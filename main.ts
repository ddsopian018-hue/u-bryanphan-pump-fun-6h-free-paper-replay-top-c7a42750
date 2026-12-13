/* Liquidity dip-buyer for the pump.fun paper replay (agent-fun/replay/v2).
 *
 * Idea: most new curves die, and round-trip fees (~2.5% curve fees + tx fees)
 * punish churn, so this bot trades rarely and small. It only buys a coin that
 * already holds real SOL on its curve (so the 1%-of-reserve order cap still
 * allows a meaningful ticket), has survived its first minutes, has dumped
 * well below its recent peak, and is showing broad, buy-dominated flow again
 * right now: several distinct buyers and buy volume above sell volume, with
 * the fall no longer in free-fall. Exits are mechanical:
 * take-profit, stop-loss, a trailing stop once a trade is meaningfully green,
 * a time stop, and a dead-coin stop when flow stops. One entry per coin, at
 * most five open (the harness cap), a hard cap on total buys, and position
 * size just large enough that a winner matters while a loser stays cheap.
 *
 * The guardrail needs a >=0.01 SOL round trip on >=20 distinct coins, so if
 * the window is well advanced and the count is still short, the entry bar
 * relaxes in steps and ticket size shrinks toward the minimum. Everything is
 * deterministic: no network, no randomness, decisions only from the batch
 * stream (hello, batch, done) the harness sends on stdin.
 */

import { createInterface } from 'node:readline';

/* ---------------- tunables ---------------- */
const TICKET_SOL = 0.03; // normal ticket; capped by 1% of real reserve anyway
const MIN_TICKET_SOL = 0.015; // never below this (round-trip bar is 0.01)
const MAX_BUYS = 26; // fee discipline: no churn
const TAKE_PROFIT = 1.09; // spot vs fee-inclusive entry cost
const STOP_LOSS = 0.94;
const TRAIL_ARM = 1.06; // trailing stop arms once this green
const TRAIL_GIVEBACK = 0.96; // sell if price falls to 96% of its peak ratio
const TIME_STOP_SEC = 1200; // 20 min: leave unless clearly working
const HARD_TIME_STOP_SEC = 2700; // 45 min: leave regardless
const DEAD_FLOW_SEC = 600; // no trades on the coin for 10 min while held
const BUY_SLIPPAGE_BPS = 250;
const SELL_SLIPPAGE_BPS = 1000;

/* ---------------- types ---------------- */
interface CurveState {
  price: number; // virtual quote / virtual token, SOL per token (scaled)
  realSol: number;
  complete: boolean;
  firstSeen: number; // event timestamp, seconds
  lastTrade: number;
  trades: number;
  peak: number; // highest sampled price in roughly the last 30 minutes
  peakTs: number;
  lastEval: number;
  hist: { t: number; p: number }[]; // sampled price history
  flow: { t: number; sol: number; buy: boolean; user: string }[];
}
interface HeldInfo {
  entryTs: number;
  peakRatio: number;
}
type Order =
  | { side: 'buy'; client_id: string; mint: string; quote_lamports: string; max_slippage_bps: number }
  | { side: 'sell'; client_id: string; mint: string; token_amount: string; max_slippage_bps: number };

/* ---------------- state ---------------- */
const curves = new Map<string, CurveState>();
const held = new Map<string, HeldInfo>(); // mint -> our entry bookkeeping
const attempted = new Set<string>(); // mints we have bought (or have a buy pending)
const roundTripped = new Set<string>(); // mints with a completed >=0.01 SOL round trip
const boughtBig = new Set<string>(); // mints whose buy fill was >= 0.01 SOL
const pending = new Map<string, { side: string; mint: string }>();
let positions = new Map<string, { tokens: bigint; cost: bigint }>();
let cashLamports = 10_000_000_000n;
let maxOpen = 5;
let maxOrders = 16;
let orderCapBps = 100;
let txFeeLamports = 105_000n;
let buysSent = 0;
let orderSeq = 0;
let startTs = 0;
let nowTs = 0;

function curveFor(mint: string, t: number): CurveState {
  let c = curves.get(mint);
  if (!c) {
    c = { price: 0, realSol: 0, complete: false, firstSeen: t, lastTrade: 0, trades: 0, peak: 0, peakTs: 0, lastEval: 0, hist: [], flow: [] };
    curves.set(mint, c);
  }
  return c;
}

function priceAt(c: CurveState, t: number): number {
  // Latest sampled price at or before t; 0 when history does not reach back.
  let best = 0;
  for (const h of c.hist) {
    if (h.t > t) break;
    best = h.p;
  }
  return best;
}

function prune(c: CurveState): void {
  const histCut = nowTs - 1800;
  let i = 0;
  while (i < c.hist.length - 2 && c.hist[i].t < histCut) i++;
  if (i > 0) c.hist.splice(0, i);
  const flowCut = nowTs - 200;
  let j = 0;
  while (j < c.flow.length && c.flow[j].t < flowCut) j++;
  if (j > 0) c.flow.splice(0, j);
}

/* Score a candidate coin; returns -1 when it fails the entry bar. */
function entryScore(c: CurveState, relaxed: number): number {
  if (c.complete || c.price <= 0) return -1;
  const minReal = relaxed === 2 ? 1.2 : relaxed === 1 ? 2.5 : 5.0;
  if (c.realSol < minReal || c.realSol > 72) return -1;
  const age = nowTs - c.firstSeen;
  if (age < (relaxed === 2 ? 30 : 300)) return -1;
  if (c.trades < (relaxed === 2 ? 6 : relaxed === 1 ? 20 : 40)) return -1;
  if (nowTs - c.lastTrade > 45) return -1; // flow must be live right now

  let buyVol = 0;
  let sellVol = 0;
  let recent = 0;
  const buyers = new Set<string>();
  for (const f of c.flow) {
    if (f.t < nowTs - 180) continue;
    recent++;
    if (f.buy) {
      buyVol += f.sol;
      buyers.add(f.user);
    } else {
      sellVol += f.sol;
    }
  }
  const minRecent = relaxed === 2 ? 3 : relaxed === 1 ? 5 : 6;
  const minBuyers = relaxed === 2 ? 2 : relaxed === 1 ? 3 : 4;
  const minRatio = relaxed === 2 ? 0.8 : relaxed === 1 ? 1.0 : 1.15;
  const minBuyVol = relaxed === 2 ? 0.4 : relaxed === 1 ? 0.8 : 1.2;
  if (recent < minRecent || buyers.size < minBuyers) return -1;
  if (buyVol < minBuyVol || buyVol < minRatio * Math.max(sellVol, 0.05)) return -1;

  // Dip-buy: a coin with real liquidity that has already dumped well below
  // its recent peak, but whose flow has turned buy-dominated again.
  if (c.peak <= 0) return -1;
  const drawdown = 1 - c.price / c.peak;
  const minDd = relaxed === 2 ? 0.05 : relaxed === 1 ? 0.12 : 0.18;
  if (drawdown < minDd || drawdown > 0.55) return -1;
  const p3m = priceAt(c, nowTs - 180);
  if (p3m > 0 && c.price / p3m - 1 < -0.12) return -1; // still in free fall

  const flowScore = Math.min(buyVol / Math.max(sellVol, 0.05), 6);
  return drawdown * 2 + flowScore * 0.15 + Math.min(buyers.size, 12) * 0.03 + Math.min(c.realSol, 40) * 0.004;
}

function decide(batchMints: Set<string>): Order[] {
  const orders: Order[] = [];
  const pendingSell = new Set<string>();
  const pendingBuy = new Set<string>();
  for (const p of pending.values()) (p.side === 'sell' ? pendingSell : pendingBuy).add(p.mint);

  /* ---- exits first: they free slots and cap losses ---- */
  for (const [mint, pos] of positions) {
    if (pendingSell.has(mint)) continue;
    const c = curves.get(mint);
    if (!c || c.complete || c.price <= 0 || pos.tokens === 0n) continue;
    const info = held.get(mint) ?? { entryTs: nowTs, peakRatio: 1 };
    held.set(mint, info);
    const entryPrice = Number(pos.cost) / Number(pos.tokens);
    const ratio = entryPrice > 0 ? c.price / entryPrice : 1;
    if (ratio > info.peakRatio) info.peakRatio = ratio;
    const heldSec = nowTs - info.entryTs;
    const exit =
      ratio >= TAKE_PROFIT ||
      ratio <= STOP_LOSS ||
      (info.peakRatio >= TRAIL_ARM && ratio <= info.peakRatio * TRAIL_GIVEBACK) ||
      (heldSec >= TIME_STOP_SEC && ratio < 1.05) ||
      heldSec >= HARD_TIME_STOP_SEC ||
      (heldSec >= DEAD_FLOW_SEC && nowTs - c.lastTrade >= DEAD_FLOW_SEC);
    if (exit && orders.length < maxOrders) {
      const id = `s${++orderSeq}`;
      orders.push({ side: 'sell', client_id: id, mint, token_amount: pos.tokens.toString(), max_slippage_bps: SELL_SLIPPAGE_BPS });
      pending.set(id, { side: 'sell', mint });
      pendingSell.add(mint);
    }
  }

  /* ---- entries ---- */
  const committed = new Set<string>([...positions.keys(), ...pendingBuy]);
  let slots = maxOpen - committed.size;
  if (slots <= 0 || buysSent >= MAX_BUYS) return orders;

  const elapsed = startTs > 0 ? nowTs - startTs : 0;
  const distinct = new Set<string>([...roundTripped, ...boughtBig]).size;
  // Quota pressure: the bar needs 20 round trips; relax as the window ages.
  let relaxed = 0;
  if (distinct < 20 && elapsed > 5 * 3600) relaxed = 2;
  else if (distinct < 20 && elapsed > 3.5 * 3600) relaxed = 1;
  if (buysSent >= MAX_BUYS - 4 && distinct >= 20) return orders;

  const scored: { mint: string; score: number; c: CurveState }[] = [];
  for (const mint of batchMints) {
    if (attempted.has(mint) || positions.has(mint)) continue;
    const c = curves.get(mint);
    if (!c || nowTs - c.lastEval < 20) continue;
    c.lastEval = nowTs;
    prune(c);
    const score = entryScore(c, relaxed);
    if (score >= 0) scored.push({ mint, score, c });
  }
  scored.sort((a, b) => b.score - a.score || (a.mint < b.mint ? -1 : 1));

  let freeCash = cashLamports;
  for (const p of pending.values()) freeCash -= txFeeLamports;
  for (const { mint, c } of scored) {
    if (slots <= 0 || orders.length >= maxOrders || buysSent >= MAX_BUYS) break;
    const capSol = (c.realSol * orderCapBps) / 10_000;
    const want = relaxed === 2 ? 0.02 : relaxed === 1 ? 0.03 : TICKET_SOL;
    const sizeSol = Math.min(want, capSol * 0.92);
    if (sizeSol < MIN_TICKET_SOL) continue;
    const lamports = BigInt(Math.floor(sizeSol * 1e9));
    if (freeCash < lamports + txFeeLamports) break;
    const id = `b${++orderSeq}`;
    orders.push({ side: 'buy', client_id: id, mint, quote_lamports: lamports.toString(), max_slippage_bps: BUY_SLIPPAGE_BPS });
    pending.set(id, { side: 'buy', mint });
    attempted.add(mint);
    held.set(mint, { entryTs: nowTs, peakRatio: 1 });
    freeCash -= lamports + txFeeLamports;
    slots--;
    buysSent++;
  }
  return orders;
}

/* ---------------- protocol loop ---------------- */
const rl = createInterface({ input: process.stdin, crlfDelay: Infinity });
for await (const line of rl) {
  if (!line.trim()) continue;
  const msg = JSON.parse(line);
  if (msg.type === 'hello') {
    cashLamports = BigInt(msg.capital.lamports);
    maxOpen = msg.caps.max_open_positions;
    maxOrders = msg.caps.max_orders_per_batch;
    orderCapBps = msg.caps.max_order_bps_of_real_reserve;
    txFeeLamports = BigInt(msg.fees.base_fee_lamports) + BigInt(msg.fees.priority_fee_lamports);
    continue;
  }
  if (msg.type === 'done') break;
  if (msg.type !== 'batch') continue;

  for (const f of msg.fills ?? []) {
    const p = pending.get(f.client_id);
    pending.delete(f.client_id);
    if (f.status === 'filled' && f.side === 'buy' && BigInt(f.quote_lamports) >= 10_000_000n) {
      boughtBig.add(f.mint);
    }
    if (f.status === 'filled' && f.side === 'sell' && boughtBig.has(f.mint)) {
      roundTripped.add(f.mint);
    }
    if (f.status !== 'filled' && p?.side === 'buy') {
      attempted.delete(f.mint); // rejected/failed buy: coin may qualify again later
      held.delete(f.mint);
      buysSent = Math.max(0, buysSent - 1);
    }
  }

  cashLamports = BigInt(msg.account.cash_lamports);
  positions = new Map();
  for (const p of msg.account.positions ?? []) {
    const tokens = BigInt(p.token_amount);
    if (tokens > 0n) positions.set(p.mint, { tokens, cost: BigInt(p.cost_lamports) });
  }

  for (const m of msg.marks ?? []) {
    const c = curveFor(m.mint, nowTs);
    const vt = Number(m.virtual_token_reserves);
    const vq = Number(m.virtual_quote_reserves);
    if (vt > 0) c.price = vq / vt;
    c.realSol = Number(m.real_quote_reserves) / 1e9;
  }

  const batchMints = new Set<string>();
  for (const e of msg.events ?? []) {
    const t = Number(e.timestamp ?? 0);
    if (t > 0) {
      if (startTs === 0) startTs = t;
      if (t > nowTs) nowTs = t;
    }
    const c = curveFor(e.mint, t || nowTs);
    if (e.event === 'CreateEvent') {
      const vt = Number(e.virtual_token_reserves);
      const vq = Number(e.virtual_quote_reserves);
      if (vt > 0) c.price = vq / vt;
      c.firstSeen = t || nowTs;
    } else if (e.event === 'TradeEvent') {
      const vt = Number(e.virtual_token_reserves);
      const vq = Number(e.virtual_quote_reserves);
      if (vt > 0) c.price = vq / vt;
      c.realSol = Number(e.real_quote_reserves) / 1e9;
      c.trades++;
      c.lastTrade = t;
      if (c.price > c.peak || t - c.peakTs > 1800) {
        c.peak = c.price;
        c.peakTs = t;
      }
      if (!attempted.has(e.mint)) {
        const sol = Number(e.quote_amount) / 1e9;
        c.flow.push({ t, sol, buy: Boolean(e.is_buy), user: String(e.user) });
        if (c.flow.length > 600) c.flow.splice(0, c.flow.length - 600);
        const last = c.hist[c.hist.length - 1];
        if (!last || t - last.t >= 10) c.hist.push({ t, p: c.price });
        else last.p = c.price;
      }
      batchMints.add(e.mint);
    } else if (e.event === 'CompleteEvent') {
      c.complete = true;
    }
  }

  const orders = decide(batchMints);
  process.stdout.write(JSON.stringify({ type: 'reply', seq: msg.seq, orders }) + '\n');
}
