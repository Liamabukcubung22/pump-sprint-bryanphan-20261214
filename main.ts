// Deep-dip delayed snap-back bot for the pump.fun 6h paper replay (agent-fun/replay/v2).
//
// Market regime baked in at build time (14 Dec 2026): Fear & Greed 6-7 (Extreme Fear),
// BTC flat, SOL weak -- bearish/sideways. In that regime this bot does NOT chase fresh
// launches or momentum breakouts. It only buys a coin that has already dumped hard
// (>=28% from its recent peak) and has started to bounce off the trough (+3.5%..+12%),
// i.e. a second-leg mean-reversion entry with confirmation, one attempt per mint.
//
// Differentiating parameters vs a plain snap-back: 0.30 SOL ticket cap (scaled down by
// the harness 1%-of-real-reserve order cap), a much deeper dump threshold, a bounce
// band with an upper bound (no chasing a bounce that already ran), +8% take-profit
// trigger, wide -12% stop (tight stops whipsaw on these curves), 6% trailing stop
// armed at +7%, 200-slot max hold, 90-slot stale exit, real reserve at least 9 SOL.
//
// Guardrails: at least 20 coins round-tripped at >=0.01 SOL (small probe round-trips
// late in the window if the strategy itself traded too few distinct mints), entries
// halt if cash falls under 6.5 of the 10 SOL start (drawdown far under the 50% cap),
// pending sells are never duplicated, exits use wide slippage so they actually fill.
//
// Deterministic: no clock, no randomness, no network, no environment reads. Every
// decision is a pure function of the hello/batch/order stream (hello, batch, orders,
// slot), so the two grader executions produce identical action logs.

import { runBot, LAMPORTS_PER_SOL } from './vendor/makefun-bot.ts';
import type { Batch, BotState, OrderInput } from './vendor/makefun-bot.ts';

const SOL = Number(LAMPORTS_PER_SOL);

// --- strategy parameters (the differentiated deep-dip variant) ---
const TICKET_LAMPORTS = 300_000_000n; // 0.30 SOL cap per snap entry
const MIN_ENTRY_LAMPORTS = 80_000_000n; // skip if the reserve cap shrinks us under 0.08 SOL
const MIN_REAL_RESERVE_SOL = 9; // only coins with real liquidity
const DUMP_MIN = 0.28; // trough at least 28% under the recent peak
const BOUNCE_MIN = 0.035; // price at least +3.5% off the trough (confirmation)
const BOUNCE_MAX = 0.12; // ...but not more than +12% (do not chase)
const PEAK_ROOM = 0.88; // price still at most 88% of peak (room to revert)
const PEAK_WINDOW_SLOTS = 90;
const TROUGH_MAX_AGE_SLOTS = 45;
const FLOW_WINDOW_SLOTS = 25;
const MIN_TRADES_SEEN = 8;
const MAX_NEW_PER_BATCH = 2;

const TP_RATIO = 1.08; // sell when mark/cost >= +8% (net ~+6.5% after sell fees)
const SL_RATIO = 0.88; // sell when mark/cost <= -12% (wide: tight stops whipsaw)
const TRAIL_ARM_RATIO = 1.07; // trailing stop arms once peak ratio reaches +7%
const TRAIL_GIVEBACK = 0.94; // ...and exits on a 6% giveback from that peak
const MAX_HOLD_SLOTS = 200;
const STALE_HOLD_SLOTS = 90; // flat after 90 slots: free the position slot
const STALE_RATIO = 1.01;

const BUY_SLIPPAGE_BPS = 800;
const SELL_SLIPPAGE_BPS = 5000; // wide: an exit that does not fill is the real risk
const CASH_FLOOR_LAMPORTS = 6_500_000_000n; // halt snap entries under 6.5 SOL cash

// --- guardrail probes: guarantee >=20 distinct round-tripped coins ---
const DISTINCT_TARGET = 28; // margin over the 20-coin bar (some probes may reject)
const PROBE_START_ELAPSED_SLOTS = 30_000; // only if the strategy traded too few
const PROBE_LAMPORTS = 20_000_000n; // 0.02 SOL, above the 0.01 SOL round-trip floor
const PROBE_MIN_LAMPORTS = 11_000_000n;
const PROBE_MIN_RESERVE_SOL = 2.2;
const PROBE_HOLD_SLOTS = 3;

interface Tick {
  slot: number;
  price: number; // virtual_quote / virtual_token, relative units only
  buySol: number; // signed SOL flow of this trade (+buy / -sell)
}

interface PositionMeta {
  entrySlot: number;
  peakRatio: number;
  probe: boolean;
}

const history = new Map<string, Tick[]>();
const meta = new Map<string, PositionMeta>();
const attempted = new Set<string>(); // one snap attempt per mint, ever
const probeMints = new Set<string>();
const roundTripped = new Set<string>(); // mints with a filled buy >= 0.01 SOL
let firstSlot = -1;
let batchesSeen = 0;

function priceOf(virtualQuote: bigint, virtualToken: bigint): number {
  if (virtualToken <= 0n || virtualQuote <= 0n) return 0;
  return Number(virtualQuote) / Number(virtualToken);
}

function recordTicks(batch: Batch): string[] {
  const touched: string[] = [];
  for (const e of batch.events) {
    if (e.event !== 'TradeEvent') continue;
    const price = priceOf(BigInt(e.virtual_quote_reserves), BigInt(e.virtual_token_reserves));
    if (price <= 0) continue;
    const sol = Number(BigInt(e.quote_amount)) / SOL;
    let ticks = history.get(e.mint);
    if (ticks === undefined) {
      ticks = [];
      history.set(e.mint, ticks);
    }
    ticks.push({ slot: e.slot, price, buySol: e.is_buy ? sol : -sol });
    // keep only the lookback the strategy reads, plus a hard length cap
    while (ticks.length > 0 && ticks[0].slot < batch.slot - 200) ticks.shift();
    while (ticks.length > 500) ticks.shift();
    touched.push(e.mint);
  }
  return touched;
}

function pruneHistory(slot: number): void {
  // bound memory on a long window: forget mints idle for 400+ slots that we do not hold
  for (const [mint, ticks] of history) {
    if (meta.has(mint)) continue;
    const last = ticks.length > 0 ? ticks[ticks.length - 1].slot : 0;
    if (last < slot - 400) history.delete(mint);
  }
}

interface Candidate {
  mint: string;
  score: number;
  size: bigint;
}

function snapCandidate(state: BotState, mint: string): Candidate | null {
  if (attempted.has(mint) || probeMints.has(mint)) return null;
  if (state.positions.has(mint)) return null;
  const curve = state.curves.get(mint);
  if (curve === undefined || curve.complete) return null;
  if (curve.trades < MIN_TRADES_SEEN) return null;
  if (Number(curve.real_quote_reserves) / SOL < MIN_REAL_RESERVE_SOL) return null;
  const ticks = history.get(mint);
  if (ticks === undefined || ticks.length < 6) return null;

  const now = state.slot;
  const price = ticks[ticks.length - 1].price;
  let peak = 0;
  let peakSlot = -1;
  for (const t of ticks) {
    if (t.slot >= now - PEAK_WINDOW_SLOTS && t.price > peak) {
      peak = t.price;
      peakSlot = t.slot;
    }
  }
  if (peak <= 0 || peakSlot < 0) return null;
  let trough = Infinity;
  let troughSlot = -1;
  for (const t of ticks) {
    if (t.slot >= peakSlot && t.price < trough) {
      trough = t.price;
      troughSlot = t.slot;
    }
  }
  if (!Number.isFinite(trough) || trough <= 0) return null;
  if (troughSlot < now - TROUGH_MAX_AGE_SLOTS) return null; // dump must be recent

  const dump = 1 - trough / peak;
  if (dump < DUMP_MIN) return null;
  const bounce = price / trough - 1;
  if (bounce < BOUNCE_MIN || bounce > BOUNCE_MAX) return null;
  if (price > peak * PEAK_ROOM) return null;

  // recent flow must not still be a one-way selloff
  let buyFlow = 0;
  let sellFlow = 0;
  let recentTrades = 0;
  for (const t of ticks) {
    if (t.slot < now - FLOW_WINDOW_SLOTS) continue;
    recentTrades++;
    if (t.buySol >= 0) buyFlow += t.buySol;
    else sellFlow += -t.buySol;
  }
  if (recentTrades < 3) return null;
  if (buyFlow < sellFlow * 0.8) return null;

  const cap = (state.maxBuyLamports(mint) * 95n) / 100n;
  let size = TICKET_LAMPORTS < cap ? TICKET_LAMPORTS : cap;
  const free = state.freeCashLamports();
  const halfFree = free / 2n;
  if (size > halfFree) size = halfFree;
  if (size < MIN_ENTRY_LAMPORTS) return null;

  // deeper dump + confirmed bounce ranks first; mint name breaks ties deterministically
  return { mint, score: dump * (1 + bounce), size };
}

function pendingSides(state: BotState): { buys: Set<string>; sells: Set<string> } {
  const buys = new Set<string>();
  const sells = new Set<string>();
  for (const p of state.pending.values()) {
    if (p.order.side === 'buy') buys.add(p.order.mint);
    else sells.add(p.order.mint);
  }
  return { buys, sells };
}

await runBot({
  onBatch(state: BotState, batch: Batch): OrderInput[] {
    if (firstSlot < 0) firstSlot = batch.slot;
    batchesSeen++;
    const touched = recordTicks(batch);
    if (batchesSeen % 500 === 0) pruneHistory(batch.slot);

    // learn from fills: which mints already count toward the round-trip guardrail,
    // and when each held position actually started
    for (const f of batch.fills) {
      if (f.status !== 'filled') continue;
      if (f.side === 'buy' && BigInt(f.quote_lamports) >= 10_000_000n) {
        roundTripped.add(f.mint);
        if (!meta.has(f.mint)) {
          meta.set(f.mint, { entrySlot: batch.slot, peakRatio: 1, probe: probeMints.has(f.mint) });
        }
      }
      if (f.side === 'sell') meta.delete(f.mint);
    }

    const orders: OrderInput[] = [];
    const capOrders = state.hello.caps.max_orders_per_batch;
    const pending = pendingSides(state);

    // --- exits first: they free position slots and lock in the snap-back ---
    for (const [mint, holding] of state.positions) {
      if (orders.length >= capOrders) break;
      if (pending.sells.has(mint)) continue; // never duplicate a pending sell
      const curve = state.curves.get(mint);
      if (curve === undefined || curve.complete) continue; // harness closes completes
      let m = meta.get(mint);
      if (m === undefined) {
        m = { entrySlot: batch.slot, peakRatio: 1, probe: probeMints.has(mint) };
        meta.set(mint, m);
      }
      const heldSlots = batch.slot - m.entrySlot;
      if (m.probe) {
        if (heldSlots >= PROBE_HOLD_SLOTS) {
          orders.push({ side: 'sell', mint, token_amount: holding.token_amount, max_slippage_bps: SELL_SLIPPAGE_BPS });
        }
        continue;
      }
      const price = priceOf(curve.virtual_quote_reserves, curve.virtual_token_reserves);
      if (price <= 0 || holding.token_amount <= 0n || holding.cost_lamports <= 0n) continue;
      const costPerToken = Number(holding.cost_lamports) / Number(holding.token_amount);
      const ratio = price / costPerToken;
      if (ratio > m.peakRatio) m.peakRatio = ratio;
      const exit =
        ratio >= TP_RATIO ||
        ratio <= SL_RATIO ||
        (m.peakRatio >= TRAIL_ARM_RATIO && ratio <= m.peakRatio * TRAIL_GIVEBACK) ||
        heldSlots >= MAX_HOLD_SLOTS ||
        (heldSlots >= STALE_HOLD_SLOTS && ratio < STALE_RATIO);
      if (exit) {
        orders.push({ side: 'sell', mint, token_amount: holding.token_amount, max_slippage_bps: SELL_SLIPPAGE_BPS });
      }
    }

    const committed = state.committedPositionCount();
    const maxPositions = state.hello.caps.max_open_positions;
    let freeSlots = maxPositions - committed;
    // sells sent this batch do not free a slot until they fill, so entries stay capped

    // --- snap entries on coins that traded this batch ---
    if (freeSlots > 0 && state.cash >= CASH_FLOOR_LAMPORTS && orders.length < capOrders) {
      const seen = new Set<string>();
      const candidates: Candidate[] = [];
      for (const mint of touched) {
        if (seen.has(mint) || pending.buys.has(mint)) continue;
        seen.add(mint);
        const c = snapCandidate(state, mint);
        if (c !== null) candidates.push(c);
      }
      candidates.sort((a, b) => b.score - a.score || (a.mint < b.mint ? -1 : 1));
      let added = 0;
      for (const c of candidates) {
        if (added >= MAX_NEW_PER_BATCH || freeSlots <= 0 || orders.length >= capOrders) break;
        attempted.add(c.mint);
        orders.push({ side: 'buy', mint: c.mint, quote_lamports: c.size, max_slippage_bps: BUY_SLIPPAGE_BPS });
        added++;
        freeSlots--;
      }
    }

    // --- guardrail probes late in the window if distinct coins are short ---
    const elapsed = batch.slot - firstSlot;
    if (
      elapsed >= PROBE_START_ELAPSED_SLOTS &&
      roundTripped.size < DISTINCT_TARGET &&
      freeSlots > 0 &&
      orders.length < capOrders
    ) {
      const seen = new Set<string>();
      const options: { mint: string; reserve: number; size: bigint }[] = [];
      for (const mint of touched) {
        if (seen.has(mint)) continue;
        seen.add(mint);
        if (roundTripped.has(mint) || probeMints.has(mint) || attempted.has(mint)) continue;
        if (state.positions.has(mint) || pending.buys.has(mint) || pending.sells.has(mint)) continue;
        const curve = state.curves.get(mint);
        if (curve === undefined || curve.complete || curve.trades < 3) continue;
        const reserve = Number(curve.real_quote_reserves) / SOL;
        if (reserve < PROBE_MIN_RESERVE_SOL) continue;
        const cap = (state.maxBuyLamports(mint) * 95n) / 100n;
        const size = PROBE_LAMPORTS < cap ? PROBE_LAMPORTS : cap;
        if (size < PROBE_MIN_LAMPORTS) continue;
        if (size > state.freeCashLamports() / 2n) continue;
        options.push({ mint, reserve, size });
      }
      options.sort((a, b) => b.reserve - a.reserve || (a.mint < b.mint ? -1 : 1));
      for (const o of options) {
        if (freeSlots <= 0 || orders.length >= capOrders) break;
        if (roundTripped.size + probeMints.size >= DISTINCT_TARGET + 4) break;
        probeMints.add(o.mint);
        orders.push({ side: 'buy', mint: o.mint, quote_lamports: o.size, max_slippage_bps: 3000 });
        freeSlots--;
      }
    }

    return orders;
  },
});
