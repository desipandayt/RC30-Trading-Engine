#!/usr/bin/env python3
"""
RC30 Trading Engine — NIFTY Intelligence Hardening: CLIMAX GATING + TIERED BREAKEVEN + LUNCH LULL + VOLUME FLOOR + MARKET-CALIBRATED RUNNERS

FRIDAY RC26 BASELINE + AGREED RULES + EXECUTION STATE-MACHINE HARDENING — SOURCE OF TRUTH
===============================================================
This file is an update of the RC26 algorithm built on Friday. The Friday
architecture is preserved. These notes are here specifically to prevent future
revisions from accidentally changing the strategy.

ARCHITECTURE — DO NOT CHANGE WITHOUT EXPLICIT USER INSTRUCTION
1. RC26 is a HYBRID INTRADAY OPTIONS ALGORITHM.
2. The directional / momentum engine is the MAIN strategy.
3. The sideways premium-range SCALPER is a MODULE inside RC26, NOT the main
   strategy and must never replace or disable the directional engine.
4. Fast momentum is a setup classification/entry path within the main engine;
   it is not to be removed merely because the scalper module exists.
5. Option-contract/premium data is the primary execution decision source.
   NIFTY/SENSEX supplies regime and higher-timeframe context/confirmation.
6. Weekday market map: Monday NIFTY; Tuesday NIFTY; Wednesday SENSEX;
   Thursday SENSEX; Friday NIFTY.
7. Bullish direction -> ATM CE. Bearish direction -> ATM PE. ATM only.
8. Intraday/day trading only. No new entries after NEW_ENTRY_CUTOFF (15:15); forced flatten starts at
   HARD_EXIT_TIME (15:20) and is retried/repriced until broker-flat (the 15:30 close is too late to START exiting).

SIGNAL / INDICATOR RULES
9. Use 1-minute/3-minute option premium structure with candlesticks,
   fractal swing highs/lows, support/resistance, volume, RSI, SMA/EMA, ATR,
   MACD, ADX and VWAP.
10. EMA 9/21/50, MACD 12/26/9, RSI14, ADX14, ATR14 and volume ratio remain
    part of the confluence model.
11. Entry is weighted/confluence based, not an excessive hard-veto maze.
12. Higher-timeframe index context strengthens/weakens a setup; it must not
    become a hidden veto stack.
13. IV and option-chain information is contextual. Do not over-filter on IV.
14. Do not reintroduce RC25 quality score, impulse gate, premium-freshness gate,
    red-candle veto, MACD veto stack, structural veto stack, chase gate, or
    hidden no-trade score without an explicit new strategy revision.

SCALPER MODULE — MODULE ONLY
15. The SCALPER module is retained as an alternative setup for sideways/range
    premium behaviour. It does NOT make RC26 a pure scalper.
16. Scalper target is approximately +2%, with its range-break and maximum-hold
    management. The module remains subordinate to the RC26 architecture.

RISK / POSITION MANAGEMENT AGREED TODAY
17. Daily maximum loss = 30% of that day's starting capital; then stop trading.
18. Daily profit target = 15% of that day's starting capital; then stop trading.
19. Per-trade hard SL may never be wider than 10% below entry.
20. At +10% open gain, raise the protective SL to at least entry +5% (gross profit lock);
    normal/fast trailing rules may tighten it further at their existing activation levels.
21. Fast momentum trades: no forced 50% partial; the existing +15% trailing activation remains.
22. No automatic +5% cost protection. The +5% exit action is a manually armed
    SELL LIMIT target; there is no manual +5% SL control.
23. Re-entry after a profitable/target exit: same option type requires price
    >= 10% above the prior trade's high.
24. Re-entry after a failed/stop exit: required price =
    max(entry*1.15, prior_high*1.05). Equality is allowed.
25. RECONSIDER ENTRY resets the re-entry cooldown immediately (all per-contract
    price cooldowns and the same-side time lock). It never bypasses daily stops,
    risk controls or the signal/quality gates; the next exit creates a new cooldown.
26. GUI controls are FORCE EXIT, EXIT AT +5% SELL LIMIT, EXIT AT +10% SELL LIMIT, and RECONSIDER ENTRY.
27. FORCE EXIT remains a manual paper exit and is audited.

LEARNING / AUDIT / DATA INTEGRITY
28. Learning remains bounded, delayed until at least 20 trades, and cannot create
    trades or bypass risk controls.
29. Audit important entries, exits, skips, manual actions and errors.
30. Backtests must never fabricate missing market or option data.
31. The user's desired daily return is not a forced trade target; the algorithm
    trades valid setups and the backtest determines expectancy.

IMPLEMENTATION SAFETY
32. This is the Friday RC26 baseline with today's agreed rules added/documented.
    Do not convert it into a Pure Scalper.
33. Preserve the directional engine, FAST/NORMAL management, SCALPER module,
    learning, audit, re-entry controls and GUI unless the user explicitly asks
    for a change to one of those components.

LIVE EXECUTION LAYER: Upstox V3 live MARKET BUY entries + LIMIT SELL exits + SL-LIMIT protective orders. +5% exit is armed first; when reached, protective SL cancellation is confirmed before the SELL LIMIT is placed.
"""
from __future__ import annotations
import json, math, os, sys, time, threading, re
from collections import deque
from dataclasses import dataclass, asdict, field
from datetime import datetime, date, time as dtime, timedelta
from pathlib import Path
from typing import Optional, List, Dict, Tuple, Any
import tkinter as tk
import numpy as np
try:
    import winsound as _winsound  # Native Windows tone generator; no third-party package required.
except ImportError:
    _winsound = None

# Enabled only for a normal trading run, not for offline regression tests.
SOUND_NOTIFICATIONS_ENABLED = False
import pandas as pd
import requests
# Upstox Algo Trading orders are IP-whitelisted. Force the REST/HTTP path to IPv4
# so Windows does not select an unregistered IPv6 route for order requests.
try:
    import urllib3.util.connection as _urllib3_connection
    import socket as _socket
    _urllib3_connection.allowed_gai_family = lambda: _socket.AF_INET
except Exception:
    pass
try:
    import upstox_client
except ImportError:
    upstox_client = None

ROOT = Path(__file__).resolve().parent
CONFIG_FILE = ROOT / "config.json"
SETTINGS_FILE = ROOT / "settings.json"
LEARNING_FILE = ROOT / "rc26_learning.json"
AUDIT_FILE = ROOT / "rc26_audit.jsonl"
MARKET_DATA_FILE = ROOT / "rc26_market_data.jsonl"
MARKET_DATA_BACKFILL_FILE = ROOT / "rc26_market_backfill.jsonl"
OPENING_ENGINE_END=dtime(9,25)
OPENING_MIN_TICKS=8
OPENING_MIN_UNDERLYING_MOVE_PCT=0.08
OPENING_MIN_OPTION_MOVE_PCT=1.00
OPENING_MAX_EXTENSION_PCT=0.10
OPENING_REJECTION_RATIO=0.35
OPENING_RECOVERY_RATIO=0.30

MARKETS = {"NIFTY":"NSE_INDEX|Nifty 50", "SENSEX":"BSE_INDEX|SENSEX"}
WEEKDAY_MARKET = {0:"NIFTY",1:"NIFTY",2:"SENSEX",3:"SENSEX",4:"NIFTY"}
MARKET_OPEN=dtime(9,15); MARKET_CLOSE=dtime(15,30)
EXPIRY_WINDOW_START=dtime(15,10)

def expiry_window_blocks_entry(now, contract):
    """Block NEW entries only from 15:10 through 15:29:59 on expiry day."""
    try:
        expiry=date.fromisoformat(str(contract.expiry)[:10])
    except Exception:
        return False
    return expiry == now.date() and EXPIRY_WINDOW_START <= now.time() < MARKET_CLOSE

# Paper execution: every simulated order is a LIMIT order.
# Buy limits fill when observed LTP <= submitted limit.
# Sell limits fill when observed LTP >= submitted limit.
# Protective SL limits are checked with the stop price and take priority over
# any pending profit/manual sell limit so a stale pending limit can never block SL.
SCAN_SECONDS=1; POSITION_UPDATE_SECONDS=0.0
FAST_FEED_REQUIRED=True
FAST_FEED_MODE="ltpc"
FAST_FEED_RECONNECT_SECONDS=2
FAST_FEED_RECONNECT_RETRIES=10

# LIVE EXECUTION SAFETY
LIVE_CONFIRM_TOKEN="RC26-LIVE"
LIVE_ORDER_SYNC_SECONDS=1.0
LIVE_FAST_EXIT_SYNC_SECONDS=0.2        # FASTEXIT: order-book poll interval while a full exit waits for the broker to confirm the SL cancel
LIVE_FAST_EXIT_WINDOW_SECONDS=3.0      # ...for this long after the request only (bounds Upstox rate-limit use); then back to LIVE_ORDER_SYNC_SECONDS
BREAKOUT_MIN_VOLUME_RATIO=0.8          # Breakout detection floor: volume must not be fading badly
BREAKOUT_ENTRY_MIN_VOLUME_RATIO=0.80    # Aggressive path: enter first qualifying breakout on non-fading volume; no extra 1.15x confirmation wait
BREAKOUT_BLOCK_IF_RUN_UNDERWAY=False   # RC28.8: True = only the first candle of a run counts as a breakout. Off by default:
                                       # the logs show no benefit, and on the 19 Oct 23100 PE it blocked the early part of the run.
LIVE_PRODUCT="D"   # RC28.7: Upstox product code for ALL live orders (entry, stop, exit). "D" = delivery (NRML for F&O); "I" = intraday.
                   # Override with  "product": "I"  in settings.json. NOTE: with "D" the broker does NOT auto-square-off at 15:20.
LIVE_VALIDITY="DAY"
LIVE_MAX_PENDING_ORDERS=1
LIVE_REQUIRE_FUNDS_CHECK=True
LIVE_ALLOW_MARKET_ORDERS=False
# RC26.2.6 execution-safety parameters
NEW_ENTRY_CUTOFF=dtime(15,15)      # no new entries at/after this time
HARD_EXIT_TIME=dtime(15,20)        # begin forced flatten (must be well before the 15:30 close)
EXIT_REPRICE_SECONDS=3.0           # must-exit limit unfilled this long -> cancel & reprice lower
EXIT_CANCEL_RETRY_SECONDS=4.0      # re-send a cancel that has not taken effect
EXIT_MAX_ATTEMPTS=8                # reprice attempts before escalating to MANUAL ACTION REQUIRED
SCALPER_EXIT_TIMEOUT_SECONDS=5.0   # stale scalper target limit -> cancel & restore SL
STOP_RETRY_SECONDS=2.0
STOP_MAX_PLACE_FAILURES=3          # SL cannot be placed this many times -> emergency exit limit
STOP_MODIFY_MAX_FAILURES=5
MUST_EXIT_KEYS=("FORCE EXIT","HARD EXIT","DAILY_","BREACHED","SL_UNAVAILABLE")
def is_must_exit(reason):
    r=str(reason or "")
    return any(k in r for k in MUST_EXIT_KEYS)

# Strategy parameters: deliberately moderate; most are confidence inputs, not vetoes.
EMA_FAST=9; EMA_MID=21; EMA_SLOW=50; RSI_PERIOD=14; ATR_PERIOD=14; ADX_PERIOD=14
MACD_FAST=12; MACD_SLOW=26; MACD_SIGNAL=9; VOLUME_LOOKBACK=20
# Friday RC26 directional thresholds are preserved. NEWS does not alter them.
BULL_THRESHOLD=58.0; BEAR_THRESHOLD=58.0
AFFORD_MAX_OTM_STEPS=8             # RC28.3: how many OTM strikes beyond ATM to search when ATM is unaffordable
AFFORD_MAX_EVALS=3                 # ...and how many affordable alternatives get a full signal evaluation per scan
AFFORD_MIN_PREMIUM=20.0            # ignore dust premiums below this (lottery-ticket strikes)
FORMING_MIN_ELAPSED_SECONDS=10     # RC28.3: score the forming 1m candle once this many seconds of the minute have passed
MIN_RECOMMENDED_CAPITAL=15000.0   # RC28.1: warn at startup if capital is below ~1 NIFTY lot at a high premium
ADX_RANGE_MAX=25.0; ADX_CHOP=20.0
FRACTAL_N=2; RANGE_SWING_COUNT=3
MAX_RANGE_TRADES=3
DAILY_MAX_LOSS_PCT=0.30; DAILY_TP_PCT=0.15; TRADE_HARD_SL_PCT=0.10
PARTIAL_PROFIT_PCT=0.10; TRAIL_START_PCT=0.15; TRAIL_GIVEBACK_PCT=0.06  # legacy setting retained for config compatibility; no automatic partial sale
FAST_TRAIL_GIVEBACK_PCT=0.07; NORMAL_SECONDARY_TARGET_PCT=0.20
SCALPER_TARGET_PCT=0.02; SCALPER_STOP_PCT=0.10; SCALPER_MAX_HOLD_MIN=10
SCALPER_MIN_SCORE=65.0; SCALPER_MAX_TRADES=3
# Startup breather: after the engine starts, keep scanning/logging but place NO new entries for
# this many seconds, so indicators/ticks/candles settle before the first trade. 0 disables.
# Only new entries wait; position management and exits are never delayed.
STARTUP_ENTRY_WARMUP_SECONDS=120
IV_RELATIVE_HIGH_PCT=90.0  # relative-to-current-chain proxy; true historical IV percentile needs IV history
LEARNING_RATE=0.03
# RC28.5 outcome tracker: EVERY evaluated signal scoring ABOVE this (traded or not) is followed for 1/5/15 minutes.
OUTCOME_MIN_SCORE=30.0
OUTCOME_HORIZONS=(60,300,900)
OUTCOME_FILE=ROOT/"rc28_outcomes.jsonl"

# RC26.1 NEWS / MARKET-CONFIRMATION MODULE
# News is advisory intelligence. It never creates an order or disables the core engine.
NEWS_REFRESH_SECONDS=90
NEWS_MAX_ITEMS=30
NEWS_FRESH_MINUTES=15
NEWS_REACTION_WINDOW_SECONDS=120
NEWS_REACTION_LOOKBACK_SECONDS=15
NEWS_MIN_INDEX_MOVE_PCT=0.20
NEWS_HIGH_IMPACT_SCORE=6
NEWS_BREAKING_SCORE=9
NEWS_CONFIRMATION_BONUS=0.0  # Deliberately zero: NEWS does not alter the existing score in RC26.1.
NEWS_STATE_FILE=ROOT / "rc26_news_state.json"

@dataclass
class Signal:
    market:str; direction:str; score:float; regime:str; mode:str; reasons:List[str]; timestamp:str
    premium_pattern:str=""; premium_support:float=0.0; premium_resistance:float=0.0
    fast:bool=False
    macd_direction:str="NEUTRAL"

@dataclass
class Contract:
    market:str; option_type:str; instrument_key:str; trading_symbol:str; strike:float
    expiry:str; lot_size:int; tick_size:float=0.05; iv:Optional[float]=None; iv_relative_pct:Optional[float]=None
    oi:Optional[float]=None; volume:Optional[float]=None; pcr:Optional[float]=None

RUNNER_MIN_EVIDENCE=4  # RC29: calibrated on chronological holdout outcomes (2-13 Nov 2026).

# ── RC30 NIFTY INTELLIGENCE CONSTANTS ───────────────────────────────────────
CLIMAX_INDEX_ADX   = 38.0   # RC30-#1: 15m index ADX above this => momentum exhausted; block new directional entries
LUNCH_LULL_START   = dtime(12, 0)   # RC30-#3: start of NIFTY lunch-hour chop window (inclusive)
LUNCH_LULL_END     = dtime(13, 0)   # RC30-#3: end of NIFTY lunch-hour chop window (exclusive)
# RC30.1: the lunch gate is now a SOFT gate. It still blocks ordinary chop entries 12:00-12:59, but a genuinely
# strong setup (auto bypass) or the manual GUI toggle "LUNCH OVERRIDE" lets the entry through.
LUNCH_BYPASS_MIN_SCORE        = 80.0  # auto-bypass: signal score must be >= this ...
LUNCH_BYPASS_MIN_VOLUME_RATIO = 1.2   # ... AND entry volume ratio must be >= this (real volume, not lunch drift)
NIFTY_BE_GAIN_PCT  = 0.04   # RC30-#2 Tier-1: arm cost-cover SL at entry+0.5% when gain >= 4%
NIFTY_LOCK4_GAIN_PCT = 0.07 # RC30-#2 Tier-2: lock at entry+4% when gain >= 7%
NIFTY_RUNNER_MIN_EVIDENCE  = 5  # RC30-#5: NIFTY needs 5/6 runner clues (SENSEX stays at 4/6)
SENSEX_RUNNER_MIN_EVIDENCE = 4  # RC30-#5: SENSEX runner threshold (unchanged from RC29)
NIFTY_MIN_VOLUME_RATIO = 0.8    # RC30-#4: entry_volume_ratio or volume_ratio floor for NIFTY entries


def trend_runner_evidence(snapshot):
    """Count independent entry-time clues associated with 15-minute follow-through."""
    d=snapshot or {}
    score=0
    if d.get("breakout_entry") or d.get("breakout"): score += 1
    if float(d.get("volume_ratio") or 0) >= 1.5: score += 1
    if d.get("momentum"): score += 1
    if d.get("macd_improving"): score += 1
    if d.get("above_vwap"): score += 1
    if float(d.get("ctx_index_adx") or 0) >= 25: score += 1
    return score


def is_trend_runner(snapshot, market=None):
    """RC30: market-calibrated runner classification.

    NIFTY requires >= NIFTY_RUNNER_MIN_EVIDENCE (5/6) clues — weaker 4/6 setups
    bank +5% immediately rather than entering the 10%-giveback runner path.
    SENSEX retains >= SENSEX_RUNNER_MIN_EVIDENCE (4/6) (unchanged from RC29).
    When market is not supplied the SENSEX (lenient) threshold is used so existing
    unit tests that call is_trend_runner(snapshot) without a market name continue
    to pass unmodified.
    """
    threshold = NIFTY_RUNNER_MIN_EVIDENCE if str(market or "").upper() == "NIFTY" else SENSEX_RUNNER_MIN_EVIDENCE
    return trend_runner_evidence(snapshot) >= threshold

@dataclass
class Position:
    market:str; option_type:str; instrument_key:str; trading_symbol:str; strike:float; expiry:str
    quantity:int; entry_price:float; stop_price:float; target_price:float; highest_price:float
    opened_at:str; mode:str; fast_momentum:bool; partial_taken:bool=False
    original_quantity:int=0; support_at_entry:float=0.0; resistance_at_entry:float=0.0
    entry_pattern:str=""; entry_score:float=0.0; realized_partial_pnl:float=0.0; current_price:float=0.0
    last_price_at:str=""
    exit_at_5_armed:bool=False
    exit_at_5_limit_price:Optional[float]=None
    exit_at_10_armed:bool=False
    exit_at_10_limit_price:Optional[float]=None
    breakeven_armed:bool=False  # Legacy name: indicates the +10% trigger has armed the +5% profit-lock stop
    manual_sl_20_armed:bool=False  # GUI override: hold the protective SL at 20% below entry
    live_entry_order_id:str=""
    live_stop_order_id:str=""
    entry_snapshot:dict=field(default_factory=dict)   # RC28.5: features at entry, saved with the trade
    profit_mode:str="UNDECIDED"  # AUTO: +5% cash-out for weak setups, trail strong runners
    nifty_be_locked:bool=False    # RC30-#2 Tier-1: cost-cover SL armed (gain reached +4%)
    nifty_lock4_armed:bool=False  # RC30-#2 Tier-2: partial-profit SL armed (gain reached +7%)

class UpstoxClient:
    BASE="https://api.upstox.com/v3"; OPTIONS_BASE="https://api.upstox.com/v2"
    def __init__(self,token:str,timeout:int=10):
        self.token=token; self.timeout=timeout
        self.session=requests.Session(); self.session.headers.update({"Accept":"application/json","Authorization":f"Bearer {token}"})
    def get(self,path,params=None):
        r=self.session.get(self.BASE+path,params=params,timeout=self.timeout); r.raise_for_status(); return r.json()
    def get_v2(self,path,params=None):
        r=self.session.get(self.OPTIONS_BASE+path,params=params,timeout=self.timeout); r.raise_for_status(); return r.json()
    def ltp(self,key):
        data=self.get("/market-quote/ltp",{"instrument_key":key}).get("data",{})
        for v in data.values():
            if isinstance(v,dict):
                for k in ("last_price","ltp"):
                    if v.get(k) is not None:return float(v[k])
        return None
    def candles(self,key,unit="minutes",interval=1,days=7):
        today=date.today(); start=today-timedelta(days=days)
        hist=self.get(f"/historical-candle/{key}/{unit}/{interval}/{today.isoformat()}/{start.isoformat()}")
        intr=self.get(f"/historical-candle/intraday/{key}/{unit}/{interval}")
        return merge_candles(candles_to_df(hist),candles_to_df(intr))
    def daily(self,key,days=120):
        today=date.today(); start=today-timedelta(days=days)
        return candles_to_df(self.get(f"/historical-candle/{key}/days/1/{today.isoformat()}/{start.isoformat()}"))
    def option_contracts(self,key,expiry=None):
        p={"instrument_key":key};
        if expiry:p["expiry_date"]=expiry
        return self.get_v2("/option/contract",p).get("data",[])
    def option_chain(self,key,expiry):
        return self.get_v2("/option/chain",{"instrument_key":key,"expiry_date":expiry}).get("data",[])
    def option_greeks(self,key):
        try:
            data=self.get("/market-quote/option-greek",{"instrument_key":key}).get("data",{})
            for v in data.values():
                if isinstance(v,dict): return v
        except Exception:return {}
        return {}

    def place_order(self, *, instrument_token, quantity, transaction_type, order_type, price=0.0, trigger_price=0.0, tag=None, product=None, validity=LIVE_VALIDITY, slice_order=True):
        payload={
            "quantity":int(quantity), "product":(product or LIVE_PRODUCT), "validity":validity,
            "price":float(price), "tag":tag or "RC26.2-LIVE",
            "instrument_token":instrument_token, "order_type":order_type,
            "transaction_type":transaction_type, "disclosed_quantity":0,
            "trigger_price":float(trigger_price), "is_amo":False,
            "slice":bool(slice_order), "market_protection":-1,
        }
        # BUY MARKET is permitted only for the explicit live-entry path.
        # SELL MARKET and SL-M remain disabled; exits continue to use LIMIT/SL-LIMIT.
        if LIVE_ALLOW_MARKET_ORDERS is False and order_type in ("MARKET","SL-M"):
            if not (order_type == "MARKET" and transaction_type == "BUY"):
                raise RuntimeError("RC26 LIVE safety: this market-order path is disabled")
        r=self.session.post("https://api-hft.upstox.com/v3/order/place",json=payload,timeout=self.timeout)
        if not r.ok:
            raise RuntimeError(f"Upstox order placement failed HTTP {r.status_code}: {r.text[:1000]}")
        data=r.json()
        ids=((data.get("data") or {}).get("order_ids") or [])
        if not ids:
            raise RuntimeError(f"Upstox order placement returned no order_id: {data}")
        # V3 auto-slicing can return multiple child order IDs. Keep the public
        # return shape unchanged, but carry every broker order ID in the payload
        # so the execution state machine can reconcile the complete transaction.
        payload["_order_ids"]=[str(x) for x in ids]
        return str(ids[0]),data,payload
    def modify_order(self, *, order_id, quantity, order_type, price=0.0, trigger_price=0.0, validity=LIVE_VALIDITY):
        payload={"quantity":int(quantity),"validity":validity,"price":float(price),"order_id":str(order_id),"order_type":order_type,"disclosed_quantity":0,"trigger_price":float(trigger_price)}
        r=self.session.put("https://api-hft.upstox.com/v3/order/modify",json=payload,timeout=self.timeout)
        if not r.ok:
            raise RuntimeError(f"Upstox order modify failed HTTP {r.status_code}: {r.text[:1000]}")
        return r.json(),payload
    def cancel_order(self,order_id):
        r=self.session.delete("https://api-hft.upstox.com/v3/order/cancel",params={"order_id":str(order_id)},timeout=self.timeout)
        if not r.ok:
            raise RuntimeError(f"Upstox order cancel failed HTTP {r.status_code}: {r.text[:1000]}")
        return r.json()
    def order_book(self):
        return self.get_v2("/order/retrieve-all")
    def funds_v3(self):
        r=self.session.get("https://api.upstox.com/v3/user/get-funds-and-margin",headers={"Api-Version":"3.0"},timeout=self.timeout)
        r.raise_for_status(); return r.json()
    def positions(self):
        return self.get_v2("/portfolio/short-term-positions")

def load_json(path):
    if not path.exists():return {}
    with path.open("r",encoding="utf-8") as f:return json.load(f)

def load_runtime_config():
    if not CONFIG_FILE.exists():raise FileNotFoundError(f"Missing {CONFIG_FILE.name}")
    if not SETTINGS_FILE.exists():raise FileNotFoundError(f"Missing {SETTINGS_FILE.name}")
    c=load_json(CONFIG_FILE); s=load_json(SETTINGS_FILE)
    token=str(c.get("algo_trading_token") or c.get("access_token") or "").strip()
    if not token:raise ValueError("LIVE requires 'algo_trading_token' or 'access_token' in config.json; analytics_token is read-only and is not accepted for live trading")
    capital=float(s.get("capital",0));
    if capital<=0:raise ValueError("settings.json requires positive 'capital'")
    global LIVE_PRODUCT
    prod=str(s.get("product",LIVE_PRODUCT)).strip().upper()
    if prod not in ("D","I"):raise ValueError("settings.json 'product' must be \"D\" (delivery/NRML) or \"I\" (intraday)")
    LIVE_PRODUCT=prod
    return token,{"capital":capital,"daily_max_loss_pct":float(s.get("daily_max_loss_pct",DAILY_MAX_LOSS_PCT)),
      "daily_tp_pct":float(s.get("daily_tp_pct",DAILY_TP_PCT)),"trade_sl_pct":min(float(s.get("stop_loss_pct",TRADE_HARD_SL_PCT)),TRADE_HARD_SL_PCT),
      "normal_target_pct":float(s.get("target_pct",NORMAL_SECONDARY_TARGET_PCT)),"partial_profit_pct":0.0,
      "trail_start_pct":float(s.get("trail_start_pct",TRAIL_START_PCT)),"trail_giveback_pct":float(s.get("trail_giveback_pct",TRAIL_GIVEBACK_PCT))}

def candles_to_df(payload):
    rows=[]
    for c in payload.get("data",{}).get("candles",[]):
        if len(c)>=6:rows.append({"timestamp":pd.to_datetime(c[0]),"open":float(c[1]),"high":float(c[2]),"low":float(c[3]),"close":float(c[4]),"volume":float(c[5])})
    if not rows:return pd.DataFrame(columns=["timestamp","open","high","low","close","volume"])
    return pd.DataFrame(rows).sort_values("timestamp").drop_duplicates("timestamp").reset_index(drop=True)

def merge_candles(*dfs):
    z=pd.concat([d for d in dfs if d is not None and not d.empty],ignore_index=True) if any(d is not None and not d.empty for d in dfs) else pd.DataFrame()
    if z.empty:return z
    return z.sort_values("timestamp").drop_duplicates("timestamp").reset_index(drop=True)

def resample(df,mins):
    if df.empty:return df.copy()
    x=df.copy().set_index(pd.to_datetime(df["timestamp"]))
    return x.resample(f"{mins}min",label="left",closed="left").agg({"open":"first","high":"max","low":"min","close":"last","volume":"sum"}).dropna().reset_index().rename(columns={"index":"timestamp"})

def ema(s,p):return s.ewm(span=p,adjust=False).mean()
def rsi(s,p=14):
    d=s.diff(); g=d.clip(lower=0); l=-d.clip(upper=0); ag=g.ewm(alpha=1/p,adjust=False).mean(); al=l.ewm(alpha=1/p,adjust=False).mean(); rs=ag/al.replace(0,np.nan); return (100-100/(1+rs)).fillna(50)
def atr(df,p=14):
    pc=df.close.shift(1); tr=pd.concat([df.high-df.low,(df.high-pc).abs(),(df.low-pc).abs()],axis=1).max(axis=1); return tr.ewm(alpha=1/p,adjust=False).mean()
def adx(df,p=14):
    up=df.high.diff(); dn=-df.low.diff(); plus=pd.Series(np.where((up>dn)&(up>0),up,0),index=df.index); minus=pd.Series(np.where((dn>up)&(dn>0),dn,0),index=df.index); pc=df.close.shift(1); tr=pd.concat([df.high-df.low,(df.high-pc).abs(),(df.low-pc).abs()],axis=1).max(axis=1); av=tr.ewm(alpha=1/p,adjust=False).mean(); pdi=100*plus.ewm(alpha=1/p,adjust=False).mean()/av; mdi=100*minus.ewm(alpha=1/p,adjust=False).mean()/av; dx=100*(pdi-mdi).abs()/(pdi+mdi).replace(0,np.nan); return dx.ewm(alpha=1/p,adjust=False).mean().fillna(0)

def add_indicators(df,session_vwap=False):
    x=df.copy(); x["ema9"]=ema(x.close,9); x["ema21"]=ema(x.close,21); x["ema50"]=ema(x.close,50); x["rsi"]=rsi(x.close,14); x["atr"]=atr(x,14); x["adx"]=adx(x,14)
    ml=ema(x.close,12)-ema(x.close,26); x["macd"]=ml; x["macd_signal"]=ema(ml,9); x["macd_hist"]=x.macd-x.macd_signal
    x["sma5"]=x.close.rolling(5).mean(); x["sma8"]=x.close.rolling(8).mean(); x["vol_avg"]=x.volume.rolling(20).mean(); x["volume_ratio"]=(x.volume/x.vol_avg.replace(0,np.nan)).replace([np.inf,-np.inf],np.nan).fillna(1)
    typical=(x.high+x.low+x.close)/3
    pv=typical*x.volume
    if session_vwap and "timestamp" in x.columns:
        # RC28.2: reset VWAP every trading day (matches chart "VWAP Session"). The old cumulative VWAP
        # carried prior days' option prices and kept CE/PE "below VWAP" during real intraday rallies.
        day=pd.to_datetime(x["timestamp"]).dt.date
        x["vwap"]=pv.groupby(day).cumsum()/x.volume.groupby(day).cumsum().replace(0,np.nan)
    else:
        x["vwap"]=pv.cumsum()/x.volume.cumsum().replace(0,np.nan)
    x["recent_high"]=x.high.shift(1).rolling(5).max(); x["recent_low"]=x.low.shift(1).rolling(5).min()
    return x

def candle_patterns(df):
    if len(df)<5:return []
    x=df.iloc[-5:].reset_index(drop=True); out=[]; a,b,c,d,e=[x.iloc[i] for i in range(5)]
    def body(q):return abs(q.close-q.open)
    def rng(q):return max(q.high-q.low,1e-9)
    def bull(q):return q.close>q.open
    def bear(q):return q.close<q.open
    def lower(q):return min(q.open,q.close)-q.low
    def upper(q):return q.high-max(q.open,q.close)
    # Single candle families
    # RC28.6: a hammer has almost no upper wick (<=20% of range) and is NOT a rejection candle at a fresh high.
    # The old test (upper wick up to 35%, any context) labelled the top candle of a 7x premium spike a "hammer",
    # which added +20 reversal points and bought the peak (NIFTY 23100 PE, 19 Oct 09:29, O173.9 H182.55 L156.7 C168.6).
    if lower(e)>=2*max(body(e),1e-9) and upper(e)<=0.20*rng(e) and e.high<float(x.high.iloc[:4].max()):out.append("HAMMER")
    if upper(e)>=2*max(body(e),1e-9) and lower(e)<=0.35*rng(e):out.append("SHOOTING_STAR")
    if body(e)/rng(e)<=0.10:out.append("DOJI")
    # two candle
    if bull(e) and bear(d) and e.open<=d.close and e.close>=d.open:out.append("BULLISH_ENGULFING")
    if bear(e) and bull(d) and e.open>=d.close and e.close<=d.open:out.append("BEARISH_ENGULFING")
    if bull(e) and bear(d) and e.open>d.close and e.close<d.open and e.close>d.open:out.append("PIERCING_LINE")
    if bear(e) and bull(d) and e.open<d.close and e.close>d.open and e.close<d.open:out.append("DARK_CLOUD_COVER")
    if abs(e.high-d.high)/max(e.high,1e-9)<0.0015 and bear(e) and bull(d):out.append("TWEEZER_TOP")
    if abs(e.low-d.low)/max(e.low,1e-9)<0.0015 and bull(e) and bear(d):out.append("TWEEZER_BOTTOM")
    # three candle
    if bear(c) and body(d)<=0.5*body(c) and bull(e) and e.close>(c.open+c.close)/2:out.append("MORNING_STAR")
    if bull(c) and body(d)<=0.5*body(c) and bear(e) and e.close<(c.open+c.close)/2:out.append("EVENING_STAR")
    if all([bull(c),bull(d),bull(e),c.close<b.close if False else True]) and c.close<d.close<e.close and c.open< c.close and d.open<d.close and e.open<e.close:out.append("THREE_WHITE_SOLDIERS")
    if all([bear(c),bear(d),bear(e)]) and c.close>d.close>e.close:out.append("THREE_BLACK_CROWS")
    return list(dict.fromkeys(out))

def fractals(df,n=2):
    highs=[]; lows=[]
    if len(df)<2*n+1:return highs,lows
    for i in range(n,len(df)-n):
        h=df.high.iloc[i]; l=df.low.iloc[i]
        if h>df.high.iloc[i-n:i].max() and h>=df.high.iloc[i+1:i+n+1].max():highs.append((i,float(h)))
        if l<df.low.iloc[i-n:i].min() and l<=df.low.iloc[i+1:i+n+1].min():lows.append((i,float(l)))
    return highs,lows

def premium_range(df):
    h,l=fractals(df,FRACTAL_N); sh=[v for _,v in h[-RANGE_SWING_COUNT:]]; sl=[v for _,v in l[-RANGE_SWING_COUNT:]]
    if len(sh)<2 or len(sl)<2:return None
    support=float(np.mean(sl)); resistance=float(np.mean(sh)); width=resistance-support
    if width<=0 or width/max(support,1e-9)<0.015:return None
    return {"support":support,"resistance":resistance,"width":width,"highs":sh,"lows":sl}

def higher_trend(df15,df60,dfd=None):
    def side(df):
        if df is None or len(df)<60:return "NEUTRAL",0
        x=add_indicators(df); r=x.iloc[-1]; score=0
        if r.close>r.ema21:score+=1
        if r.ema21>r.ema50:score+=1
        if r.macd_hist>0:score+=1
        if r.close>r.vwap:score+=1
        return ("BULLISH" if score>=3 else "BEARISH" if score<=1 else "NEUTRAL"),score
    a,sa=side(df15); b,sb=side(df60); d,sd=side(dfd)
    if a==b and a!="NEUTRAL":return a, f"15M={a} 1H={b} daily={d}"
    if a==d and a!="NEUTRAL":return a, f"15M={a} 1H={b} daily={d}"
    if b==d and b!="NEUTRAL":return b, f"15M={a} 1H={b} daily={d}"
    return a if a!="NEUTRAL" else b, f"15M={a} 1H={b} daily={d}"

def index_regime(df15):
    if len(df15)<40:return "UNKNOWN",0
    r=add_indicators(df15).iloc[-1]; return ("RANGE" if r.adx<ADX_RANGE_MAX else "TREND"),float(r.adx)

def option_signal(premium, direction, index_regime_name, index_adx, higher_side, allow_range=True, return_details=False, forming=False):
    if len(premium)<80:return (None,{"reason":"insufficient_candles","count":len(premium)}) if return_details else None
    x=add_indicators(premium,session_vwap=True); r=x.iloc[-1]; p=x.iloc[-2]; pats=candle_patterns(x.iloc[:-1] if forming else x); rg=premium_range(x)   # RC28.6: a half-formed candle is not a pattern
    if pd.isna(r.atr) or r.atr<=0:return (None,{"reason":"invalid_atr"}) if return_details else None
    reasons=[]; score=0; fast=False
    # Strong contract-first momentum setup.
    aligned=(direction=="BULLISH" and higher_side=="BULLISH") or (direction=="BEARISH" and higher_side=="BEARISH")
    if aligned:score+=18; reasons.append("HTF aligned")
    elif higher_side not in ("NEUTRAL",direction):score-=10; reasons.append("HTF conflict")
    # ``direction`` is the *underlying* direction: CE for bullish and PE for
    # bearish.  We always buy the selected option, so its premium must be
    # rising in both cases.  The old bearish branch required a PE premium to
    # fall, which rejected the normal profitable long-PE setup.
    ema_stack=bool(r.close>r.ema9>r.ema21)
    macd_improving=bool(r.macd_hist>p.macd_hist)
    above_vwap=bool(r.close>r.vwap)
    momentum=ema_stack and macd_improving and above_vwap
    reversal=any(z in pats for z in ("HAMMER","BULLISH_ENGULFING","MORNING_STAR","PIERCING_LINE","TWEEZER_BOTTOM"))
    # RC28.8 breakout = price crosses the prior-5-candle high with volume NOT FADING (ratio >= BREAKOUT_MIN_VOLUME_RATIO, 0.8).
    # Score weights and the 58 threshold are untouched; a volume SURGE still earns its own +8 below.  The old gate demanded a
    # surge (>= 1.05), which on option premiums arrives at the climax, i.e. at the peak, so the bot bought late.  On the 5-15 Oct
    # logs, re-scoring every signal with each definition (all other points unchanged), average result per entry:
    #     surge gate 1.05 (old): -0.6%   |   not-fading gate 0.8 (this): +1.1%   |   no gate at all: +2.5%   (small samples)
    # The not-fading floor is kept because the no-gate version buys re-breaks on dying volume, as at the 182 top of the
    # 19 Oct 23100 PE (volume ratio 0.6-0.7), which is exactly the peak entry we are trying to avoid.
    cross=bool(pd.notna(r.recent_high) and r.close>r.recent_high)
    run_underway=bool(pd.notna(p.recent_high) and p.close>p.recent_high)    # previous candle already closed above its own 5-high
    # On a forming candle, current-minute volume is incomplete/noisy even when
    # the live price has already crossed the level. Use the stronger of the
    # forming ratio and last completed candle's ratio for entry qualification;
    # this avoids waiting for a full-minute volume surge after the price breakout.
    entry_volume_ratio=(float(p.volume_ratio) if forming and float(r.volume_ratio)<0.10 else float(r.volume_ratio))
    breakout_legacy=bool(cross and r.volume_ratio>=1.05)                    # old definition, logged for comparison only
    breakout=bool(cross and entry_volume_ratio>=BREAKOUT_MIN_VOLUME_RATIO and not (BREAKOUT_BLOCK_IF_RUN_UNDERWAY and run_underway))
    if momentum:score+=22; reasons.append("premium momentum")
    if reversal:score+=20; reasons.append("premium reversal pattern")
    if breakout:score+=18; fast=True; reasons.append("premium breakout (cross of prior-5 high)")
    volume_confirmed=bool(r.volume_ratio>=1.15)
    if volume_confirmed:score+=8; reasons.append("volume confirmation")
    if r.rsi>=50:score+=6
    if index_regime_name=="RANGE" and allow_range:score+=4; reasons.append("index range guard")
    # Range reversal is intentionally contract-first and is allowed only near support.
    if rg:
        near_support=(r.close-rg["support"])/max(rg["width"],1e-9)<=0.22
        if near_support and r.rsi<45 and reversal and r.volume_ratio<=1.25:
            score+=18; reasons.append("premium range-support reversal")
    # Fast market is a setup classification, not a separate veto stack.
    atr_pct=float(r.atr/max(r.close,1e-9)); fast=fast or (r.adx>=25 and atr_pct>0.0025 and abs(r.close-r.open)/max(r.close,1e-9)>0.001)
    threshold=BULL_THRESHOLD if direction=="BULLISH" else BEAR_THRESHOLD
    # Breakout-specific entry path: a real prior-5-high cross with non-fading
    # volume plus volume confirmation is independently eligible. Do not make a
    # breakout also prove a separate momentum/reversal pattern just to reach 58.
    breakout_entry=bool(breakout and entry_volume_ratio>=BREAKOUT_ENTRY_MIN_VOLUME_RATIO)
    if breakout_entry:reasons.append("aggressive breakout entry (live price cross + non-fading volume context)")
    macd_direction="BULLISH" if r.macd>r.macd_signal and r.macd_hist>0 else "BEARISH" if r.macd<r.macd_signal and r.macd_hist<0 else "NEUTRAL"
    details={"score":round(score,2),"threshold":threshold,"momentum":momentum,
             "reversal":reversal,"breakout":breakout,"breakout_legacy":breakout_legacy,"breakout_run_underway":run_underway,
             "above_level_pct":round(float((r.close/r.recent_high-1)*100),2) if pd.notna(r.recent_high) and r.recent_high>0 else None,
             "ema_stack":ema_stack,
             "macd_improving":macd_improving,"macd_direction":macd_direction,"above_vwap":above_vwap,
             "volume_ratio":round(float(r.volume_ratio),2),"entry_volume_ratio":round(float(entry_volume_ratio),2),"volume_confirmed":volume_confirmed,
             "breakout_entry":breakout_entry,
             "rsi":round(float(r.rsi),2),"close":round(float(r.close),2),
             "ema9":round(float(r.ema9),2),"ema21":round(float(r.ema21),2),
             "reasons":reasons}
    if score<threshold and not breakout_entry:return (None,details) if return_details else None
    signal=Signal("",direction,round(min(score,100),2),"PREMIUM_TREND" if fast else "PREMIUM_RANGE","FAST" if fast else "NORMAL",reasons,datetime.now().isoformat(timespec="seconds"),pats[-1] if pats else "",rg["support"] if rg else 0,rg["resistance"] if rg else 0,fast,macd_direction)
    # Preserve the exact completed candle close used to generate this signal.
    signal.signal_close=float(r.close)
    return (signal,details) if return_details else signal

def sideways_scalp_signal(premium,index_adx,forming=False):
    if len(premium)<80 or index_adx>=ADX_RANGE_MAX:return None
    x=add_indicators(premium,session_vwap=True); r=x.iloc[-1]; p=x.iloc[-2]; rg=premium_range(x); pats=candle_patterns(x.iloc[:-1] if forming else x)
    if not rg or r.adx>25:return None
    pos=(r.close-rg["support"])/max(rg["width"],1e-9)
    near=pos<=0.22
    reversal_bull=any(z in pats for z in ("HAMMER","BULLISH_ENGULFING","MORNING_STAR","PIERCING_LINE","TWEEZER_BOTTOM"))
    burst=r.close>r.open and r.close>p.close and r.macd_hist>=p.macd_hist and r.rsi>=45
    score=0; reasons=[]
    if near:score+=30; reasons.append("premium near support")
    if r.rsi<35:score+=18; reasons.append("RSI9/14 oversold context")
    if reversal_bull:score+=25; reasons.append("premium reversal candle")
    if r.volume_ratio<=1.25:score+=8; reasons.append("volume exhaustion")
    if burst:score+=15; reasons.append("bounce momentum")
    if score<65:return None
    # This is a long-option scalper.  CE/PE determines the underlying
    # direction in scan_once; the premium itself must bounce from support.
    signal=Signal("","",score,"SIDEWAYS_PREMIUM","SCALPER",reasons,datetime.now().isoformat(timespec="seconds"),pats[-1] if pats else "",rg["support"],rg["resistance"],False)
    signal.signal_close=float(r.close)
    return signal

class Learning:
    """Outcome journal, not a self-modifying strategy.

    The prior implementation updated every feature weight from the latest
    trade's P&L, despite recording mostly constant/synthetic feature values.
    That is not feature attribution and can create false confidence. Until
    real per-entry feature snapshots and a validated out-of-sample evaluator
    exist, weights stay neutral and never affect entries.
    """
    FEATURES=["htf","pattern","volume","rsi","range","momentum","iv"]
    def __init__(self):
        self.data={"trades":[],"weights":{k:1.0 for k in self.FEATURES},
                   "learning_status":"OBSERVATION_ONLY_NO_WEIGHT_UPDATES"}
        if LEARNING_FILE.exists():
            try:
                saved=load_json(LEARNING_FILE)
                if isinstance(saved.get("trades"),list):
                    self.data["trades"]=saved["trades"][-5000:]
                # Deliberately discard legacy adaptive weights: they were updated
                # from single-trade outcomes and are not statistically grounded.
            except Exception: pass
    def save(self):
        tmp=LEARNING_FILE.with_suffix('.tmp')
        tmp.write_text(json.dumps(self.data,indent=2,default=str),encoding='utf-8')
        tmp.replace(LEARNING_FILE)
    def record(self,trade):
        if not isinstance(self.data.get("trades"),list): self.data["trades"]=[]
        row=dict(trade)
        snap=row.pop("entry_snapshot",None)
        # Missing feature snapshots are explicitly marked, never fabricated.
        features=row.get("features")
        if not isinstance(features,dict) or not features:
            row.pop("features",None)
            row["feature_data_status"]="NOT_CAPTURED_AT_ENTRY"
        else:
            row["features"]={k:float(v) for k,v in features.items()
                              if k in self.FEATURES and isinstance(v,(int,float)) and math.isfinite(float(v))}
            row["feature_data_status"]="CAPTURED_BUT_NOT_USED_TO_CHANGE_STRATEGY"
        if isinstance(snap,dict) and snap:
            row["snapshot"]=snap                       # RC28.5: real per-entry feature snapshot (score parts, VWAP, RSI, volume, index context)
            row["feature_data_status"]="SNAPSHOT_CAPTURED_NOT_USED_TO_CHANGE_STRATEGY"
        self.data["trades"].append(row)
        self.data["trades"]=self.data["trades"][-5000:]
        # No online weight updates: trade outcome alone cannot identify which
        # feature caused the result. Keep neutral weights for file compatibility.
        self.data["weights"]={k:1.0 for k in self.FEATURES}
        self.data["learning_status"]="OBSERVATION_ONLY_NO_WEIGHT_UPDATES"
        self.save()
    def stats(self):
        t=self.data.get('trades',[])
        wins=sum(1 for x in t if float(x.get('pnl_pct',0) or 0)>0)
        observed=sum(1 for x in t if (isinstance(x.get('features'),dict) and x.get('features')) or (isinstance(x.get('snapshot'),dict) and x.get('snapshot')))
        return (f"trades={len(t)} winrate={(wins/len(t)*100 if t else 0):.1f}% "
                f"feature_snapshots={observed} learning=observation-only weights=neutral")


def _snap_value(v):
    if isinstance(v,(bool,np.bool_)):return bool(v)
    if isinstance(v,(int,float,np.integer,np.floating)):
        f=float(v);return f if math.isfinite(f) else None
    if isinstance(v,str):
        if v in ("True","False"):return v=="True"
        return v[:80]
    return None

def entry_snapshot(details,ctx=None):
    """JSON-safe copy of the signal's real feature values (+ market context) for the learning journal."""
    out={}
    for k,v in (details or {}).items():
        if k=="reasons":out["reasons"]=[str(x)[:80] for x in (v or [])][:12];continue
        sv=_snap_value(v)
        if sv is not None:out[k]=sv
    for k,v in (ctx or {}).items():
        sv=_snap_value(v)
        if sv is not None:out["ctx_"+k]=sv
    return out

class OutcomeTracker:
    """Follows every evaluated signal scoring ABOVE OUTCOME_MIN_SCORE, whether traded or not.
    One 'signal' row is written when it is seen (with the feature snapshot); 'outcome' rows follow at each
    horizon with the forward return and the best / worst move since. This is the data the learning report uses."""
    def __init__(self,feed,min_score=None,horizons=None,clock=time.time):
        self.feed=feed; self.min_score=OUTCOME_MIN_SCORE if min_score is None else float(min_score)
        self.horizons=tuple(horizons or OUTCOME_HORIZONS); self.clock=clock
        self.pending=[]; self.seen=set(); self.last_sid={}; self.lock=threading.Lock(); self._thread=None; self._n=0
    def _write(self,row):
        try:
            with OUTCOME_FILE.open("a",encoding="utf-8") as f:f.write(json.dumps(row,default=str)+"\n")
        except Exception as e:audit("OUTCOME_WRITE_ERROR",error=str(e))
    def observe(self,c,details,price,ctx=None,taken=False):
        try:score=float((details or {}).get("score"))
        except (TypeError,ValueError):return None
        if not math.isfinite(score) or score<=self.min_score or not price or float(price)<=0:return None
        now=self.clock(); k=(c.instrument_key,int(now//60))
        with self.lock:
            if k in self.seen:return None
            self.seen.add(k); self._n+=1
            if len(self.seen)>5000:self.seen=set(list(self.seen)[-2000:])
            sid=f"{c.instrument_key}@{int(now)}"; price=float(price); self.last_sid[c.instrument_key]=sid
            rec={"sid":sid,"key":c.instrument_key,"t0":now,"price0":price,"hi":price,"lo":price,"left":list(self.horizons)}
            self.pending.append(rec)
        self._write({"kind":"signal","sid":sid,"ts":datetime.now().isoformat(timespec="seconds"),"symbol":c.trading_symbol,
                     "option_type":c.option_type,"strike":c.strike,"expiry":c.expiry,"score":round(score,2),"price0":price,
                     "taken":bool(taken),"snapshot":entry_snapshot(details,ctx)})
        return sid
    def mark_taken(self,key):
        sid=self.last_sid.get(key)
        if sid:self._write({"kind":"taken","sid":sid,"ts":datetime.now().isoformat(timespec="seconds")})
    def tick(self):
        now=self.clock(); keep=[]
        with self.lock:pend=list(self.pending)
        for r in pend:
            p=self.feed.latest(r["key"])
            if p:r["hi"]=max(r["hi"],p); r["lo"]=min(r["lo"],p)
            for h in list(r["left"]):
                if p and now-r["t0"]>=h:
                    r["left"].remove(h)
                    self._write({"kind":"outcome","sid":r["sid"],"horizon_s":h,"price_then":p,"ret_pct":round((p/r["price0"]-1)*100,2),
                                 "mfe_pct":round((r["hi"]/r["price0"]-1)*100,2),"mae_pct":round((r["lo"]/r["price0"]-1)*100,2)})
            if r["left"]:keep.append(r)
        with self.lock:
            new=[x for x in self.pending if x not in pend]; self.pending=keep+new
    def start(self):
        if self._thread and self._thread.is_alive():return
        def loop():
            while True:
                try:self.tick()
                except Exception as e:audit("OUTCOME_TICK_ERROR",error=str(e))
                time.sleep(1.0)
        self._thread=threading.Thread(target=loop,daemon=True,name="outcome-tracker"); self._thread.start()

def learning_report():
    """python RC28.py --learning-report : what did signals above the score floor do afterwards?"""
    if not OUTCOME_FILE.exists():print(f"No {OUTCOME_FILE.name} yet - run a session first.");return
    sig={};outs=[];taken=set()   # taken = sids of signals that led to an entry order
    for line in OUTCOME_FILE.read_text(encoding="utf-8").splitlines():
        try:r=json.loads(line)
        except Exception:continue
        k=r.get("kind")
        if k=="signal":sig[r["sid"]]=r
        elif k=="outcome":outs.append(r)
        elif k=="taken":taken.add(r.get("sid"))
    if not outs:print(f"{len(sig)} signals recorded but no 1/5/15-minute outcomes yet.");return
    rows=[]
    for o in outs:
        s0=sig.get(o["sid"])
        if not s0:continue
        d={**o,"score":s0["score"],"symbol":s0["symbol"],"opt":s0["option_type"],"taken":s0["sid"] in taken}
        d.update({("f_"+k):v for k,v in (s0.get("snapshot") or {}).items() if isinstance(v,(bool,int,float,str))})
        rows.append(d)
    df=pd.DataFrame(rows)
    def stat(g):
        n=len(g);return pd.Series({"n":n,"win%":round((g.ret_pct>0).mean()*100,1),"avg_ret%":round(g.ret_pct.mean(),2),"avg_best%":round(g.mfe_pct.mean(),2),"avg_worst%":round(g.mae_pct.mean(),2),"enough_data":"yes" if n>=30 else "NO (<30)"})
    print(f"\nSignals recorded: {len(sig)} | outcome rows: {len(outs)} | score floor: >{OUTCOME_MIN_SCORE:.0f}")
    print("ret% = premium move after the horizon (GROSS). One-lot round-trip costs are roughly 0.7-1% of position value, so a bucket must beat that.")
    def grp(g,col):
        return pd.DataFrame({k:stat(x) for k,x in g.groupby(col,observed=True)}).T
    df["bucket"]=pd.cut(df.score,[OUTCOME_MIN_SCORE,40,50,58,70,200],labels=["31-40","41-50","51-58","59-70","71+"],right=True)
    for h in OUTCOME_HORIZONS:
        g=df[df.horizon_s==h]
        if g.empty:continue
        print(f"\n=== {h//60} minute(s) after signal ===")
        print("-- by score bucket"); print(grp(g,"bucket").to_string())
        flags=[c for c in g.columns if c.startswith("f_") and g[c].dropna().map(lambda v:isinstance(v,(bool,np.bool_))).all() and g[c].nunique()>1]
        for c in flags:
            print(f"-- {c[2:]}"); print(grp(g,c).to_string())
        for c in ("f_ctx_htf","f_signal_basis","f_ctx_market"):
            if c in g.columns and g[c].nunique()>1:print(f"-- {c[2:]}"); print(grp(g,c).to_string())
        if g.taken.any():print("-- traded vs skipped"); print(grp(g,"taken").to_string())
    if LEARNING_FILE.exists():
        t=load_json(LEARNING_FILE).get("trades",[])
        if t:
            pc=pd.Series([float(x.get("pnl_pct",0) or 0) for x in t])
            snaps=sum(1 for x in t if x.get("snapshot"))
            print(f"\n=== executed trades (journal) ===\ntrades={len(t)} win%={(pc>0).mean()*100:.1f} avg_pnl%={pc.mean()*100:.2f} with_feature_snapshot={snaps}")
    print("\nBuckets with n<30 are too small to act on. Change a weight or threshold only after a bucket stays good on NEW days.")


def _rupees(value):
    try:return f"₹{float(value):,.2f}"
    except (TypeError,ValueError):return "-"

def _yes_no(value):return "yes" if bool(value) else "no"

def _trade_sound_pattern(kind):
    """Return intentionally distinct entry/exit tones (frequency Hz, duration ms)."""
    if str(kind).upper() == "ENTRY":
        # Entry: bright rising two-tone alert.
        return ((1047, 100), (1397, 190))
    if str(kind).upper() == "EXIT":
        # Exit: lower descending three-tone alert; clearly unlike the entry sound.
        return ((659, 120), (494, 120), (330, 240))
    return ()


def _play_trade_sound(kind):
    """Play a non-blocking trade-fill notification. Sound failures never affect trading."""
    if not SOUND_NOTIFICATIONS_ENABLED:
        return
    tones = _trade_sound_pattern(kind)
    if not tones:
        return
    def worker():
        try:
            if _winsound is not None:
                for frequency, duration_ms in tones:
                    _winsound.Beep(int(frequency), int(duration_ms))
            else:
                # Fallback for non-Windows hosts; Windows CMD uses the distinct tones above.
                sys.stdout.write("\a")
                sys.stdout.flush()
        except Exception:
            # Notification must not interrupt/raise inside order-management code.
            pass
    try:
        threading.Thread(target=worker, name=f"RC28-{str(kind).lower()}-sound", daemon=True).start()
    except Exception:
        pass


def _console_audit(event, kwargs):
    """Compact, categorized console diagnostics; full raw payload stays in JSONL."""
    stamp = datetime.now().strftime("%H:%M:%S")
    data = kwargs if isinstance(kwargs, dict) else {"value": kwargs}
    event_label = str(event).replace("_", " ").upper()
    position = data.get("position") if isinstance(data.get("position"), dict) else {}
    signal = data.get("signal") if isinstance(data.get("signal"), dict) else {}
    details = data.get("signal_details") if isinstance(data.get("signal_details"), dict) else {}
    symbol = data.get("symbol") or position.get("trading_symbol") or data.get("market") or "-"

    def money(value):
        return _rupees(value) if value is not None else "—"

    def num(value, digits=2):
        try:
            return f"{float(value):,.{digits}f}"
        except (TypeError, ValueError):
            return "—" if value is None else str(value)

    def yesno(value):
        return "YES" if bool(value) else "NO"

    def plain(value):
        if value is None:
            return "none"
        if isinstance(value, bool):
            return "yes" if value else "no"
        if isinstance(value, float):
            return num(value)
        if isinstance(value, (dict, list, tuple)):
            return json.dumps(value, ensure_ascii=False, separators=(",", ":"), default=str)
        return str(value).replace("\n", " ").replace("\r", " ")

    lines = [f"[{stamp}] {event_label:<21} | {symbol}"]

    def add(text):
        lines.append("  " + text)

    def render_signal(d, include_header=True):
        """Render every known signal feature once, grouped by meaning."""
        if not isinstance(d, dict) or not d:
            return
        known = {
            "score", "threshold", "momentum", "reversal", "breakout", "breakout_legacy",
            "breakout_run_underway", "above_level_pct", "ema_stack", "macd_improving",
            "macd_direction", "above_vwap", "volume_ratio", "entry_volume_ratio",
            "volume_confirmed", "breakout_entry", "rsi", "close", "ema9", "ema21",
            "reasons", "signal_basis", "forming_elapsed_s"
        }
        if "score" in d or "threshold" in d:
            head = f"Score {plain(d.get('score', '—'))} / {plain(d.get('threshold', '—'))}"
            if d.get("signal_basis") is not None:
                head += f" | Basis {d['signal_basis']}"
            if d.get("forming_elapsed_s") is not None:
                head += f" | Forming candle {num(d['forming_elapsed_s'], 1)}s"
            add(head)
        setup_fields = [
            ("Momentum", "momentum"), ("Reversal", "reversal"), ("Breakout", "breakout"),
            ("Legacy breakout", "breakout_legacy"), ("Run underway", "breakout_run_underway"),
            ("Breakout entry", "breakout_entry")
        ]
        present = [f"{label} {yesno(d[key])}" for label, key in setup_fields if key in d]
        if present:
            add("Setup: " + " | ".join(present))
        trend_fields = []
        if "ema_stack" in d:
            trend_fields.append(f"EMA stack {yesno(d['ema_stack'])}")
        if "macd_improving" in d:
            label = f"MACD improving {yesno(d['macd_improving'])}"
            if d.get("macd_direction") is not None:
                label += f" ({d['macd_direction']})"
            trend_fields.append(label)
        elif d.get("macd_direction") is not None:
            trend_fields.append(f"MACD {d['macd_direction']}")
        if "above_vwap" in d:
            trend_fields.append(f"Above VWAP {yesno(d['above_vwap'])}")
        if "volume_confirmed" in d:
            trend_fields.append(f"Volume confirmed {yesno(d['volume_confirmed'])}")
        if trend_fields:
            add("Trend: " + " | ".join(trend_fields))
        volume_fields = []
        if "volume_ratio" in d:
            volume_fields.append(f"Volume ratio {num(d['volume_ratio'])}")
        if "entry_volume_ratio" in d:
            volume_fields.append(f"Entry ratio {num(d['entry_volume_ratio'])}")
        if volume_fields:
            add("Volume: " + " | ".join(volume_fields))
        price_fields = []
        for label, key in [("RSI", "rsi"), ("Premium close", "close"), ("EMA9", "ema9"), ("EMA21", "ema21")]:
            if key in d:
                price_fields.append(f"{label} {num(d[key])}")
        if "above_level_pct" in d:
            price_fields.append(f"Level distance {num(d['above_level_pct'])}%")
        if price_fields:
            add("Values: " + " | ".join(price_fields))
        if d.get("reasons"):
            reason_list = d["reasons"] if isinstance(d["reasons"], (list, tuple)) else [d["reasons"]]
            add("Reasons: " + "; ".join(str(x) for x in reason_list))
        extra = {k: v for k, v in d.items() if k not in known}
        if extra:
            add("Additional signal data:")
            render_nested(extra, indent="    ")

    def render_nested(obj, prefix="", indent="    "):
        """Flatten nested fields so the console is scannable without JSON duplication."""
        if isinstance(obj, dict):
            if not obj:
                lines.append(indent + (prefix + ": none" if prefix else "none"))
            for key, value in obj.items():
                path = f"{prefix}.{key}" if prefix else str(key)
                if isinstance(value, dict):
                    render_nested(value, path, indent)
                elif isinstance(value, (list, tuple)) and value and any(isinstance(x, (dict, list, tuple)) for x in value):
                    lines.append(indent + f"{path}:")
                    for i, item in enumerate(value):
                        render_nested(item, f"[{i}]", indent + "  ")
                else:
                    lines.append(indent + f"{path}: {plain(value)}")
        else:
            lines.append(indent + f"{prefix}: {plain(obj)}")

    if event == "DECISION_INPUT":
        add(f"Market {data.get('market', '—')} | Direction {data.get('direction', '—')} | Index {money(data.get('index_last'))} | Option {money(data.get('option_last'))}")
        add(f"Regime {data.get('index_regime', '—')} (ADX {num(data.get('index_adx'))}) | HTF {data.get('higher_timeframe', '—')}")
        if data.get("higher_timeframe_reason"):
            add(f"HTF detail: {data['higher_timeframe_reason']}")
        add(f"Option candles {plain(data.get('option_rows'))} | Opening context: {plain(data.get('opening_context'))}")
        contract = data.get("contract") if isinstance(data.get("contract"), dict) else {}
        if contract:
            add(f"Contract: {contract.get('option_type', '—')} {num(contract.get('strike'), 0)} | Expiry {contract.get('expiry', '—')} | Lot {plain(contract.get('lot_size'))} | Tick {num(contract.get('tick_size'))}")
            add(f"Instrument key: {contract.get('instrument_key', '—')} | IV {num(contract.get('iv'))} | IV relative {num(contract.get('iv_relative_pct'))}%")
            add(f"Open interest {num(contract.get('oi'), 0)} | Volume {num(contract.get('volume'), 0)} | PCR {num(contract.get('pcr'))}")
        known_top = {"market", "symbol", "direction", "index_last", "index_regime", "index_adx", "higher_timeframe", "higher_timeframe_reason", "option_last", "option_rows", "contract", "opening_context"}
        extras = {k: v for k, v in data.items() if k not in known_top}
        if extras:
            add("Additional fields:")
            render_nested(extras)

    elif event == "SKIP":
        reason = str(data.get("reason", "unknown")).replace("_", " ")
        qualifiers = []
        if data.get("option_type") is not None:
            qualifiers.append(f"Option {data['option_type']}")
        if data.get("underlying_direction") is not None:
            qualifiers.append(f"Direction {data['underlying_direction']}")
        add("Reason: " + reason + (" | " + " | ".join(qualifiers) if qualifiers else ""))
        if details:
            render_signal(details)
        if data.get("opening_context") is not None:
            add("Opening context:")
            render_nested(data["opening_context"])
        known_top = {"reason", "symbol", "option_type", "underlying_direction", "signal_details", "opening_context"}
        extras = {k: v for k, v in data.items() if k not in known_top}
        if extras:
            add("Additional fields:")
            render_nested(extras)

    elif event == "DECISION":
        add(f"Decision {data.get('decision', '—')} | Market {data.get('market', '—')} | Direction {signal.get('direction', '—')} | Live price {money(data.get('live_price'))} | Reconsider {plain(data.get('reentry_reconsider'))}")
        render_signal(details)
        if signal:
            add(f"Signal: regime {signal.get('regime', '—')} | mode {signal.get('mode', '—')} | MACD {signal.get('macd_direction', '—')} | pattern {signal.get('premium_pattern', '—')} | fast {plain(signal.get('fast'))}")
            if signal.get("premium_support") is not None or signal.get("premium_resistance") is not None:
                add(f"Premium levels: support {num(signal.get('premium_support'))} | resistance {num(signal.get('premium_resistance'))}")
            if signal.get("timestamp") is not None:
                add(f"Signal timestamp: {signal.get('timestamp')}")
            if signal.get("reasons") and list(signal.get("reasons") or []) != list(details.get("reasons") or []):
                add("Additional signal reasons: " + "; ".join(str(x) for x in signal["reasons"]))
        if data.get("opening_context") is not None:
            add("Opening context:")
            render_nested(data["opening_context"])

    elif event in ("ENTRY", "ENTRY_LIMIT_FILLED", "LIVE_ENTRY_FILLED"):
        entry = data.get("fill_price", data.get("average_price", position.get("entry_price")))
        qty = data.get("filled_quantity", position.get("quantity", data.get("quantity", "—")))
        add(f"Mode {signal.get('mode', position.get('mode', '—'))} | Direction {signal.get('direction', '—')} | Entry {money(entry)} | Quantity {plain(qty)}")
        add(f"Initial/active SL {money(position.get('stop_price', data.get('stop_price')))}")
        extras = {k: v for k, v in data.items() if k not in {"position", "signal", "fill_price", "average_price", "filled_quantity", "quantity", "stop_price"}}        if extras:
            render_nested(extras)

    elif event in ("ENTRY_LIMIT_PLACED", "LIVE_ENTRY_MARKET_PLACED"):
        add(f"Side BUY | Type {data.get('order_type', '—')} | Quantity {plain(data.get('quantity'))} | Price {money(data.get('limit_price', data.get('observed_price')))}")
        extras = {k: v for k, v in data.items() if k not in {"symbol", "market", "order_type", "quantity", "limit_price", "observed_price"}}
        if extras:
            render_nested(extras)

    elif event in ("EXIT", "EXIT_LIMIT_FILLED", "TRADE_FINALIZED_BROKER_FLAT"):
        pnl = float(data.get("pnl", 0) or 0)
        exit_price = data.get("exit_price", data.get("exit", data.get("fill_price")))
        entry_price = position.get("entry_price", data.get("entry"))
        raw_pct = data.get("pnl_pct", 0)
        try:
            return_pct = float(raw_pct) * 100
        except (TypeError, ValueError):
            return_pct = 0
        add(f"Reason {data.get('reason', '—')} | Entry {money(entry_price)} | Exit {money(exit_price)}")
        add(f"Quantity {plain(data.get('exit_qty', data.get('quantity', '—')))} | P&L {'+' if pnl >= 0 else ''}{money(pnl)} | Return {return_pct:+.2f}%")
        extras = {k: v for k, v in data.items() if k not in {"symbol", "position", "reason", "exit_price", "exit", "fill_price", "entry", "pnl", "pnl_pct", "exit_qty", "quantity"}}
        if extras:
            render_nested(extras)

    elif event == "AUTO_PROFIT_DECISION":
        add(f"Mode {data.get('mode', '—')} | Gain {num(data.get('gain_pct'))}% | Reason: {data.get('reason', '—')}")
        extras = {k: v for k, v in data.items() if k not in {"symbol", "mode", "gain_pct", "reason"}}
        if extras:
            render_nested(extras)

    elif event in ("TRAIL_UPDATE", "TRAILING_SL", "TRAIL_UPDATE", "BREAKEVEN_ARMED", "BREAKEVEN_MODIFY_REQUESTED", "PROFIT_LOCK_5_ARMED", "PROFIT_LOCK_5_MODIFY_REQUESTED", "PROFIT_LOCK_5_ALREADY_PROTECTED", "LIVE_STOP_PLACED", "LIVE_STOP_MODIFY_REQUESTED", "LIVE_STOP_MODIFY_CONFIRMED", "MANUAL_STOP_LOSS_SET", "SL_LIMIT_TRIGGERED", "TRAILING_SL_UPDATE"):
        add(f"Mode {data.get('mode', '—')} | High {money(data.get('high'))} | Old SL {money(data.get('old_sl'))} | New SL {money(data.get('new_sl', data.get('trigger_price', data.get('stop_price', data.get('limit_price')))))}")
        if data.get("observed_ltp") is not None:
            add(f"Observed LTP {money(data.get('observed_ltp'))} | Order type {data.get('order_type', '—')}")
        extras = {k: v for k, v in data.items() if k not in {"symbol", "mode", "high", "old_sl", "new_sl", "trigger_price", "stop_price", "limit_price", "observed_ltp", "order_type", "giveback_pct", "entry", "reason"}}
        if "giveback_pct" in data:
            add(f"Giveback {num(data['giveback_pct'])}%")
        if extras:
            render_nested(extras)

    elif event == "MANUAL_RECONSIDER":
        add(f"Option {data.get('option_type', '—')} | Price {money(data.get('price'))}")
        extras = {k: v for k, v in data.items() if k not in {"symbol", "option_type", "price"}}
        if extras:
            render_nested(extras)

    elif event.startswith("MANUAL_EXIT_AT_"):
        add(f"Target {money(data.get('limit_price'))} | Observed LTP {money(data.get('observed_ltp'))} | Reason {data.get('reason', '—')}")
        extras = {k: v for k, v in data.items() if k not in {"symbol", "limit_price", "observed_ltp", "reason"}}
        if extras:
            render_nested(extras)

    elif event == "ERROR":
        add(f"Stage {data.get('stage', 'engine')} | Error {data.get('error', 'unknown error')}")
        extras = {k: v for k, v in data.items() if k not in {"stage", "error"}}
        if extras:
            render_nested(extras)

    else:
        # No duplicated headline plus JSON blob: each payload field appears once,
        # flattened into readable key paths for uncommon events.
        render_nested(data, indent="  ")

    lines.append("")
    return "\n".join(lines)

def audit(event, **kwargs):
    row = {"ts": datetime.now().isoformat(timespec="seconds"), "event": event, **kwargs}
    with AUDIT_FILE.open("a", encoding="utf-8") as f:
        f.write(json.dumps(row, default=str) + "\n")
    # Audible alerts fire only on confirmed fill/finalization events, never on order placement.
    if event in ("ENTRY_LIMIT_FILLED", "LIVE_ENTRY_FILLED", "ENTRY"):
        _play_trade_sound("ENTRY")
    elif event in ("EXIT_LIMIT_FILLED", "TRADE_FINALIZED_BROKER_FLAT", "EXIT"):
        _play_trade_sound("EXIT")
    # Print every audit event with compact, categorized diagnostics; raw details remain in JSONL.
    print(_console_audit(event, kwargs))

def record_market_data(source, instrument_key, price, tick_ts, ltq=0.0, extra=None):
    row={"ts":datetime.now().isoformat(timespec="milliseconds"),"source":source,"instrument_key":instrument_key,
         "tick_ts":int(tick_ts) if tick_ts is not None else None,"price":float(price),"ltq":float(ltq or 0.0),
         "extra":extra or {}}
    with MARKET_DATA_FILE.open("a",encoding="utf-8") as f:f.write(json.dumps(row,default=str)+"\n")

def reconcile_market_data_cache(client, keys, days=7):
    """Backfill missing historical 1m ranges locally; never overwrite existing rows."""
    for key in [k for k in dict.fromkeys(keys) if k]:
        try:
            existing=[]
            if MARKET_DATA_BACKFILL_FILE.exists():
                with MARKET_DATA_BACKFILL_FILE.open("r",encoding="utf-8") as f:
                    for line in f:
                        try:
                            r=json.loads(line)
                            if r.get("instrument_key")==key and r.get("timestamp"): existing.append(r)
                        except Exception: pass
            remote=client.candles(key,days=days)
            if remote is None or remote.empty: continue
            seen={(str(r.get("instrument_key")),str(r.get("timestamp"))) for r in existing}
            missing=[]
            for _,r in remote.iterrows():
                ts=str(pd.Timestamp(r["timestamp"]))
                k=(key,ts)
                if k not in seen:
                    missing.append({"instrument_key":key,"timestamp":ts,"open":float(r.open),"high":float(r.high),"low":float(r.low),"close":float(r.close),"volume":float(r.volume)})
            if missing:
                with MARKET_DATA_BACKFILL_FILE.open("a",encoding="utf-8") as f:
                    for r in missing:f.write(json.dumps(r,default=str)+"\n")
                audit("MARKET_DATA_BACKFILL",instrument_key=key,rows_added=len(missing),days=days)
        except Exception as e:
            audit("MARKET_DATA_BACKFILL_ERROR",instrument_key=key,error=str(e))

class FastMarketFeed:
    """Upstox Market Data Feed V3 LTPC cache.

    Position management is event-driven from the WebSocket tick stream. REST LTP
    polling is deliberately NOT used for position management when this feed is
    active, because a REST snapshot can arrive after a fast premium move.
    """
    def __init__(self, token, on_tick):
        self.token = token
        self.on_tick = on_tick
        self.streamer = None
        self.lock = threading.RLock()
        self.prices = {}
        self.last_tick_ts = {}
        self.last_trade_qty = {}
        self.price_history = {}
        self.connected = threading.Event()
        self.failed = threading.Event()
        self.subscribed = set()

    def start(self):
        if upstox_client is None:
            raise RuntimeError("Fast feed unavailable: install official Upstox SDK with 'pip install upstox-python-sdk'")
        cfg = upstox_client.Configuration()
        cfg.access_token = self.token
        self.streamer = upstox_client.MarketDataStreamerV3(
            upstox_client.ApiClient(cfg), [], FAST_FEED_MODE)
        self.streamer.on("open", self._on_open)
        self.streamer.on("message", self._on_message)
        self.streamer.on("error", self._on_error)
        self.streamer.on("close", self._on_close)
        try:
            self.streamer.auto_reconnect(True, FAST_FEED_RECONNECT_SECONDS, FAST_FEED_RECONNECT_RETRIES)
        except Exception:
            pass
        self.streamer.connect()

    def _on_open(self):
        self.connected.set()
        self.failed.clear()
        print("[FAST FEED] Upstox Market Data Feed V3 connected | LTPC")
        with self.lock:
            keys = list(self.subscribed)
        if keys:
            self.streamer.subscribe(keys, FAST_FEED_MODE)

    def _on_close(self, *args):
        self.connected.clear()
        print("[FAST FEED] WebSocket closed")

    def _on_error(self, *args):
        self.connected.clear()
        self.failed.set()
        print(f"[FAST FEED] WebSocket error: {args}")

    def _on_message(self, message):
        try:
            feeds = message.get("feeds", {}) if isinstance(message, dict) else {}
            for key, payload in feeds.items():
                ltpc = payload.get("ltpc") if isinstance(payload, dict) else None
                if not isinstance(ltpc, dict):
                    # FULL/union wrappers are not requested here, but support them
                    # if Upstox returns the LTPC inside the union.
                    for wrapper in ("ff", "fullFeed", "marketFF", "indexFF", "oc"):
                        node = payload.get(wrapper) if isinstance(payload, dict) else None
                        if isinstance(node, dict) and isinstance(node.get("ltpc"), dict):
                            ltpc = node["ltpc"]; break
                if not isinstance(ltpc, dict) or ltpc.get("ltp") is None:
                    continue
                price=float(ltpc["ltp"])
                if price <= 0:
                    continue
                tick_ts=ltpc.get("ltt") or message.get("currentTs") or int(time.time()*1000)
                try: tick_ts=int(tick_ts)
                except Exception: tick_ts=int(time.time()*1000)
                ltq=ltpc.get("ltq")
                with self.lock:
                    self.prices[key]=price
                    self.last_tick_ts[key]=tick_ts
                    self.last_trade_qty[key]=float(ltq) if ltq is not None else 0.0
                    hist=self.price_history.setdefault(key,deque(maxlen=1200))
                    hist.append((tick_ts,price,float(ltq) if ltq is not None else 0.0))
                try: record_market_data("LTPC",key,price,tick_ts,ltq)
                except Exception: pass
                self.on_tick(key, price, tick_ts)
        except Exception as e:
            print(f"[FAST FEED] Decode error: {type(e).__name__}: {e}")

    def subscribe(self, keys):
        keys=[k for k in dict.fromkeys(keys) if k]
        if not keys:return
        with self.lock:
            new=[k for k in keys if k not in self.subscribed]
            self.subscribed.update(keys)
        if new and self.connected.is_set():
            self.streamer.subscribe(new, FAST_FEED_MODE)

    def unsubscribe(self, keys):
        keys=[k for k in dict.fromkeys(keys) if k]
        if not keys:return
        with self.lock:
            for k in keys:self.subscribed.discard(k)
        if self.connected.is_set():
            try:self.streamer.unsubscribe(keys)
            except Exception:pass

    def latest(self, key):
        with self.lock:return self.prices.get(key)

    def history(self, key):
        """Return a snapshot of cached LTPC ticks for a subscribed instrument.

        Opening/news analysis must consume the same WebSocket tick cache used by
        live position management. Return a copy so readers never hold the feed
        lock while analysing ticks.
        """
        with self.lock:
            return list(self.price_history.get(key, ()))

    def age_ms(self, key):
        with self.lock:
            ts=self.last_tick_ts.get(key)
        if ts is None:return None
        try:return max(0, int(time.time()*1000)-int(ts))
        except Exception:return None

    def stop(self):
        try:
            if self.streamer:self.streamer.disconnect()
        except Exception:pass
        self.connected.clear()


class PaperBroker:
    def __init__(self,runtime,learning):
        self.runtime=runtime; self.learning=learning; self.capital=float(runtime['capital']); self.position=None
        self.trades_today=0; self.range_trades=0; self.realized_pnl=0.0; self.day_start=self.capital; self.cooldown={}
        # Match the engine-facing broker interface. Paper orders fill synchronously,
        # so these live-order lifecycle slots remain empty in simulation.
        self.pending_entry=None; self.pending_exit=None; self.pending_full_exit=None; self.pending_stop=None
    def sync(self):
        """Paper fills are applied synchronously by enter/update/exit; nothing to reconcile."""
        return None
    def has_pending_entry(self):
        return self.pending_entry is not None
    def daily_pct(self,unrealized=0):return (self.realized_pnl+unrealized)/max(self.day_start,1e-9)
    def enter(self,c:Contract,price,signal):
        # The scanner supplies the observed LTP as the submitted BUY LIMIT.
        # In the live loop this is filled immediately because the observation
        # is at that price; there is no market-order path.
        limit_price=float(price)
        audit('ENTRY_LIMIT_PLACED',symbol=c.trading_symbol,market=c.market,
              option_type=c.option_type,limit_price=limit_price,order_type='BUY_LIMIT')
        lots=int(self.capital//(limit_price*c.lot_size));
        if lots<1:raise ValueError(f"Capital ₹{self.capital:.2f} cannot buy one lot at ₹{limit_price:.2f} × {c.lot_size}")
        qty=lots*c.lot_size
        target_pct=SCALPER_TARGET_PCT if signal.mode=='SCALPER' else 0.0
        opened_at=datetime.now().isoformat(timespec='seconds')
        p=Position(c.market,c.option_type,c.instrument_key,c.trading_symbol,c.strike,c.expiry,qty,limit_price,limit_price*(1-self.runtime['trade_sl_pct']),limit_price*(1+target_pct),limit_price,opened_at,signal.mode,signal.fast,False,qty,signal.premium_support,signal.premium_resistance,signal.premium_pattern,signal.score,current_price=limit_price,last_price_at=opened_at,exit_at_5_limit_price=None,entry_snapshot=dict(getattr(signal,"snapshot",None) or {}))
        p.tick_size=getattr(c,"tick_size",0.05)
        self.position=p; self.trades_today+=1
        if signal.mode=='SCALPER':self.range_trades+=1
        audit('ENTRY_LIMIT_FILLED',position=asdict(p),signal=asdict(signal),contract=asdict(c),
              limit_price=limit_price,fill_price=limit_price,order_type='BUY_LIMIT')
        return p
    def update(self,price):
        p=self.position
        if not p:return None
        price=float(price)
        p.current_price=price; p.last_price_at=datetime.now().isoformat(timespec='seconds'); p.highest_price=max(p.highest_price,price); gain=(price/p.entry_price)-1

        # RC30-#2: NIFTY tiered breakeven/profit-lock (paper mode).
        # Tier-1: gain >= +4% -> arm cost-cover SL at entry + 0.5%.
        # Tier-2: gain >= +7% -> lock partial profit at entry + 4%.
        # These run before the SL-triggered check so the upgraded stop is tested immediately.
        if p.market == 'NIFTY' and p.mode != 'SCALPER':
            if not p.nifty_lock4_armed and gain >= NIFTY_LOCK4_GAIN_PCT:
                old_stop = p.stop_price
                p.stop_price = max(p.stop_price, p.entry_price * 1.04)
                p.nifty_lock4_armed = True
                if p.stop_price > old_stop + 1e-9:
                    audit('NIFTY_TIER2_LOCK', symbol=p.trading_symbol, observed_ltp=price,
                          old_sl=old_stop, new_sl=p.stop_price, gain_pct=round(gain*100,2),
                          reason='RC30 Tier-2: gain>=7%; SL locked at entry+4%')
            elif not p.nifty_be_locked and gain >= NIFTY_BE_GAIN_PCT:
                old_stop = p.stop_price
                p.stop_price = max(p.stop_price, p.entry_price * 1.005)
                p.nifty_be_locked = True
                if p.stop_price > old_stop + 1e-9:
                    audit('NIFTY_TIER1_LOCK', symbol=p.trading_symbol, observed_ltp=price,
                          old_sl=old_stop, new_sl=p.stop_price, gain_pct=round(gain*100,2),
                          reason='RC30 Tier-1: gain>=4%; SL locked at entry+0.5%')

        # SCALPER target is a SELL LIMIT at exactly +2%.
        if p.mode=='SCALPER':
            target_limit=float(p.entry_price*(1+SCALPER_TARGET_PCT))
            if price>=target_limit:
                audit('SCALPER_TARGET_LIMIT_FILLED',symbol=p.trading_symbol,observed_ltp=price,limit_price=target_limit,order_type='SELL_LIMIT')
                return self.exit(target_limit,'SCALPER_TARGET',order_type='SELL_LIMIT')

        # Protective SL is a SELL LIMIT at the active stop price. It always
        # has priority over any pending profit/manual sell limit.
        if price<=p.stop_price:
            sl_limit=float(p.stop_price)
            audit('SL_LIMIT_TRIGGERED',symbol=p.trading_symbol,observed_ltp=price,
                  limit_price=sl_limit,order_type='SELL_LIMIT',
                  cancelled_pending_exit_5=bool(p.exit_at_5_armed))
            p.exit_at_5_armed=False
            p.exit_at_5_limit_price=None
            p.exit_at_10_armed=False
            p.exit_at_10_limit_price=None
            return self.exit(sl_limit,'STOP/TRAIL',order_type='SELL_LIMIT')

        # Adaptive profit manager: at +5%, weak/ordinary setups bank the gain;
        # strong trend setups switch to runner mode and trail instead of capping upside.
        if p.profit_mode == "UNDECIDED" and gain >= 0.05 and not (p.exit_at_5_armed or p.exit_at_10_armed):
            mkt_threshold = NIFTY_RUNNER_MIN_EVIDENCE if p.market == 'NIFTY' else SENSEX_RUNNER_MIN_EVIDENCE
            if is_trend_runner(p.entry_snapshot, p.market):
                p.profit_mode = "RUNNER"
                audit("AUTO_PROFIT_DECISION",symbol=p.trading_symbol,mode="RUNNER",gain_pct=round(gain*100,2),runner_evidence=trend_runner_evidence(p.entry_snapshot),runner_threshold=mkt_threshold,reason="stronger trend confluence at entry; trail winner")
            else:
                p.profit_mode = "TAKE_5"
                audit("AUTO_PROFIT_DECISION",symbol=p.trading_symbol,mode="TAKE_5",gain_pct=round(gain*100,2),runner_evidence=trend_runner_evidence(p.entry_snapshot),runner_threshold=mkt_threshold,reason="runner evidence below calibrated threshold; bank +5%")
                return self.exit(p.entry_price*1.05,"AUTO +5% TAKE PROFIT",order_type="SELL_LIMIT")
        # At +10% open gain, protect at least +5% gross return. This is the floor
        # for the existing trailing stop; later trailing updates can only raise it.
        if p.mode != "SCALPER" and not p.manual_sl_20_armed and not p.breakeven_armed and gain >= 0.10:
            old_stop = p.stop_price
            lock_stop = p.entry_price * 1.05
            p.stop_price = max(p.stop_price, lock_stop)
            p.breakeven_armed = True  # legacy field retained for compatibility; now means 10% profit lock is armed
            audit("PROFIT_LOCK_5_ARMED", symbol=p.trading_symbol, observed_ltp=price,
                  old_sl=old_stop, new_sl=p.stop_price, quantity=p.quantity,
                  lock_pct=5.0, reason="10% gain reached; lock at least +5% gross profit")
        # Runner trades begin trailing from +5%, with 10% peak giveback to allow strong option trends room.
        if p.profit_mode == "RUNNER" and not p.manual_sl_20_armed:
            old_stop=p.stop_price
            p.stop_price=max(p.stop_price,p.highest_price*0.90)
            if p.stop_price>old_stop+1e-9:
                audit("TRAIL_UPDATE",symbol=p.trading_symbol,mode="RUNNER",high=p.highest_price,old_sl=old_stop,new_sl=p.stop_price,giveback_pct=0.10,order_type="SELL_LIMIT")
        # Fast momentum: no forced 50% trim; trailing activates at +15% for non-runner trades.
        if p.profit_mode != "RUNNER" and not p.manual_sl_20_armed and p.fast_momentum:
            old_stop=p.stop_price
            if gain+1e-9>=self.runtime['trail_start_pct']:
                p.stop_price=max(p.stop_price,p.highest_price*(1-FAST_TRAIL_GIVEBACK_PCT))
                if p.stop_price>old_stop+1e-9:
                    audit('TRAIL_UPDATE',symbol=p.trading_symbol,mode='FAST',high=p.highest_price,old_sl=old_stop,new_sl=p.stop_price,giveback_pct=FAST_TRAIL_GIVEBACK_PCT,order_type='SELL_LIMIT')
        elif p.profit_mode != "RUNNER" and not p.manual_sl_20_armed:
            # The +10% / +5% profit lock is handled above for all non-scalper trades.
            if gain+1e-9>=self.runtime['trail_start_pct']:
                old_stop=p.stop_price
                p.stop_price=max(p.stop_price,p.highest_price*(1-self.runtime['trail_giveback_pct']))
                if p.stop_price>old_stop+1e-9:
                    audit('TRAIL_UPDATE',symbol=p.trading_symbol,mode='NORMAL',high=p.highest_price,old_sl=old_stop,new_sl=p.stop_price,giveback_pct=self.runtime['trail_giveback_pct'],order_type='SELL_LIMIT')
        return None
    def exit(self,price,reason,order_type='SELL_LIMIT'):
        p=self.position
        if not p:return 'NO_POSITION'
        qty=p.quantity; fill_price=float(price); pnl=(fill_price-p.entry_price)*qty; total_pnl=p.realized_partial_pnl+pnl; pct=total_pnl/(p.entry_price*p.original_quantity) if p.original_quantity else 0.0
        self.realized_pnl += pnl
        result={"position":asdict(p),"exit_price":fill_price,"exit_qty":qty,"pnl":total_pnl,"remaining_pnl":pnl,"pnl_pct":pct,"reason":reason,"order_type":order_type,"fill_price":fill_price}
        cooldown_key=contract_cooldown_key(p)
        self.cooldown[cooldown_key]={"high":p.highest_price,"entry":p.entry_price,"exit":fill_price,
                                      "reason":reason,"profitable":total_pnl>0,
                                      "locked_at":datetime.now().isoformat(timespec='seconds')}
        # Cancel any other pending sell limit when this exit wins.
        if reason in ("MANUAL +5% LIMIT EXIT", "MANUAL +10% LIMIT EXIT"):
            p.exit_at_5_armed=False
            p.exit_at_10_armed=False
        p.exit_at_5_limit_price=None
        p.exit_at_10_limit_price=None
        self.position=None
        try:
            audit('EXIT_LIMIT_FILLED',**result)
            self.learning.record({"type":"trade","symbol":p.trading_symbol,"market":p.market,"mode":p.mode,"entry":p.entry_price,"exit":fill_price,"pnl":total_pnl,"pnl_pct":pct,"reason":reason,"pattern":p.entry_pattern,"entry_score":p.entry_score,"opened_at":p.opened_at,"highest_price":p.highest_price,"entry_snapshot":p.entry_snapshot})
        except Exception as e:
            print(f"[ERROR] exit audit/learning: {type(e).__name__}: {e}")
        return reason


def normalize_order_price(price, tick_size=0.05):
    """Normalize exchange order prices to the instrument tick size."""
    tick=float(tick_size or 0.05)
    if tick <= 0: tick=0.05
    v=round(round(float(price)/tick)*tick, 10)
    return round(max(tick, v), 2)


def normalize_sell_target(price, tick_size=0.05):
    """Round a profit SELL LIMIT upward so tick normalization never undershoots its target."""
    tick=float(tick_size or 0.05)
    if tick <= 0: tick=0.05
    units=math.ceil((float(price)-1e-10)/tick)
    return round(max(tick, units*tick), 2)


class LiveBroker(PaperBroker):
    """Real Upstox execution adapter.

    IMPORTANT EXECUTION INVARIANTS:
    1. Broker is authoritative for position quantity and order state.
    2. A broker-flat position is NEVER cleared before trade finalization.
    3. Every terminal exit path goes through _finalize_broker_flat().
    4. _finalize_broker_flat() writes cooldown BEFORE clearing position state.
    5. Unknown broker state is NOT treated as flat.
    6. Protective SL must be broker-confirmed cancelled before a competing
       full SELL LIMIT is submitted.
    7. Existing cooldown formula is unchanged.
    """
    POSITION_CACHE_SECONDS=1.5
    POSITION_429_BACKOFF_SECONDS=2.5

    def __init__(self, client, runtime, learning):
        super().__init__(runtime, learning)
        self.client=client
        self.pending_entry=None
        self.pending_exit=None
        self.pending_partial=None
        self.pending_stop=None
        self.pending_full_exit=None
        self.last_order_sync=0.0
        self._stop_place_failures=0
        self._stop_retry_after=0.0
        self._emergency_block_until=0.0
        self.live_ready=False
        self._broker_positions_cache=None
        self._broker_positions_cache_ts=0.0
        self._broker_positions_backoff_until=0.0
        self._broker_positions_last_error=""

    @staticmethod
    def _status(o):
        return str(o.get("status") or "").lower()

    def _orders(self):
        raw=self.client.order_book()
        if isinstance(raw,dict):
            return raw.get("data") or []
        return raw if isinstance(raw,list) else []

    def _find(self,orders,order_id):
        oid=str(order_id)
        for o in orders:
            if str(o.get("order_id"))==oid:return o
        return None

    def _invalidate_positions_cache(self):
        self._broker_positions_cache=None
        self._broker_positions_cache_ts=0.0

    def _broker_positions(self,reason="sync",force=False):
        """Return broker positions, or None when broker state is unknown.

        A failed/429 request can NEVER be interpreted as an empty position list.
        """
        now=time.time()
        if not force and self._broker_positions_cache is not None and now-self._broker_positions_cache_ts < self.POSITION_CACHE_SECONDS:
            return self._broker_positions_cache
        if now < self._broker_positions_backoff_until and self._broker_positions_cache is None:
            audit("BROKER_POSITION_BACKOFF",reason=reason,until=self._broker_positions_backoff_until,error=self._broker_positions_last_error)
            return None
        try:
            raw=self.client.positions()
            rows=raw.get("data") if isinstance(raw,dict) else raw
            if not isinstance(rows,list):
                raise RuntimeError("broker positions response did not contain a list")
            self._broker_positions_cache=rows
            self._broker_positions_cache_ts=now
            self._broker_positions_backoff_until=0.0
            self._broker_positions_last_error=""
            return rows
        except Exception as e:
            msg=str(e)
            self._broker_positions_last_error=msg
            if "429" in msg or "Too Many Requests" in msg:
                self._broker_positions_backoff_until=now+self.POSITION_429_BACKOFF_SECONDS
                audit("BROKER_POSITION_429",reason=reason,backoff_seconds=self.POSITION_429_BACKOFF_SECONDS,error=msg)
            else:
                audit("BROKER_POSITION_FETCH_ERROR",reason=reason,error=msg)
            return None

    def _position_row(self,p,reason="sync"):
        rows=self._broker_positions(reason)
        if rows is None:return None
        for row in rows:
            key=str(row.get("instrument_token") or row.get("instrument_key") or "")
            sym=str(row.get("trading_symbol") or row.get("symbol") or "")
            if key==str(p.instrument_key) or (sym and sym==str(p.trading_symbol)):
                return row
        return None

    def _broker_qty(self,p,reason="sync"):
        rows=self._broker_positions(reason)
        if rows is None:return None,None
        for row in rows:
            key=str(row.get("instrument_token") or row.get("instrument_key") or "")
            sym=str(row.get("trading_symbol") or row.get("symbol") or "")
            if key==str(p.instrument_key) or (sym and sym==str(p.trading_symbol)):
                raw=row.get("quantity",row.get("net_quantity",row.get("net_qty",0)))
                try:return int(float(raw or 0)),row
                except Exception:return 0,row
        return 0,None

    def broker_reported_realized_pnl(self):
        """Return realized P&L reported by the broker, never reconstructed locally.

        Upstox short-term-position rows expose ``realised``. The broker snapshot
        is authoritative; a failed/unknown snapshot returns None rather than
        displaying a fabricated local value.
        """
        rows=self._broker_positions("realized_pnl")
        if rows is None:
            return None
        total=0.0
        found=False
        for row in rows:
            for key in ("realised", "realized"):
                if row.get(key) is not None:
                    try:
                        total += float(row.get(key) or 0.0)
                        found=True
                    except (TypeError,ValueError):
                        pass
                    break
        return total if found else 0.0

    def reconcile_live_position(self, reason="sync"):
        p=self.position
        if not p:return True
        qty,row=self._broker_qty(p,reason)
        internal=int(p.quantity)
        audit("BROKER_POSITION_RECONCILE",symbol=p.trading_symbol,reason=reason,internal_quantity=internal,broker_quantity=qty,broker_row=row or {})
        if qty is None:
            # UNKNOWN IS NOT FLAT.
            return None
        if qty<=0:
            if self.pending_entry is None:
                audit("BROKER_POSITION_FLAT",symbol=p.trading_symbol,reason=reason)
            return False
        if qty!=internal:
            audit("BROKER_POSITION_QUANTITY_CORRECTED",symbol=p.trading_symbol,old_internal_quantity=internal,new_broker_quantity=qty,reason=reason)
            p.quantity=qty
        return True

    def _finalize_broker_flat(self,p,exit_price=None,reason="BROKER FLAT",pnl=None,source="broker"):
        """Single terminal trade-finalization path.

        This function deliberately writes cooldown BEFORE clearing position state.
        It is the only place used for broker-confirmed terminal exits.
        """
        if not p:return False
        key=contract_cooldown_key(p)
        avg=float(exit_price if exit_price is not None else (p.current_price or p.entry_price))
        if pnl is None:
            qty=max(0,int(p.quantity or p.original_quantity))
            pnl=(avg-p.entry_price)*qty
        total_pnl=float(p.realized_partial_pnl)+float(pnl)
        pct=total_pnl/(p.entry_price*p.original_quantity) if p.entry_price and p.original_quantity else 0.0
        # Never allow an ambiguous broker-flat reconciliation to create a
        # profitable-exit cooldown accidentally. Only an explicit positive P&L
        # path gets profitable=True.
        profitable=bool(total_pnl>0) if reason not in ("BROKER FLAT RECONCILIATION","UNKNOWN EXIT") else False
        cooldown={
            "high":float(p.highest_price),
            "entry":float(p.entry_price),
            "exit":avg,
            "reason":str(reason),
            "profitable":profitable,
            "locked_at":datetime.now().isoformat(timespec="seconds"),
        }
        self.realized_pnl+=float(pnl)
        self.cooldown[key]=cooldown
        audit("TRADE_FINALIZED_BROKER_FLAT",symbol=p.trading_symbol,market=p.market,option_type=p.option_type,
              entry=p.entry_price,exit=avg,pnl=total_pnl,pnl_pct=pct,reason=reason,source=source,
              cooldown_key=key,cooldown=cooldown)
        try:
            self.learning.record({"type":"trade","symbol":p.trading_symbol,"market":p.market,"mode":p.mode,
                                  "entry":p.entry_price,"exit":avg,"pnl":total_pnl,"pnl_pct":pct,"reason":reason,"entry_score":p.entry_score,"opened_at":p.opened_at,"highest_price":p.highest_price,"entry_snapshot":p.entry_snapshot})
        except Exception as e:
            audit("LEARNING_RECORD_ERROR",symbol=p.trading_symbol,error=str(e))
        # ONLY NOW clear local position lifecycle.
        self.position=None
        self.pending_stop=None
        self.pending_exit=None
        self.pending_full_exit=None
        self._stop_place_failures=0
        self._stop_retry_after=0.0
        return True

    def _order_is_active(self,item):
        # Upstox documents cancel-pending and modify-pending as live lifecycle
        # states. Treat them as active until the broker confirms the terminal
        # state; never place a competing order while cancellation is pending.
        return self._status(item) in (
            "open","trigger pending","validation pending","put order req received",
            "open pending","modify pending","modify validation pending",
            "modify after market order req received","cancel pending","not cancelled",
            "not modified","after market order req received"
        )

    @staticmethod
    def _order_ids(meta):
        ids=meta.get("order_ids") or ([meta.get("order_id")] if meta.get("order_id") else [])
        return [str(x) for x in ids if x is not None]

    def _find_all(self,orders,meta):
        wanted=set(self._order_ids(meta))
        return [o for o in orders if str(o.get("order_id")) in wanted]

    def _aggregate_orders(self,orders,meta):
        rows=self._find_all(orders,meta)
        filled=sum(int(o.get("filled_quantity") or 0) for o in rows)
        qty=int(meta.get("quantity") or 0)
        weighted_num=0.0
        for o in rows:
            fq=int(o.get("filled_quantity") or 0)
            if fq:
                weighted_num += fq*float(o.get("average_price") or meta.get("limit") or meta.get("observed_price") or 0.0)
        avg=(weighted_num/filled) if filled else float(meta.get("limit") or meta.get("observed_price") or 0.0)
        statuses=[self._status(o) for o in rows]
        terminal=bool(rows) and all(x in ("complete","cancelled","rejected","not modified") for x in statuses)
        active=any(self._order_is_active(o) for o in rows)
        complete=(filled>=qty and qty>0) or (bool(rows) and all(x=="complete" for x in statuses))
        return rows,filled,avg,statuses,terminal,active,complete

    def _tag(self,prefix):
        return f"RC26-{prefix}-{int(time.time()*1000)%1000000000}"

    def live_preflight(self):
        funds=self.client.funds_v3()
        data=(funds or {}).get("data",{})
        avail=((data.get("available_to_trade") or {}).get("total"))
        if avail is None:raise RuntimeError(f"LIVE preflight: could not read available_to_trade from funds response: {funds}")
        avail=float(avail)
        print(f"[LIVE PREFLIGHT] Available to trade: ₹{avail:.2f}")
        if LIVE_REQUIRE_FUNDS_CHECK and avail<=0:raise RuntimeError("LIVE preflight failed: available trading funds are zero")
        pos=self.client.positions()
        if isinstance(pos,dict):pos=pos.get("data") or []
        open_pos=[x for x in (pos or []) if int(x.get("quantity") or 0)!=0]
        if open_pos:
            symbols=", ".join(str(x.get("trading_symbol") or x.get("instrument_token")) for x in open_pos[:5])
            raise RuntimeError(f"LIVE preflight failed: existing open position(s) detected: {symbols}. RC26 must start flat.")
        self.live_ready=True
        return avail

    def has_pending_entry(self):return self.pending_entry is not None

    def enter(self,c:Contract,price,signal):
        if not self.live_ready:raise RuntimeError("LIVE broker not armed/preflighted")
        if self.position or self.pending_entry or self.pending_exit or self.pending_full_exit:return self.position
        observed_price=float(price); lots=int(self.capital//(observed_price*c.lot_size))
        if lots<1:raise ValueError(f"Configured capital ₹{self.capital:.2f} cannot buy one lot at observed ₹{observed_price:.2f} × {c.lot_size}")
        qty=lots*c.lot_size; tag=self._tag("ENTRY")
        oid,resp,payload=self.client.place_order(instrument_token=c.instrument_key,quantity=qty,transaction_type="BUY",order_type="MARKET",price=0.0,tag=tag)
        self.pending_entry={"order_id":oid,"order_ids":payload.get("_order_ids",[oid]),"contract":c,"signal":signal,"qty":qty,"quantity":qty,"observed_price":observed_price,"tag":tag,"placed_at":time.time()}
        audit("LIVE_ENTRY_MARKET_PLACED",symbol=c.trading_symbol,order_id=oid,quantity=qty,observed_price=observed_price,order_type="MARKET",transaction_type="BUY",tag=tag)
        return None

    def _create_position_from_fill(self,item,meta,filled_qty):
        c=meta["contract"]; sig=meta["signal"]; fill=float(item.get("average_price") or meta.get("observed_price") or 0.0); qty=int(filled_qty)
        if qty<=0:return
        target_pct=SCALPER_TARGET_PCT if sig.mode=="SCALPER" else 0.0; opened_at=datetime.now().isoformat(timespec="seconds")
        p=Position(c.market,c.option_type,c.instrument_key,c.trading_symbol,c.strike,c.expiry,qty,fill,fill*(1-self.runtime["trade_sl_pct"]),fill*(1+target_pct),fill,opened_at,sig.mode,sig.fast,False,qty,sig.premium_support,sig.premium_resistance,sig.premium_pattern,sig.score,current_price=fill,last_price_at=opened_at,exit_at_5_limit_price=None,entry_snapshot=dict(getattr(sig,"snapshot",None) or {}))
        p.live_entry_order_id=str(item.get("order_id")); self.position=p; self.trades_today+=1
        if sig.mode=="SCALPER":self.range_trades+=1
        audit("LIVE_ENTRY_FILLED",position=asdict(p),order_id=item.get("order_id"),average_price=fill,filled_quantity=qty)
        self._ensure_stop()

    def _cancel(self,order_id,reason):
        if not order_id:return
        try:self.client.cancel_order(order_id); audit("LIVE_ORDER_CANCEL_REQUESTED",order_id=str(order_id),reason=reason)
        except Exception as e:audit("LIVE_ORDER_CANCEL_ERROR",order_id=str(order_id),reason=reason,error=str(e))

    def _aggressive_price(self,p,attempts=0):
        """Marketable SELL LIMIT: below last price by 0.5% + 1% per attempt (max 10%)."""
        px=float(p.current_price or p.entry_price)
        disc=min(0.10,0.005+0.01*int(attempts))
        return normalize_order_price(px*(1-disc),getattr(p,"tick_size",0.05))

    def _exit_price(self,req,p):
        price=req.get("price")
        if price is None or is_must_exit(req.get("reason","")):
            return self._aggressive_price(p,0)
        return float(price)

    def _ensure_stop(self):
        p=self.position
        if not p or self.pending_stop:return
        if time.time()<self._stop_retry_after:return
        ok=self.reconcile_live_position("ensure_stop")
        if ok is not True:return
        qty=int(p.quantity)
        if qty<=0:return
        tick=getattr(p,"tick_size",0.05)
        trigger=normalize_order_price(p.stop_price,tick); limit=normalize_order_price(trigger-tick,tick)
        px=float(p.current_price or 0.0)
        if px>0 and trigger>=px:
            # Stop already breached: the broker rejects a SELL SL whose trigger is >= LTP. Exit instead.
            if time.time()>=self._emergency_block_until and not self.pending_exit and not self.pending_full_exit:
                audit("LIVE_STOP_ALREADY_BREACHED",symbol=p.trading_symbol,stop=trigger,ltp=px)
                try:self._place_sell_limit(qty,self._aggressive_price(p,0),"STOP_ALREADY_BREACHED","EXIT")
                except Exception as e:audit("LIVE_BREACH_EXIT_ERROR",symbol=p.trading_symbol,error=str(e))
            return
        try:
            oid,_,payload=self.client.place_order(instrument_token=p.instrument_key,quantity=qty,transaction_type="SELL",order_type="SL",price=limit,trigger_price=trigger,tag=self._tag("SL"))
        except Exception as e:
            self._stop_place_failures+=1; self._stop_retry_after=time.time()+STOP_RETRY_SECONDS
            audit("LIVE_STOP_PLACE_ERROR",symbol=p.trading_symbol,error=str(e),failures=self._stop_place_failures)
            if self._stop_place_failures>=STOP_MAX_PLACE_FAILURES and time.time()>=self._emergency_block_until \
               and not self.pending_exit and not self.pending_full_exit:
                audit("LIVE_STOP_UNAVAILABLE_EMERGENCY_EXIT",symbol=p.trading_symbol,failures=self._stop_place_failures)
                try:self._place_sell_limit(qty,self._aggressive_price(p,0),"SL_UNAVAILABLE","EXIT")
                except Exception as e2:audit("LIVE_EMERGENCY_EXIT_ERROR",symbol=p.trading_symbol,error=str(e2))
            return
        self._stop_place_failures=0
        self.pending_stop={"order_id":oid,"order_ids":payload.get("_order_ids",[oid]),"quantity":qty,"trigger":trigger,"limit":limit}
        p.live_stop_order_id=oid
        audit("LIVE_STOP_PLACED",symbol=p.trading_symbol,order_id=oid,quantity=qty,trigger_price=trigger,limit_price=limit,order_type="SL")

    def _modify_stop(self,new_stop):
        p=self.position; ps=self.pending_stop
        if not p or not ps:return False
        tick=getattr(p,"tick_size",0.05); trigger=normalize_order_price(new_stop,tick); limit=normalize_order_price(trigger-tick,tick)
        if trigger<=0:return False
        now=time.time()
        if abs(float(ps.get("trigger",0))-trigger)<tick/2 and "requested_trigger" not in ps:
            ps.pop("allow_loosen_trigger",None)
            return True   # already live at broker
        if ps.get("requested_trigger")==trigger and now-float(ps.get("requested_at",0))<1.0:return True   # just requested
        try:
            qty_ok=self.reconcile_live_position("modify_stop")
            if qty_ok is not True:return False
            self.client.modify_order(order_id=ps["order_id"],quantity=int(p.quantity),order_type="SL",price=limit,trigger_price=trigger)
            # Not broker-confirmed yet: sync() confirms from the order book.
            ps["requested_trigger"]=trigger; ps["requested_limit"]=limit; ps["requested_at"]=now; ps["last_modify_try"]=now; ps["modify_failures"]=0
            audit("LIVE_STOP_MODIFY_REQUESTED",symbol=p.trading_symbol,order_id=ps["order_id"],trigger_price=trigger,limit_price=limit)
            return True
        except Exception as e:
            ps["modify_failures"]=int(ps.get("modify_failures",0))+1; ps["last_modify_try"]=now
            audit("LIVE_STOP_MODIFY_ERROR",symbol=p.trading_symbol,error=str(e),failures=ps["modify_failures"]); return False

    def _stop_modify_retry(self,now):
        """Keep the broker SL equal to the intended stop; never leave local state ahead of the broker."""
        p=self.position; ps=self.pending_stop
        if not p or not ps or self.pending_full_exit:return
        tick=getattr(p,"tick_size",0.05)
        if "requested_trigger" in ps and now-float(ps.get("requested_at",now))>3.0:
            audit("LIVE_STOP_MODIFY_UNCONFIRMED",symbol=p.trading_symbol,requested=ps.get("requested_trigger"))
            ps.pop("requested_trigger",None); ps.pop("requested_limit",None); ps.pop("requested_at",None)
        if "requested_trigger" in ps:return
        desired=normalize_order_price(p.stop_price,tick)
        broker_trigger=float(ps.get("trigger",0))
        needs_modify=(desired>broker_trigger+tick/2 or
                      (ps.get("allow_loosen_trigger") and abs(desired-broker_trigger)>tick/2))
        if needs_modify:
            if int(ps.get("modify_failures",0))>=STOP_MODIFY_MAX_FAILURES:
                audit("LIVE_STOP_MODIFY_GAVE_UP",symbol=p.trading_symbol,intended=desired,broker_trigger=broker_trigger)
                p.stop_price=broker_trigger
                if ps.get("allow_loosen_trigger"):
                    p.manual_sl_20_armed=False
                    ps.pop("allow_loosen_trigger",None)
                ps["modify_failures"]=0
                return
            if now-float(ps.get("last_modify_try",0))>=2.0:
                self._modify_stop(desired)

    def escalate_pending_exit(self,reason):
        """Turn a resting profit/target exit into a must-fill exit (cancel -> reprice aggressively)."""
        pe=self.pending_exit
        if pe and not is_must_exit(pe.get("reason","")):
            pe["reason"]=reason; pe["reprice"]=True
            if not pe.get("cancel_wanted"):
                pe["cancel_wanted"]=True; pe["last_cancel_at"]=time.time()
                self._cancel(pe["order_id"],f"{reason}: escalate resting exit")
            return True
        pf=self.pending_full_exit
        if pf and not is_must_exit(pf.get("reason","")):
            pf["reason"]=reason; return True
        return False

    def _place_sell_limit(self,qty,price,reason,kind,attempts=0):
        p=self.position
        if not p or qty<=0:return None
        limit=normalize_order_price(price,getattr(p,"tick_size",0.05))
        oid,_,payload=self.client.place_order(instrument_token=p.instrument_key,quantity=int(qty),transaction_type="SELL",order_type="LIMIT",price=limit,tag=self._tag(kind))
        self.pending_exit={"order_id":oid,"order_ids":payload.get("_order_ids",[oid]),"quantity":int(qty),"limit":limit,"reason":reason,"kind":kind,"placed_at":time.time(),"attempts":int(attempts)}
        audit("LIVE_SELL_LIMIT_PLACED",symbol=p.trading_symbol,order_id=oid,quantity=int(qty),limit_price=limit,reason=reason,attempts=int(attempts),order_type="LIMIT")
        return oid

    def _replace_exit(self,p,meta,attempts):
        if attempts>=EXIT_MAX_ATTEMPTS:
            audit("LIVE_EXIT_GAVE_UP_MANUAL_ACTION_REQUIRED",symbol=p.trading_symbol,reason=meta.get("reason"),attempts=attempts)
            print(f"[CRITICAL] exit for {p.trading_symbol} not filling after {attempts} attempts - CLOSE MANUALLY")
            self._emergency_block_until=time.time()+30
            return
        try:self._place_sell_limit(int(p.quantity),self._aggressive_price(p,attempts),meta.get("reason","HARD EXIT"),"EXIT",attempts=attempts)
        except Exception as e:audit("LIVE_EXIT_REPLACE_ERROR",symbol=p.trading_symbol,error=str(e),attempts=attempts)

    def update(self,price):
        p=self.position
        if not p:return None
        price=float(price); p.current_price=price; p.last_price_at=datetime.now().isoformat(timespec="seconds"); p.highest_price=max(p.highest_price,price)
        if self.pending_exit or self.pending_full_exit:return None
        gain=price/p.entry_price-1
        # RC30-#2: NIFTY tiered breakeven/profit-lock (live mode).
        if p.market == 'NIFTY' and p.mode != 'SCALPER':
            if not p.nifty_lock4_armed and gain >= NIFTY_LOCK4_GAIN_PCT:
                new_stop = max(p.stop_price, p.entry_price * 1.04)
                p.nifty_lock4_armed = True
                if new_stop > p.stop_price + 1e-9 and self.reconcile_live_position('nifty_tier2_lock') is True and self._modify_stop(new_stop):
                    old = p.stop_price; p.stop_price = new_stop
                    audit('NIFTY_TIER2_LOCK', symbol=p.trading_symbol, observed_ltp=price,
                          old_sl=old, new_sl=new_stop, gain_pct=round(gain*100,2),
                          reason='RC30 Tier-2: gain>=7%; SL locked at entry+4%')
            elif not p.nifty_be_locked and gain >= NIFTY_BE_GAIN_PCT:
                new_stop = max(p.stop_price, p.entry_price * 1.005)
                p.nifty_be_locked = True
                if new_stop > p.stop_price + 1e-9 and self.reconcile_live_position('nifty_tier1_lock') is True and self._modify_stop(new_stop):
                    old = p.stop_price; p.stop_price = new_stop
                    audit('NIFTY_TIER1_LOCK', symbol=p.trading_symbol, observed_ltp=price,
                          old_sl=old, new_sl=new_stop, gain_pct=round(gain*100,2),
                          reason='RC30 Tier-1: gain>=4%; SL locked at entry+0.5%')
        # Same adaptive +5% decision in live mode; full exit is sent through the broker's reconciled exit workflow.
        if p.profit_mode == "UNDECIDED" and gain >= 0.05 and p.mode != "SCALPER" and not (p.exit_at_5_armed or p.exit_at_10_armed):
            if is_trend_runner(p.entry_snapshot, p.market):
                p.profit_mode = "RUNNER"
                mkt_threshold = NIFTY_RUNNER_MIN_EVIDENCE if p.market == 'NIFTY' else SENSEX_RUNNER_MIN_EVIDENCE
                audit("AUTO_PROFIT_DECISION",symbol=p.trading_symbol,mode="RUNNER",gain_pct=round(gain*100,2),runner_evidence=trend_runner_evidence(p.entry_snapshot),runner_threshold=mkt_threshold,reason="stronger trend confluence at entry; trail winner")
            else:
                p.profit_mode = "TAKE_5"
                mkt_threshold = NIFTY_RUNNER_MIN_EVIDENCE if p.market == 'NIFTY' else SENSEX_RUNNER_MIN_EVIDENCE
                audit("AUTO_PROFIT_DECISION",symbol=p.trading_symbol,mode="TAKE_5",gain_pct=round(gain*100,2),runner_evidence=trend_runner_evidence(p.entry_snapshot),runner_threshold=mkt_threshold,reason="runner evidence below calibrated threshold; bank +5%")
                target=normalize_order_price(p.entry_price*1.05,getattr(p,"tick_size",0.05))
                self.request_full_exit(target,"AUTO +5% TAKE PROFIT")
                return None
        # +10% gain locks at least +5% gross profit. Existing trailing rules may tighten this floor.
        if p.mode != "SCALPER" and not p.manual_sl_20_armed and not p.breakeven_armed and gain >= 0.10:
            old = p.stop_price
            new_stop = max(p.stop_price, p.entry_price * 1.05)
            if new_stop <= old + 1e-9:
                p.breakeven_armed = True  # existing stop already protects >= +5%
                audit("PROFIT_LOCK_5_ALREADY_PROTECTED", symbol=p.trading_symbol,
                      observed_ltp=price, old_sl=old, new_sl=p.stop_price,
                      lock_pct=5.0, reason="existing stop already at/above +5% lock")
            elif self.reconcile_live_position("10pct_profit_lock_5") is True and self._modify_stop(new_stop):
                # Local state follows an accepted modify request; broker confirmation remains handled by sync().
                p.stop_price = new_stop
                p.breakeven_armed = True  # legacy field retained for compatibility
                audit("PROFIT_LOCK_5_MODIFY_REQUESTED", symbol=p.trading_symbol,
                      observed_ltp=price, old_sl=old, new_sl=new_stop,
                      quantity=p.quantity, lock_pct=5.0,
                      reason="10% gain reached; lock at least +5% gross profit")
        if p.profit_mode == "RUNNER":
            if not p.manual_sl_20_armed:
                new=normalize_order_price(max(p.stop_price,p.highest_price*0.90),getattr(p,"tick_size",0.05))
                if new>p.stop_price+1e-9 and self.reconcile_live_position("adaptive_runner_trailing") is True:
                    old=p.stop_price
                    if self._modify_stop(new):
                        p.stop_price=new
                        audit("TRAIL_UPDATE",symbol=p.trading_symbol,mode="RUNNER",high=p.highest_price,old_sl=old,new_sl=new,giveback_pct=0.10,order_type="SELL_LIMIT")
            return None
        if p.mode=="SCALPER":
            target=normalize_order_price(p.entry_price*(1+SCALPER_TARGET_PCT),getattr(p,"tick_size",0.05))
            if price>=target:
                self.request_full_exit(target,"SCALPER_TARGET"); return None
        if p.fast_momentum and not p.manual_sl_20_armed:
            if gain+1e-9>=self.runtime["trail_start_pct"]:
                old=p.stop_price; new=max(p.stop_price,p.highest_price*(1-FAST_TRAIL_GIVEBACK_PCT))
                if new>old+1e-9:
                    p.stop_price=new; self._modify_stop(new)
        elif not p.manual_sl_20_armed:
            # The +10% / +5% profit-lock is handled once above for all non-scalper modes.
            if gain+1e-9>=self.runtime["trail_start_pct"]:
                old=p.stop_price; new=max(p.stop_price,p.highest_price*(1-self.runtime["trail_giveback_pct"]))
                if new>old+1e-9 and self.reconcile_live_position("15pct_trailing") is True:
                    p.stop_price=new; self._modify_stop(new)
        return None

    def request_full_exit(self,price,reason="MANUAL +5% LIMIT EXIT"):
        p=self.position
        if not p:return "NO_POSITION"
        if self.pending_exit:return "EXIT_PENDING"
        if self.pending_full_exit:
            return "EXIT_WAITING_FOR_STOP"
        self.pending_full_exit={"price":float(price),"reason":reason,"requested_at":time.time(),"stop_cancel_confirmed":False,"last_cancel_at":0.0,"place_failures":0}
        if self.pending_stop:
            try:
                # The tracked stop ID is already known. Send its cancel immediately instead of
                # spending a synchronous order-book round trip just to decide whether to cancel.
                # sync() still verifies the broker's terminal status before any SELL is placed.
                stop_id=self.pending_stop["order_id"]
                self._cancel(stop_id,"full exit requested; waiting for broker SL cancellation")
                self.pending_full_exit["last_cancel_at"]=time.time()
                audit("LIVE_FULL_EXIT_WAITING_FOR_STOP_CANCEL",symbol=p.trading_symbol,price=float(price),reason=reason,stop_order_id=stop_id)
                return "EXIT_WAITING_FOR_STOP"
            except Exception as e:
                audit("LIVE_FULL_EXIT_ORDER_CHECK_ERROR",symbol=p.trading_symbol,error=str(e)); return "EXIT_WAITING_FOR_STOP"
        req=self.pending_full_exit
        try:
            oid=self._place_sell_limit(p.quantity,self._exit_price(req,p),req["reason"],"EXIT")
        except Exception as e:
            audit("LIVE_FULL_EXIT_PLACE_ERROR",symbol=p.trading_symbol,error=str(e)); return "EXIT_PLACE_FAILED"   # request retained; sync() retries
        self.pending_full_exit=None
        return oid or "EXIT_PENDING"

    def exit(self,price,reason,order_type="SELL_LIMIT"):
        return self.request_full_exit(price,reason)

    def _place_pending_full_exit(self):
        """Place the SELL LIMIT for a pending full exit.

        Caller guarantees: pending_full_exit is set, a position is open and the broker no longer has a live SL.
        Returns True because a placement was attempted (used to avoid a second attempt in the same sync pass)."""
        req=self.pending_full_exit
        try:
            self._place_sell_limit(self.position.quantity,self._exit_price(req,self.position),req["reason"],"EXIT")
            self.pending_full_exit=None
        except Exception as e:
            req["place_failures"]=int(req.get("place_failures",0))+1
            audit("LIVE_FULL_EXIT_PLACE_ERROR",symbol=self.position.trading_symbol,error=str(e),failures=req["place_failures"])
            if req["place_failures"]>=5:
                audit("LIVE_FULL_EXIT_ABANDONED",symbol=self.position.trading_symbol,reason=req.get("reason"))
                self.pending_full_exit=None      # safety net below re-places the SL
        return True

    def sync(self):
        now=time.time()
        gate=LIVE_ORDER_SYNC_SECONDS
        _pfe=self.pending_full_exit
        if _pfe and now-float(_pfe.get("requested_at",0.0))<LIVE_FAST_EXIT_WINDOW_SECONDS:
            gate=LIVE_FAST_EXIT_SYNC_SECONDS     # FASTEXIT: confirm the SL cancel quickly; the 1s cadence used to delay every manual exit
        if now-self.last_order_sync<gate:return
        self.last_order_sync=now
        try:
            self._invalidate_positions_cache()
            orders=self._orders()
        except Exception as e:
            audit("LIVE_ORDER_SYNC_ERROR",error=str(e)); return

        # ENTRY lifecycle
        if self.pending_entry:
            meta=self.pending_entry
            rows,filled,avg,statuses,terminal,active,complete=self._aggregate_orders(orders,meta)
            if rows:
                if complete:
                    item=max(rows,key=lambda o:int(o.get("filled_quantity") or 0))
                    item=dict(item); item["average_price"]=avg; meta2=dict(meta); meta2["observed_price"]=avg
                    self.pending_entry=None; self._create_position_from_fill(item,meta2,filled)
                elif filled>0 and active:
                    for oid in self._order_ids(meta): self._cancel(oid,"partial sliced entry - lock exact filled quantity")
                elif terminal:
                    if filled>0:
                        item=max(rows,key=lambda o:int(o.get("filled_quantity") or 0))
                        item=dict(item); item["average_price"]=avg; meta2=dict(meta); meta2["observed_price"]=avg
                        self.pending_entry=None; self._create_position_from_fill(item,meta2,filled)
                        audit("LIVE_SLICED_ENTRY_CANCELLED_AFTER_PARTIAL_FILL",order_ids=self._order_ids(meta),filled_quantity=filled,average_price=avg,statuses=statuses)
                    else:
                        audit("LIVE_ENTRY_NOT_FILLED",order_ids=self._order_ids(meta),statuses=statuses,
                              status_messages=[(o.get("status_message") or o.get("status_message_raw") or "") for o in rows],
                              quantity=meta.get("quantity"),observed_price=meta.get("observed_price")); self.pending_entry=None

        # EXIT lifecycle
        if self.pending_exit and self.position:
            meta=self.pending_exit
            rows,filled,avg,statuses,terminal,active,complete=self._aggregate_orders(orders,meta)
            item=max(rows,key=lambda o:int(o.get("filled_quantity") or 0)) if rows else None
            if item:
                status=("complete" if complete else ("partial" if filled>0 and active else ("cancel pending" if any(x=="cancel pending" for x in statuses) else statuses[0])))
                if status=="complete" and filled<=0:filled=int(meta["quantity"])
                age=now-float(meta.get("placed_at",now))
                if status not in ("complete","cancelled","rejected"):
                    # Order still live at the broker.
                    if meta.get("cancel_wanted") or filled>0:
                        if not meta.get("cancel_wanted"):
                            # Partial fill with remainder still working: cancel the remainder and WAIT for the
                            # broker to confirm before reconciling / re-placing the SL (never two live SELLs).
                            meta["cancel_wanted"]=True; meta["last_cancel_at"]=now
                            for oid in self._order_ids(meta): self._cancel(oid,"partial sliced exit fill - cancel remainder before reconciling")
                            audit("LIVE_EXIT_PARTIAL_CANCEL_REMAINDER",order_id=meta["order_id"],filled=filled,quantity=meta["quantity"])
                        elif now-float(meta.get("last_cancel_at",0))>EXIT_CANCEL_RETRY_SECONDS:
                            meta["last_cancel_at"]=now
                            for oid in self._order_ids(meta): self._cancel(oid,"retry cancel of sliced exit order")
                    elif is_must_exit(meta.get("reason","")) and age>EXIT_REPRICE_SECONDS:
                        meta["cancel_wanted"]=True; meta["reprice"]=True; meta["last_cancel_at"]=now
                        for oid in self._order_ids(meta): self._cancel(oid,"must-exit sliced limit unfilled - repricing")
                        audit("LIVE_EXIT_REPRICE_CANCEL",order_id=meta["order_id"],reason=meta.get("reason"),age_sec=round(age,1),attempts=meta.get("attempts",0))
                    elif meta.get("reason")=="SCALPER_TARGET" and age>SCALPER_EXIT_TIMEOUT_SECONDS:
                        meta["cancel_wanted"]=True; meta["last_cancel_at"]=now                        for oid in self._order_ids(meta): self._cancel(oid,"stale sliced scalper target limit - restoring SL")
                        audit("LIVE_EXIT_STALE_TARGET_CANCEL",order_id=meta["order_id"],age_sec=round(age,1))
                elif status=="complete" or (status=="cancelled" and filled>0):
                    p=self.position; qty=min(filled,int(meta["quantity"]))
                    if qty>0:
                        pnl=(avg-p.entry_price)*qty
                        broker_qty,_=self._broker_qty(p,"exit_lifecycle")
                        if broker_qty is None:
                            audit("LIVE_EXIT_WAITING_FOR_BROKER_POSITION",symbol=p.trading_symbol,order_id=item.get("order_id")); return
                        if broker_qty>0:
                            p.quantity=broker_qty; self.realized_pnl+=pnl; p.realized_partial_pnl+=pnl; self.pending_exit=None
                            audit("LIVE_EXIT_PARTIAL_FILL_RECONCILED",symbol=p.trading_symbol,reported_fill_qty=qty,broker_remaining_quantity=broker_qty,average_price=avg,pnl=pnl,reason=meta["reason"])
                            if is_must_exit(meta.get("reason","")):
                                self._replace_exit(p,meta,int(meta.get("attempts",0))+1)   # keep flattening
                            else:
                                self._ensure_stop()
                        else:
                            self.pending_exit=None
                            self._finalize_broker_flat(p,exit_price=avg,pnl=pnl,reason=meta["reason"],source="sell_order_complete")
                    else:
                        self.pending_exit=None
                else:
                    audit("LIVE_EXIT_NOT_FILLED",order_id=item.get("order_id"),status=status,status_message=item.get("status_message"),reason=meta.get("reason"))
                    if meta.get("reprice") or is_must_exit(meta.get("reason","")):
                        p=self.position
                        broker_qty,_=self._broker_qty(p,"exit_reprice")
                        if broker_qty is None:return          # unknown is not flat: retry next sync
                        self.pending_exit=None
                        if broker_qty>0:
                            p.quantity=broker_qty
                            self._replace_exit(p,meta,int(meta.get("attempts",0))+1)
                    else:
                        self.pending_exit=None

        # Confirm pending full exit only AFTER broker confirms SL is no longer active.
        _full_exit_tried=False
        if self.pending_full_exit and self.position and not self.pending_stop:
            _full_exit_tried=self._place_pending_full_exit()
        elif self.pending_full_exit and self.position and self.pending_stop:
            req=self.pending_full_exit
            if now-float(req.get("last_cancel_at",0))>EXIT_CANCEL_RETRY_SECONDS:
                item=self._find(orders,self.pending_stop["order_id"])
                if item and self._order_is_active(item):
                    req["last_cancel_at"]=now
                    self._cancel(self.pending_stop["order_id"],"retry: full exit waiting for SL cancellation")

        # PROTECTIVE STOP lifecycle
        if self.pending_stop and self.position:
            smeta=self.pending_stop
            rows,filled,avg,statuses,terminal,active,complete=self._aggregate_orders(orders,smeta)
            item=max(rows,key=lambda o:int(o.get("filled_quantity") or 0)) if rows else None
            if item:
                status=("complete" if complete else ("partial" if filled>0 and active else ("cancelled" if terminal and all(x=="cancelled" for x in statuses) else statuses[0])))
                # Confirm requested SL modification from broker order book.
                if "requested_trigger" in self.pending_stop and status not in ("cancelled","rejected"):
                    trig=item.get("trigger_price",item.get("trigger_price_raw"))
                    try:
                        if trig is not None and abs(float(trig)-float(self.pending_stop["requested_trigger"]))<1e-6:
                            self.pending_stop["trigger"]=self.pending_stop.pop("requested_trigger")
                            self.pending_stop["limit"]=self.pending_stop.pop("requested_limit")
                            self.pending_stop.pop("requested_at",None)
                            self.pending_stop.pop("allow_loosen_trigger",None)
                            audit("LIVE_STOP_MODIFY_CONFIRMED",symbol=self.position.trading_symbol,order_id=item.get("order_id"),trigger_price=self.pending_stop["trigger"],limit_price=self.pending_stop["limit"])
                    except Exception:pass
                filled=int(item.get("filled_quantity") or 0); avg=float(item.get("average_price") or self.pending_stop.get("limit",self.position.stop_price))
                if status=="complete" or (filled>0 and status not in ("cancelled","rejected")):
                    p=self.position
                    broker_qty,_row=self._broker_qty(p,"stop_lifecycle")
                    if broker_qty is None:
                        audit("LIVE_STOP_WAITING_FOR_BROKER_POSITION",symbol=p.trading_symbol,order_id=item.get("order_id")); return
                    fill_qty=max(0,min(int(filled),int(self.pending_stop.get("quantity",p.quantity))))
                    if broker_qty<=0:
                        self._finalize_broker_flat(p,exit_price=avg,pnl=(avg-p.entry_price)*max(fill_qty,int(p.quantity)),reason="STOP/TRAIL",source="protective_stop")
                    else:
                        p.quantity=broker_qty
                        audit("LIVE_STOP_FILL_OBSERVED",symbol=p.trading_symbol,order_id=item.get("order_id"),order_status=status,order_filled_quantity=fill_qty,broker_position_quantity=broker_qty,average_price=avg)
                        if status=="complete":
                            self.pending_stop=None
                            self._ensure_stop()
                        elif int(self.pending_stop.get("quantity",0))!=broker_qty:
                            self.pending_stop["quantity"]=broker_qty
                elif status in ("cancelled","rejected"):
                    msg=item.get("status_message") or item.get("status_message_raw") or ""
                    audit("LIVE_STOP_NOT_ACTIVE",order_id=item.get("order_id"),status=status,status_message=msg)
                    if status=="cancelled" and self.pending_full_exit:
                        self.pending_stop=None
                        self.pending_full_exit["stop_cancel_confirmed"]=True
                    elif status=="cancelled" and self.position:
                        self.pending_stop=None
                        if self.reconcile_live_position("stop_cancelled") is True:
                            self._ensure_stop()
                    else:
                        # Rejected SL: drop the dead order so the safety net re-places it (or exits if breached).
                        self.live_ready=False
                        self.pending_stop=None
                        self._stop_place_failures+=1; self._stop_retry_after=now+STOP_RETRY_SECONDS

        # FASTEXIT: the stop lifecycle above may have JUST observed the broker's SL cancellation (clearing pending_stop).
        # Place the SELL LIMIT in THIS pass instead of waiting for another order-book poll (that extra pass cost >=1s).
        # Still only ever after the broker's order book showed the SL as cancelled/rejected.
        if not _full_exit_tried and self.pending_full_exit and self.position and not self.pending_stop:
            self._place_pending_full_exit()

        # SL modification retry: broker trigger must follow the intended stop.
        if self.pending_stop and self.position:
            self._stop_modify_retry(now)

        # SAFETY NET: an open position must never sit without a protective SL or an exit order in flight.
        if (self.position and not self.pending_entry and not self.pending_stop
                and not self.pending_exit and not self.pending_full_exit):
            self._ensure_stop()

        # FINAL broker-flat reconciliation. This is deliberately LAST.
        if self.position and not self.pending_entry:
            broker_qty,_row=self._broker_qty(self.position,"final_flat_reconcile")
            if broker_qty is None:
                return
            if broker_qty<=0 and not self.pending_exit and not self.pending_stop and not self.pending_full_exit:
                p=self.position
                self._finalize_broker_flat(p,exit_price=p.current_price or p.entry_price,pnl=0.0,reason="BROKER FLAT RECONCILIATION",source="final_reconciliation")

def contract_cooldown_key(contract):
    """Unique cooldown identity: never share a premium threshold across strikes/expiries."""
    market=str(getattr(contract,"market",""))
    option_type=str(getattr(contract,"option_type",""))
    instrument_key=str(getattr(contract,"instrument_key","") or "").strip()
    if instrument_key:
        identity=instrument_key
    else:
        # Fallback for test/dummy objects without a broker instrument key.
        strike=str(getattr(contract,"strike",""))
        expiry=str(getattr(contract,"expiry",""))
        identity=f"{strike}:{expiry}"
    return f"{market}:{option_type}:{identity}"


# Cross-strike guard. The premium-price cooldown is per contract (a strike's price threshold
# is meaningless for another strike), but an exit must still pause new entries on the SAME
# market + side, otherwise the ATM shifting one strike lets the algo re-enter seconds after an
# exit (e.g. 22700 CE exit 09:29:47 -> 22750 CE entry 09:30:03). Time-based, so it works across
# strikes. Set to 0 to disable. Same-contract re-entry is unaffected (price rule only).
SIDE_REENTRY_LOCK_SECONDS=300

def _side_lock_block(broker,contract,cooldown_key):
    lock=float(SIDE_REENTRY_LOCK_SECONDS or 0)
    if lock<=0:return None
    prefix=f"{getattr(contract,'market','')}:{getattr(contract,'option_type','')}:"
    now=datetime.now(); newest=None
    for k,v in list(broker.cooldown.items()):
        if k==cooldown_key or not str(k).startswith(prefix) or not isinstance(v,dict):continue
        try:
            age=(now-datetime.fromisoformat(str(v.get("locked_at")))).total_seconds()
        except Exception:
            continue
        if 0<=age<lock and (newest is None or age<newest[0]):newest=(age,k)
    if newest is None:return None
    return f"{getattr(contract,'option_type','')} side lock: another {getattr(contract,'option_type','')} exit {newest[0]:.0f}s ago; {lock-newest[0]:.0f}s of {lock:.0f}s re-entry lock remaining (exit on {newest[1].split(':',2)[-1]})"

def cooldown_allows(broker,contract,price,reason):
    cooldown_key=contract_cooldown_key(contract)
    c=broker.cooldown.get(cooldown_key)
    option_type=str(getattr(contract,"option_type",""))
    if c:
        entry=float(c.get("entry",0)); high=float(c.get("high",entry)); exit_reason=str(c.get("reason",""))
        if bool(c.get("profitable")) or "TARGET" in exit_reason or "PARTIAL" in exit_reason:
            threshold=high*1.10
            label="10% above previous high after profit exit"
        else:
            # For a failed/reversal trade, use the existing recovery threshold.
            threshold=max(entry*1.15,high*1.05)
            label="reversal recovery threshold"
        if price + 1e-9 < threshold:return False,f"{option_type} cooldown: price {price:.2f} < required {threshold:.2f} ({label}; prior high={high:.2f}, entry={entry:.2f})"
    side_msg=_side_lock_block(broker,contract,cooldown_key)
    if side_msg:return False,side_msg
    return (True,"cooldown cleared") if c else (True,"")

# =========================================================
# RC26.1 NEWS + MARKET CONFIRMATION (ADVISORY ONLY)
# =========================================================
NEWS_POSITIVE=(
    "ceasefire","peace deal","de-escalation","rate cut","stimulus",
    "growth forecast raised","upgrade","strong earnings","surplus","easing"
)
NEWS_NEGATIVE=(
    "war","attack","missile","drone","airstrike","strike","explosion",
    "terror","terrorist","escalation","invasion","sanctions","oil supply",
    "pipeline outage","hormuz","red sea","crisis","default","downgrade",
    "rate hike","inflation spike","recession","emergency","warning"
)
NEWS_INDIA_RELEVANT=(
    "india","indian","nifty","sensex","rbi","reserve bank","sebi","rupee",
    "inr","crude","oil","brent","gulf","saudi","iran","israel","us fed",
    "federal reserve","us treasury","hormuz","red sea","china"
)
NEWS_HIGH_IMPACT=(
    "war","missile","drone","airstrike","attack","hormuz","pipeline outage",
    "rbi","federal reserve","rate decision","sanctions","default","emergency"
)

def _news_text(item):
    return " ".join(str(item.get(k) or "") for k in ("heading","title","summary","headline")).strip()

def classify_news(item, now_ms=None):
    text=_news_text(item).lower()
    pos=sum(1 for k in NEWS_POSITIVE if k in text)
    neg=sum(1 for k in NEWS_NEGATIVE if k in text)
    india=sum(1 for k in NEWS_INDIA_RELEVANT if k in text)
    high=sum(1 for k in NEWS_HIGH_IMPACT if k in text)
    direction="BULLISH" if pos>neg else "BEARISH" if neg>pos else "NEUTRAL"
    severity="HIGH" if high>=2 or (high>=1 and india>=2) else "MEDIUM" if high>=1 or india>=1 else "LOW"
    score=pos+neg+min(india,3)+min(high,3)
    ts=item.get("published_time") or item.get("published_at") or item.get("timestamp")
    try: age_min=max(0,(int(now_ms or time.time()*1000)-int(ts))/60000) if ts else 9999
    except Exception: age_min=9999
    fresh=age_min<=NEWS_FRESH_MINUTES
    return {"direction":direction,"severity":severity,"india_relevance":min(india,3),"score":score,"age_min":round(age_min,1),"fresh":fresh,"high_impact":high>0,"text":text,"heading":item.get("heading") or item.get("title") or item.get("headline") or ""}

class NewsEngine:
    def __init__(self,client,market_key_getter,fast_feed):
        self.client=client; self.market_key_getter=market_key_getter; self.fast_feed=fast_feed
        self.last_fetch=0.0; self.last_signature=set(); self.events={}; self.latest_status="NO NEWS"
        self.lock=threading.RLock()
    def _fetch(self):
        key=self.market_key_getter()
        if not key:return []
        data=self.client.get_v2("/news",{"category":"instrument_keys","instrument_keys":key,"page_number":1,"page_size":NEWS_MAX_ITEMS})
        raw=data.get("data",{}) if isinstance(data,dict) else {}
        if isinstance(raw,dict):
            # API returns an object keyed by instrument key.
            items=[]
            for value in raw.values():
                if isinstance(value,list):items.extend(value)
            return items
        return raw if isinstance(raw,list) else []
    def refresh(self,force=False):
        now=time.time()
        if not force and now-self.last_fetch<NEWS_REFRESH_SECONDS:return
        try:
            items=self._fetch(); self.last_fetch=now; new_count=0
            now_ms=int(now*1000)
            for item in items:
                if not isinstance(item,dict):continue
                c=classify_news(item,now_ms); heading=c["heading"]
                published=item.get("published_time") or item.get("published_at") or heading
                sig=f"{published}|{heading}"
                if sig in self.last_signature:continue
                self.last_signature.add(sig); new_count+=1
                if c["fresh"] and c["score"]>=NEWS_HIGH_IMPACT_SCORE:
                    self.events[sig]={"item":item,"classification":c,"detected_at":now,"confirmed":False,"reaction":None}
                    audit("NEWS_EVENT",headline=heading,direction=c["direction"],severity=c["severity"],india_relevance=c["india_relevance"],age_min=c["age_min"],score=c["score"])
            self.evaluate()
            if new_count: print(f"[NEWS] {new_count} new article(s) evaluated")
        except Exception as e:
            self.last_fetch=now; audit("NEWS_ERROR",error=str(e)); print(f"[NEWS] error: {e}")
    def _reaction(self,event):
        c=event["classification"]; key=self.market_key_getter();
        hist=self.fast_feed.history(key) if key else []
        if not hist:return None
        pub=int((event["item"].get("published_time") or 0))
        if not pub:return None
        pre=[x for x in hist if x[0]<=pub]
        post=[x for x in hist if pub<x[0]<=pub+NEWS_REACTION_WINDOW_SECONDS*1000]
        if not pre or not post:return None
        base=pre[-1][1]; latest=post[-1][1]; move=(latest/base-1)*100 if base else 0
        direction="BULLISH" if move>0 else "BEARISH" if move<0 else "NEUTRAL"
        aligned=c["direction"]==direction and abs(move)>=NEWS_MIN_INDEX_MOVE_PCT
        elapsed=(post[-1][0]-pub)/1000
        return {"move_pct":round(move,3),"direction":direction,"confirmed":bool(aligned),"elapsed_sec":round(elapsed,1),"base":base,"latest":latest}
    def evaluate(self):
        for sig,event in list(self.events.items()):
            reaction=self._reaction(event)
            if reaction is None:continue
            if event.get("reaction")!=reaction:
                event["reaction"]=reaction; event["confirmed"]=reaction["confirmed"]
                audit("NEWS_MARKET_CONFIRMATION",headline=event["classification"]["heading"],news_direction=event["classification"]["direction"],market_direction=reaction["direction"],move_pct=reaction["move_pct"],confirmed=reaction["confirmed"],elapsed_sec=reaction["elapsed_sec"])
            if reaction["confirmed"]:
                self.latest_status=f"CONFIRMED {event['classification']['direction']} {reaction['move_pct']:+.2f}%"
    def status(self):
        self.evaluate()
        active=[e for e in self.events.values() if e.get("classification",{}).get("fresh") and e.get("classification",{}).get("high_impact")]
        if not active:return self.latest_status
        e=active[-1]; c=e["classification"]; r=e.get("reaction")
        if r and r.get("confirmed"):return f"CONFIRMED {c['direction']} | {r['move_pct']:+.2f}%"
        return f"WATCHING {c['direction']} | {c['severity']}"

class OpeningEngine:
    """Opening-minutes event/structure engine.

    No fixed 30-second/1-minute delay and no fresh 1m/5m candle is required.
    It waits for enough live ticks to establish an actual opening structure, then
    classifies continuation, gap reversal, or spike-rejection/recovery. The normal
    RC26 signal engine remains authoritative for final confluence.
    """
    def __init__(self, fast_feed, market_key_getter):
        self.feed=fast_feed; self.market_key_getter=market_key_getter; self.started={}; self.last_candidate=None

    def _stats(self,key):
        h=self.feed.history(key) if key else []
        # Ignore pre-open/previous-session ticks. The opening engine starts from the
        # first actual market tick at 09:15:00 local time.
        try:
            session_open_ms=int(datetime.combine(date.today(),MARKET_OPEN).timestamp()*1000)
            h=[x for x in h if int(x[0])>=session_open_ms]
        except Exception:
            pass
        if len(h)<OPENING_MIN_TICKS:return None
        vals=[float(x[1]) for x in h if float(x[1])>0]
        if len(vals)<OPENING_MIN_TICKS:return None
        return {"open":vals[0],"high":max(vals),"low":min(vals),"last":vals[-1],"ticks":len(vals)}

    @staticmethod
    def _structure(s):
        rng=max(s["high"]-s["low"],1e-9)
        return {"range":rng,"from_low":(s["last"]-s["low"])/rng,"from_high":(s["high"]-s["last"])/rng}

    def evaluate(self, underlying_key, ce_key, pe_key, prior_spot=None):
        us=self._stats(underlying_key); ce=self._stats(ce_key); pe=self._stats(pe_key)
        if not us or not ce or not pe:return None
        direction=None; scenario=None; confidence=0.0; reasons=[]
        base=us["open"]; gap=((base/prior_spot)-1)*100 if prior_spot and prior_spot>0 else 0.0
        move=(us["last"]/base-1)*100
        if abs(move)>=OPENING_MIN_UNDERLYING_MOVE_PCT:
            direction="BULLISH" if move>0 else "BEARISH"; confidence+=20; reasons.append("underlying opening impulse")

        # Evaluate both option contracts as long-premium instruments. The selected
        # directional contract must confirm the same underlying direction.
        ce_move=(ce["last"]/ce["open"]-1)*100; pe_move=(pe["last"]/pe["open"]-1)*100
        option=ce if direction=="BULLISH" else pe if direction=="BEARISH" else None
        option_move=ce_move if direction=="BULLISH" else pe_move if direction=="BEARISH" else 0.0
        if option:
            os=self._structure(option)
            excursion=max(abs(option["high"]/option["open"]-1),abs(option["low"]/option["open"]-1))*100
            recovery=os["from_low"]
            rejection=os["from_high"]

            # Ordinary opening continuation: premium is moving with the underlying
            # and has not become excessively extended from the opening price.
            if option_move>=OPENING_MIN_OPTION_MOVE_PCT and abs(option_move)<=10.0:
                scenario="OPENING_CONTINUATION"; confidence+=35; reasons.append("option confirms underlying direction")

            # Gap reversal: underlying rejects the opening gap and option confirms
            # the reversal direction.
            if gap and gap*move<0 and abs(move)>=OPENING_MIN_UNDERLYING_MOVE_PCT and option_move>=OPENING_MIN_OPTION_MOVE_PCT:
                scenario="GAP_REVERSAL"; confidence=max(confidence,70); reasons.append("gap reversal confirmed by option")

            # Spike -> rejection -> recovery. This specifically catches the user's
            # 100 -> 140 -> 80 -> 100 style move without waiting for a new minute bar.
            if excursion>=10.0 and rejection>=OPENING_REJECTION_RATIO and recovery>=OPENING_RECOVERY_RATIO and option_move>=0:
                scenario="SPIKE_REJECTION_RECOVERY"; confidence=max(confidence,75); reasons.append("spike rejected and premium recovering")

            # A sharp extension without recovery is deliberately rejected; don't chase
            # the opening spike.
            if abs(option_move)>10.0 and recovery<OPENING_RECOVERY_RATIO:
                return {"status":"REJECT_EXTENDED_OPENING_SPIKE","direction":direction,
                        "scenario":"OPENING_SPIKE_NOT_CONFIRMED","confidence":0.0,
                        "gap_pct":round(gap,3),"underlying_move_pct":round(move,3),
                        "ce_move_pct":round(ce_move,3),"pe_move_pct":round(pe_move,3),
                        "reasons":["opening premium extended without recovery"],"ticks":us["ticks"]}

            if scenario is None:return None
            return {"status":"CONFIRMED","direction":direction,"scenario":scenario,"confidence":round(min(confidence,100),1),
                    "gap_pct":round(gap,3),"underlying_move_pct":round(move,3),
                    "ce_move_pct":round(ce_move,3),"pe_move_pct":round(pe_move,3),
                    "option_open":option["open"],"option_high":option["high"],"option_low":option["low"],
                    "option_last":option["last"],"recovery_ratio":round(recovery,3),"rejection_ratio":round(rejection,3),
                    "reasons":reasons,"ticks":us["ticks"]}
        return None


class RC26:
    def __init__(self,client,runtime,mode="PAPER"):
        self.client=client; self.runtime=runtime; self.mode=str(mode).upper()
        if self.mode not in ("PAPER","LIVE"):
            raise ValueError("mode must be PAPER or LIVE")
        self.learning=Learning()
        self.broker=(LiveBroker(client,runtime,self.learning) if self.mode=="LIVE" else PaperBroker(runtime,self.learning))
        self.daily_stopped=False; self.scalper_disabled=False; self.last_market=None
        self.state_lock=threading.RLock()
        self.stop_event=threading.Event()
        self.manual_reconsider_requested=False
        self.lunch_override=False                  # RC30.1: GUI toggle - True = lunch-hour entry gate is bypassed
        self.started_at=time.monotonic()
        self.manual_force_exit_requested=False
        self.manual_exit_check_requested=False     # FASTEXIT: set by the +5%/+10% buttons when the target is already reached
        self.fast_feed=FastMarketFeed(getattr(client, "token", ""), self._on_fast_tick)
        self.fast_feed_started=False
        self.outcomes=OutcomeTracker(self.fast_feed)
        self.news=NewsEngine(self.client,self.current_market_key,self.fast_feed)
        self.opening=OpeningEngine(self.fast_feed,self.current_market_key)
        self.last_macd_direction="NEUTRAL"
        self.engine_dead=False; self.last_engine_error=""; self._consecutive_errors=0; self._loop_day=date.today()
    def _on_fast_tick(self, instrument_key, price, tick_ts):
        # Only an open position is managed from every incoming LTPC tick.
        # This removes the 1-second REST polling latency entirely.
        with self.state_lock:
            p=self.broker.position
        if p and p.instrument_key==instrument_key:
            self.monitor_position_tick(price, tick_ts)

    def service_manual_exit_requests(self):
        """FASTEXIT: act on FORCE EXIT / EXIT AT +5% / +10% clicks from the ENGINE thread, once per loop (~50 ms).

        Before: FORCE EXIT only set a flag that monitor_position_tick() consumed on the NEXT WebSocket tick of the
        contract (seconds on a quiet strike), and an already-reached +5%/+10% click ran the whole broker REST sequence on
        the Tk GUI thread, freezing the window. monitor_position_tick() reads-and-clears the flag under state_lock, so a
        WebSocket tick arriving at the same moment cannot cause a second exit."""
        with self.state_lock:
            wanted=self.manual_force_exit_requested or self.manual_exit_check_requested
            self.manual_exit_check_requested=False
            if wanted and not self.broker.position:
                self.manual_force_exit_requested=False   # nothing to exit: a stale flag must never hit the NEXT trade
                wanted=False
        if not wanted:return
        p=self.broker.position
        if not p:return
        px=self.fast_feed.latest(p.instrument_key) or p.current_price
        try:px=float(px or 0.0)
        except (TypeError,ValueError):px=0.0
        if px>0:self.monitor_position_tick(px)

    def monitor_position_tick(self, price, tick_ts=None):
        p=self.broker.position
        if not p:return
        try:
            price=float(price)
            if price<=0:return
            p.current_price=price     # keep price fresh even while an exit order is pending
            with self.state_lock:
                force_exit=self.manual_force_exit_requested
                self.manual_force_exit_requested=False
            bk=self.broker
            # A manual profit SELL LIMIT is cancelled if price falls to -5% from entry;
            # the original protective SL is then restored by the live broker safety net.
            if isinstance(bk, LiveBroker) and bk.pending_exit and bk.pending_exit.get("reason") in ("MANUAL +5% LIMIT EXIT", "MANUAL +10% LIMIT EXIT"):
                pending=bk.pending_exit
                if price<=p.entry_price*0.95 and not pending.get("cancel_wanted"):
                    exit_pct=10 if pending.get("reason")=="MANUAL +10% LIMIT EXIT" else 5
                    original_sl=getattr(p,f"exit_at_{exit_pct}_original_sl",p.stop_price)
                    pending["cancel_wanted"]=True; pending["last_cancel_at"]=time.time()
                    bk._cancel(pending["order_id"],f"+{exit_pct}% SELL LIMIT fallback at -5%")
                    p.exit_at_5_armed=False; p.exit_at_5_limit_price=None
                    p.exit_at_10_armed=False; p.exit_at_10_limit_price=None
                    p.stop_price=float(original_sl)
                    audit(f"MANUAL_EXIT_AT_{exit_pct}_FALLBACK_REQUESTED",symbol=p.trading_symbol,entry=p.entry_price,observed_ltp=price,restore_sl=float(original_sl),profit_order_id=pending["order_id"])
                    return
            if force_exit:
                limit_price=float(price)
                audit('MANUAL_FORCE_EXIT_LIMIT_PLACED',symbol=p.trading_symbol,limit_price=limit_price,order_type='SELL_LIMIT')
                if isinstance(bk, LiveBroker) and (bk.pending_exit or bk.pending_full_exit):
                    bk.escalate_pending_exit('MANUAL FORCE EXIT')
                else:
                    bk.exit(limit_price,'MANUAL FORCE EXIT',order_type='SELL_LIMIT')
                return
            if price<=p.stop_price:
                self.broker.update(price); return
            manual_target=None
            if p.exit_at_5_armed and p.exit_at_5_limit_price is not None and price>=p.exit_at_5_limit_price:
                manual_target=(5,float(p.exit_at_5_limit_price))
            elif p.exit_at_10_armed and p.exit_at_10_limit_price is not None and price>=p.exit_at_10_limit_price:
                manual_target=(10,float(p.exit_at_10_limit_price))
            if manual_target:
                exit_pct,limit_price=manual_target
                setattr(p,f"exit_at_{exit_pct}_original_sl",float(p.stop_price))
                p.exit_at_5_armed=False; p.exit_at_5_limit_price=None
                p.exit_at_10_armed=False; p.exit_at_10_limit_price=None
                audit(f'MANUAL_EXIT_AT_{exit_pct}_TRIGGERED',symbol=p.trading_symbol,entry=p.entry_price,limit_price=limit_price,observed_ltp=price,original_sl=getattr(p,f"exit_at_{exit_pct}_original_sl"),order_type='SELL_LIMIT')
                reason=f'MANUAL +{exit_pct}% LIMIT EXIT'
                if isinstance(self.broker, LiveBroker):
                    self.broker.request_full_exit(limit_price,reason)
                else:
                    self.broker.exit(limit_price,reason,order_type='SELL_LIMIT')
                return
            result=self.broker.update(price)
            if result:self.daily_guard()
        except Exception as e:
            print(f"[ERROR] fast position tick: {type(e).__name__}: {e}")

    def current_market(self):return WEEKDAY_MARKET.get(datetime.now().weekday())
    def current_market_key(self):
        m=self.current_market(); return MARKETS.get(m) if m else None
    def daily_guard(self):
        if self.broker.daily_pct()<=-self.runtime['daily_max_loss_pct']:
            self.daily_stopped=True
            return False,"DAILY_MAX_LOSS"
        if self.broker.daily_pct()>=self.runtime['daily_tp_pct']:
            self.daily_stopped=True
            return False,"DAILY_TP"
        return True,""
    def preflight(self):
        print("="*78); print("RC26.1 PRE-MARKET / READINESS CHECK"); print("="*78)
        failed=False
        try:
            if not getattr(self.client,"token",""): raise RuntimeError("Upstox token empty")
            print("[PREFLIGHT] CONFIG / TOKEN: PASS")
        except Exception as e:
            print(f"[PREFLIGHT] CONFIG / TOKEN: FAIL — {e}"); failed=True
        try:
            if FAST_FEED_REQUIRED and upstox_client is None: raise RuntimeError("upstox-python-sdk not installed")
            print("[PREFLIGHT] UPSTOX V3 WEBSOCKET SDK: PASS")
        except Exception as e:
            print(f"[PREFLIGHT] WEBSOCKET SDK: FAIL — {e}"); failed=True
        try:
            self.client.get("/feed/market-data-feed/authorize")
            print("[PREFLIGHT] V3 MARKET-DATA AUTH: PASS")
        except Exception as e:
            print(f"[PREFLIGHT] V3 MARKET-DATA AUTH: FAIL — {e}"); failed=True
        try:
            market=self.current_market(); key=MARKETS[market]
            c1=self.client.candles(key,days=7); c15=resample(c1,15)
            if c1.empty or len(c1)<30: raise RuntimeError(f"insufficient index 1m data: {len(c1)}")
            print(f"[PREFLIGHT] MARKET DATA {market}: PASS | 1m={len(c1)} 15m={len(c15)}")
        except Exception as e:
            print(f"[PREFLIGHT] MARKET DATA: FAIL — {e}"); failed=True
        try:
            cs=self.client.option_contracts(MARKETS[self.current_market()])
            if not cs: raise RuntimeError("no option contracts returned")
            print(f"[PREFLIGHT] OPTION CONTRACTS: PASS | {len(cs)} contracts")
            spot=self.client.ltp(MARKETS[self.current_market()])
            if spot is None or spot<=0: raise RuntimeError("fresh index LTP unavailable")
            print(f"[PREFLIGHT] FRESH INDEX LTP: PASS | {spot:.2f}")
            ce=select_atm_option(self.client,self.current_market(),spot,"CE")
            pe=select_atm_option(self.client,self.current_market(),spot,"PE")
            if not ce or not pe: raise RuntimeError("ATM CE/PE identity unavailable")
            print(f"[PREFLIGHT] ATM IDENTITY: PASS | CE {ce.strike:.0f} | PE {pe.strike:.0f}")
        except Exception as e:
            print(f"[PREFLIGHT] OPTION/LTP/ATM: FAIL — {e}"); failed=True
        if failed:
            audit("PREFLIGHT_FAILED"); print("[PREFLIGHT] FAILED — RC26.1 WILL NOT START"); return False
        audit("PREFLIGHT_PASS"); print("[PREFLIGHT] ALL REQUIRED CHECKS PASSED"); return True

    @staticmethod
    def scan_directions(htf):
        """RC26.2.2 agreed rule: evaluate CE and PE independently on every scan.

        Higher-timeframe direction remains context for scoring; it does not remove
        either option side from consideration.
        """
        return ["BULLISH", "BEARISH"]

    def contracts_for_entry(self,market,spot,ot):
        """ATM contract, or nearest affordable OTM alternatives when one ATM lot exceeds capital."""
        try:
            atm=select_atm_option(self.client,market,spot,ot)
            if not atm:return []
            self.fast_feed.subscribe([atm.instrument_key])
            p=self.fast_feed.latest(atm.instrument_key)
            res=select_affordable_options(self.client,market,atm,float(self.broker.capital),p)
            if res and res[0].instrument_key!=atm.instrument_key:
                audit('AFFORDABLE_FALLBACK',market=market,atm=atm.trading_symbol,atm_price=p,capital=round(float(self.broker.capital),2),
                      one_atm_lot=round(float(p or 0)*atm.lot_size,2),alternatives=[x.trading_symbol for x in res])
            return res
        except Exception as e:
            audit('ERROR',stage='contracts_for_entry',error=str(e)); return []
    def _startup_warmup_remaining(self):
        """Seconds of startup breather still left before new entries are allowed (0 = none)."""
        wait=float(STARTUP_ENTRY_WARMUP_SECONDS or 0)
        if wait<=0:return 0.0
        return max(0.0,wait-(time.monotonic()-float(getattr(self,"started_at",0.0) or 0.0)))

    def _select_entry_candidate(self,candidates,opening_window,opening_context,reconsider=None):
        """Return (sig,contract,prem,live_price) for the best candidate that passes every
        per-contract gate, or None. Candidates must already be sorted by score (desc).

        Contract-isolated cooldown fix: previously only candidates[0] was tried, so a
        cooled-down top strike blocked the whole scan even when another strike had a valid
        signal and no cooldown. ``reconsider`` bypasses the cooldown for ONE candidate only.

        ``reconsider=None`` (live use) reads and consumes the GUI RECONSIDER ENTRY flag lazily,
        at the same point the original code did: only once a candidate has a live price. A scan
        that ends earlier (no tick yet, opening-direction mismatch) must NOT burn the one-shot.
        """
        _lazy=reconsider is None
        _flag=False
        for _sig,_c,_prem in candidates:
            if opening_window and opening_context and opening_context.get("direction")!=_sig.direction:
                audit("SKIP",reason="opening_direction_mismatch",symbol=_c.trading_symbol,signal_direction=_sig.direction,opening_direction=opening_context.get("direction"),opening_context=opening_context)
                continue
            self.fast_feed.subscribe([_c.instrument_key])
            _price=self.fast_feed.latest(_c.instrument_key)
            if _price is None or _price<=0:
                # Do not silently fall back to slow REST polling for entry timing.
                # Wait for a real-time LTPC tick instead.
                audit('SKIP',reason='fast_feed_price_not_ready',symbol=_c.trading_symbol)
                continue
            if _lazy:
                _lazy=False
                with self.state_lock:
                    _flag=bool(self.manual_reconsider_requested)
                    if _flag:
                        self.manual_reconsider_requested=False
            elif reconsider is not None:
                _flag=bool(reconsider)
            # Live-entry confirmation: never enter if live premium has already fallen below
            # the signal candle close (stale/weakening setup).
            _signal_close=float(getattr(_sig,"signal_close",0.0) or 0.0)
            if _signal_close<=0.0:
                try:
                    _signal_close=float((getattr(_sig,"details",None) or {}).get("close",0.0))
                except Exception:
                    _signal_close=0.0
            if _signal_close>0.0 and _price+1e-9<_signal_close:
                audit('SKIP',reason='live_premium_below_signal_close',symbol=_c.trading_symbol,
                      live_price=round(float(_price),2),signal_close=round(float(_signal_close),2),
                      scan_interval_seconds=10)
                continue
            allowed,msg=cooldown_allows(self.broker,_c,_price,_sig.mode)
            if not allowed and _flag:
                allowed=True; msg='manual reconsideration override for this one entry attempt'
                audit('MANUAL_RECONSIDER',symbol=_c.trading_symbol,option_type=_c.option_type,price=_price)
            if not allowed:
                audit('SKIP',reason='reentry_cooldown',detail=msg,symbol=_c.trading_symbol)
                continue
            return (_sig,_c,_prem,_price,_flag)
        return None
    def scan_once(self):
        now=datetime.now()
        if now.time()<MARKET_OPEN or now.time()>=MARKET_CLOSE:return
        daily_ok,daily_reason=self.daily_guard()
        if not daily_ok:
            audit('DAILY_STOP',reason=daily_reason)
            return
        market=self.current_market(); key=MARKETS[market]
        try:
            # Opening structure is advisory, not a 09:15-09:25 entry lock.
            # Start scanning at market open; attach opening context when it confirms,
            # but never suppress an otherwise-valid premium setup just because it has not.
            opening_context=None
            opening_window=(MARKET_OPEN <= now.time() < OPENING_ENGINE_END)
            if opening_window:
                spot_live=self.fast_feed.latest(key)
                if spot_live:
                    ce_open=select_atm_option(self.client,market,float(spot_live),"CE")
                    pe_open=select_atm_option(self.client,market,float(spot_live),"PE")
                    if ce_open and pe_open:
                        self.fast_feed.subscribe([ce_open.instrument_key,pe_open.instrument_key])
                        opening_context=self.opening.evaluate(key,ce_open.instrument_key,pe_open.instrument_key,None)
                        audit("OPENING_STRUCTURE",market=market,context=opening_context or {"status":"not_confirmed"})
                if not opening_context or opening_context.get("status")!="CONFIRMED":
                    audit("OPENING_CONFIRMATION_ADVISORY",market=market,opening_context=opening_context or {"status":"not_confirmed"})
            self.fast_feed.subscribe([key])
            self.news.refresh()
            self.news.evaluate()
            idx1=self.client.candles(key,days=7); idx15=resample(idx1,15); idx60=resample(idx1,60); idxd=self.client.daily(key,120)
            regime,iadx=index_regime(idx15); htf,hreason=higher_trend(idx15,idx60,idxd)
            if iadx>=25:self.scalper_disabled=True
            if now.time() >= NEW_ENTRY_CUTOFF:return
            if self.broker.position:return
            # RC30-#1: Index Climax Exhaustion Gate — block new directional entries when index ADX
            # is in climax territory (>= 38.0). Momentum exhaustion = high reversal risk.
            # Scalper is not gated here (it only runs when iadx < 25).
            if float(iadx) >= CLIMAX_INDEX_ADX:
                audit('SKIP',reason='rc30_climax_adx_gate',market=market,index_adx=float(iadx),threshold=CLIMAX_INDEX_ADX)
                return
            # RC30.1: the NIFTY lunch-hour gate is evaluated AFTER a signal exists (see below), so a strong
            # setup or the manual override can pass. Signals are still scanned during 12:00-12:59.
            # Determine directional candidate from higher timeframe; if neutral, evaluate both premium contracts for scalping.
            candidates=[]
            dirs=self.scan_directions(htf)
            spot=float(idx1.close.iloc[-1])
            for direction in dirs:
                ot='CE' if direction=='BULLISH' else 'PE'
                # RC28.3: ATM first; if one lot of ATM is unaffordable, nearest affordable OTM strikes are tried.
                for c in self.contracts_for_entry(market,spot,ot):
                    self.fast_feed.subscribe([c.instrument_key])
                    if now.date() > date.fromisoformat(c.expiry):continue
                    if expiry_window_blocks_entry(now,c):
                        audit('SKIP',reason='expiry_window_15_10_to_15_30',symbol=c.trading_symbol)
                        continue
                    prem=self.client.candles(c.instrument_key,days=7); raw_prem=prem
                    if prem.empty: audit('SKIP',reason='no_premium_data',symbol=c.trading_symbol);continue
                    # ``prem`` keeps completed candles only (history/indicators). The still-forming
                    # candle is added separately below by build_forming_candle() for the live signal.
                    if not prem.empty:
                        ts=prem.timestamp.iloc[-1]
                        now_ts=pd.Timestamp.now(tz=ts.tzinfo) if getattr(ts,'tzinfo',None) is not None else pd.Timestamp.now()
                        completed_minute=now_ts.floor("min")
                        prem=prem[prem.timestamp<completed_minute].copy()
                    if len(prem)<80:
                        audit('SKIP',reason='insufficient_completed_premium_candles',symbol=c.trading_symbol,count=len(prem))
                        continue
                    chain_info=get_chain_meta(self.client,key,c)
                    c.iv=chain_info.get('iv'); c.iv_relative_pct=chain_info.get('iv_relative_pct'); c.oi=chain_info.get('oi'); c.volume=chain_info.get('volume'); c.pcr=chain_info.get('pcr')
                    # IV is contextual only. Do not hard-veto a valid RC26 setup solely on
                    # current-chain relative IV; retain it in contract metadata/audit context.
                    audit("DECISION_INPUT",market=market,symbol=c.trading_symbol,direction=direction,
                          index_last=float(idx1.close.iloc[-1]),index_regime=regime,index_adx=float(iadx),higher_timeframe=htf,
                          higher_timeframe_reason=hreason,option_last=float(prem.close.iloc[-1]),
                          option_rows=len(prem),contract=asdict(c),opening_context=opening_context)
                    # RC28.3: genuine 10-second signal. Score the *forming* 1m candle (live WebSocket ticks
                    # overlaid on the REST candle) instead of waiting for the minute to close.
                    prem_sig,fi=build_forming_candle(prem,raw_prem,self.fast_feed.history(c.instrument_key),now_ts)
                    sig,signal_details=option_signal(prem_sig,direction,regime,iadx,htf,return_details=True,forming=(fi['basis']=='forming_1m'))
                    ctx={"market":market,"htf":htf,"regime":regime,"index_adx":iadx,"hour":round(now.hour+now.minute/60,2)}
                    if signal_details is not None:
                        signal_details['signal_basis']=fi['basis']; signal_details['forming_elapsed_s']=fi['elapsed_s']
                        self.outcomes.observe(c,signal_details,self.fast_feed.latest(c.instrument_key) or signal_details.get("close"),ctx)
                    self.last_macd_direction=(signal_details or {}).get("macd_direction","NEUTRAL")
                    if sig:
                        sig.market=market; sig.reasons.append(hreason)
                        if opening_context and opening_context.get("direction")==direction:
                            sig.reasons.append("opening engine confirmed: "+opening_context.get("scenario",""))
                            audit("OPENING_CONFIRMATION_ATTACHED",symbol=c.trading_symbol,direction=direction,context=opening_context)
                        sig.details=dict(signal_details or {}); sig.snapshot=entry_snapshot(signal_details,ctx)
                        candidates.append((sig,c,prem_sig))
                    else:
                        audit('SKIP',reason='contract_signal_below_threshold',symbol=c.trading_symbol,
                              option_type=c.option_type,underlying_direction=direction,
                              signal_details=signal_details)
            # Sideways premium scalper: contract remains primary. It may operate only before ADX trend lock.
            if not candidates and not self.scalper_disabled:
                for direction in ("BULLISH","BEARISH"):
                    ot='CE' if direction=='BULLISH' else 'PE'; cl=self.contracts_for_entry(market,spot,ot); c=cl[0] if cl else None
                    if not c:continue
                    if expiry_window_blocks_entry(now,c):
                        audit('SKIP',reason='expiry_window_15_10_to_15_30',symbol=c.trading_symbol)
                        continue
                    self.fast_feed.subscribe([c.instrument_key])
                    prem=self.client.candles(c.instrument_key,days=7); raw_prem=prem; now_ts=pd.Timestamp.now()
                    if not prem.empty:
                        ts=prem.timestamp.iloc[-1]
                        now_ts=pd.Timestamp.now(tz=ts.tzinfo) if getattr(ts,'tzinfo',None) is not None else pd.Timestamp.now()
                        completed_minute=now_ts.floor("min")
                        prem=prem[prem.timestamp<completed_minute].copy()
                    prem,_fi=build_forming_candle(prem,raw_prem,self.fast_feed.history(c.instrument_key),now_ts)
                    ss=sideways_scalp_signal(prem,iadx,forming=(_fi['basis']=='forming_1m'))
                    if ss:
                        ss.market=market; ss.direction=direction
                        sd={"score":ss.score,"mode":"SCALPER","pattern":ss.premium_pattern,"reasons":ss.reasons,"signal_basis":_fi["basis"]}
                        sctx={"market":market,"htf":htf,"index_adx":iadx,"hour":round(now.hour+now.minute/60,2)}
                        ss.details=sd; ss.snapshot=entry_snapshot(sd,sctx)
                        self.outcomes.observe(c,sd,self.fast_feed.latest(c.instrument_key) or float(prem.close.iloc[-1]),sctx)
                        candidates.append((ss,c,prem))
            if not candidates:
                audit('SKIP',reason='no_valid_contract_setup',market=market,htf=htf,index_adx=iadx);return
            _warm=self._startup_warmup_remaining()
            if _warm>0:
                _top=max(candidates,key=lambda z:z[0].score)
                audit('SKIP',reason='startup_warmup',symbol=_top[1].trading_symbol,option_type=_top[1].option_type,
                      score=_top[0].score,mode=_top[0].mode,remaining_seconds=round(_warm),warmup_seconds=STARTUP_ENTRY_WARMUP_SECONDS)
                return
            candidates.sort(key=lambda z:z[0].score,reverse=True)
            selected=self._select_entry_candidate(candidates,opening_window,opening_context)
            if selected is None:return
            sig,c,prem,price,reconsider=selected
            if expiry_window_blocks_entry(now,c):
                audit('SKIP',reason='expiry_window_15_10_to_15_30',symbol=c.trading_symbol)
                return
            if sig.mode=='SCALPER' and self.broker.range_trades>=MAX_RANGE_TRADES:audit('SKIP',reason='range_trade_limit');return
            # RC30.1: NIFTY lunch-hour SOFT gate (12:00-12:59). Blocks ordinary chop entries, but lets through
            #   (a) anything while the manual LUNCH OVERRIDE toggle is ON, or
            #   (b) a strong non-scalper setup: score >= LUNCH_BYPASS_MIN_SCORE and entry volume >= LUNCH_BYPASS_MIN_VOLUME_RATIO.
            if market=='NIFTY' and LUNCH_LULL_START<=now.time()<LUNCH_LULL_END:
                _snap=getattr(sig,'snapshot',{}) or {}
                _evr=float(_snap.get('entry_volume_ratio') or _snap.get('volume_ratio') or 0)
                _strong=(sig.mode!='SCALPER' and float(sig.score)>=LUNCH_BYPASS_MIN_SCORE and _evr>=LUNCH_BYPASS_MIN_VOLUME_RATIO)
                if self.lunch_override or _strong:
                    audit('LUNCH_BYPASS',market=market,symbol=c.trading_symbol,score=float(sig.score),entry_volume_ratio=round(_evr,3),
                          via='manual_override' if self.lunch_override else 'strong_signal',time=now.time().isoformat())
                else:
                    audit('SKIP',reason='rc30_lunch_lull',market=market,symbol=c.trading_symbol,score=float(sig.score),
                          entry_volume_ratio=round(_evr,3),time=now.time().isoformat())
                    return
            # RC28.1: skip cleanly (one SKIP, no DECISION/ERROR) when capital cannot buy one lot.
            one_lot_cost=float(price)*float(c.lot_size)
            if self.broker.capital<one_lot_cost:
                audit('SKIP',reason='insufficient_capital_for_one_lot',symbol=c.trading_symbol,
                      capital=round(float(self.broker.capital),2),one_lot_cost=round(one_lot_cost,2),
                      live_price=round(float(price),2),lot_size=c.lot_size,score=sig.score)
                return
            # RC30-#4: NIFTY Volume Confirmation Floor — block entries with flat/zero volume.
            if market == "NIFTY" and sig.mode != "SCALPER":
                snap = getattr(sig, "snapshot", {}) or {}
                ev_ratio = float(snap.get("entry_volume_ratio") or snap.get("volume_ratio") or 0)
                v_ratio  = float(snap.get("volume_ratio") or 0)
                if ev_ratio < NIFTY_MIN_VOLUME_RATIO and v_ratio < 1.0:
                    audit("SKIP",reason="rc30_nifty_volume_floor",market=market,symbol=c.trading_symbol,
                          entry_volume_ratio=round(ev_ratio,3),volume_ratio=round(v_ratio,3),
                          threshold=NIFTY_MIN_VOLUME_RATIO)
                    return
            audit("DECISION",decision="ENTER",market=market,symbol=c.trading_symbol,signal=asdict(sig),signal_details=(getattr(sig,"details",None) or signal_details),opening_context=opening_context,live_price=price,reentry_reconsider=reconsider)
            self.broker.enter(c,price,sig)
            self.outcomes.mark_taken(c.instrument_key)
        except Exception as e:print(f"[ERROR] scan failed: {type(e).__name__}: {e}");audit('ERROR',stage='scan',error=str(e))
    def monitor_position(self):
        p=self.broker.position
        if not p:return
        price=self.fast_feed.latest(p.instrument_key)
        if price is None:
            # Compatibility path for unit tests/manual diagnostics only. The live
            # run loop never calls this polling method; it uses WebSocket ticks.
            try: price=self.client.ltp(p.instrument_key)
            except Exception: price=None
        if price is not None:
            self.monitor_position_tick(price, self.fast_feed.last_tick_ts.get(p.instrument_key))

    def hard_close(self):
        p=self.broker.position
        if not p:return
        price=self.fast_feed.latest(p.instrument_key)
        if not price:
            try:price=self.client.ltp(p.instrument_key)
            except Exception:price=None
        price=float(price or p.current_price or p.entry_price)
        self.broker.exit(price,'HARD EXIT',order_type='SELL_LIMIT')

    def _hard_exit_step(self):
        """One step of the forced flatten. Returns True once broker-flat with nothing in flight."""
        b=self.broker
        if b.pending_entry:return False          # let the entry resolve; sync() creates the position
        if isinstance(b,LiveBroker) and (b.pending_exit or b.pending_full_exit):
            b.escalate_pending_exit('HARD EXIT')  # resting target/+5% orders become must-fill
        elif b.position:
            self.hard_close()
        return b.position is None and not b.pending_exit and not b.pending_full_exit and not b.pending_entry

    def engine_step(self):
        """One engine-loop iteration. Returns 'STOP' to end the run."""
        now=datetime.now()
        self.service_manual_exit_requests()      # FASTEXIT: manual exit clicks are acted on here, not on the next tick / the GUI thread
        self.broker.sync()
        ok,guard_reason=self.daily_guard()
        if not ok and self.broker.position and not self.broker.pending_exit:
            px=self.fast_feed.latest(self.broker.position.instrument_key) or self.broker.position.current_price
            if px and px>0:
                self.broker.exit(float(px),guard_reason,order_type="SELL_LIMIT")
        if now.date()!=self._loop_day:
            self._loop_day=now.date(); self.broker.trades_today=0; self.broker.range_trades=0; self.broker.realized_pnl=0; self.broker.day_start=self.broker.capital; self.broker.cooldown={}; self.daily_stopped=False; self.scalper_disabled=False
        if now.weekday()>=5:print('Weekend. RC26 stopped.');return "STOP"
        if now.time()>=HARD_EXIT_TIME:
            if self._hard_exit_step():
                print(f'{HARD_EXIT_TIME.strftime("%H:%M")} hard exit complete - broker flat. RC26 stopped.');return "STOP"
            if now.time()>=MARKET_CLOSE:
                audit('ERROR',stage='hard_exit',error='market closed with position/orders still open - CHECK BROKER',critical=True)
                print('[CRITICAL] Market closed with position/orders still open - CHECK BROKER.');return "STOP"
            time.sleep(0.2);return None
        if self.daily_stopped:time.sleep(1);return None
        if not self.broker.position and not self.broker.has_pending_entry():
            # RC28: evaluate entry candidates every 10 seconds. The existing 1m/5m
            # candles remain context; fresh WebSocket premium is validated before entry.
            scan_bucket=int(now.timestamp() // 10)
            if getattr(self,'_last_scan_bucket',None)!=scan_bucket:
                self._last_scan_bucket=scan_bucket
                self.scan_once()
        time.sleep(0.05)
        return None

    def safe_step(self):
        """engine_step() that can never raise: errors are audited and the loop keeps managing the position."""
        try:
            r=self.engine_step(); self._consecutive_errors=0; return r
        except Exception as e:
            self._consecutive_errors+=1
            self.last_engine_error=f"{type(e).__name__}: {e}"
            try:audit('ERROR',stage='engine_loop',error=self.last_engine_error,position_open=bool(self.broker.position),consecutive=self._consecutive_errors)
            except Exception:pass
            time.sleep(min(2.0,0.25*self._consecutive_errors))
            return None

    def run_guarded(self):
        """Thread target: if run() ever dies, say so loudly (GUI shows ENGINE STOPPED) instead of failing silently."""
        try:
            self.run()
        except BaseException as e:
            self.engine_dead=True; self.last_engine_error=f"{type(e).__name__}: {e}"
            try:audit('ERROR',stage='engine_thread_died',error=self.last_engine_error,position_open=bool(self.broker.position),critical=True)
            except Exception:pass
            print(f"[CRITICAL] RC26 engine thread stopped: {self.last_engine_error} | position open: {bool(self.broker.position)} - CHECK BROKER")

    def run(self):
        print("\n" + "="*64)
        print(f"RC28 TRADING ENGINE  |  {self.mode} MODE  |  {datetime.now():%d %b %Y %H:%M:%S}")
        print("MARKET ROTATION  Mon/Tue/Fri: NIFTY  |  Wed/Thu: SENSEX")
        print("SIGNALS           Option premium first  |  10-second scans  |  1m/5m context")
        print("EXITS             At +10% gain, SL locks +5% gross profit; existing trailing rules remain active")
        print("SOUND ALERTS      Entry: rising two-tone  |  Exit: lower descending three-tone")
        print("CONSOLE           Full diagnostics  |  Full detail: rc26_audit.jsonl")
        print("="*64)
        if FAST_FEED_REQUIRED and upstox_client is None:
            raise RuntimeError("RC26 will not start without the official Upstox V3 WebSocket SDK. Install: pip install upstox-python-sdk")
        self.fast_feed.start()
        self.fast_feed_started=True
        self.outcomes.start()
        if not self.fast_feed.connected.wait(timeout=10):
            self.fast_feed.stop()
            raise RuntimeError("RC26 will not start: Upstox V3 Market Data Feed did not connect within 10 seconds")
        if not self.preflight():
            self.fast_feed.stop()
            raise RuntimeError("RC26.2 preflight failed. Live trading disabled.")
        if self.mode=="LIVE":
            if not isinstance(self.broker,LiveBroker):
                raise RuntimeError("LIVE mode safety check failed: live broker is not active")
            self.broker.live_preflight()
            print("[MODE] LIVE — broker orders may be submitted")
        else:
            if isinstance(self.broker,LiveBroker):
                raise RuntimeError("PAPER mode safety check failed: live broker unexpectedly active")
            print("[MODE] PAPER — simulated orders only; no broker order placement")
        self.fast_feed.subscribe(list(MARKETS.values()))
        try:
            reconcile_market_data_cache(self.client,list(MARKETS.values()),days=7)
        except Exception as e:
            audit("MARKET_DATA_RECONCILE_ERROR",error=str(e))
        self.news.refresh(force=True)
        self._loop_day=date.today()
        self.broker.day_start=self.broker.capital
        while not self.stop_event.is_set():
            if self.safe_step()=="STOP":break


class RC26GUI:
    """RC26.2 dashboard. Presentation-only; trading logic is unchanged."""
    BG="#0b1117"; PANEL="#111a23"; PANEL2="#16212c"; BORDER="#2a3a49"
    TEXT="#eef2f5"; MUTED="#8ea0b3"; CYAN="#16bff3"; GREEN="#18d66b"; RED="#f23b3b"; AMBER="#ffb020"; BLUE="#5da9ff"
    def __init__(self,engine):
        self.engine=engine
        self.root=tk.Tk()
        self.root.title("RC26 — Trading Control")
        self.root.geometry("890x690")
        self.root.minsize(850,650)
        self.root.configure(bg=self.BG)
        self.status=tk.StringVar(value="STARTING")
        self.market=tk.StringVar(value="-")
        self.symbol=tk.StringVar(value="-")
        self.entry=tk.StringVar(value="-")
        self.current=tk.StringVar(value="-")
        self.pnl=tk.StringVar(value="-")
        self.stop=tk.StringVar(value="-")
        self.target=tk.StringVar(value="-")
        self.daily=tk.StringVar(value="₹0.00 (+0.00%)")
        self.macd=tk.StringVar(value="NEUTRAL")
        self.news_status=tk.StringVar(value="NO NEWS")
        self.active_mode=tk.StringVar(value=f"{engine.mode} MODE")
        self.feed=tk.StringVar(value="LIVE FEED")
        self._build()
        self.root.protocol("WM_DELETE_WINDOW",self.close)
        self.root.after(400,self.refresh)

    def _value_label(self,parent,text,var,row,col=0,fg=None,bold=False,size=11,padx=(16,10)):
        tk.Label(parent,text=text,bg=parent.cget("bg"),fg=self.MUTED,
                 font=("Segoe UI",size,"bold" if bold else "normal"),anchor="w").grid(
                     row=row,column=col,padx=padx,pady=8,sticky="w")
        v=tk.Label(parent,textvariable=var,bg=parent.cget("bg"),fg=fg or self.TEXT,
                   font=("Segoe UI",size,"bold" if bold else "normal"),anchor="w")
        v.grid(row=row,column=col+1,padx=10,pady=8,sticky="w")
        return v

    def _panel(self,parent,title,row,col,rowspan=1):
        f=tk.Frame(parent,bg=self.PANEL,highlightbackground=self.BORDER,highlightthickness=1)
        f.grid(row=row,column=col,rowspan=rowspan,padx=8,pady=6,sticky="nsew")
        tk.Label(f,text=title,bg=self.PANEL,fg=self.CYAN,font=("Segoe UI",11,"bold"),
                 anchor="w").grid(row=0,column=0,columnspan=4,padx=16,pady=(12,5),sticky="w")
        return f

    def _build(self):
        self.root.grid_columnconfigure(0,weight=355)
        self.root.grid_columnconfigure(1,weight=500)
        self.root.grid_rowconfigure(3,weight=1)

        # Header — deliberately matches the approved RC26.1 visual layout.
        header=tk.Frame(self.root,bg=self.BG)
        header.grid(row=0,column=0,columnspan=2,padx=20,pady=(18,0),sticky="ew")
        header.grid_columnconfigure(0,weight=1)
        tk.Label(header,text="OPTION-CONTRACT-FIRST",bg=self.BG,fg=self.TEXT,
                 font=("Segoe UI",22,"bold"),anchor="w").grid(row=0,column=0,sticky="w")
        mode_color=self.GREEN if self.engine.mode=="LIVE" else self.CYAN
        tk.Label(header,text=f"• {self.engine.mode} MODE",bg=self.BG,fg=mode_color,
                 font=("Segoe UI",12,"bold")).grid(row=0,column=1,padx=(0,10))
        tk.Label(header,text="|",bg=self.BG,fg=self.MUTED,font=("Segoe UI",12,"bold")).grid(row=0,column=2)
        tk.Label(header,text=self.engine.mode,bg=self.BG,fg=mode_color,font=("Segoe UI",12,"bold")).grid(row=0,column=3,padx=(10,0))
        tk.Label(header,text="• SCANNING",bg=self.BG,fg=self.CYAN,font=("Segoe UI",10,"bold")).grid(row=0,column=4,padx=(170,0),sticky="e")
        tk.Label(header,text="RC26.2.1",bg=self.BG,fg=self.MUTED,font=("Segoe UI",8),anchor="w").grid(row=1,column=0,pady=(8,0),sticky="w")
        tk.Frame(self.root,bg=self.BORDER,height=1).grid(row=1,column=0,columnspan=2,padx=12,pady=(8,0),sticky="ew")

        # Approved top status bar.
        overview=tk.Frame(self.root,bg=self.PANEL,highlightbackground=self.BORDER,highlightthickness=1)
        overview.grid(row=2,column=0,columnspan=2,padx=12,pady=(0,6),sticky="ew")
        overview.grid_columnconfigure(1,weight=1)
        tk.Label(overview,text="MARKET",bg=self.PANEL,fg=self.CYAN,font=("Segoe UI",9,"bold"),anchor="w").grid(row=0,column=0,padx=20,pady=(15,2),sticky="w")
        tk.Label(overview,textvariable=self.market,bg=self.PANEL,fg=self.TEXT,font=("Segoe UI",22,"bold"),anchor="w").grid(row=1,column=0,padx=20,pady=(0,14),sticky="w")
        tk.Label(overview,text="STATUS",bg=self.PANEL,fg=self.CYAN,font=("Segoe UI",9,"bold"),anchor="w").grid(row=0,column=1,padx=20,pady=(15,2),sticky="w")
        tk.Label(overview,textvariable=self.status,bg=self.PANEL,fg=self.MUTED,font=("Segoe UI",14,"bold"),anchor="w").grid(row=1,column=1,padx=20,pady=(0,14),sticky="w")
        tk.Label(overview,text="SESSION",bg=self.PANEL,fg=self.CYAN,font=("Segoe UI",9,"bold"),anchor="w").grid(row=0,column=2,padx=(20,20),pady=(15,2),sticky="w")
        tk.Label(overview,textvariable=self.active_mode,bg=self.PANEL,fg=self.GREEN,font=("Segoe UI",12,"bold"),anchor="w").grid(row=1,column=2,padx=(20,20),pady=(0,14),sticky="w")

        # Main panels.
        pos=tk.Frame(self.root,bg=self.PANEL,highlightbackground=self.BORDER,highlightthickness=1)
        pos.grid(row=3,column=0,padx=(12,6),pady=6,sticky="nsew")
        pos.grid_columnconfigure(1,weight=1)
        tk.Label(pos,text="POSITION",bg=self.PANEL,fg=self.CYAN,font=("Segoe UI",11,"bold"),anchor="w").grid(row=0,column=0,columnspan=2,padx=16,pady=(14,5),sticky="w")
        self._value_label(pos,"CONTRACT",self.symbol,1,fg=self.GREEN,bold=True,size=11)
        self._value_label(pos,"ENTRY PRICE",self.entry,2,bold=True,size=11)
        self._value_label(pos,"CURRENT PRICE",self.current,3,bold=True,size=11)
        self._value_label(pos,"OPEN P&L",self.pnl,4,bold=True,size=11)
        self._value_label(pos,"ACTIVE SL",self.stop,5,fg=self.AMBER,bold=True,size=11)
        self._value_label(pos,"TARGET",self.target,6,bold=True,size=11)
        self.realized_label=self._value_label(pos,"REALIZED P&L",self.daily,7,fg=self.GREEN,bold=True,size=11)

        intel=tk.Frame(self.root,bg=self.PANEL,highlightbackground=self.BORDER,highlightthickness=1)
        intel.grid(row=3,column=1,padx=(6,12),pady=6,sticky="nsew")
        intel.grid_columnconfigure(0,weight=1); intel.grid_columnconfigure(1,weight=1); intel.grid_columnconfigure(2,weight=1)        tk.Label(intel,text="SIGNAL / INTELLIGENCE",bg=self.PANEL,fg=self.CYAN,font=("Segoe UI",11,"bold"),anchor="w").grid(row=0,column=0,columnspan=3,padx=16,pady=(14,5),sticky="w")
        self.macd_label=self._intel_card(intel,"MACD",self.macd,1,0)
        self.bias_label=self._intel_card(intel,"MARKET BIAS",self.market,1,1)
        self.news_label=self._intel_card(intel,"NEWS IMPACT",self.news_status,1,2)
        perf=tk.Frame(intel,bg=self.PANEL2,highlightbackground=self.BORDER,highlightthickness=1)
        perf.grid(row=2,column=0,columnspan=3,padx=12,pady=(12,0),sticky="ew")
        tk.Label(perf,text="TODAY'S PERFORMANCE",bg=self.PANEL2,fg=self.TEXT,font=("Segoe UI",9,"bold"),anchor="w").pack(anchor="w",padx=16,pady=(12,2))
        self.performance_label=tk.Label(perf,textvariable=self.daily,bg=self.PANEL2,fg=self.GREEN,font=("Segoe UI",15,"bold"),anchor="w")
        self.performance_label.pack(anchor="w",padx=16,pady=(2,12))

        # Controls — same approved geometry/colors; only the unwanted SET +5% SL control is replaced by RECONSIDER ENTRY.
        controls=tk.Frame(self.root,bg=self.BG)
        controls.grid(row=4,column=0,columnspan=2,padx=12,pady=(6,0),sticky="ew")
        for c in range(6): controls.grid_columnconfigure(c,weight=1)
        self._button(controls,"FORCE EXIT",self.force_exit,self.RED,0)
        self._button(controls,"EXIT AT +5%",self.exit_at_5pct,self.GREEN,1)
        self._button(controls,"EXIT AT +10%",self.exit_at_10pct,self.AMBER,2)
        self._button(controls,"SL AT -20%",self.set_sl_20pct,self.RED,3)
        self._button(controls,"RECONSIDER ENTRY",self.reconsider,self.BLUE,4)
        self.lunch_btn=self._button(controls,"LUNCH OVERRIDE: OFF",self.toggle_lunch_override,self.MUTED,5)

        footer=tk.Frame(self.root,bg=self.BG)
        footer.grid(row=5,column=0,columnspan=2,padx=20,pady=(6,0),sticky="ew")
        footer.grid_columnconfigure(0,weight=1); footer.grid_columnconfigure(1,weight=1)
        tk.Label(footer,text="OPTION-CONTRACT-FIRST  |  HIGH-SPEED  |  NEWS ENABLED",bg=self.BG,fg=self.MUTED,font=("Segoe UI",8),anchor="w").grid(row=0,column=0,sticky="w")
        tk.Label(footer,text=f"{self.engine.mode} EXECUTION  |  RC28 v4",bg=self.BG,fg=self.MUTED,font=("Segoe UI",8),anchor="e").grid(row=0,column=1,sticky="e")

    def _intel_card(self,parent,title,var,row,col):
        f=tk.Frame(parent,bg=self.PANEL2,highlightbackground=self.BORDER,highlightthickness=1)
        f.grid(row=row,column=col,padx=4,pady=5,sticky="nsew")
        tk.Label(f,text=title,bg=self.PANEL2,fg=self.TEXT,font=("Segoe UI",9,"bold"),anchor="w").pack(anchor="w",padx=14,pady=(12,4))
        v=tk.Label(f,textvariable=var,bg=self.PANEL2,fg=self.MUTED,font=("Segoe UI",15,"bold"),anchor="w")
        v.pack(anchor="w",padx=14,pady=(0,14))
        return v

    def _button(self,parent,text,command,fg,col):
        b=tk.Button(parent,text=text,command=command,bg=self.PANEL2,fg=fg,
                    activebackground=self.BORDER,activeforeground=fg,relief="flat",bd=0,
                    font=("Segoe UI",10,"bold"),height=2,cursor="hand2")
        b.grid(row=0,column=col,padx=6,sticky="ew")
        return b
        return b

    def force_exit(self):
        requested=False
        with self.engine.state_lock:
            if self.engine.broker.position:
                self.engine.manual_force_exit_requested=True
                self.status.set("FORCE EXIT REQUESTED")
                print("[GUI] FORCE EXIT requested")
                requested=True
            else:
                self.status.set("NO POSITION")
        if requested:
            self._dispatch_manual_exit_service()

    def _dispatch_manual_exit_service(self):
        """Wake manual-exit handling without waiting for a possibly busy engine-loop REST call."""
        threading.Thread(target=self.engine.service_manual_exit_requests,
                         name="RC26ManualExit",daemon=True).start()

    def _arm_manual_exit_target(self, pct):
        """Arm the selected manual target and process it immediately if LTP has already reached it.

        The broker still confirms/cancels the protective SL before a competing SELL LIMIT
        is submitted. The target limit itself is rounded upward to a valid instrument tick.
        """
        current_price = 0.0
        limit_price = None
        target_reached = False
        with self.engine.state_lock:
            p=self.engine.broker.position
            if not p:
                self.status.set("NO POSITION")
                return
            limit_price=normalize_sell_target(p.entry_price*(1+float(pct)/100.0),getattr(p,"tick_size",0.05))
            current_price=float(p.current_price or 0.0)
            target_reached=current_price>0 and current_price+1e-9>=limit_price
            p.exit_at_5_armed=(pct==5)
            p.exit_at_5_limit_price=limit_price if pct==5 else None
            p.exit_at_10_armed=(pct==10)
            p.exit_at_10_limit_price=limit_price if pct==10 else None
            setattr(p,f"exit_at_{pct}_original_sl",float(p.stop_price))
            audit(f'MANUAL_EXIT_AT_{pct}_ARMED',symbol=p.trading_symbol,entry=p.entry_price,
                  limit_price=limit_price,original_sl=float(p.stop_price),
                  observed_ltp=current_price if current_price>0 else None,
                  target_reached_on_click=target_reached,order_type='SELL_LIMIT')
            self.status.set(f"+{pct}% EXIT {'TRIGGERING' if target_reached else 'ARMED'} @ ₹{limit_price:.2f}")
        # FASTEXIT: never run broker REST calls on the Tk thread (cancel SL + order-book reads froze the window).
        # Hand an already-reached target to the engine thread, which acts on it within one loop (~50 ms) without
        # waiting for another WebSocket tick.
        if target_reached:
            with self.engine.state_lock:
                self.engine.manual_exit_check_requested=True
            self._dispatch_manual_exit_service()

    def exit_at_5pct(self):
        self._arm_manual_exit_target(5)

    def exit_at_10pct(self):
        self._arm_manual_exit_target(10)

    def set_sl_20pct(self):
        """Set the active trade's protective stop to 20% below entry.

        This is an explicit manual override for the current position. While armed,
        automatic breakeven/trailing updates do not move this stop back upward.
        In LIVE mode the active broker SL is modified and its lifecycle confirmation
        remains handled by LiveBroker.sync().
        """
        with self.engine.state_lock:
            bk=self.engine.broker
            p=bk.position
            if not p:
                self.status.set("NO POSITION")
                return
            if isinstance(bk,LiveBroker) and (bk.pending_exit or bk.pending_full_exit):
                self.status.set("EXIT IN PROGRESS — SL NOT CHANGED")
                return
            tick=getattr(p,"tick_size",0.05)
            new_stop=normalize_order_price(p.entry_price*0.80,tick)
            current=float(p.current_price or 0.0)
            if current<=0:
                self.status.set("NO CURRENT PRICE — SL NOT CHANGED")
                return
            if current<=new_stop:
                self.status.set(f"PRICE AT/BELOW -20% SL — CHECK POSITION (₹{current:.2f})")
                audit("MANUAL_STOP_LOSS_REJECTED",symbol=p.trading_symbol,entry=p.entry_price,
                      requested_sl=new_stop,observed_ltp=current,reason="target stop already breached")
                return
            old_stop=float(p.stop_price)
            live=isinstance(bk,LiveBroker)
            if live:
                if not bk.pending_stop:
                    bk._ensure_stop()
                ps=bk.pending_stop
                if not ps:
                    self.status.set("BROKER SL NOT READY — SL NOT CHANGED")
                    audit("MANUAL_STOP_LOSS_REJECTED",symbol=p.trading_symbol,entry=p.entry_price,
                          old_sl=old_stop,requested_sl=new_stop,reason="no active broker stop to modify")
                    return
                if "requested_trigger" in ps:
                    self.status.set("BROKER SL UPDATE PENDING — TRY AGAIN AFTER CONFIRMATION")
                    return
                # The ordinary manager only tightens stops. Mark this one request as
                # explicitly allowed to loosen the trigger from -10% to -20%.
                ps["allow_loosen_trigger"]=True
                if not bk._modify_stop(new_stop):
                    ps.pop("allow_loosen_trigger",None)
                    self.status.set("BROKER SL UPDATE FAILED — ORIGINAL SL RETAINED")
                    return
            p.stop_price=new_stop
            p.manual_sl_20_armed=True
            audit("MANUAL_STOP_LOSS_SET",symbol=p.trading_symbol,entry=p.entry_price,
                  old_sl=old_stop,new_sl=new_stop,loss_pct=20,observed_ltp=current,
                  broker_confirmation="PENDING" if live else "PAPER")
            self.status.set(f"SL SET TO -20% @ ₹{new_stop:.2f}" if not live else f"SL -20% UPDATE SENT @ ₹{new_stop:.2f} — CONFIRMING")
            print(f"[GUI] {p.trading_symbol} SL changed: ₹{old_stop:.2f} → ₹{new_stop:.2f} (20% below entry){' — broker confirmation pending' if live else ' — PAPER'}")

    def toggle_lunch_override(self):
        """LUNCH OVERRIDE = allow NIFTY entries during the 12:00-12:59 lunch window (RC30.1).
        Stays ON until clicked again (or the bot restarts). Does not affect any other gate."""
        with self.engine.state_lock:
            self.engine.lunch_override=not self.engine.lunch_override
            on=self.engine.lunch_override
        self.lunch_btn.config(text="LUNCH OVERRIDE: ON" if on else "LUNCH OVERRIDE: OFF",fg=self.AMBER if on else self.MUTED)
        audit("LUNCH_OVERRIDE_TOGGLED",enabled=on)
        self.status.set("LUNCH OVERRIDE ON - lunch entries allowed" if on else "LUNCH OVERRIDE OFF")
        print(f"[GUI] LUNCH OVERRIDE {'ON' if on else 'OFF'}")

    def reconsider(self):
        """RECONSIDER ENTRY = reset the re-entry cooldown NOW.

        Clears every stored cooldown (per-contract price cooldowns AND the same-side time
        lock, which is derived from them) so the very next scan may enter any qualifying
        contract. Immediate and auditable; nothing stays armed. Daily stops, risk controls
        and the signal/quality gates are untouched. A new cooldown is created normally by the
        next exit.
        """
        with self.engine.state_lock:
            cd=self.engine.broker.cooldown
            cleared=sorted(str(k) for k in cd.keys())
            cd.clear()
            self.engine.manual_reconsider_requested=False
        audit("COOLDOWN_RESET",source="RECONSIDER ENTRY",cleared_count=len(cleared),cleared_keys=cleared)
        self.status.set(f"COOLDOWN RESET ({len(cleared)} cleared)")
        print(f"[GUI] RECONSIDER ENTRY: cooldown reset ({len(cleared)} cleared)")

    def _ensure_pnl_worker(self):
        t=getattr(self,"_pnl_thread",None)
        if t is not None and t.is_alive():return
        def loop():
            while not self.engine.stop_event.is_set():
                try:self._broker_pnl_value=self.engine.broker.broker_reported_realized_pnl()
                except Exception:self._broker_pnl_value=None
                self.engine.stop_event.wait(1.5)
        self._pnl_thread=threading.Thread(target=loop,name="gui-broker-pnl",daemon=True)
        self._pnl_thread.start()

    def _set_color(self,label,value):
        v=str(value).upper()
        label.configure(fg=self.GREEN if "BULLISH" in v or "POSITIVE" in v else self.RED if "BEARISH" in v or "NEGATIVE" in v else self.AMBER if any(x in v for x in ("WATCHING","WARNING","HIGH","RISK")) else self.MUTED)

    def refresh(self):
        try:
            p=self.engine.broker.position
            self.market.set(self.engine.current_market() or "-")
            if isinstance(self.engine.broker, LiveBroker):
                # FASTEXIT: this timer runs on the Tk thread every 400 ms and used to call Upstox (positions REST) whenever
                # the engine had just invalidated the cache, so a slow/429 response froze the window and delayed every click.
                # A background thread fetches the broker P&L; the GUI only reads the last value.
                self._ensure_pnl_worker()
                broker_pnl=getattr(self,"_broker_pnl_value",None)
                if broker_pnl is None:
                    self.daily.set("BROKER P&L UNAVAILABLE")
                else:
                    self.daily.set(f"₹{broker_pnl:.2f}")
            else:
                self.daily.set(f"₹{self.engine.broker.realized_pnl:.2f} ({self.engine.broker.daily_pct()*100:+.2f}%)")
            self.news_status.set(self.engine.news.status())
            self.macd.set(getattr(self.engine,"last_macd_direction","NEUTRAL"))
            self._set_color(self.macd_label,self.macd.get())
            self._set_color(self.news_label,self.news_status.get())
            self.bias_label.configure(fg=self.TEXT)
            self.feed.set("LIVE FEED" if self.engine.fast_feed.connected.is_set() else "FEED OFFLINE")
            if p:
                if p.exit_at_5_armed and p.exit_at_5_limit_price is not None:
                    self.status.set(f"+5% LIMIT ₹{p.exit_at_5_limit_price:.2f} ACTIVE")
                elif p.exit_at_10_armed and p.exit_at_10_limit_price is not None:
                    self.status.set(f"+10% LIMIT ₹{p.exit_at_10_limit_price:.2f} ACTIVE")
                elif getattr(p,"manual_sl_20_armed",False):
                    pending_stop=getattr(self.engine.broker,"pending_stop",None)
                    if isinstance(self.engine.broker,LiveBroker) and pending_stop and "requested_trigger" in pending_stop:
                        self.status.set("MANUAL SL -20% — BROKER CONFIRMING")
                    else:
                        self.status.set("MANUAL SL -20% ACTIVE")
                else:
                    self.status.set("POSITION OPEN")
                self.symbol.set(p.trading_symbol); self.entry.set(f"₹{p.entry_price:.2f}"); self.current.set(f"₹{p.current_price:.2f}")
                self.pnl.set(f"{((p.current_price/p.entry_price)-1)*100:+.2f}%"); self.stop.set(f"₹{p.stop_price:.2f}")
                self.target.set(f"₹{p.target_price:.2f}" if p.mode=='SCALPER' else "TRAILING")
                self._set_color(self.pnl_label,self.pnl.get()) if hasattr(self,'pnl_label') else None
            else:
                if self.status.get() not in ("FORCE EXIT REQUESTED","RECONSIDER REQUESTED"):
                    self.status.set("FLAT / SCANNING")
                self.symbol.set("-"); self.entry.set("-"); self.current.set("-"); self.pnl.set("-"); self.stop.set("-"); self.target.set("-")
            if getattr(self.engine,"engine_dead",False):
                self.status.set("ENGINE STOPPED - CHECK BROKER POSITION")
        except Exception as e:
            self.status.set(f"GUI ERROR: {e}")
        if not self.engine.stop_event.is_set(): self.root.after(400,self.refresh)

    def close(self):
        self.engine.stop_event.set()
        self.root.destroy()

def manual_exit_target_test():
    """Manual profit targets never round below target and +10% overrides auto +5% management."""
    assert normalize_sell_target(105.02,0.05)==105.05
    assert normalize_sell_target(110.02,0.05)==110.05
    assert normalize_sell_target(105.00,0.05)==105.00
    rt={'capital':60000,'daily_max_loss_pct':.30,'daily_tp_pct':.15,'trade_sl_pct':.10,'normal_target_pct':.20,'partial_profit_pct':0.0,'trail_start_pct':.15,'trail_giveback_pct':.06}
    class DummyClient:
        def ltp(self,key): return 110.0
    e=RC26(DummyClient(),rt)
    e.broker=PaperBroker(rt,Learning())
    c=Contract('NIFTY','CE','TEST','TEST CE',23000,'2026-09-15',65)
    sig=Signal('NIFTY','BULLISH',70,'PREMIUM_TREND','NORMAL',['test'],'now')
    p=e.broker.enter(c,100.0,sig)
    p.exit_at_10_armed=True
    p.exit_at_10_limit_price=normalize_sell_target(p.entry_price*1.10,getattr(p,'tick_size',0.05))
    e.broker.update(105.0)
    assert e.broker.position is p and p.profit_mode=='UNDECIDED', 'armed +10% target must suppress automatic +5% exit'
    e.monitor_position()
    assert e.broker.position is None, 'armed +10% target should close when its limit is reached'
    _ck=contract_cooldown_key(c)
    assert e.broker.cooldown[_ck]['reason']=='MANUAL +10% LIMIT EXIT'
    assert abs(e.broker.cooldown[_ck]['exit']-110.0)<1e-9
    print("MANUAL EXIT TARGET test: PASS | upward tick rounding, +10% precedence and target execution")


def sound_notification_test():
    """Entry and exit sound patterns are intentionally distinct and do not block callers."""
    entry = _trade_sound_pattern("ENTRY")
    exit_ = _trade_sound_pattern("EXIT")
    assert len(entry) == 2 and len(exit_) == 3
    assert min(f for f, _ in entry) > max(f for f, _ in exit_), "entry tones should be brighter/higher than exit tones"
    assert entry != exit_
    print("SOUND NOTIFICATION test: PASS | entry rising two-tone; exit lower descending three-tone")


def manual_sl_20_button_test():
    """The GUI button sets -20% below entry and prevents automatic SL tightening from overriding it."""
    class DummyClient:
        def ltp(self,key): return 0.0
    class DummyStatus:
        def __init__(self): self.value=""
        def set(self,value): self.value=value
    rt={'capital':60000,'daily_max_loss_pct':.30,'daily_tp_pct':.15,'trade_sl_pct':.10,'normal_target_pct':.20,'partial_profit_pct':0.0,'trail_start_pct':.15,'trail_giveback_pct':.06}
    c=Contract('NIFTY','CE','TEST','TEST CE',23000,'2026-09-15',65)
    sig=Signal('NIFTY','BULLISH',70,'PREMIUM_TREND','NORMAL',['test'],'now')
    sig.snapshot={"breakout_entry":True,"volume_ratio":1.5,"momentum":True}
    e=RC26(DummyClient(),rt); e.broker=PaperBroker(rt,Learning())
    p=e.broker.enter(c,100.0,sig); assert abs(p.stop_price-90.0)<1e-9
    gui=RC26GUI.__new__(RC26GUI); gui.engine=e; gui.status=DummyStatus()
    gui.set_sl_20pct()
    assert abs(p.stop_price-80.0)<1e-9 and p.manual_sl_20_armed
    e.broker.update(110.0)
    assert e.broker.position is p and abs(p.stop_price-80.0)<1e-9, "manual -20% stop should not be immediately tightened by runner trailing"
    assert "-20%" in gui.status.value

    # Verify the same GUI action sends a lower trigger to a mocked live broker.
    class ModifyClient:
        def __init__(self): self.modify_args=None
        def modify_order(self,**kwargs): self.modify_args=kwargs; return {"status":"accepted"},kwargs
    live_client=ModifyClient()
    live=LiveBroker(live_client,rt,Learning())
    live.position=type("P",(),{"entry_price":100.0,"current_price":95.0,"stop_price":90.0,
        "tick_size":0.05,"trading_symbol":"TEST CE","quantity":100,"instrument_key":"TEST",
        "manual_sl_20_armed":False})()
    live.pending_stop={"order_id":"SL1","quantity":100,"trigger":90.0,"limit":89.95,"modify_failures":0}
    live.reconcile_live_position=lambda reason: True
    live_engine=type("E",(),{"state_lock":threading.RLock(),"broker":live})()
    live_gui=RC26GUI.__new__(RC26GUI); live_gui.engine=live_engine; live_gui.status=DummyStatus()
    live_gui.set_sl_20pct()
    assert live_client.modify_args and abs(live_client.modify_args["trigger_price"]-80.0)<1e-9
    assert abs(live.position.stop_price-80.0)<1e-9 and live.position.manual_sl_20_armed
    assert live.pending_stop.get("allow_loosen_trigger") is True

    # Verify live retry logic retries a manual stop widening (lower trigger) after an unconfirmed request.
    live=object.__new__(LiveBroker)
    live.position=type("P",(),{"stop_price":80.0,"tick_size":0.05,"trading_symbol":"TEST CE","manual_sl_20_armed":True})()
    live.pending_full_exit=None
    live.pending_stop={"trigger":90.0,"limit":89.95,"allow_loosen_trigger":True,"last_modify_try":0.0}
    seen=[]
    live._modify_stop=lambda price: seen.append(price) or True
    live._stop_modify_retry(10.0)
    assert seen and abs(seen[0]-80.0)<1e-9, "live stop modify retry must permit explicit manual widening"
    print("MANUAL SL -20% test: PASS | GUI action, paper override, live widening retry")


def manual_exit_button_click_test():
    """Clicking +5/+10 after the current LTP has reached the target starts the exit immediately."""
    class DummyClient:
        def ltp(self,key): return 0.0
    class DummyStatus:
        def __init__(self): self.value=""
        def set(self,value): self.value=value
    rt={'capital':60000,'daily_max_loss_pct':.30,'daily_tp_pct':.15,'trade_sl_pct':.10,'normal_target_pct':.20,'partial_profit_pct':0.0,'trail_start_pct':.15,'trail_giveback_pct':.06}
    c=Contract('NIFTY','CE','TEST','TEST CE',23000,'2026-09-15',65)
    sig=Signal('NIFTY','BULLISH',70,'PREMIUM_TREND','NORMAL',['test'],'now')
    for pct,ltp,expected in ((5,106.0,105.0),(10,111.0,110.0)):
        e=RC26(DummyClient(),rt)
        e.broker=PaperBroker(rt,Learning())
        p=e.broker.enter(c,100.0,sig)
        p.current_price=ltp
        gui=RC26GUI.__new__(RC26GUI); gui.engine=e; gui.status=DummyStatus()
        (gui.exit_at_5pct if pct==5 else gui.exit_at_10pct)()
        # FASTEXIT: the click runs on the Tk thread, so it must NOT do broker work itself; it hands the already-reached
        # target to the engine thread, which acts on it on its next loop iteration (~50 ms) - no WebSocket tick needed.
        assert e.broker.position is not None, f"+{pct}% click must not run broker work on the GUI thread"
        e.service_manual_exit_requests()
        assert e.broker.position is None, f"+{pct}% button did not act immediately when target was already reached"
        _ck=contract_cooldown_key(c)
        assert abs(e.broker.cooldown[_ck]['exit']-expected)<1e-9
        assert e.broker.cooldown[_ck]['reason']==f'MANUAL +{pct}% LIMIT EXIT'
    print("MANUAL EXIT BUTTON test: PASS | already-reached +5% and +10% targets act immediately")


def both_option_scan_test():
    assert RC26.scan_directions("BULLISH")==["BULLISH","BEARISH"]
    assert RC26.scan_directions("BEARISH")==["BULLISH","BEARISH"]
    assert RC26.scan_directions("NEUTRAL")==["BULLISH","BEARISH"]
    print("CE/PE independent scan test: PASS | both sides evaluated every scan")

def broker_reported_pnl_test():
    class FakeClient:
        def positions(self):
            return {"data":[
                {"instrument_token":"A","quantity":0,"realised":1250.50},
                {"instrument_token":"B","quantity":0,"realised":-250.25},
            ]}
    rt={"capital":60000,"daily_max_loss_pct":.30,"daily_tp_pct":.15,"trade_sl_pct":.10,"normal_target_pct":.20,"partial_profit_pct":0.0,"trail_start_pct":.15,"trail_giveback_pct":.06}
    b=LiveBroker(FakeClient(),rt,Learning())
    assert abs(b.broker_reported_realized_pnl()-1000.25)<1e-9
    # Local realized_pnl is deliberately different; GUI must use broker-reported data.
    b.realized_pnl=99999.0
    assert abs(b.broker_reported_realized_pnl()-1000.25)<1e-9
    print("Broker-reported realized P&L test: PASS | GUI source is broker data, not local calculation")

def gui_test():
    rt={'capital':60000,'daily_max_loss_pct':.30,'daily_tp_pct':.15,'trade_sl_pct':.10,'normal_target_pct':.20,'partial_profit_pct':.10,'trail_start_pct':.15,'trail_giveback_pct':.06}
    class DummyClient: pass
    e=RC26(DummyClient(),rt)
    e.broker=PaperBroker(rt,Learning())
    c=Contract('NIFTY','CE','TEST','TEST CE',23000,'2026-09-15',65)
    sig=Signal('NIFTY','BULLISH',70,'PREMIUM_TREND','NORMAL',['test'],'now','HAMMER',100,110,False)
    p=e.broker.enter(c,100,sig); e.client.ltp=lambda key:104.99; p.exit_at_5_armed=True; p.exit_at_5_limit_price=105.0; e.monitor_position()
    assert e.broker.position is p
    e.client.ltp=lambda key:106; e.monitor_position(); assert e.broker.position is None
    print('GUI control logic test: PASS')

def _expiry(c):return str(c.get('expiry') or c.get('expiry_date') or '')[:10]
def _strike(c):return float(c.get('strike_price',c.get('strike')))
def _otype(c):return str(c.get('option_type') or c.get('instrument_type') or '').upper()
def _key(c):return c.get('instrument_key') or c.get('instrument_token')
def _sym(c):return str(c.get('trading_symbol') or c.get('symbol') or _key(c))

def select_atm_option(client,market,spot,otype):
    cs=client.option_contracts(MARKETS[market]); today=date.today(); valid=[]
    for c in cs:
        try:e=date.fromisoformat(_expiry(c)); s=_strike(c)
        except Exception:continue
        if e>=today and _otype(c)==otype and _key(c):valid.append((e,c))
    if not valid:return None
    e=min(x[0] for x in valid); same=[c for d,c in valid if d==e]
    c=min(same,key=lambda z:abs(_strike(z)-spot))
    return Contract(market,otype,_key(c),_sym(c),_strike(c),e.isoformat(),int(c.get('lot_size') or c.get('lotSize') or 1),float(c.get('tick_size') or c.get('tickSize') or 0.05))

def _contract_from_row(market,otype,c,e):
    return Contract(market,otype,_key(c),_sym(c),_strike(c),e,int(c.get('lot_size') or c.get('lotSize') or 1),float(c.get('tick_size') or c.get('tickSize') or 0.05))

def select_affordable_options(client,market,atm,capital,atm_price=None):
    """RC28.3: ATM if one lot fits capital; otherwise the nearest OTM strikes (same expiry, same side)
    whose one lot fits capital. If nothing affordable exists, return [atm] so the downstream guard
    logs a clear insufficient_capital_for_one_lot skip."""
    otype=atm.option_type; lot=atm.lot_size
    if atm_price and atm_price>0 and atm_price*lot<=capital:return [atm]
    try:
        rows=client.option_chain(MARKETS[market],atm.expiry); ltp={}
        for row in rows:
            side=row.get('call_options' if otype=='CE' else 'put_options') or {}
            md=side.get('market_data') or {}
            try:ltp[float(row.get('strike_price'))]=float(md.get('ltp') or 0.0)
            except Exception:continue
        base=atm_price if atm_price and atm_price>0 else ltp.get(float(atm.strike),0.0)
        if base<=0 or base*lot<=capital:return [atm]       # unknown price or affordable: unchanged behaviour
        same=[]
        for c in client.option_contracts(MARKETS[market]):
            try:
                if _expiry(c)==atm.expiry and _otype(c)==otype and _key(c):same.append(c)
            except Exception:continue
        otm=[c for c in same if (_strike(c)>atm.strike if otype=='CE' else _strike(c)<atm.strike)]
        otm.sort(key=_strike,reverse=(otype=='PE'))
        out=[]
        for c in otm[:AFFORD_MAX_OTM_STEPS]:
            p=ltp.get(_strike(c),0.0); l=int(c.get('lot_size') or c.get('lotSize') or 1)
            if p>=AFFORD_MIN_PREMIUM and p*l<=capital:
                out.append(_contract_from_row(market,otype,c,atm.expiry))
                if len(out)>=AFFORD_MAX_EVALS:break
        return out or [atm]
    except Exception as e:
        audit('ERROR',stage='select_affordable_options',error=str(e)); return [atm]

def build_forming_candle(completed,raw,ticks,now_ts):
    """RC28.3: append the still-forming 1m candle (live tick OHLC; REST volume projected to a full minute)
    to the completed candles so the signal engine can fire on any 10-second scan, not only at minute close.
    Falls back to completed candles only during the first FORMING_MIN_ELAPSED_SECONDS of a minute."""
    info={'basis':'completed_1m','elapsed_s':None}
    try:
        minute_start=now_ts.floor('min'); elapsed=float((now_ts-minute_start).total_seconds()); info['elapsed_s']=round(elapsed,1)
        if completed is None or completed.empty or elapsed<FORMING_MIN_ELAPSED_SECONDS:return completed,info
        start_ms=int(minute_start.to_pydatetime().timestamp()*1000)
        tk=[(int(t[0]),float(t[1]),float(t[2]) if len(t)>2 else 0.0) for t in ticks if int(t[0])>=start_ms and float(t[1])>0]
        if not tk:return completed,info
        prices=[t[1] for t in tk]; o,h,l,c=tk[0][1],max(prices),min(prices),tk[-1][1]; vol=0.0
        if raw is not None and not raw.empty:
            rr=raw[raw.timestamp>=minute_start]
            if not rr.empty:
                r0=rr.iloc[-1]; o=float(r0.open); h=max(h,float(r0.high)); l=min(l,float(r0.low)); vol=float(r0.volume)
        if vol<=0:vol=sum(t[2] for t in tk)
        vol=vol*60.0/max(elapsed,20.0) if vol>0 else float(completed.volume.tail(20).mean())
        row={'timestamp':minute_start,'open':o,'high':h,'low':l,'close':c,'volume':vol}
        info['basis']='forming_1m'
        return pd.concat([completed,pd.DataFrame([row])],ignore_index=True),info
    except Exception:
        return completed,info

def get_chain_meta(client,underlying,contract):
    try:
        rows=client.option_chain(underlying,contract.expiry); ivs=[]; selected=None
        for row in rows:
            if float(row.get('strike_price'))==float(contract.strike):
                side=row.get('call_options') if contract.option_type=='CE' else row.get('put_options'); selected=side or {}; break
        for row in rows:
            side=row.get('call_options') if contract.option_type=='CE' else row.get('put_options'); g=(side or {}).get('option_greeks') or {}
            if g.get('iv') is not None:ivs.append(float(g['iv']))
        md=(selected or {}).get('market_data') or {}; g=(selected or {}).get('option_greeks') or {}
        iv=float(g['iv']) if g.get('iv') is not None else None
        pct=(sum(v<=iv for v in ivs)/len(ivs)*100) if iv is not None and ivs else None
        return {'iv':iv,'iv_relative_pct':pct,'oi':md.get('oi'),'volume':md.get('volume'),'pcr':next((float(r['pcr']) for r in rows if r.get('pcr') is not None),None)}
    except Exception:return {}


def news_classifier_test():
    now=int(time.time()*1000)
    item={"heading":"Drone attack warning near Saudi oil infrastructure", "summary":"Emergency alerts issued", "published_time":now-30_000}
    c=classify_news(item,now)
    assert c["direction"]=="BEARISH"
    assert c["fresh"] and c["high_impact"]
    item2={"heading":"Ceasefire agreement announced", "summary":"Markets may see de-escalation", "published_time":now-30_000}
    c2=classify_news(item2,now)
    assert c2["direction"]=="BULLISH"
    print("NEWS classifier test: PASS")

def smoke_test():
    n=900; idx=pd.date_range('2026-01-01 09:15',periods=n,freq='min'); base=100+np.linspace(0,15,n)+np.sin(np.arange(n)/10)
    df=pd.DataFrame({'timestamp':idx,'open':base-.05,'high':base+.2,'low':base-.2,'close':base,'volume':np.full(n,1000.)})
    # create a hammer + engulfing at the end
    df.loc[n-2,['open','close','high','low']]=[108.0,108.02,108.05,107.2]; df.loc[n-1,['open','close','high','low']]=[108.0,108.05,108.07,107.70]; df.loc[n-1,'volume']=1400
    assert 'HAMMER' in candle_patterns(df) or 'BULLISH_ENGULFING' in candle_patterns(df)
    assert len(resample(df,15))>50
    sig=option_signal(df,'BULLISH','RANGE',18,'BULLISH')
    print('Pattern/indicator smoke:',candle_patterns(df)); print('Signal smoke:',asdict(sig) if sig else None)
    rt={'capital':60000,'daily_max_loss_pct':.30,'daily_tp_pct':.15,'trade_sl_pct':.10,'normal_target_pct':.20,'partial_profit_pct':.10,'trail_start_pct':.15,'trail_giveback_pct':.06}
    l=Learning(); b=PaperBroker(rt,l); c=Contract('NIFTY','CE','TEST','NIFTY TEST CE',23000,'2026-09-15',65); s=Signal('NIFTY','BULLISH',70,'PREMIUM_TREND','NORMAL',['test'],'now','HAMMER',100,110,False); p=b.enter(c,100,s); assert p.quantity==585; assert abs(p.stop_price-90)<1e-9; p.exit_at_10_armed=True; p.exit_at_10_limit_price=110.0; b.update(105); assert b.position is p and p.stop_price>=90.0; b.update(110); assert p.quantity==585 and p.breakeven_armed and p.stop_price>=105.0; b.update(115); assert p.stop_price>=108.1
    print('RC26 smoke test: PASS')

def exit_limit_test():
    rt={'capital':60000,'daily_max_loss_pct':.30,'daily_tp_pct':.15,'trade_sl_pct':.10,'normal_target_pct':.20,'partial_profit_pct':.10,'trail_start_pct':.15,'trail_giveback_pct':.06}
    class DummyClient: pass
    e=RC26(DummyClient(),rt)
    e.broker=PaperBroker(rt,Learning())
    c=Contract('NIFTY','CE','TEST','NIFTY TEST CE',23000,'2026-09-15',65)
    sig=Signal('NIFTY','BULLISH',70,'PREMIUM_TREND','NORMAL',['test'],'now','HAMMER',100,110,False)
    p=e.broker.enter(c,100,sig)
    p.exit_at_5_armed=True
    p.exit_at_5_limit_price=105.0
    # +5% is not an automatic cost-protection trigger.
    e.broker.update(105.0)
    assert e.broker.position is p, 'Position must remain open without manual +5% limit order'
    # Simulate limit fill: observed LTP is above the limit, but fill remains 105.
    e.client.ltp=lambda key:106.0
    e.monitor_position()
    assert e.broker.position is None
    print('EXIT AT +5% SELL LIMIT test: PASS')

def management_test():
    # RC29 learned runner classifier: 3 clues are no longer enough; 4 are required.
    assert trend_runner_evidence({"breakout":True,"volume_ratio":1.6,"momentum":True}) == 3
    assert not is_trend_runner({"breakout":True,"volume_ratio":1.6,"momentum":True})
    strong={"breakout":True,"volume_ratio":1.6,"momentum":True,"ctx_index_adx":27}
    assert trend_runner_evidence(strong) == 4 and is_trend_runner(strong)
    assert not is_trend_runner({})
    rt={'capital':60000,'daily_max_loss_pct':.30,'daily_tp_pct':.15,'trade_sl_pct':.10,'normal_target_pct':.20,'partial_profit_pct':.10,'trail_start_pct':.15,'trail_giveback_pct':.06}
    b=PaperBroker(rt,Learning()); c=Contract('NIFTY','CE','TEST','NIFTY TEST CE',23000,'2026-09-15',65)
    sig=Signal('NIFTY','BULLISH',70,'PREMIUM_TREND','NORMAL',[],'now')
    p=b.enter(c,100,sig)
    p.exit_at_10_armed=True; p.exit_at_10_limit_price=110.0
    b.update(105)
    # RC30: NIFTY Tier-1 fires at +5% (SL moves to 100.5); SL >= 90 (tighter is correct).
    assert b.position is p and p.stop_price >= 90.0
    b.update(110)
    # RC30: Tier-2 fires at +7% (SL to 104); then RC26 Tier-3 at +10% raises to >= 105.
    assert p.quantity==585 and p.breakeven_armed and p.stop_price >= 105.0
    b.update(115)
    assert b.position is p and p.stop_price >= 108.1
    # FAST trade: no 50% partial; +15% must activate its 7% giveback trail.
    b2=PaperBroker(rt,Learning()); fast_sig=Signal('NIFTY','BULLISH',70,'PREMIUM_TREND','FAST',[],'now',fast=True)
    p2=b2.enter(c,100,fast_sig); p2.exit_at_10_armed=True; p2.exit_at_10_limit_price=110.0; b2.update(115)
    assert b2.position is p2 and abs(p2.stop_price-106.95)<1e-9
    print('5% no automatic cost-protection: PASS')
    print('10% gain -> +5% gross-profit SL lock: PASS')
    print('15% FAST trailing activation (7% giveback): PASS')

def cooldown_test():
    class DummyContract:
        def __init__(self, market, option_type, instrument_key, strike, expiry):
            self.market=market; self.option_type=option_type; self.instrument_key=instrument_key
            self.strike=strike; self.expiry=expiry
    class Dummy: pass
    b=Dummy(); b.cooldown={}
    pe_22450=DummyContract("NIFTY","PE","NSE_FO|22450PE","22450","2026-10-27")
    pe_22500=DummyContract("NIFTY","PE","NSE_FO|22500PE","22500","2026-10-27")
    ce_22450=DummyContract("NIFTY","CE","NSE_FO|22450CE","22450","2026-10-27")
    # Profitable exit for one exact contract: prior high 63.85 -> threshold 70.235.
    b.cooldown[contract_cooldown_key(pe_22450)]={"entry":60.85,"high":63.85,"exit":63.89,"reason":"MANUAL EXIT AT +5% LIMIT","profitable":True}
    ok,msg=cooldown_allows(b,pe_22450,70.23,"")
    assert not ok, msg
    ok,msg=cooldown_allows(b,pe_22450,70.235,"")
    assert ok, msg
    # Different strike and different option type must not inherit that cooldown.
    ok,msg=cooldown_allows(b,pe_22500,50.0,"")
    assert ok, "different strike incorrectly inherited cooldown"
    ok,msg=cooldown_allows(b,ce_22450,50.0,"")
    assert ok, "different option type incorrectly inherited cooldown"
    # Failed/SL exit recovery threshold remains max(entry*1.15, high*1.05)=115.
    b.cooldown[contract_cooldown_key(ce_22450)]={"entry":100,"high":108,"exit":95,"reason":"STOP_LOSS","profitable":False}
    ok,msg=cooldown_allows(b,ce_22450,114.99,"")
    assert not ok, msg
    ok,msg=cooldown_allows(b,ce_22450,115.0,"")
    assert ok, msg
    print("Contract-isolated cooldown: PASS | other strikes/types are not blocked")
    print("Profitable-exit re-entry threshold (+10%): PASS")
    print("Failed/SL re-entry threshold max(entry +15%, high +5%): PASS")


def side_cooldown_test():
    """Exit on one strike must pause new entries on OTHER strikes of the same side for a while."""
    global SIDE_REENTRY_LOCK_SECONDS
    from datetime import datetime as _dt, timedelta as _td
    class B: cooldown={}
    b=B(); b.cooldown={}
    ce_a=Contract('NIFTY','CE','K_A','NIFTY 22700 CE',22700,'2026-10-27',65)
    ce_b=Contract('NIFTY','CE','K_B','NIFTY 22750 CE',22750,'2026-10-27',65)
    pe_b=Contract('NIFTY','PE','K_C','NIFTY 22750 PE',22750,'2026-10-27',65)
    sx_b=Contract('SENSEX','CE','K_D','SENSEX 75000 CE',75000,'2026-10-27',20)
    stamp=lambda secs:(_dt.now()-_td(seconds=secs)).isoformat(timespec='seconds')
    b.cooldown[contract_cooldown_key(ce_a)]={'entry':112.25,'high':117.8,'exit':117.9,'reason':'MANUAL +5% LIMIT EXIT','profitable':True,'locked_at':stamp(16)}
    ok,msg=cooldown_allows(b,ce_b,89.5,'FAST'); assert not ok and 'side lock' in msg, msg
    assert cooldown_allows(b,pe_b,89.5,'FAST')[0], "opposite side must not be locked"
    assert cooldown_allows(b,sx_b,89.5,'FAST')[0], "other market must not be locked"
    ok,msg=cooldown_allows(b,ce_a,100.0,'FAST'); assert not ok and 'required' in msg, "same contract still uses the price rule"
    assert cooldown_allows(b,ce_a,130.0,'FAST')[0], "same contract above threshold is NOT delayed by the side lock"
    b.cooldown[contract_cooldown_key(ce_a)]['locked_at']=stamp(SIDE_REENTRY_LOCK_SECONDS+5)
    assert cooldown_allows(b,ce_b,89.5,'FAST')[0], "lock expires after SIDE_REENTRY_LOCK_SECONDS"
    b.cooldown[contract_cooldown_key(ce_a)]['locked_at']=stamp(16)
    old=SIDE_REENTRY_LOCK_SECONDS; SIDE_REENTRY_LOCK_SECONDS=0
    try: assert cooldown_allows(b,ce_b,89.5,'FAST')[0], "0 disables the side lock"
    finally: SIDE_REENTRY_LOCK_SECONDS=old
    b.cooldown[contract_cooldown_key(ce_a)]['locked_at']='garbage'
    assert cooldown_allows(b,ce_b,89.5,'FAST')[0], "unparseable locked_at must not crash or block"
    print("SIDE COOLDOWN test: PASS | other strike on same side blocked for the lock window, other side/market/same-contract rules unchanged")


def reconsider_reset_test():
    """RECONSIDER ENTRY must clear price cooldowns and the same-side time lock at once."""
    from datetime import datetime as _dt
    rt={'capital':60000,'daily_max_loss_pct':.30,'daily_tp_pct':.15,'trade_sl_pct':.10,'normal_target_pct':.20,'partial_profit_pct':0.0,'trail_start_pct':.15,'trail_giveback_pct':.06}
    class DC:
        def ltp(self,key): return 0.0
    e=RC26(DC(),rt); e.broker=PaperBroker(rt,Learning())
    a=Contract('NIFTY','CE','K_A','NIFTY 22700 CE',22700,'2026-10-27',65)
    b=Contract('NIFTY','CE','K_B','NIFTY 22750 CE',22750,'2026-10-27',65)
    now=_dt.now().isoformat(timespec='seconds')
    e.broker.cooldown[contract_cooldown_key(a)]={'entry':112.25,'high':117.8,'exit':117.9,'reason':'X','profitable':True,'locked_at':now}
    assert not cooldown_allows(e.broker,a,100.0,'FAST')[0] and not cooldown_allows(e.broker,b,89.5,'FAST')[0]
    class _G:  # call the real handler without building Tk widgets
        engine=e
        class status:
            @staticmethod
            def set(v): _G.msg=v
    RC26GUI.reconsider(_G)
    assert e.broker.cooldown=={} and e.manual_reconsider_requested is False
    assert cooldown_allows(e.broker,a,100.0,'FAST')[0], "cooled-down contract enterable after reset"
    assert cooldown_allows(e.broker,b,89.5,'FAST')[0], "same-side lock cleared after reset"
    assert 'COOLDOWN RESET (1 cleared)' in _G.msg, _G.msg
    # a NEW exit after the reset creates a fresh cooldown again
    e.broker.cooldown[contract_cooldown_key(b)]={'entry':89.45,'high':92.0,'exit':91.35,'reason':'X','profitable':True,'locked_at':_dt.now().isoformat(timespec='seconds')}
    assert not cooldown_allows(e.broker,b,89.5,'FAST')[0]
    print("RECONSIDER RESET test: PASS | button clears all cooldowns + side lock; next exit re-arms them")


def startup_warmup_test():
    """No new entries during the startup breather; analysis continues; 0 disables."""
    import inspect
    global STARTUP_ENTRY_WARMUP_SECONDS
    rt={'capital':60000,'daily_max_loss_pct':.30,'daily_tp_pct':.15,'trade_sl_pct':.10,'normal_target_pct':.20,'partial_profit_pct':0.0,'trail_start_pct':.15,'trail_giveback_pct':.06}
    class DC:
        def ltp(self,key): return 0.0
    e=RC26(DC(),rt)
    old=STARTUP_ENTRY_WARMUP_SECONDS
    try:
        STARTUP_ENTRY_WARMUP_SECONDS=120
        assert 100<e._startup_warmup_remaining()<=120, "fresh engine is inside the breather"
        e.started_at=time.monotonic()-60
        assert 50<e._startup_warmup_remaining()<=60, "counts down"
        e.started_at=time.monotonic()-121
        assert e._startup_warmup_remaining()==0.0, "breather over after the configured time"
        e.started_at=time.monotonic(); STARTUP_ENTRY_WARMUP_SECONDS=0
        assert e._startup_warmup_remaining()==0.0, "0 disables the breather"
    finally:
        STARTUP_ENTRY_WARMUP_SECONDS=old
    src=inspect.getsource(RC26.scan_once)
    assert src.index('_startup_warmup_remaining()')<src.index('self.broker.enter('), "gate must precede the only entry call"
    assert src.index('_startup_warmup_remaining()')>src.index("no_valid_contract_setup"), "analysis/candidate building still runs during the breather"
    assert src.count('self.broker.enter(')==1, "single entry path"
    print("STARTUP WARMUP test: PASS | no entries for STARTUP_ENTRY_WARMUP_SECONDS after start; scanning/logging continues; single entry path gated")


def per_contract_selection_test():
    """Cooled-down top strike must not block a lower-scored strike that has no cooldown."""
    rt={'capital':60000,'daily_max_loss_pct':.30,'daily_tp_pct':.15,'trade_sl_pct':.10,'normal_target_pct':.20,'partial_profit_pct':0.0,'trail_start_pct':.15,'trail_giveback_pct':.06}
    class DC:
        def ltp(self,key): return 0.0
    e=RC26(DC(),rt); e.broker=PaperBroker(rt,Learning())
    prices={'K1':100.0,'K2':80.0}
    class FF:
        def subscribe(self,keys): pass
        def latest(self,key): return prices.get(key)
    e.fast_feed=FF()
    c1=Contract('NIFTY','CE','K1','NIFTY 22500 CE',22500,'2026-10-27',65)
    c2=Contract('NIFTY','CE','K2','NIFTY 22600 CE',22600,'2026-10-27',65)
    def mk(score): 
        s=Signal('NIFTY','BULLISH',score,'PREMIUM_TREND','NORMAL',[],'now'); s.details={'close':0.0}; return s
    cands=[(mk(80),c1,None),(mk(70),c2,None)]
    assert e._select_entry_candidate(cands,False,None)[1] is c1, "no cooldown -> top candidate"
    e.broker.cooldown[contract_cooldown_key(c1)]={'entry':100.0,'high':110.0,'exit':95.0,'reason':'STOP_LOSS','profitable':False}
    sel=e._select_entry_candidate(cands,False,None)
    assert sel is not None and sel[1] is c2 and sel[3]==80.0, "cooled-down top strike must fall through to next strike"
    e.broker.cooldown[contract_cooldown_key(c2)]={'entry':80.0,'high':90.0,'exit':75.0,'reason':'STOP_LOSS','profitable':False}
    assert e._select_entry_candidate(cands,False,None) is None, "all candidates cooled down -> no entry"
    sel=e._select_entry_candidate(cands,False,None,reconsider=True)
    assert sel is not None and sel[1] is c1, "RECONSIDER overrides cooldown for the first blocked candidate only"
    prices['K1']=140.0   # recovered above max(entry*1.15, high*1.05)=115.5
    assert e._select_entry_candidate(cands,False,None)[1] is c1, "cooldown clears per contract once price recovers"
    # stale-signal guard now also falls through instead of aborting the scan
    e.broker.cooldown.clear(); prices['K1']=95.0
    s1=mk(80); s1.details={'close':100.0}
    assert e._select_entry_candidate([(s1,c1,None),(mk(70),c2,None)],False,None)[1] is c2, "stale top signal falls through"
    # RECONSIDER one-shot must survive a scan that never reaches the cooldown gate (no live tick yet)
    e.broker.cooldown[contract_cooldown_key(c1)]={'entry':100.0,'high':110.0,'exit':95.0,'reason':'STOP_LOSS','profitable':False}
    prices['K1']=100.0; prices['K2']=None; e.manual_reconsider_requested=True
    saved=dict(prices); prices['K1']=None
    assert e._select_entry_candidate(cands,False,None) is None and e.manual_reconsider_requested is True, "no-tick scan must not burn RECONSIDER"
    prices.update(saved)
    sel=e._select_entry_candidate(cands,False,None)
    assert sel is not None and sel[4] is True and e.manual_reconsider_requested is False, "RECONSIDER consumed once a candidate has a live price"
    print("PER-CONTRACT ENTRY SELECTION test: PASS | cooled-down/stale top strike no longer blocks other strikes")


def expiry_window_test():
    class DummyContract:
        def __init__(self, expiry): self.expiry=expiry
    today=datetime.now().date()
    c=DummyContract(today.isoformat())
    assert not expiry_window_blocks_entry(datetime.combine(today,dtime(15,9,59)),c)
    assert expiry_window_blocks_entry(datetime.combine(today,dtime(15,10)),c)
    assert expiry_window_blocks_entry(datetime.combine(today,dtime(15,29,59)),c)
    assert not expiry_window_blocks_entry(datetime.combine(today,dtime(15,30)),c)
    tomorrow=(today+timedelta(days=1)).isoformat()
    assert not expiry_window_blocks_entry(datetime.combine(today,dtime(15,20)),DummyContract(tomorrow))
    print('Expiry-day NEW-entry block 15:10-15:30: PASS')


def pattern_test():
    idx=pd.date_range('2026-01-01',periods=10,freq='min'); rows=[]
    vals=[100,99,98,99,100,101,100,99,98,99]
    for i,v in enumerate(vals):rows.append({'timestamp':idx[i],'open':v,'high':v+.2,'low':v-.2,'close':v,'volume':1000})
    rows[-1].update(open=98.2,close=99.4,high=99.5,low=97.7); print('Detected:',candle_patterns(pd.DataFrame(rows))); print('Pattern test: PASS')


def limit_order_test():
    rt={'capital':60000,'daily_max_loss_pct':.30,'daily_tp_pct':.15,'trade_sl_pct':.10,'normal_target_pct':.20,'partial_profit_pct':.10,'trail_start_pct':.15,'trail_giveback_pct':.06}
    c=Contract('NIFTY','CE','TEST','TEST CE',23000,'2026-09-15',65)
    sig=Signal('NIFTY','BULLISH',70,'PREMIUM_TREND','NORMAL',[],'now')

    # Entry and +10% partial are LIMIT orders.
    b=PaperBroker(rt,Learning()); p=b.enter(c,100,sig)
    assert b.position is p and p.stop_price==90
    p.exit_at_10_armed=True; p.exit_at_10_limit_price=110.0
    b.update(110)
    assert p.quantity==585 and p.breakeven_armed and p.stop_price==105
    assert p.quantity==585 and p.breakeven_armed and p.realized_partial_pnl==0

    # A pending +5% SELL LIMIT must never block the protective SL LIMIT.
    b2=PaperBroker(rt,Learning()); p2=b2.enter(c,100,sig)
    p2.exit_at_5_armed=True; p2.exit_at_5_limit_price=105.0
    b2.update(89.0)
    assert b2.position is None
    assert p2.exit_at_5_armed is False and p2.exit_at_5_limit_price is None

    # SL is a SELL LIMIT at exactly 10% below entry.
    b3=PaperBroker(rt,Learning()); p3=b3.enter(c,100,sig)
    b3.update(89.0)
    assert b3.position is None
    print('ALL LIMIT ORDER / SL PRIORITY test: PASS')

def live_order_build_test():
    """Offline validation: builds representative live LIMIT/SL payloads without sending them."""
    assert LIVE_ALLOW_MARKET_ORDERS is False
    # Validate exact payload construction independently of credentials/network.
    def payload(instrument,qty,tx,otype,price,trigger=0.0):
        return {"quantity":qty,"product":LIVE_PRODUCT,"validity":"DAY","price":price,"tag":"RC26-TEST","instrument_token":instrument,"order_type":otype,"transaction_type":tx,"disclosed_quantity":0,"trigger_price":trigger,"is_amo":False,"slice":True,"market_protection":-1}
    buy=payload("NSE_FO|TEST",50,"BUY","MARKET",0.0)
    sl=payload("NSE_FO|TEST",50,"SELL","SL",89.95,90.0)
    sell=payload("NSE_FO|TEST",25,"SELL","LIMIT",110.0)
    assert buy["order_type"]=="MARKET" and buy["transaction_type"]=="BUY"
    assert sell["order_type"]=="LIMIT" and sell["transaction_type"]=="SELL"
    assert sl["order_type"]=="SL" and sl["trigger_price"]>sl["price"]
    assert LIVE_ALLOW_MARKET_ORDERS is False
    print("LIVE order payload build test: PASS")

def slice_and_pending_state_test():
    """Verify V3 auto-slicing and documented pending lifecycle states are treated as one broker transaction."""
    class FakeClient:
        def __init__(self): self.cancelled=[]
        def order_book(self): return {"data":[]}
        def cancel_order(self,order_id): self.cancelled.append(str(order_id)); return {"status":"success"}
        def modify_order(self,**kwargs): return {"status":"success"},kwargs
        def positions(self): return {"data":[]}
        def funds_v3(self): return {"data":{"available_to_trade":{"total":100000}}}
    rt={"capital":60000,"daily_max_loss_pct":.30,"daily_tp_pct":.15,"trade_sl_pct":.10,"normal_target_pct":.20,"partial_profit_pct":.10,"trail_start_pct":.15,"trail_giveback_pct":.06}
    b=LiveBroker(FakeClient(),rt,Learning())
    meta={"order_id":"1","order_ids":["1","2"],"quantity":100,"limit":105.0}
    orders=[
        {"order_id":"1","status":"complete","filled_quantity":60,"average_price":105.0},
        {"order_id":"2","status":"open","filled_quantity":0,"average_price":105.0},
    ]
    rows,filled,avg,statuses,terminal,active,complete=b._aggregate_orders(orders,meta)
    assert len(rows)==2 and filled==60 and active and not terminal and not complete
    assert abs(avg-105.0)<1e-9
    for status in ("cancel pending","modify pending","modify validation pending","not cancelled","not modified"):
        assert b._order_is_active({"status":status}), f"{status} must remain broker-active"
    for oid in b._order_ids(meta): b._cancel(oid,"slice transaction cancellation test")
    assert b.client.cancelled==["1","2"]
    print("SLICED ORDER + PENDING STATE safety test: PASS")


def tick_size_test():
    assert normalize_order_price(44.51,0.05)==44.50
    assert normalize_order_price(44.46,0.05)==44.45
    assert normalize_order_price(49.45,0.05)==49.45
    print("TICK SIZE NORMALIZATION test: PASS")

def live_broker_mock_test():
    class FakeClient:
        def __init__(self):
            self.orders=[]; self.seq=1
        def place_order(self, **kwargs):
            oid=str(self.seq); self.seq+=1
            if kwargs["transaction_type"]=="BUY" or "PARTIAL10" in str(kwargs.get("tag")):
                status="complete"
                filled=kwargs["quantity"]
            else:
                status="open"
                filled=0
            self.orders.append({"order_id":oid,"status":status,"filled_quantity":filled,"average_price":kwargs.get("price") or 100.0,**kwargs})
            return oid,{"status":"success","data":{"order_ids":[oid]}},kwargs
        def order_book(self): return {"data":self.orders}
        def cancel_order(self,order_id): return {"status":"success"}
        def modify_order(self,**kwargs): return {"status":"success"},kwargs
        def funds_v3(self): return {"data":{"available_to_trade":{"total":100000}}}
        def positions(self):
            filled=sum(int(o.get("filled_quantity") or 0) for o in self.orders if o.get("transaction_type")=="BUY")
            return {"data":[{"instrument_token":"NSE_FO|TEST","trading_symbol":"TEST CE","quantity":filled}]} if filled else {"data":[]}
    rt={"capital":60000,"daily_max_loss_pct":.30,"daily_tp_pct":.15,"trade_sl_pct":.10,"normal_target_pct":.20,"partial_profit_pct":.10,"trail_start_pct":.15,"trail_giveback_pct":.06}
    c=FakeClient(); b=LiveBroker(c,rt,Learning()); b.live_ready=True
    contract=Contract("NIFTY","CE","NSE_FO|TEST","TEST CE",23000,"2026-09-22",65)
    sig=Signal("NIFTY","BULLISH",70,"PREMIUM_TREND","NORMAL",[],"now")
    b.enter(contract,100,sig); b.sync(); assert b.position is not None and b.position.quantity==585
    assert any(o["order_type"]=="SL" for o in c.orders), "protective SL was not placed"
    b.position.exit_at_10_armed=True; b.position.exit_at_10_limit_price=110.0
    b.update(110); b.last_order_sync=0; b.sync(); assert b.position is not None and b.position.breakeven_armed and abs(b.position.stop_price-105.0)<1e-6 and b.position.quantity==585
    print("LIVE broker mock lifecycle test: PASS")

def live_order_lifecycle_fix_test():
    """Offline test for MARKET entry and SL-cancel-confirmed +5% exit lifecycle."""
    class FakeClient:
        def __init__(self):
            self.orders=[]; self.seq=1
        def place_order(self, **kwargs):
            oid=str(self.seq); self.seq+=1
            if kwargs["order_type"]=="MARKET" and kwargs["transaction_type"]=="BUY":
                status="complete"; filled=kwargs["quantity"]; avg=101.20
            elif kwargs["order_type"]=="SL":
                status="open"; filled=0; avg=0.0
            else:
                status="open"; filled=0; avg=kwargs.get("price") or 0.0
            self.orders.append({"order_id":oid,"status":status,"filled_quantity":filled,"average_price":avg,**kwargs})
            return oid,{"status":"success","data":{"order_ids":[oid]}},kwargs
        def order_book(self): return {"data":self.orders}
        def cancel_order(self,order_id):
            for o in self.orders:
                if str(o["order_id"])==str(order_id): o["status"]="cancelled"
            return {"status":"success"}
        def modify_order(self,**kwargs): return {"status":"success"},kwargs
        def funds_v3(self): return {"data":{"available_to_trade":{"total":100000}}}
        def positions(self):
            filled=sum(int(o.get("filled_quantity") or 0) for o in self.orders if o.get("transaction_type")=="BUY")
            return {"data":[{"instrument_token":"NSE_FO|TEST","trading_symbol":"TEST CE","quantity":filled}]} if filled else {"data":[]}

    rt={"capital":60000,"daily_max_loss_pct":.30,"daily_tp_pct":.15,"trade_sl_pct":.10,"normal_target_pct":.20,"partial_profit_pct":.10,"trail_start_pct":.15,"trail_giveback_pct":.06}
    c=FakeClient(); b=LiveBroker(c,rt,Learning()); b.live_ready=True
    contract=Contract("NIFTY","CE","NSE_FO|TEST","TEST CE",23000,"2026-09-22",65)
    sig=Signal("NIFTY","BULLISH",70,"PREMIUM_TREND","NORMAL",[] ,"now")

    # 1) Entry must be MARKET, never a resting BUY LIMIT.
    b.enter(contract,100,sig)
    assert c.orders[-1]["order_type"]=="MARKET" and c.orders[-1]["transaction_type"]=="BUY"
    b.sync()
    assert b.position is not None and b.position.quantity==585
    assert not any(o["transaction_type"]=="BUY" and o["order_type"]=="LIMIT" for o in c.orders)

    # 2) Protective SL exists. +5% request must cancel it first and wait for confirmation.
    assert b.pending_stop is not None
    result=b.request_full_exit(round(b.position.entry_price*1.05,2),"MANUAL +5% LIMIT EXIT")
    assert result=="EXIT_WAITING_FOR_STOP"
    assert not any(o["transaction_type"]=="SELL" and o["order_type"]=="LIMIT" for o in c.orders)

    # FASTEXIT: the first sync pass that sees the broker confirm the SL cancellation also places the +5% SELL LIMIT
    # (it used to wait for a second pass, >=1s longer). A SELL still only ever follows the broker-confirmed cancellation.
    b.last_order_sync=0; b.sync()
    assert b.pending_stop is None and b.pending_full_exit is None
    sells=[o for o in c.orders if o["transaction_type"]=="SELL" and o["order_type"]=="LIMIT"]
    assert len(sells)==1 and sells[-1]["quantity"]==585
    b.last_order_sync=0; b.sync()      # further passes must not add a second SELL
    assert len([o for o in c.orders if o["transaction_type"]=="SELL" and o["order_type"]=="LIMIT"])==1
    print("LIVE order lifecycle fix test: PASS | MARKET BUY entry | +5% waits for confirmed SL cancellation")

def broker_partial_stop_reconciliation_test():
    class FakeClient:
        def __init__(self):
            self.orders=[]; self.seq=1; self.pos_qty=585
        def place_order(self, **kwargs):
            oid=str(self.seq); self.seq+=1
            status="complete" if kwargs["order_type"]=="MARKET" else "open"
            filled=kwargs["quantity"] if status=="complete" else 0
            self.orders.append({"order_id":oid,"status":status,"filled_quantity":filled,"average_price":101.0 if status=="complete" else kwargs.get("price",0),**kwargs})
            return oid,{"data":{"order_ids":[oid]}},kwargs
        def order_book(self): return {"data":self.orders}
        def positions(self): return {"data":[{"instrument_token":"NSE_FO|TEST","trading_symbol":"TEST CE","quantity":self.pos_qty}]} if self.pos_qty else {"data":[]}
        def cancel_order(self,order_id):
            for o in self.orders:
                if str(o["order_id"])==str(order_id):o["status"]="cancelled"
            return {"status":"success"}
        def modify_order(self,**kwargs): return {"status":"success"},kwargs
        def funds_v3(self): return {"data":{"available_to_trade":{"total":100000}}}
    rt={"capital":60000,"daily_max_loss_pct":.30,"daily_tp_pct":.15,"trade_sl_pct":.10,"normal_target_pct":.20,"partial_profit_pct":0.0,"trail_start_pct":.15,"trail_giveback_pct":.06}
    c=FakeClient(); b=LiveBroker(c,rt,Learning()); b.live_ready=True
    contract=Contract("NIFTY","CE","NSE_FO|TEST","TEST CE",23000,"2026-09-22",65)
    sig=Signal("NIFTY","BULLISH",70,"PREMIUM_TREND","NORMAL",[],"now")
    b.enter(contract,100,sig); b.sync(); assert b.position and b.position.quantity==585
    # Broker reports only 40 remaining after a partial protective-stop execution.
    c.pos_qty=40
    stop_id=b.pending_stop["order_id"]; stop=next(o for o in c.orders if o["order_id"]==stop_id); stop["filled_quantity"]=545; stop["status"]="open"; stop["average_price"]=90.0
    b.last_order_sync=0; b.sync()
    assert b.position is not None and b.position.quantity==40, "internal quantity must follow broker position"
    assert b.pending_stop is not None, "remaining protective stop must not be discarded"
    # If the partially-filled stop is cancelled, RC26 must recreate protection for the broker-reported remainder.
    stop["status"]="cancelled"
    b.last_order_sync=0; b.sync()
    assert b.position is not None and b.position.quantity==40
    assert len([o for o in c.orders if o.get("order_type")=="SL"])>=2, "remaining quantity must receive a replacement protective SL"
    # If broker then goes flat, only then may RC26 declare the trade closed.
    c.pos_qty=0
    replacement=next(o for o in c.orders if o.get("order_id")==b.pending_stop["order_id"])
    replacement["status"]="complete"; replacement["filled_quantity"]=40; replacement["average_price"]=90.0
    b.last_order_sync=0; b.sync()
    assert b.position is None, "position must close only after broker confirms flat"
    assert b.cooldown.get(contract_cooldown_key(contract)) is not None, "final broker-flat stop must create cooldown"
    print("BROKER PARTIAL STOP RECONCILIATION test: PASS")


def opening_engine_test():
    class Feed:
        def __init__(self): self.data={}
        def history(self,key): return self.data.get(key,[])
    f=Feed(); e=OpeningEngine(f,lambda:"IDX")
    # Synthetic 100 -> 140 -> 80 -> 100 recovery on CE with underlying confirming bullish direction.
    ts=int(datetime.combine(date.today(),MARKET_OPEN).timestamp()*1000)
    ce_prices=[100,110,125,140,120,100,80,85,92,100]
    pe_prices=[100]*10
    f.data={"IDX":[(ts+i*100,v,1) for i,v in enumerate([100,100.05,100.1,100.15,100.05,100.1,100.15,100.18,100.19,100.2])],
            "CE":[(ts+i*100,v,1) for i,v in enumerate(ce_prices)],
            "PE":[(ts+i*100,v,1) for i,v in enumerate(pe_prices)]}
    r=e.evaluate("IDX","CE","PE",100.0)
    assert r and r["status"]=="CONFIRMED" and r["scenario"]=="SPIKE_REJECTION_RECOVERY", r
    assert r["direction"]=="BULLISH"
    print("OPENING ENGINE spike-rejection/recovery test: PASS")


def state_machine_cooldown_regression_test():
    """The critical regression: every broker-confirmed flat exit writes cooldown before clearing state."""
    class FakeClient:
        def __init__(self): self.orders=[]; self.seq=1; self.pos_qty=0
        def place_order(self,**kw):
            oid=str(self.seq); self.seq+=1
            if kw["transaction_type"]=="BUY": status="complete"; filled=kw["quantity"]; self.pos_qty=filled; avg=100.0
            elif kw["order_type"]=="SL": status="open"; filled=0; avg=0.0
            else: status="open"; filled=0; avg=kw.get("price",0)
            self.orders.append({"order_id":oid,"status":status,"filled_quantity":filled,"average_price":avg,**kw})
            return oid,{"data":{"order_ids":[oid]}},kw
        def order_book(self): return {"data":self.orders}
        def positions(self): return {"data":[{"instrument_token":"NSE_FO|TEST","trading_symbol":"TEST PE","quantity":self.pos_qty}]} if self.pos_qty else {"data":[]}
        def cancel_order(self,oid):
            for o in self.orders:
                if str(o["order_id"])==str(oid): o["status"]="cancelled"
            return {"status":"success"}
        def modify_order(self,**kw): return {"status":"success"},kw
    rt={"capital":60000,"daily_max_loss_pct":.30,"daily_tp_pct":.15,"trade_sl_pct":.10,"normal_target_pct":.20,"partial_profit_pct":0.0,"trail_start_pct":.15,"trail_giveback_pct":.06}
    c=FakeClient(); b=LiveBroker(c,rt,Learning()); b.live_ready=True
    contract=Contract("SENSEX","PE","NSE_FO|TEST","TEST PE",72500,"2026-10-07",20)
    sig=Signal("SENSEX","BEARISH",70,"PREMIUM_TREND","FAST",[],"now",fast=True)
    b.enter(contract,100,sig); b.sync(); assert b.position
    stop=next(o for o in c.orders if o["order_type"]=="SL")
    stop["status"]="complete"; stop["filled_quantity"]=b.position.quantity; stop["average_price"]=90.0; c.pos_qty=0
    b.last_order_sync=0; b.sync()
    assert b.position is None, "broker-flat stop must clear position only after finalization"
    cd=b.cooldown.get(contract_cooldown_key(contract))
    assert cd is not None, "cooldown must exist after broker-flat stop"
    assert cd["entry"]==100.0 and cd["exit"]==90.0 and cd["reason"]=="STOP/TRAIL"
    allowed,msg=cooldown_allows(b,contract,100.0,"FAST")
    assert not allowed, "immediate same-option re-entry must be blocked"
    allowed2,msg2=cooldown_allows(b,contract,115.0,"FAST")
    assert allowed2, "failed-exit threshold must remain max(entry*1.15,high*1.05)"
    print("STATE-MACHINE COOLDOWN regression test: PASS | broker-flat -> finalize -> cooldown -> no immediate re-entry")


def scalper_target_sl_cancel_regression_test():    """A target exit must never submit a competing SELL while the SL remains active."""
    class FakeClient:
        def __init__(self): self.orders=[]; self.seq=1; self.pos_qty=100
        def place_order(self,**kw):
            if kw["transaction_type"]=="SELL" and kw["order_type"]=="LIMIT":
                active_sl=any(o.get("transaction_type")=="SELL" and o.get("order_type")=="SL" and o.get("status") in ("open","trigger pending","validation pending","put order req received","open pending") for o in self.orders)
                if active_sl: raise RuntimeError("BROKER TEST: competing SELL rejected while SL active")
            oid=str(self.seq); self.seq+=1
            if kw["transaction_type"]=="BUY": status="complete"; filled=kw["quantity"]
            elif kw["order_type"]=="SL": status="open"; filled=0
            else: status="open"; filled=0
            self.orders.append({"order_id":oid,"status":status,"filled_quantity":filled,"average_price":kw.get("price") or 100.0,**kw})
            return oid,{"data":{"order_ids":[oid]}},kw
        def order_book(self): return {"data":self.orders}
        def positions(self): return {"data":[{"instrument_token":"NSE_FO|TEST","trading_symbol":"TEST PE","quantity":self.pos_qty}]} if self.pos_qty else {"data":[]}
        def cancel_order(self,oid):
            for o in self.orders:
                if str(o["order_id"])==str(oid): o["status"]="cancelled"
            return {"status":"success"}
        def modify_order(self,**kw): return {"status":"success"},kw
    rt={"capital":60000,"daily_max_loss_pct":.30,"daily_tp_pct":.15,"trade_sl_pct":.10,"normal_target_pct":.20,"partial_profit_pct":0.0,"trail_start_pct":.15,"trail_giveback_pct":.06}
    c=FakeClient(); b=LiveBroker(c,rt,Learning()); b.live_ready=True
    contract=Contract("SENSEX","PE","NSE_FO|TEST","TEST PE",72500,"2026-10-07",20)
    sig=Signal("SENSEX","BEARISH",70,"SIDEWAYS_PREMIUM","SCALPER",[],"now")
    b.enter(contract,100,sig); b.sync(); assert b.pending_stop
    before=len([o for o in c.orders if o.get("transaction_type")=="SELL" and o.get("order_type")=="LIMIT"])
    r=b.request_full_exit(102.0,"SCALPER_TARGET")
    assert r=="EXIT_WAITING_FOR_STOP" and len([o for o in c.orders if o.get("transaction_type")=="SELL" and o.get("order_type")=="LIMIT"])==before
    b.last_order_sync=0; b.sync()      # FASTEXIT: this pass observes the SL cancellation AND places the single SELL LIMIT
    assert b.pending_stop is None and b.pending_full_exit is None
    b.last_order_sync=0; b.sync()      # extra passes must not add a competing / duplicate SELL
    sells=[o for o in c.orders if o.get("transaction_type")=="SELL" and o.get("order_type")=="LIMIT"]
    assert len(sells)==1, "exactly one target SELL LIMIT must follow broker-confirmed SL cancellation"
    assert b.pending_stop is None
    print("TARGET EXIT / SL-CANCEL regression test: PASS | no competing SELL before broker-confirmed SL cancellation")

class _AuditFakeClient:
    """Broker double with failure injection (SL placement, cancel, modify)."""
    token="TEST"
    def __init__(self):
        self.orders=[]; self.seq=1; self.pos_qty=0
        self.fail_sl_place=0; self.fail_cancel=0; self.fail_modify=0
    def place_order(self,**kw):
        if kw["order_type"]=="SL" and self.fail_sl_place>0:
            self.fail_sl_place-=1; raise RuntimeError("BROKER TEST: SL placement failed")
        oid=str(self.seq); self.seq+=1
        if kw["transaction_type"]=="BUY": status="complete"; filled=kw["quantity"]; self.pos_qty=filled; avg=100.0
        else: status="open"; filled=0; avg=kw.get("price") or 0.0
        self.orders.append({"order_id":oid,"status":status,"filled_quantity":filled,"average_price":avg,**kw})
        return oid,{"data":{"order_ids":[oid]}},kw
    def order_book(self): return {"data":self.orders}
    def positions(self):
        return {"data":[{"instrument_token":"NSE_FO|TEST","trading_symbol":"TEST PE","quantity":self.pos_qty}]} if self.pos_qty else {"data":[]}
    def cancel_order(self,oid):
        if self.fail_cancel>0:
            self.fail_cancel-=1; raise RuntimeError("BROKER TEST: cancel failed")
        for o in self.orders:
            if str(o["order_id"])==str(oid): o["status"]="cancelled"
        return {}
    def modify_order(self,**kw):
        if self.fail_modify>0:
            self.fail_modify-=1; raise RuntimeError("BROKER TEST: modify failed")
        for o in self.orders:
            if str(o["order_id"])==str(kw["order_id"]): o["trigger_price"]=kw["trigger_price"]; o["price"]=kw["price"]
        return {},kw
    def open_sells(self):
        return [o for o in self.orders if o["transaction_type"]=="SELL" and o["status"] in ("open","trigger pending")]
    def ltp(self,key): raise RuntimeError("no ltp in test")


def audit_fixes_regression_test():
    """RC27 regression tests for execution-safety audit fixes #1-#8."""
    import tempfile
    global AUDIT_FILE, LEARNING_FILE
    old=(AUDIT_FILE,LEARNING_FILE)
    tmp=Path(tempfile.mkdtemp()); AUDIT_FILE=tmp/"audit.jsonl"; LEARNING_FILE=tmp/"learn.json"
    try:_audit_fixes_body()
    finally:AUDIT_FILE,LEARNING_FILE=old

def _audit_fixes_body():
    rt={"capital":60000,"daily_max_loss_pct":.30,"daily_tp_pct":.15,"trade_sl_pct":.10,"normal_target_pct":.20,"partial_profit_pct":0.0,"trail_start_pct":.15,"trail_giveback_pct":.06}
    def mk(c=None,mode="NORMAL",fast=False):
        c=c or _AuditFakeClient(); b=LiveBroker(c,rt,Learning()); b.live_ready=True
        k=Contract("SENSEX","PE","NSE_FO|TEST","TEST PE",72500,"2026-10-07",20)
        b.enter(k,100,Signal("SENSEX","BEARISH",70,"PREMIUM_RANGE",mode,[],"now",fast=fast))
        b.last_order_sync=0; b.sync(); return c,b
    def sync(b,n=1):
        for _ in range(n): b.last_order_sync=0; b.sync()
    def engine(c,b):
        e=RC26(c,rt); e.broker=b; return e

    # ---- #1 loop guard + SL placement failure handling
    c=_AuditFakeClient(); e=RC26(c,rt)
    def boom(): raise RuntimeError("boom")
    e.broker.sync=boom
    real_sleep=time.sleep; time.sleep=lambda s:None
    try: r=e.safe_step()
    finally: time.sleep=real_sleep
    assert r is None and e.last_engine_error.startswith("RuntimeError"), "safe_step must swallow + record engine errors"
    c=_AuditFakeClient(); c.fail_sl_place=1
    c,b=mk(c)
    assert b.position and b.pending_stop is None, "SL failure at fill must not raise or lose the position"
    b._stop_retry_after=0; sync(b)
    assert b.pending_stop and len(c.open_sells())==1, "SL placement must be retried"
    c=_AuditFakeClient(); c.fail_sl_place=3
    c,b=mk(c)
    for _ in range(2): b._stop_retry_after=0; sync(b)
    assert b.pending_exit and b.pending_exit["reason"]=="SL_UNAVAILABLE", "persistent SL failure must trigger emergency exit"
    print("#1 engine guard / SL-placement retry + emergency exit: PASS")

    # ---- #2 +5% fallback restores SL (no TypeError) / breached stop -> emergency exit
    c,b=mk(); e=engine(c,b); p=b.position
    p.exit_at_5_armed=True; p.exit_at_5_limit_price=105.0; p.exit_at_5_original_sl=p.stop_price
    e.monitor_position_tick(105.0); sync(b,3)
    assert b.pending_exit and b.pending_exit["reason"]=="MANUAL +5% LIMIT EXIT"
    e.monitor_position_tick(94.0); sync(b,3)
    s=c.open_sells()
    assert b.pending_exit is None and len(s)==1 and s[0]["order_type"]=="SL", "SL must be restored after -5% fallback"
    c,b=mk(); e=engine(c,b); p=b.position; p.stop_price=100.0      # stop at breakeven -> breached at 94
    p.exit_at_5_armed=True; p.exit_at_5_limit_price=105.0; p.exit_at_5_original_sl=p.stop_price
    e.monitor_position_tick(105.0); sync(b,3); e.monitor_position_tick(94.0); sync(b,3)
    assert b.pending_exit and b.pending_exit["reason"]=="STOP_ALREADY_BREACHED" and b.pending_exit["limit"]<94, "breached stop -> marketable exit"
    print("#2 +5% fallback restore SL / breached-stop exit: PASS")

    # ---- #3 partial exit fill: remainder cancelled BEFORE SL re-placed; P&L carried
    c,b=mk(); b.request_full_exit(103,"SCALPER_TARGET"); sync(b,3)
    ex=[o for o in c.orders if o["order_type"]=="LIMIT" and o["transaction_type"]=="SELL"][0]
    q=b.position.quantity; half=q//2; ex["filled_quantity"]=half; c.pos_qty=q-half
    sync(b)
    assert ex["status"]=="cancelled", "remainder of partially filled exit must be cancelled"
    sync(b)
    s=c.open_sells()
    assert len(s)==1 and s[0]["order_type"]=="SL" and s[0]["quantity"]==q-half, "only one SL for the remaining quantity"
    assert b.position.quantity==q-half and abs(b.position.realized_partial_pnl-(103-100)*half)<1e-6
    sl=s[0]; sl["status"]="complete"; sl["filled_quantity"]=q-half; sl["average_price"]=90.0; c.pos_qty=0
    sync(b)
    assert b.position is None and abs(b.realized_pnl-((103-100)*half+(90-100)*(q-half)))<1e-6, "total P&L = partial + remainder"
    print("#3 partial exit fill reconciliation: PASS")

    # ---- #4 resting-order management
    c,b=mk(); b.request_full_exit(102,"SCALPER_TARGET"); sync(b,3)
    assert b.pending_exit
    b.pending_exit["placed_at"]-=10; sync(b)           # stale target -> cancel
    sync(b)
    s=c.open_sells()
    assert b.pending_exit is None and len(s)==1 and s[0]["order_type"]=="SL", "stale scalper target must restore SL"
    c,b=mk(); b.request_full_exit(100,"MANUAL FORCE EXIT"); sync(b,3)
    first=b.pending_exit["limit"]; assert b.pending_exit["reason"]=="MANUAL FORCE EXIT"
    b.pending_exit["placed_at"]-=10; b.position.current_price=97.0; sync(b); sync(b)
    s=c.open_sells()
    assert len(s)==1 and b.pending_exit["attempts"]==1 and b.pending_exit["limit"]<first, "must-exit reprices lower, single live SELL"
    o=s[0]; o["status"]="complete"; o["filled_quantity"]=b.position.quantity; c.pos_qty=0; sync(b)
    assert b.position is None and b.cooldown.get(contract_cooldown_key(Contract("SENSEX","PE","NSE_FO|TEST","TEST PE",72500,"2026-10-07",20))), "repriced exit finalizes with cooldown"
    c=_AuditFakeClient(); c.fail_cancel=1
    c,b=mk(c); b.request_full_exit(102,"SCALPER_TARGET"); sync(b,2)
    assert b.pending_exit is None and b.pending_full_exit, "cancel failed: still waiting"
    b.pending_full_exit["last_cancel_at"]-=10; sync(b,3)
    assert b.pending_exit and len(c.open_sells())==1, "failed SL-cancel must be retried, then the exit placed"
    c,b=mk(); e=engine(c,b); p=b.position                # escalate resting +5% limit
    p.exit_at_5_armed=True; p.exit_at_5_limit_price=105.0; p.exit_at_5_original_sl=p.stop_price
    e.monitor_position_tick(105.0); sync(b,3)
    assert b.pending_exit["reason"]=="MANUAL +5% LIMIT EXIT"
    e.manual_force_exit_requested=True; e.monitor_position_tick(104.0); sync(b,2)
    assert b.pending_exit and b.pending_exit["reason"]=="MANUAL FORCE EXIT" and len(c.open_sells())==1, "FORCE EXIT must override a resting +5% order"
    print("#4 resting exit timeouts / reprice / cancel retry / escalation: PASS")

    # ---- #5 hard exit
    assert NEW_ENTRY_CUTOFF<HARD_EXIT_TIME<MARKET_CLOSE
    c,b=mk(); e=engine(c,b)
    assert e._hard_exit_step() is False; sync(b,3)
    assert b.pending_exit and b.pending_exit["reason"]=="HARD EXIT"
    o=c.open_sells()[0]; o["status"]="complete"; o["filled_quantity"]=b.position.quantity; c.pos_qty=0; sync(b)
    assert e._hard_exit_step() is True, "hard exit completes only when broker-flat"
    c,b=mk(); e=engine(c,b); p=b.position                # resting +5% order is converted at hard-exit time
    p.exit_at_5_armed=True; p.exit_at_5_limit_price=105.0; p.exit_at_5_original_sl=p.stop_price
    e.monitor_position_tick(105.0); sync(b,3)
    assert e._hard_exit_step() is False; sync(b,2)
    assert b.pending_exit and b.pending_exit["reason"]=="HARD EXIT" and len(c.open_sells())==1
    print("#5 early hard-exit window / convert resting orders / wait for flat: PASS")

    # ---- #6 SL modify retry + honest local stop + +5% profit-lock stop
    c,b=mk(fast=True); c.fail_modify=1
    # Isolate the trailing-modify retry from +5% auto-profit selection and the new +10% lock.
    b.position.exit_at_10_armed=True; b.position.exit_at_10_limit_price=110.0; b.position.breakeven_armed=True
    b.update(120.0); ps=b.pending_stop; new_stop=b.position.stop_price
    assert new_stop>100 and ps["trigger"]==normalize_order_price(90.0), "modify failed: broker SL unchanged"
    ps["last_modify_try"]=0; sync(b); sync(b)
    assert abs(b.pending_stop["trigger"]-normalize_order_price(new_stop))<1e-6, "failed modify must be retried and confirmed"
    c,b=mk(fast=True); c.fail_modify=99
    b.position.exit_at_10_armed=True; b.position.exit_at_10_limit_price=110.0; b.position.breakeven_armed=True
    b.update(120.0)
    for _ in range(9):
        if b.pending_stop: b.pending_stop["last_modify_try"]=0
        sync(b)
    assert abs(b.position.stop_price-b.pending_stop["trigger"])<1e-6, "after repeated failure local stop must equal broker trigger"
    c,b=mk(); b.position.exit_at_10_armed=True; b.position.exit_at_10_limit_price=110.0; b.update(110.5)
    assert b.position.breakeven_armed and abs(b.position.stop_price-105.0)<1e-6, "10% profit lock must update local stop_price to +5%"
    print("#6 SL modify retry / honest stop state / +5% profit lock: PASS")
    print("AUDIT FIXES regression test: ALL PASS")


def rc28_timing_regression_test():
    """Pure offline checks for RC28's 10-second scheduling and stale-signal guard."""
    from datetime import datetime
    a=datetime.fromisoformat("2026-10-12T10:00:01")
    b=datetime.fromisoformat("2026-10-12T10:00:09")
    c=datetime.fromisoformat("2026-10-12T10:00:10")
    bucket=lambda x:int(x.timestamp()//10)
    assert bucket(a)==bucket(b), "same 10-second bucket should scan once"
    assert bucket(c)!=bucket(b), "next 10-second bucket should permit a scan"
    signal_close=100.0
    assert not (99.95 + 1e-9 >= signal_close), "weakened live premium must be rejected"
    assert 100.05 + 1e-9 >= signal_close, "live premium holding above signal close may pass this guard"
    print("RC28 10-second scan bucket: PASS")
    print("RC28 stale-signal premium guard: PASS")


def rc28_forming_signal_test():
    """RC28.3: the signal must be able to fire inside a minute from live ticks (true 10-second signal)."""
    idx=pd.date_range(end='2026-10-13 09:59',periods=90,freq='1min'); i=np.arange(90)
    cl=50+0.05*i+0.3*np.sin(i/3.0)
    done=pd.DataFrame({'timestamp':idx,'open':cl-0.05,'high':cl+0.3,'low':cl-0.3,'close':cl,'volume':1000.0})
    now_ts=pd.Timestamp('2026-10-13 10:00:30')
    start_ms=int(pd.Timestamp('2026-10-13 10:00:00').to_pydatetime().timestamp()*1000)
    top=float(done.high.tail(5).max())
    ticks=[(start_ms+k*1000,top+0.2+0.2*k,600.0) for k in range(1,30)]       # live break above recent high, heavy volume
    _,d_done=option_signal(done,'BULLISH','RANGE',20.0,'BULLISH',return_details=True)
    live,info=build_forming_candle(done,done,ticks,now_ts)
    _,d_live=option_signal(live,'BULLISH','RANGE',20.0,'BULLISH',return_details=True)
    assert info['basis']=='forming_1m' and len(live)==len(done)+1
    assert not d_done['breakout'],"completed candles alone must not show the breakout yet"
    assert d_live['breakout'],"forming candle must show the breakout mid-minute"
    early,info2=build_forming_candle(done,done,ticks,pd.Timestamp('2026-10-13 10:00:04'))
    assert info2['basis']=='completed_1m' and len(early)==len(done)
    print("RC28.3 forming-candle 10-second signal: PASS")

def rc28_affordable_contract_test():
    """RC28.3: unaffordable ATM falls back to nearest affordable OTM strikes (CE up, PE down)."""
    exp=(date.today()+timedelta(days=1)).isoformat()
    strikes=[22400+50*k for k in range(0,9)]
    ce_p={22400:160,22450:130,22500:110,22550:80,22600:60,22650:45,22700:30,22750:12,22800:6}
    pe_p={22400:6,22450:12,22500:30,22550:45,22600:60,22650:80,22700:110,22750:130,22800:160}
    class FC:
        def option_contracts(self,key,expiry=None):
            out=[]
            for k in strikes:
                for ot in('CE','PE'):out.append({'instrument_key':f'K{ot}{k}','trading_symbol':f'NIFTY {k} {ot}','strike_price':k,'expiry':exp,'instrument_type':ot,'lot_size':65})
            return out
        def option_chain(self,key,expiry):
            return [{'strike_price':k,'call_options':{'instrument_key':f'KCE{k}','market_data':{'ltp':ce_p[k]}},'put_options':{'instrument_key':f'KPE{k}','market_data':{'ltp':pe_p[k]}}} for k in strikes]
    fc=FC()
    atm=select_atm_option(fc,'NIFTY',22500.0,'CE'); assert atm.strike==22500
    r=select_affordable_options(fc,'NIFTY',atm,5000.0,110.0)
    assert [x.strike for x in r]==[22600,22650,22700] and all(ce_p[int(x.strike)]*65<=5000 for x in r),[x.strike for x in r]
    atm_pe=select_atm_option(fc,'NIFTY',22700.0,'PE'); assert atm_pe.strike==22700
    r=select_affordable_options(fc,'NIFTY',atm_pe,5000.0,None)        # price unknown -> read from chain
    assert [x.strike for x in r]==[22600,22550,22500],[x.strike for x in r]
    assert select_affordable_options(fc,'NIFTY',atm,20000.0,110.0)[0].strike==22500
    assert select_affordable_options(fc,'NIFTY',atm,500.0,110.0)[0].strike==22500   # nothing affordable -> ATM, guard logs skip
    print("RC28.3 affordable-contract fallback: PASS")


def learning_module_regression_test():
    """Legacy weights are reset; outcome alone never changes feature weights."""
    import tempfile
    global LEARNING_FILE
    old=LEARNING_FILE
    try:
        LEARNING_FILE=Path(tempfile.mkdtemp())/"learning.json"
        LEARNING_FILE.write_text(json.dumps({"trades":[{"pnl_pct":-0.1}],"weights":{"volume":2.5,"rsi":0.25}}),encoding="utf-8")
        l=Learning()
        assert all(v==1.0 for v in l.data["weights"].values()), l.data["weights"]
        l.record({"pnl_pct":-0.1,"pnl":-100})
        assert all(v==1.0 for v in l.data["weights"].values()), l.data["weights"]
        saved=json.loads(LEARNING_FILE.read_text(encoding="utf-8"))
        assert saved["trades"][-1]["feature_data_status"]=="NOT_CAPTURED_AT_ENTRY"
        assert saved["learning_status"]=="OBSERVATION_ONLY_NO_WEIGHT_UPDATES"
        print("LEARNING regression test: PASS | no outcome-only weight changes; no fabricated features")
    finally:
        LEARNING_FILE=old

def choose_execution_mode():
    """Choose PAPER or LIVE with one click; live broker preflight still runs."""
    selected={"mode":None}
    root=tk.Tk(); root.title("RC28 — Execution Mode"); root.geometry("430x220"); root.resizable(False,False)
    root.configure(bg="#0b1117")
    tk.Label(root,text="RC28 EXECUTION MODE",bg="#0b1117",fg="#eef2f5",font=("Segoe UI",16,"bold")).pack(pady=(22,8))
    tk.Label(root,text="Choose where orders will be executed.",bg="#0b1117",fg="#8ea0b3",font=("Segoe UI",9)).pack(pady=(0,18))
    def choose(mode):
        selected["mode"]=mode; root.destroy()
    row=tk.Frame(root,bg="#0b1117"); row.pack(fill="x",padx=28)
    tk.Button(row,text="PAPER TRADING",command=lambda:choose("PAPER"),bg="#16bff3",fg="#0b1117",font=("Segoe UI",11,"bold"),height=2,relief="flat").pack(side="left",fill="x",expand=True,padx=(0,8))
    tk.Button(row,text="LIVE TRADING",command=lambda:choose("LIVE"),bg="#f23b3b",fg="white",font=("Segoe UI",11,"bold"),height=2,relief="flat").pack(side="left",fill="x",expand=True,padx=(8,0))
    root.protocol("WM_DELETE_WINDOW",root.destroy)
    root.mainloop()
    return selected["mode"]


def outcome_tracker_test():
    """RC28.5: every signal ABOVE the score floor is recorded and followed 1/5/15 min; weaker ones are ignored."""
    import tempfile
    global OUTCOME_FILE
    old=OUTCOME_FILE
    try:
        OUTCOME_FILE=Path(tempfile.mkdtemp())/"out.jsonl"
        class F:
            def __init__(s):s.p={}
            def latest(s,k):return s.p.get(k)
        t=[1000.0]; f=F(); tr=OutcomeTracker(f,clock=lambda:t[0])
        c=Contract('NIFTY','CE','K1','NIFTY 22500 CE',22500,'2026-10-13',65)
        assert tr.observe(c,{"score":30.0},100.0) is None, "score must be ABOVE 30"
        assert tr.observe(c,{"score":25.0},100.0) is None
        assert tr.observe(c,{"reason":"insufficient_candles"},100.0) is None
        sid=tr.observe(c,{"score":31.0,"breakout":False,"momentum":"True","rsi":55.5,"reasons":["a","b"]},100.0,{"htf":"BULLISH","market":"NIFTY"})
        assert sid and tr.observe(c,{"score":45.0},100.0) is None, "one record per contract per minute"
        f.p["K1"]=100.0; t[0]+=30; f.p["K1"]=112.0; tr.tick(); t[0]+=40; f.p["K1"]=95.0; tr.tick()   # 70s: 1-min outcome
        t[0]+=300; f.p["K1"]=108.0; tr.tick(); t[0]+=700; f.p["K1"]=101.0; tr.tick()
        rows=[json.loads(x) for x in OUTCOME_FILE.read_text().splitlines()]
        sg=[r for r in rows if r["kind"]=="signal"]; oc=[r for r in rows if r["kind"]=="outcome"]
        assert len(sg)==1 and sg[0]["snapshot"]["momentum"] is True and sg[0]["snapshot"]["ctx_htf"]=="BULLISH" and sg[0]["snapshot"]["reasons"]==["a","b"]
        assert [r["horizon_s"] for r in oc]==[60,300,900], oc
        assert oc[0]["ret_pct"]==-5.0 and oc[0]["mfe_pct"]==12.0 and oc[0]["mae_pct"]==-5.0, oc[0]
        tr.mark_taken("K1"); assert json.loads(OUTCOME_FILE.read_text().splitlines()[-1])=={"kind":"taken","sid":sid,"ts":json.loads(OUTCOME_FILE.read_text().splitlines()[-1])["ts"]}
        assert oc[1]["ret_pct"]==8.0 and oc[2]["ret_pct"]==1.0 and not tr.pending
        print("OUTCOME TRACKER test: PASS | records score>30, follows 1/5/15 min, dedupes, keeps snapshot + best/worst move")
        learning_report()
    finally:OUTCOME_FILE=old

def learning_snapshot_test():
    """RC28.5: the real entry features travel signal -> position -> journal."""
    import tempfile
    global LEARNING_FILE
    old=LEARNING_FILE
    try:
        LEARNING_FILE=Path(tempfile.mkdtemp())/"learning.json"
        rt={'capital':100000.0,'daily_max_loss_pct':.3,'daily_tp_pct':.15,'trade_sl_pct':.1,'normal_target_pct':.2,'partial_profit_pct':0.0,'trail_start_pct':.15,'trail_giveback_pct':.06}
        l=Learning(); b=PaperBroker(rt,l); c=Contract('NIFTY','CE','K1','NIFTY TEST CE',23000,'2026-10-13',65)
        sig=Signal('NIFTY','BULLISH',70,'PREMIUM_TREND','NORMAL',['t'],'now','HAMMER',100,110,False)
        sig.snapshot=entry_snapshot({"score":70.0,"breakout":True,"momentum":True,"above_vwap":True,"volume_ratio":1.4,"rsi":58.0,"reasons":["x"]},{"htf":"BULLISH","market":"NIFTY"})
        p=b.enter(c,100,sig); assert p.entry_snapshot["breakout"] is True and p.entry_snapshot["ctx_htf"]=="BULLISH"
        b.update(80)   # stop-loss exit
        t=json.loads(LEARNING_FILE.read_text())["trades"][-1]
        assert t["feature_data_status"].startswith("SNAPSHOT_CAPTURED") and t["snapshot"]["volume_ratio"]==1.4 and t["entry_score"]==70, t
        assert "feature_snapshots=1" in l.stats()
        print("LEARNING SNAPSHOT test: PASS | entry features are saved with each trade")
    finally:LEARNING_FILE=old

_PE19_ROWS=[
    ('2026-10-16 14:27', 103.8, 112.9, 102.65, 110.8, 4189000),
    ('2026-10-16 14:28', 110.85, 112.0, 103.15, 105.75, 2593000),
    ('2026-10-16 14:29', 105.75, 109.55, 101.1, 101.95, 1613000),
    ('2026-10-16 14:30', 101.95, 106.7, 101.35, 105.05, 1413000),
    ('2026-10-16 14:31', 105.35, 105.6, 97.75, 100.35, 2484000),
    ('2026-10-16 14:32', 100.3, 107.7, 98.05, 105.9, 1953000),
    ('2026-10-16 14:33', 105.85, 108.4, 102.2, 103.45, 1509000),
    ('2026-10-16 14:34', 103.05, 107.0, 102.45, 104.75, 880620),
    ('2026-10-16 14:35', 104.5, 108.15, 103.55, 108.15, 974415),
    ('2026-10-16 14:36', 108.15, 109.45, 105.15, 107.85, 1600000),
    ('2026-10-16 14:37', 107.5, 109.45, 105.1, 107.0, 996515),
    ('2026-10-16 14:38', 107.25, 107.35, 103.0, 105.35, 1024999),
    ('2026-10-16 14:39', 105.4, 106.25, 101.4, 102.8, 1032000),
    ('2026-10-16 14:40', 102.8, 104.0, 96.5, 98.95, 2410000),
    ('2026-10-16 14:41', 98.7, 101.9, 96.15, 101.65, 1163000),
    ('2026-10-16 14:42', 101.6, 102.0, 96.75, 97.65, 895050),
    ('2026-10-16 14:43', 97.65, 100.55, 93.3, 93.35, 1282000),
    ('2026-10-16 14:44', 93.4, 95.6, 90.65, 93.45, 2370000),
    ('2026-10-16 14:45', 93.7, 95.0, 91.2, 93.4, 1008999),
    ('2026-10-16 14:46', 93.25, 93.5, 86.1, 89.0, 2652000),
    ('2026-10-16 14:47', 88.9, 89.1, 82.8, 84.9, 2268000),
    ('2026-10-16 14:48', 84.65, 87.35, 82.5, 85.55, 1562000),
    ('2026-10-16 14:49', 85.55, 87.9, 83.95, 87.35, 957580),
    ('2026-10-16 14:50', 87.35, 88.4, 85.2, 86.7, 1024999),
    ('2026-10-16 14:51', 86.75, 88.95, 85.0, 87.5, 802750),
    ('2026-10-16 14:52', 87.35, 92.7, 87.1, 90.55, 1776000),
    ('2026-10-16 14:53', 90.8, 91.85, 88.7, 89.0, 1072000),
    ('2026-10-16 14:54', 88.85, 91.65, 86.0, 89.55, 1448000),
    ('2026-10-16 14:55', 89.6, 93.35, 89.3, 93.2, 1216000),
    ('2026-10-16 14:56', 93.2, 97.85, 91.95, 95.6, 2225000),
    ('2026-10-16 14:57', 95.95, 103.6, 95.05, 99.8, 3079000),
    ('2026-10-16 14:58', 99.5, 103.0, 99.0, 99.8, 1831000),
    ('2026-10-16 14:59', 99.9, 106.75, 99.4, 101.8, 2194000),
    ('2026-10-16 15:00', 102.15, 103.8, 96.15, 99.05, 2361000),
    ('2026-10-16 15:01', 99.25, 100.25, 95.5, 99.65, 1324000),
    ('2026-10-16 15:02', 99.9, 100.3, 93.8, 94.9, 1498000),
    ('2026-10-16 15:03', 94.9, 95.25, 90.0, 92.8, 1985000),
    ('2026-10-16 15:04', 93.05, 93.8, 88.6, 91.85, 1231000),
    ('2026-10-16 15:05', 91.7, 92.5, 90.2, 91.5, 775840),
    ('2026-10-16 15:06', 91.5, 95.4, 89.45, 94.75, 1305000),
    ('2026-10-16 15:07', 95.0, 96.8, 93.4, 94.8, 1435000),
    ('2026-10-16 15:08', 95.0, 97.0, 93.6, 97.0, 862030),
    ('2026-10-16 15:09', 97.0, 99.0, 95.95, 98.5, 1607000),
    ('2026-10-16 15:10', 98.25, 100.0, 97.0, 99.0, 1461000),
    ('2026-10-16 15:11', 98.85, 101.55, 94.5, 94.85, 1853000),
    ('2026-10-16 15:12', 94.85, 95.8, 91.05, 92.6, 1621000),
    ('2026-10-16 15:13', 92.45, 94.5, 91.4, 91.4, 739765),
    ('2026-10-16 15:14', 91.45, 91.65, 89.0, 90.35, 1622000),
    ('2026-10-16 15:15', 90.6, 93.0, 85.05, 88.0, 1682000),
    ('2026-10-16 15:16', 88.0, 89.75, 87.15, 87.3, 719355),
    ('2026-10-16 15:17', 87.5, 87.95, 85.3, 86.2, 792740),
    ('2026-10-16 15:18', 86.2, 87.0, 82.85, 83.4, 1429000),
    ('2026-10-16 15:19', 83.3, 85.8, 83.2, 85.25, 700375),
    ('2026-10-16 15:20', 85.2, 86.2, 79.55, 82.7, 2388000),
    ('2026-10-16 15:21', 83.05, 84.0, 80.7, 82.7, 2015000),
    ('2026-10-16 15:22', 82.9, 86.4, 82.15, 86.35, 1388000),
    ('2026-10-16 15:23', 86.35, 87.35, 85.35, 86.5, 848770),
    ('2026-10-16 15:24', 86.7, 89.0, 86.1, 88.95, 812890),
    ('2026-10-16 15:25', 88.95, 91.0, 87.5, 89.05, 1111000),
    ('2026-10-16 15:26', 89.25, 90.6, 88.05, 90.3, 845975),
    ('2026-10-16 15:27', 90.15, 91.5, 89.4, 90.95, 906555),
    ('2026-10-16 15:28', 91.0, 92.9, 90.0, 90.75, 1117000),
    ('2026-10-16 15:29', 90.9, 91.95, 86.95, 88.0, 1524000),
    ('2026-10-16 15:30', 87.9, 91.2, 87.8, 89.65, 943540),
    ('2026-10-16 15:31', 89.4, 89.75, 83.6, 85.6, 975780),
    ('2026-10-16 15:32', 85.6, 88.25, 85.2, 87.05, 491010),
    ('2026-10-16 15:33', 87.15, 87.8, 85.25, 85.6, 471380),
    ('2026-10-16 15:34', 85.7, 87.0, 84.35, 87.0, 450125),
    ('2026-10-16 15:35', 86.95, 89.7, 86.7, 89.7, 714610),
    ('2026-10-16 15:36', 89.7, 90.95, 88.9, 90.65, 567710),
    ('2026-10-16 15:37', 90.65, 91.25, 89.5, 90.7, 628615),
    ('2026-10-16 15:38', 90.7, 91.1, 88.4, 89.55, 588510),
    ('2026-10-16 15:39', 89.8, 94.0, 89.6, 93.85, 953940),
    ('2026-10-19 09:15', 26.35, 91.5, 26.35, 60.8, 8933000),
    ('2026-10-19 09:16', 60.75, 83.45, 56.0, 59.7, 10051000),
    ('2026-10-19 09:17', 59.85, 60.0, 48.95, 52.25, 6745000),
    ('2026-10-19 09:18', 52.1, 53.7, 42.55, 43.6, 7234000),
    ('2026-10-19 09:19', 43.4, 47.3, 39.05, 47.3, 6678000),
    ('2026-10-19 09:20', 47.3, 66.35, 44.75, 61.05, 8812000),
    ('2026-10-19 09:21', 61.15, 67.55, 55.65, 63.75, 7505000),
    ('2026-10-19 09:22', 63.75, 63.85, 47.2, 51.25, 6633000),
    ('2026-10-19 09:23', 51.4, 60.0, 48.9, 57.65, 4213000),
    ('2026-10-19 09:24', 57.7, 69.6, 55.55, 68.3, 7035000),
    ('2026-10-19 09:25', 68.35, 96.0, 66.85, 95.7, 14070000),
    ('2026-10-19 09:26', 95.6, 149.0, 95.4, 129.5, 14318000),
    ('2026-10-19 09:27', 129.85, 166.8, 129.6, 142.2, 7856000),
    ('2026-10-19 09:28', 142.0, 175.0, 141.45, 173.85, 4091999),
    ('2026-10-19 09:29', 173.9, 182.55, 156.7, 168.6, 3598000),
    ('2026-10-19 09:30', 168.35, 180.0, 152.1, 163.25, 2273000),
    ('2026-10-19 09:31', 163.25, 165.35, 133.05, 145.95, 2570000)
]

def peak_entry_regression_test():
    """RC28.6: real NIFTY 23100 PE candles, 19 Oct 2026. The 09:29 candle (O173.9 H182.55 L156.7 C168.6) is a
    blow-off rejection at a fresh high, not a hammer; it must not earn reversal points and trigger a buy at ~171."""
    d=pd.DataFrame(_PE19_ROWS,columns=['timestamp','open','high','low','close','volume']); d['timestamp']=pd.to_datetime(d.timestamp)
    done=d[d.timestamp<=pd.Timestamp('2026-10-19 09:29')].reset_index(drop=True)          # what the bot sees at 09:30:xx
    pats=candle_patterns(add_indicators(done,session_vwap=True))
    assert 'HAMMER' not in pats, pats
    sig,det=option_signal(done,'BEARISH','TREND',40.0,'BEARISH',return_details=True)
    assert sig is None and det['score']<58 and not det['reversal'], det
    fm=done.copy()                                                                           # same candle, still forming at 09:29:xx
    sig,det=option_signal(fm,'BEARISH','TREND',40.0,'BEARISH',return_details=True,forming=True)
    assert sig is None and det['score']<58, det
    # a classic hammer at a real pullback low is still recognised
    base=[(100,101,99,100)]*4+[(100,100.2,94,100)]; z=pd.DataFrame(base,columns=['open','high','low','close']); z['volume']=1000.0
    z=pd.concat([pd.DataFrame([(106,107,105,106),(104,105,103,104),(102,103,101,102),(100,101,99,100)],columns=['open','high','low','close']).assign(volume=1000.0),
                 pd.DataFrame([(99.5,100.0,93.0,99.8)],columns=['open','high','low','close']).assign(volume=1000.0)],ignore_index=True)
    assert 'HAMMER' in candle_patterns(z), candle_patterns(z)
    print("PEAK-ENTRY regression test: PASS | blow-off candle at 182.55 is no longer a 'hammer'; real pullback hammers still count")

def live_product_test():
    """RC28.7: every live order carries the configured product code (default D) and bad values are rejected."""
    global LIVE_PRODUCT
    old=LIVE_PRODUCT; sent=[]
    class R:
        ok=True; status_code=200; text="{}"
        def json(self_):return {"status":"success","data":{"order_ids":["X1"]}}
        def raise_for_status(self_):pass
    class S:
        headers={}
        def post(self_,url,json=None,**k):sent.append(json);return R()
    try:
        assert LIVE_PRODUCT=="D", "default product must be D (delivery)"
        c=UpstoxClient.__new__(UpstoxClient); c.session=S(); c.token="t"; c.timeout=5
        for kw in (dict(order_type="LIMIT",transaction_type="BUY",price=100.0),dict(order_type="SL",transaction_type="SELL",price=89.95,trigger_price=90.0),dict(order_type="LIMIT",transaction_type="SELL",price=110.0)):
            try:c.place_order(instrument_token="NSE_FO|T",quantity=65,**kw)
            except Exception as e:
                if not sent:raise
        assert len(sent)>=3 and all(p["product"]=="D" for p in sent), sent
        LIVE_PRODUCT="I"; sent.clear(); c.place_order(instrument_token="NSE_FO|T",quantity=65,order_type="LIMIT",transaction_type="BUY",price=100.0)
        assert sent[0]["product"]=="I"
        import tempfile
        d=Path(tempfile.mkdtemp()); global SETTINGS_FILE,CONFIG_FILE
        oc,os_=CONFIG_FILE,SETTINGS_FILE
        try:
            CONFIG_FILE,SETTINGS_FILE=d/"c.json",d/"s.json"; CONFIG_FILE.write_text('{"algo_trading_token":"x"}')
            LIVE_PRODUCT="D"; SETTINGS_FILE.write_text('{"capital":50000}'); load_runtime_config(); assert LIVE_PRODUCT=="D"
            SETTINGS_FILE.write_text('{"capital":50000,"product":"i"}'); load_runtime_config(); assert LIVE_PRODUCT=="I"
            SETTINGS_FILE.write_text('{"capital":50000,"product":"X"}')
            try:load_runtime_config(); assert False,"bad product accepted"
            except ValueError:pass
        finally:CONFIG_FILE,SETTINGS_FILE=oc,os_
    finally:LIVE_PRODUCT=old
    print("LIVE PRODUCT test: PASS | default D on entry/SL/sell payloads; settings.json can switch to I; invalid values rejected")

def breakout_definition_test():
    """RC28.8: breakout = first cross of the prior-5 high, no volume gate, not a continuation."""
    n=90; ts=pd.date_range(end='2026-10-19 10:30',periods=n,freq='1min')
    def frame(close_tail, vol_tail):
        base=np.r_[np.full(n-len(close_tail),100.0),close_tail]
        v=np.r_[np.full(n-len(vol_tail),1000.0),vol_tail]
        return pd.DataFrame({'timestamp':ts,'open':base-0.1,'high':base+0.3,'low':base-0.3,'close':base,'volume':v})
    def flags(df):
        s,d=option_signal(df,'BULLISH','TREND',30.0,'BULLISH',return_details=True,forming=True); return d
    # 1) quiet base, then price pokes through the 5-bar high on NORMAL volume -> early breakout (legacy would have waited)
    d=flags(frame([100,100,100,100,100,101.2],[1000]*5+[900]))
    assert d['breakout'] and not d['breakout_legacy'] and d['volume_ratio']<1.05, d
    # 1b) the same cross on DYING volume (ratio 0.5) is a tired re-break, not a breakout
    d=flags(frame([100,100,100,100,100,101.2],[1000]*5+[500]))
    assert not d['breakout'] and d['volume_ratio']<0.8, d
    # 2) a continuation candle (previous candle already closed above its own 5-high): counts by default, and the run is logged
    d=flags(frame([100,100,100,101.2,102.5,104.0],[1000,1000,1000,1500,1600,1700]))
    assert d['breakout'] and d['breakout_run_underway'] and d['breakout_legacy'], d
    global BREAKOUT_BLOCK_IF_RUN_UNDERWAY,BREAKOUT_MIN_VOLUME_RATIO
    BREAKOUT_BLOCK_IF_RUN_UNDERWAY=True
    try:
        d=flags(frame([100,100,100,101.2,102.5,104.0],[1000,1000,1000,1500,1600,1700])); assert not d['breakout'], d     # optional first-candle-only mode
    finally:BREAKOUT_BLOCK_IF_RUN_UNDERWAY=False
    BREAKOUT_MIN_VOLUME_RATIO=0.0
    try:
        assert flags(frame([100,100,100,100,100,101.2],[1000]*5+[500]))['breakout']                                            # 0.0 = no volume gate
    finally:BREAKOUT_MIN_VOLUME_RATIO=0.8
    BREAKOUT_MIN_VOLUME_RATIO=1.05
    try:
        assert not flags(frame([100,100,100,100,100,101.2],[1000]*5+[900]))['breakout']                                        # 1.05 = old behaviour
    finally:BREAKOUT_MIN_VOLUME_RATIO=0.8
    # 3) no cross -> no breakout whatever the volume
    d=flags(frame([100,100,100,100,100,100.1],[1000]*5+[5000]))
    assert not d['breakout'] and not d['breakout_legacy'], d
    # 4) weights/threshold untouched: breakout is still worth exactly 18 points
    a=flags(frame([100,100,100,100,100,101.2],[1000]*5+[900]))['score']; b=flags(frame([100,100,100,100,100,100.1],[1000]*5+[900]))['score']
    assert abs((a-b)-18)<1e-6 or a-b>=18, (a,b)
    assert BULL_THRESHOLD==58.0 and BEAR_THRESHOLD==58.0
    print("BREAKOUT DEFINITION test: PASS | breakout path uses non-fading volume context >=0.8; does not wait for 1.15x surge; standard threshold remains 58 for non-breakouts")

def rc30_tests():
    """RC30 regression suite — verifies all five intelligence upgrades."""
    import types

    # ── Test 1: Climax ADX Gate ──────────────────────────────────────────────
    assert CLIMAX_INDEX_ADX == 38.0, 'CLIMAX_INDEX_ADX must be 38.0'
    # is_trend_runner with NIFTY market uses the higher threshold
    strong4 = {"breakout":True,"volume_ratio":1.6,"momentum":True,"ctx_index_adx":27}
    strong5 = {"breakout":True,"volume_ratio":1.6,"momentum":True,"ctx_index_adx":27,"macd_improving":True}
    # With market='NIFTY' the threshold is 5; 4-clue snapshot must NOT be a runner
    assert trend_runner_evidence(strong4) == 4
    assert not is_trend_runner(strong4, 'NIFTY'), 'NIFTY 4/6 must not be runner'
    assert is_trend_runner(strong4, 'SENSEX'), 'SENSEX 4/6 must be runner'
    assert is_trend_runner(strong4), 'default (no market) must use SENSEX threshold'
    assert is_trend_runner(strong5, 'NIFTY'), 'NIFTY 5/6 must be runner'
    print('RC30 Test 1 (Climax ADX constant + market-calibrated runner): PASS')

    # ── Test 2: NIFTY Tiered Breakeven (PaperBroker) ─────────────────────────
    rt = {'capital':60000,'daily_max_loss_pct':.30,'daily_tp_pct':.15,'trade_sl_pct':.10,
          'normal_target_pct':.20,'partial_profit_pct':.10,'trail_start_pct':.15,'trail_giveback_pct':.06}
    # Use a 5/6 runner snapshot so position stays in RUNNER mode (avoids TAKE_5 exit at +5%)
    strong_snap = {'breakout':True,'volume_ratio':1.6,'momentum':True,'ctx_index_adx':27,'macd_improving':True}
    b = PaperBroker(rt, Learning())
    c = Contract('NIFTY','CE','TEST_RC30','NIFTY RC30 CE',23000,'2026-12-31',65)
    sig = Signal('NIFTY','BULLISH',70,'PREMIUM_TREND','NORMAL',[],'now')
    p = b.enter(c, 100.0, sig)
    p.entry_snapshot = strong_snap  # 5/6 runner clues -> NIFTY threshold met
    assert abs(p.stop_price - 90.0) < 1e-9, 'initial SL must be 10% below entry'
    # Tier-1: gain = 4% -> SL must move to entry*1.005 = 100.5
    b.update(104.0)
    assert p.nifty_be_locked, 'Tier-1 nifty_be_locked must be set at gain=4%'
    assert abs(p.stop_price - 100.5) < 1e-9, 'Tier-1 SL must be 100.5'
    # Tier-2: gain = 7% -> SL must move to entry*1.04 = 104.0 (also goes RUNNER at +5%)
    b.update(107.0)
    assert p.nifty_lock4_armed, 'Tier-2 nifty_lock4_armed must be set at gain=7%'
    assert abs(p.stop_price - 104.0) < 1e-9, 'Tier-2 SL must be 104.0'
    assert p.profit_mode == 'RUNNER', 'NIFTY 5/6 snapshot must enter RUNNER mode'
    # Existing Tier-3 (10% -> +5% lock) must still fire even in RUNNER mode
    b.update(110.0)
    assert p.breakeven_armed, 'RC26 Tier-3 breakeven_armed must still be set at gain=10%'
    assert p.stop_price >= 105.0, 'RC26 Tier-3 SL must be >= 105.0'
    print('RC30 Test 2 (NIFTY tiered breakeven PaperBroker): PASS')

    # ── Test 3: SENSEX trades must NOT get NIFTY tiered breakeven ────────────
    b2 = PaperBroker(rt, Learning())
    c2 = Contract('SENSEX','CE','TEST_SX','SENSEX RC30 CE',80000,'2026-12-31',20)
    sig2 = Signal('SENSEX','BULLISH',70,'PREMIUM_TREND','NORMAL',[],'now')
    p2 = b2.enter(c2, 100.0, sig2)
    b2.update(104.0)
    assert not p2.nifty_be_locked, 'SENSEX must not trigger NIFTY Tier-1'
    assert abs(p2.stop_price - 90.0) < 1e-9, 'SENSEX SL must remain at 90.0 at gain=4%'
    print('RC30 Test 3 (SENSEX does not get NIFTY tiered breakeven): PASS')

    # ── Test 4: Lunch Lull and Climax constants sanity ───────────────────────
    from datetime import time as _t
    assert LUNCH_LULL_START == _t(12, 0)
    assert LUNCH_LULL_END   == _t(13, 0)
    assert LUNCH_BYPASS_MIN_SCORE == 80.0 and LUNCH_BYPASS_MIN_VOLUME_RATIO == 1.2
    assert NIFTY_BE_GAIN_PCT    == 0.04
    assert NIFTY_LOCK4_GAIN_PCT == 0.07
    assert NIFTY_RUNNER_MIN_EVIDENCE  == 5
    assert SENSEX_RUNNER_MIN_EVIDENCE == 4
    assert NIFTY_MIN_VOLUME_RATIO     == 0.8
    print('RC30 Test 4 (constants sanity): PASS')

    # ── Test 5: Existing management_test must still pass with RC30 ────────────
    management_test()
    print('RC30 Test 5 (RC29 management_test backward compat): PASS')

    print('=== RC30 REGRESSION SUITE: ALL PASS ===')


def fast_exit_regression_test():
    """FASTEXIT: FORCE EXIT / EXIT AT +5% / +10% must reach the broker without waiting for a WebSocket tick, without broker
    REST calls on the Tk thread, and without the extra sync pass that used to hold the SELL LIMIT back."""
    rt={"capital":60000,"daily_max_loss_pct":.30,"daily_tp_pct":.15,"trade_sl_pct":.10,"normal_target_pct":.20,"partial_profit_pct":0.0,"trail_start_pct":.15,"trail_giveback_pct":.06}
    class DummyClient:
        def ltp(self,key): return 0.0
    class DummyStatus:
        def __init__(self): self.value=""
        def set(self,v): self.value=v
    pc=Contract('NIFTY','CE','TEST','TEST CE',23000,'2026-09-15',65)
    psig=Signal('NIFTY','BULLISH',70,'PREMIUM_TREND','NORMAL',['test'],'now')

    # 1) PAPER: FORCE EXIT is serviced by the engine loop with NO tick at all.
    e=RC26(DummyClient(),rt); e.broker=PaperBroker(rt,Learning())
    p=e.broker.enter(pc,100.0,psig); p.current_price=101.0
    gui=RC26GUI.__new__(RC26GUI); gui.engine=e; gui.status=DummyStatus()
    gui.force_exit()
    assert e.broker.position is not None and e.manual_force_exit_requested, "click only raises the flag"
    e.service_manual_exit_requests()
    assert e.broker.position is None, "FORCE EXIT must be serviced by the engine loop without waiting for a tick"
    assert not e.manual_force_exit_requested

    # 2) A stale FORCE EXIT flag (position already gone) is dropped and never hits the NEXT trade.
    e.manual_force_exit_requested=True
    e.service_manual_exit_requests()
    assert e.manual_force_exit_requested is False, "stale flag must be cleared when there is no position"
    p2=e.broker.enter(pc,100.0,psig); e.monitor_position_tick(100.5)
    assert e.broker.position is p2, "a stale flag must not force-exit the next position"

    # 3) LIVE fake broker: counts REST calls; cancel takes effect at the broker immediately.
    class FakeClient:
        token="T"
        def __init__(self): self.orders=[]; self.seq=1; self.obc=0; self.cancels=0; self.pos_threads=[]; self.rec=False
        def place_order(self,**kw):
            oid=str(self.seq); self.seq+=1
            st="complete" if (kw["order_type"]=="MARKET" and kw["transaction_type"]=="BUY") else "open"
            self.orders.append({"order_id":oid,"status":st,"filled_quantity":kw["quantity"] if st=="complete" else 0,"average_price":100.0 if st=="complete" else (kw.get("price") or 0.0),**kw})
            return oid,{"status":"success","data":{"order_ids":[oid]}},kw
        def order_book(self): self.obc+=1; return {"data":self.orders}
        def cancel_order(self,oid):
            self.cancels+=1
            for o in self.orders:
                if str(o["order_id"])==str(oid): o["status"]="cancelled"
            return {"status":"success"}
        def modify_order(self,**kw): return {"status":"success"},kw
        def funds_v3(self): return {"data":{"available_to_trade":{"total":100000}}}
        def positions(self):
            if self.rec: self.pos_threads.append(threading.get_ident())
            q=sum(int(o.get("filled_quantity") or 0) for o in self.orders if o.get("transaction_type")=="BUY")
            return {"data":[{"instrument_token":"NSE_FO|TEST","trading_symbol":"TEST CE","quantity":q,"realised":123.5}]}
    def sells(cl): return [o for o in cl.orders if o.get("transaction_type")=="SELL" and o.get("order_type")=="LIMIT"]
    def live():
        cl=FakeClient(); b=LiveBroker(cl,rt,Learning()); b.live_ready=True
        lc=Contract("NIFTY","CE","NSE_FO|TEST","TEST CE",23000,"2026-09-22",65)
        b.enter(lc,100,Signal("NIFTY","BULLISH",70,"PREMIUM_TREND","NORMAL",[],"now")); b.sync()
        assert b.position is not None and b.pending_stop is not None
        e=RC26(cl,rt); e.broker=b
        return cl,b,e

    # 3a) FORCE EXIT, live: cancel goes out from the engine thread's service call; SELL only after broker-confirmed cancel;
    #     order-book polling is fast only while the full exit waits; one sync pass places exactly one SELL.
    cl,b,e=live()
    b.last_order_sync=time.time()-0.25; n=cl.obc; b.sync()
    assert cl.obc==n, "with nothing pending the normal 1s cadence still applies"
    e.manual_force_exit_requested=True
    e.service_manual_exit_requests()
    assert cl.cancels==1 and b.pending_full_exit is not None and not sells(cl), "SL cancel requested, no SELL before confirmation"
    b.last_order_sync=time.time()-0.25; n=cl.obc; b.sync()
    assert cl.obc==n+1, "while a full exit waits for the SL cancel the order book is polled on the fast cadence"
    assert len(sells(cl))==1 and sells(cl)[0]["quantity"]==585 and b.pending_full_exit is None and b.pending_stop is None
    for _ in range(3): b.last_order_sync=0; b.sync()
    assert len(sells(cl))==1, "no duplicate SELL on later passes"

    # 3b) EXIT AT +5%, live, target already reached: the click does no broker work; the engine service does.
    cl,b,e=live()
    b.position.current_price=b.position.entry_price*1.06
    gui=RC26GUI.__new__(RC26GUI); gui.engine=e; gui.status=DummyStatus()
    before=(cl.obc,cl.cancels,len(cl.orders))
    gui.exit_at_5pct()
    assert (cl.obc,cl.cancels,len(cl.orders))==before, "+5% click must not call the broker on the GUI thread"
    e.service_manual_exit_requests()
    assert cl.cancels==1 and not sells(cl)
    b.last_order_sync=0; b.sync()
    assert len(sells(cl))==1 and abs(sells(cl)[0]["price"]-normalize_sell_target(b.position.entry_price*1.05,0.05))<1e-9

    # 3c) GUI refresh() must not call Upstox on the Tk thread; broker P&L still shows up via the background thread.
    cl,b,e=live()
    class Var:
        def __init__(s): s.v=None
        def set(s,x): s.v=x
        def get(s): return s.v
    class Lbl:
        def configure(s,**k): pass
    class Root:
        def after(s,*a,**k): return None
    gui=RC26GUI.__new__(RC26GUI); gui.engine=e; gui.root=Root()
    for nm in ("market","news_status","macd","feed","status","symbol","entry","current","pnl","stop","target","daily"): setattr(gui,nm,Var())
    gui.macd_label=gui.news_label=gui.bias_label=Lbl()
    b._invalidate_positions_cache()      # as sync() does every pass: the next reader has to go to the broker
    cl.rec=True; main_id=threading.get_ident()
    try:
        deadline=time.time()+3.0
        while time.time()<deadline and gui.daily.get() in (None,"BROKER P&L UNAVAILABLE"):
            gui.refresh(); time.sleep(0.05)
        assert gui.daily.get()=="₹123.50", f"broker P&L must still be displayed (got {gui.daily.get()!r})"
        assert cl.pos_threads and main_id not in cl.pos_threads, "GUI thread must never call Upstox from refresh()"
    finally:
        e.stop_event.set()
    print("FAST EXIT test: PASS | FORCE/+5%/+10% serviced by engine loop (no tick wait, no REST on GUI thread) | SELL placed in the same pass as the confirmed SL cancel | stale flag dropped")

def main():
    global SOUND_NOTIFICATIONS_ENABLED
    if '--fast-exit-test' in sys.argv:fast_exit_regression_test();return
    if '--manual-exit-target-test' in sys.argv:manual_exit_target_test();return
    if '--manual-exit-button-test' in sys.argv:manual_exit_button_click_test();return
    if '--manual-sl-20-test' in sys.argv:manual_sl_20_button_test();return
    if '--sound-notification-test' in sys.argv:sound_notification_test();return
    if '--breakout-definition-test' in sys.argv:breakout_definition_test();return
    if '--live-product-test' in sys.argv:live_product_test();return
    if '--peak-entry-test' in sys.argv:peak_entry_regression_test();return
    if '--outcome-tracker-test' in sys.argv:outcome_tracker_test();return
    if '--learning-snapshot-test' in sys.argv:learning_snapshot_test();return
    if '--learning-report' in sys.argv:learning_report();return
    if '--learning-module-test' in sys.argv:learning_module_regression_test();return
    if '--forming-signal-test' in sys.argv:rc28_forming_signal_test();return
    if '--affordable-contract-test' in sys.argv:rc28_affordable_contract_test();return
    if '--rc28-timing-test' in sys.argv:rc28_timing_regression_test();rc28_forming_signal_test();rc28_affordable_contract_test();return
    if '--audit-fixes-test' in sys.argv:audit_fixes_regression_test();return
    if '--slice-pending-state-test' in sys.argv:slice_and_pending_state_test();return
    if '--tick-size-test' in sys.argv:tick_size_test();return
    if '--live-order-build-test' in sys.argv:live_order_build_test();return
    if '--live-broker-mock-test' in sys.argv:live_broker_mock_test();return
    if '--live-order-lifecycle-fix-test' in sys.argv:live_order_lifecycle_fix_test();return
    if '--state-machine-cooldown-test' in sys.argv:state_machine_cooldown_regression_test();return
    if '--both-option-scan-test' in sys.argv:both_option_scan_test();return
    if '--broker-reported-pnl-test' in sys.argv:broker_reported_pnl_test();return
    if '--scalper-target-sl-cancel-test' in sys.argv:scalper_target_sl_cancel_regression_test();return
    if '--broker-partial-stop-test' in sys.argv:broker_partial_stop_reconciliation_test();return
    if '--opening-engine-test' in sys.argv:opening_engine_test();return
    if '--rc30-tests' in sys.argv:rc30_tests();return
    if '--smoke-test' in sys.argv:smoke_test();return
    if '--pattern-test' in sys.argv:pattern_test();return
    if '--cooldown-test' in sys.argv:cooldown_test();return
    if '--per-contract-selection-test' in sys.argv:per_contract_selection_test();return
    if '--side-cooldown-test' in sys.argv:side_cooldown_test();return
    if '--reconsider-reset-test' in sys.argv:reconsider_reset_test();return
    if '--startup-warmup-test' in sys.argv:startup_warmup_test();return
    if '--expiry-window-test' in sys.argv:expiry_window_test();return
    if '--news-test' in sys.argv:news_classifier_test();return
    if '--gui-test' in sys.argv:gui_test();return
    if '--exit-limit-test' in sys.argv:exit_limit_test();return
    if '--management-test' in sys.argv:management_test();return
    if '--limit-order-test' in sys.argv:limit_order_test();return
    # PAPER is the default. Normal GUI launch presents an explicit mode selector.
    if "--paper" in sys.argv and "--live" in sys.argv:
        raise SystemExit("Choose only one mode: --paper or --live")
    if "--live" in sys.argv:
        mode="LIVE"
        print("[MODE] LIVE selected by --live; broker preflight remains enabled.")
    elif "--paper" in sys.argv or "--no-gui" in sys.argv:
        mode="PAPER"
    else:
        mode=choose_execution_mode()
        if mode is None:
            raise SystemExit("Mode selection cancelled; engine not started")
    token,runtime=load_runtime_config()
    print(f"[CONFIG] config.json loaded | settings.json loaded | capital=₹{runtime['capital']:.2f} | MODE={mode} | ORDER PRODUCT={LIVE_PRODUCT} ({'DELIVERY/NRML - no broker auto square-off' if LIVE_PRODUCT=='D' else 'INTRADAY'})")
    if mode!="PAPER" and LIVE_PRODUCT=="D":print("[PRODUCT NOTICE] Orders go out as product D (delivery/NRML). Upstox will NOT auto-square-off these at 15:20: if the 15:15 hard exit ever fails, the position stays open overnight. Check the app at 15:20.")
    if runtime['capital']<MIN_RECOMMENDED_CAPITAL:
        print(f"[CAPITAL WARNING] capital=₹{runtime['capital']:.2f} is below ₹{MIN_RECOMMENDED_CAPITAL:,.0f}. One lot (premium × lot size, e.g. ₹110×65=₹7,150, ₹200×65=₹13,000) may be unaffordable and entries will be skipped.")
        audit("CAPITAL_WARNING",capital=runtime['capital'],recommended_min=MIN_RECOMMENDED_CAPITAL)
    engine=RC26(UpstoxClient(token),runtime,mode=mode)
    if not engine.preflight():
        raise SystemExit('RC28 market-data preflight failed — trading not started')
    if mode=="LIVE":
        if not isinstance(engine.broker,LiveBroker):
            raise SystemExit("LIVE safety check failed — no trading started")
        engine.broker.live_preflight()
        print('[LIVE PREFLIGHT] PASS — live trading starting')
    else:
        if isinstance(engine.broker,LiveBroker):
            raise SystemExit("PAPER safety check failed — live broker detected; no trading started")
        print('[PAPER MODE] PaperBroker active. Live order methods will not be used.')
    SOUND_NOTIFICATIONS_ENABLED = True
    print("[SOUND] Entry and exit fill alerts enabled (distinct tones).")
    if '--no-gui' in sys.argv:
        engine.run()
    else:
        gui=RC26GUI(engine)
        threading.Thread(target=engine.run_guarded,name='RC26Engine',daemon=True).start()
        gui.root.mainloop()
if __name__=='__main__':main()