import asyncio
import base64
import bisect
import json
import math
import os
import queue
import ssl
import threading
import time
import uuid
from collections import deque
from datetime import datetime, timedelta, timezone

import tkinter as tk
from tkinter import ttk

import requests
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import padding

import matplotlib
matplotlib.use("TkAgg")
import matplotlib.colors as mcolors
import matplotlib.dates as mdates
from matplotlib.figure import Figure
from matplotlib.ticker import FuncFormatter
from matplotlib.patches import Circle, PathPatch
from matplotlib.textpath import TextPath
from matplotlib.font_manager import FontProperties
from matplotlib.transforms import Affine2D
from matplotlib.text import Annotation
from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg

import websockets

# ---------------------------------------------------------------------------
# Config -- match whatever CryptoClockBot.py is already using
# ---------------------------------------------------------------------------
API_KEY_ID = "ec8167e4-d3c2-45cd-b6c5-691ea6984467"
_cwd = os.getcwd()
BASE_DIR = _cwd if os.path.basename(_cwd) == '++MarketApps/reports/_Keys' else os.path.join(_cwd, '++MarketApps/reports/_Keys')
PRIVATE_KEY_PATH = os.path.join(BASE_DIR, 'CodeGuruJim.txt')
BASE_URL = "https://external-api.kalshi.com"

REST_BASE_URL = "https://external-api.kalshi.com"
REST_VALUES_PATH = "/trade-api/v2/cfbenchmarks/values"
REST_BALANCE_PATH = "/trade-api/v2/portfolio/balance"
REST_MARKETS_PATH = "/trade-api/v2/markets"
REST_ORDERS_PATH = "/trade-api/v2/portfolio/events/orders"  # POST create-order (V2)
REST_FILLS_PATH = "/trade-api/v2/portfolio/fills"  # GET fills, filterable by order_id --
                                                     # the reliable way to confirm a V2 order
ORDER_BUFFER_CENTS = 3  # crosses the spread to fill immediately, same as
                         # CryptoClockBot's KalshiClient.place_market_order
RETRY_MAX_EXTRA_CENTS = 5  # if an order comes back with 0 fills, how much
                            # further past ORDER_BUFFER_CENTS we're willing to
                            # chase the price (1 extra cent per retry) before
                            # giving up -- see place_and_confirm_with_retry()
MAX_CONTRACT_PRICE_CENTS = 92  # refuse to buy (sim or live) if the ask is
                                # above this -- avoids paying near-$1 for a
                                # contract with almost no upside left
TRADE_SNAPSHOT_DIR = os.path.join(BASE_DIR, "trade_snapshots")  # where
                                # _dump_trade_snapshot() writes the JSON
                                # chart-state dump on every sell -- see
                                # _place_trade_marker()/on_sell/
                                # _live_sell_worker
BALANCE_POLL_SECONDS = 15
MARKET_POLL_SECONDS = 1  # was 0.1 -- polling Kalshi's REST /markets endpoint
                          # 10x/sec was almost certainly getting rate-limited,
                          # which is why current_market/up_price_var/
                          # down_price_var could get stuck at "--" for
                          # minutes after an asset switch even while the
                          # (separate) websocket price feed kept working
                          # fine. Once per second is plenty -- contract
                          # prices don't move meaningfully faster than that.

MARKET_SERIES_TICKER = "KXBTC15M"  # BTC's 15-min up/down series -- see
                                    # CANDIDATE_SERIES in CryptoClockBot.py

# All nine assets CryptoClockBot trades, each mapped to its CF Benchmarks
# real-time index id (for the BRTI-style price stream) and its Kalshi 15-min
# series ticker (for contract prices). Verified against cfbenchmarks.com --
# BTC is the odd one out (BRTI, not BTCUSD_RTI); everything else follows
# {SYMBOL}USD_RTI.
ASSET_CONFIG = {
    "BNB":  {"index_id": "BNBUSD_RTI",  "series": "KXBNB15M"},
    "BTC":  {"index_id": "BRTI",        "series": "KXBTC15M"},
    "DOGE": {"index_id": "DOGEUSD_RTI", "series": "KXDOGE15M"},
    "ETH":  {"index_id": "ETHUSD_RTI",  "series": "KXETH15M"},
    "HYPE": {"index_id": "HYPEUSD_RTI", "series": "KXHYPE15M"},
    "NEAR": {"index_id": "NEARUSD_RTI", "series": "KXNEAR15M"},
    "SOL":  {"index_id": "SOLUSD_RTI",  "series": "KXSOL15M"},
    "XRP":  {"index_id": "XRPUSD_RTI",  "series": "KXXRP15M"},
    "ZEC":  {"index_id": "ZECUSD_RTI",  "series": "KXZEC15M"},
}

DEFAULT_ASSET = "BTC"

# DRY_RUN mirrors CryptoClockBot's flag of the same name: while True, Buy
# Up/Down/Sell simulate fills against a local paper balance (seeded from
# your real balance) instead of touching a live order. Flip to False only
# once real order placement is wired in below.
DRY_RUN = False

WS_URL = "wss://external-api-ws.kalshi.com/trade-api/ws/v2"
WS_SIGN_PATH = "/trade-api/ws/v2"

INDEX_ID = ASSET_CONFIG[DEFAULT_ASSET]["index_id"]  # only used for the window title now
SESSION_MINUTES = 15            # Kalshi's crypto session length
PRE_SESSION_LEAD_MINUTES = 5    # how much pre-session lead-in to show on the
                                 # chart to the left of session_start -- the
                                 # x-axis widens by this much rather than
                                 # shifting, so session_end never moves
RECONNECT_BACKOFF_MAX = 30      # seconds

# Parabolic SAR tick period, pulled up here (ahead of its own AF/color
# constants further down near AROON_PERIOD_A/B) purely so
# BACKFILL_LOOKBACK_SECONDS below can size the backfill fetch against it --
# see the PARABOLIC_PERIOD block near AROON_PERIOD_A/B for what this
# actually controls.
PARABOLIC_PERIOD = 888

# Static-window Bollinger Band: at every point, the lookback window is a
# fixed BOLLINGER_LOOKBACK_SECONDS, full width from the very first *displayed*
# point (t-5min) onward -- no "expanding" ramp-up. That requires raw history
# reaching back BOLLINGER_LOOKBACK_SECONDS *before* the t-5min mark itself,
# i.e. PRE_SESSION_LEAD_MINUTES*60 + BOLLINGER_LOOKBACK_SECONDS before
# session_start -- see BACKFILL_LOOKBACK_SECONDS below, which is what
# actually gets fetched/retained. BOLLINGER_LOOKBACK_SECONDS itself stays
# just the band's own rolling window width.
BOLLINGER_LOOKBACK_SECONDS = 390  # width of the band's own rolling window
                                    # -- see self.lookback_points /
                                    # _compute_bollinger_bands.
BACKFILL_LOOKBACK_SECONDS = PRE_SESSION_LEAD_MINUTES * 60 + max(
    BOLLINGER_LOOKBACK_SECONDS, PARABOLIC_PERIOD)
                                    # how far back fetch_backfill/
                                    # lookback_points actually reach before
                                    # session_start, so both the Bollinger
                                    # band AND the Parabolic SAR seed window
                                    # are already fully warmed up right at
                                    # the leftmost displayed (t-5min) point,
                                    # instead of ramping up (or, worse,
                                    # showing no dots at all) over the first
                                    # stretch of the lead-in. The max() picks
                                    # whichever of the two needs more raw
                                    # history -- they both draw off the same
                                    # shared lookback_points tail rather than
                                    # needing separate backfills. PARABOLIC_
                                    # PERIOD is tick-count, not seconds, but
                                    # ticks arrive at roughly ~1/sec on this
                                    # feed so treating it as a seconds budget
                                    # here is a reasonable (slightly
                                    # generous) approximation.
BOLLINGER_MIN_SAMPLES = 15   # don't plot bands until at least this many ticks exist
BOLLINGER_K = 3.3          # outermost lines sit at mean +/- K * stddev
BOLLINGER_NUM_LINES = 10      # 10 lines -> 9 evenly spaced regions between them
BOLLINGER_LINEWIDTH_INNER = 3.3   # thickest, innermost (t=0, closest to mean)
BOLLINGER_LINEWIDTH_OUTER = 0.80   # thinnest, outermost (|t|=1)
BOLLINGER_COLOR_BOTTOM = "#e74c3c"  # lowest band line
BOLLINGER_COLOR_MID = "#3498db"     # middle band line
BOLLINGER_COLOR_TOP = "#179988"    # highest band line, color-graded in between

# Y-axis zoom ("envelope") -- see update_plot. The base window is centered on
# the target level, YZOOM_BAND_MULT x the widest displayed Bollinger spread on
# each side (0.75 -> 1.5x the band height in total); if price/bands/pivots
# poke outside it, it expands just enough to fit plus YZOOM_PAD_FRAC of the
# data span. Lower YZOOM_BAND_MULT = tighter zoom.
YZOOM_BAND_MULT = 0.65
YZOOM_PAD_FRAC = 0.05
YZOOM_FIT_PIVOTS = True    # stretch the view to keep the R2/S2 lines on screen
YZOOM_FIT_SAR = False      # SAR dots can clip -- its seed extremes were zooming the chart out

# Pivot-Range-Position readout shown at the compass center (see
# _compute_pivot_range / _update_aroon_compass). Same tick-based "period"
# convention as AROON_PERIOD_A/B below -- ticks back, not minutes or
# candles. Fixed value, no runtime control. (RSI's periods are the fixed
# RSI_GEOMEAN_PERIODS tuple on RollingCryptosApp -- see _compute_rsi.)
PIVOT_RANGE_PERIOD_DEFAULT = 121

# Strike-crossing rate, shown on the compass above the flip odds.
# A "crossing" = price flips from beyond +CROSSING_BAND_PCT% of that
# window's strike to beyond -CROSSING_BAND_PCT% of it (or back); ticks
# inside the dead band are ignored so jitter on the line doesn't inflate
# it. Shown as a whole count, "N/3rnds" = late-stage crossings in the last
# CROSSING_ROUNDS COMPLETED windows (each judged against its OWN strike);
# the in-progress window joins the count once it rolls over.
# Live ticks are counted as they arrive; on startup / asset switch the
# earlier windows are rebuilt from the values endpoint's tick history plus
# the settled markets' strikes (see fetch_crossing_history).
CROSSING_BAND_PCT = 0.01
CROSSING_ROUNDS = 3
CROSSING_LATE_FRACTION = 0.40   # only count crossings in the last 40% of each window
CROSSING_LATE_SECONDS = SESSION_MINUTES * 60 * CROSSING_LATE_FRACTION  # 360s

# Flip odds on the compass: rough chance price finishes on the OTHER side of
# the target line at settlement, from a random-walk model --
#   sigma_left = sigma(3m bar returns) * sqrt(seconds_left / 180)
#   z = (% from target) / sigma_left
#   flip = Phi(-|z| * FLIP_Z_SCALE)        (Phi = standard normal CDF)
# 50% sitting on the line, ~31% at 0.5 sigma, ~16% at 1 sigma. Refreshed every
# FLIP_UPDATE_SECONDS. FLIP_Z_SCALE is the calibration knob for later: if the
# snapshots show real flips happen MORE often than predicted, lower it (<1);
# less often, raise it. The 3m sigma uses the last PROX_SIGMA_BARS bars.
PROX_SIGMA_BARS = 50          # same as UNDBAR_COUNT (defined further down)
PROX_MIN_SECONDS = 30          # floor on seconds_left so sigma doesn't hit 0 at the bell
FLIP_UPDATE_SECONDS = 5
FLIP_Z_SCALE = 1.0

# Aroon Oscillator (Up - Down) over the last AROON_PERIOD_A/B ticks. Since
# self.points is one entry per streamed tick (not OHLC bars), "period"
# here means ticks back, same tick-based convention BOLLINGER_MIN_SAMPLES
# already uses -- not 100 minutes or 100 candles.
# Two needles on the compass: A is the slower/primary reading (thick
# needle), B is a faster secondary reading (thin needle) layered on top so
# short-term momentum shifts are visible against the primary trend.
AROON_PERIOD_A = 81
AROON_PERIOD_B = 36

# Up% / Neutral% / Down% readout (bottom-left, above the trade log), for
# experimenting with how far back the up/neutral/down mix stays useful.
# Same tick-based "period" convention as Aroon: each tick-to-tick move counts
# as up / down if it's beyond +/- UND_THRESH_SIGMA x the std of ALL tick moves
# in the lookback buffer (~20+ min), neutral otherwise -- a sigma-scaled
# threshold so the split means the same thing on BTC as on DOGE, calm or busy.
# The lookback is stepped through UND_LOOKBACK_STEPS with the <  > buttons.
# Every trade also logs the current reading (trade log line + snapshot JSON).
UND_LOOKBACK_STEPS = tuple(range(5, 101, 5))   # 5t .. 100t in 5-tick steps
UND_LOOKBACK_DEFAULT = 30
UND_THRESH_SIGMA = 0.5
# 3-minute bar Down/Neutral/Up stats in the chart title. Yahoo has no 3m
# interval, so its 1m candles are fetched and rolled up into 3m bars locally
# (last 1m close in each :00/:03/:06... bucket -- see fetch_yahoo_bar_closes).
# Uses the last UNDBAR_COUNT COMPLETED bars (60 x 3m = 3 hours), each bar's
# close-to-close move classed with its own sigma-scaled threshold
# (UNDBAR_THRESH_SIGMA x std of all the fetched 3m moves, ~5 days). Refetched
# UNDBAR_FETCHES_PER_SESSION times per 15-min session (once per new 3m bar)
# and on asset switch.
UNDBAR_SOURCE_INTERVAL = "1m"   # what Yahoo is asked for
UNDBAR_INTERVAL = "3m"          # what it's resampled to (labels/messages)
UNDBAR_SECONDS = 3 * 60 # 3 min * 60sec/min
UNDBAR_COUNT = 50 # 2.5 hrs * 20bars/hr
UNDBAR_THRESH_SIGMA = 0.33    # 3m-bar neutral band (30sec row uses UND_THRESH_SIGMA)
UNDBAR_RANGE = "5d"           # Yahoo caps 1m data at ~7d
UNDBAR_FETCHES_PER_SESSION = 5
UND15_ROLLOVER_DELAY_MS = 20000      # wait after rollover before refetching
TITLE_FONTSIZE = 20     # chart title (was 18)
# Bubble-letter game title above the chart (see draw_bubble_logo).
LOGO_ON = True
LOGO_TEXT = "RollingCryptos256"
LOGO_COLORS = ("#ff5e5b", "#ff9f1c", "#ffd23f", "#3bceac", "#0ead69",
               "#00bbf9", "#4361ee", "#9b5de5", "#f15bb5")   # cycled letter by letter
LOGO_OUTLINE = "#1d1d3b"
LOGO_HEIGHT = 0.13        # fraction of the figure height the logo band takes
PRICE_UNDER_LOGO = True   # draw "Price => (...)" under the logo instead of the header row
PRICE_FONTSIZE = 30
PRICE_BAND = 0.07         # fraction of the figure height the price line takes
PRICE_LINE_X = 0.40       # center of the price text (left of middle, room for the countdown)
COUNTDOWN_FONTSIZE = 26   # "(mm:ss left)" just right of the price
LEGEND_FONTSIZE = 14    # chart legend (was 13)
YAHOO_TICKERS = {"HYPE": "HYPE32196-USD"}   # anything else -> "{SYMBOL}-USD"
YAHOO_CHART_URL = "https://query1.finance.yahoo.com/v8/finance/chart/{}"


def fetch_yahoo_bar_closes(symbol):
    """[(bar_start_epoch, close), ...] ascending UNDBAR_SECONDS bars over
    UNDBAR_RANGE, built from Yahoo's UNDBAR_SOURCE_INTERVAL candles (each
    bucket's close = its last source close). Raises on HTTP / parse failure."""
    tk_ = YAHOO_TICKERS.get(symbol, f"{symbol}-USD")
    resp = requests.get(YAHOO_CHART_URL.format(tk_),
                        params={"interval": UNDBAR_SOURCE_INTERVAL, "range": UNDBAR_RANGE},
                        headers={"User-Agent": "Mozilla/5.0"}, timeout=15)
    resp.raise_for_status()
    res = resp.json()["chart"]["result"][0]
    closes = res["indicators"]["quote"][0]["close"]
    buckets = {}
    for t, c in zip(res["timestamp"], closes):
        if c is not None:
            buckets[int(t) // UNDBAR_SECONDS * UNDBAR_SECONDS] = float(c)  # ascending -> last wins
    return sorted(buckets.items())


def und_from_closes(bars, n_bars, now_epoch=None, bar_seconds=UNDBAR_SECONDS):
    """(up%, neutral%, down%, n_used) over the last n_bars COMPLETED bars
    (a still-forming last bar is dropped). None if too little data."""
    now_epoch = now_epoch or time.time()
    bars = [b for b in bars if b[0] + bar_seconds <= now_epoch]
    if len(bars) < 3:
        return None
    closes = [c for _, c in bars]
    rets = [b / a - 1.0 for a, b in zip(closes, closes[1:]) if a]
    mean = sum(rets) / len(rets)
    th = UNDBAR_THRESH_SIGMA * math.sqrt(sum((r - mean) ** 2 for r in rets) / len(rets))
    window = rets[-n_bars:]
    n = len(window)
    up = sum(1 for r in window if r > th) / n * 100
    dn = sum(1 for r in window if r < -th) / n * 100
    return up, 100.0 - up - dn, dn, n


UNDBAR_RSI_PERIODS = (9, 14, 21)   # 3m bars back; geomean, inverted like the tick RSI


def simple_rsi(prices, period):
    """Simple-average RSI (0-100) over the trailing `period` moves of
    `prices`. None if fewer than 2 prices."""
    if len(prices) < 2:
        return None
    period = min(period, len(prices) - 1)
    window = prices[-(period + 1):]
    deltas = [b - a for a, b in zip(window, window[1:])]
    avg_gain = sum(d for d in deltas if d > 0) / len(deltas)
    avg_loss = sum(-d for d in deltas if d < 0) / len(deltas)
    if avg_loss == 0:
        return 100.0 if avg_gain > 0 else 50.0
    return 100 - 100 / (1 + avg_gain / avg_loss)


def rsi_from_closes(bars, periods=UNDBAR_RSI_PERIODS, now_epoch=None,
                    bar_seconds=UNDBAR_SECONDS):
    """Inverted geometric-mean RSI (100 - geomean, same convention as the
    tick RSI readout: high = downward momentum) over COMPLETED bars only.
    None if too little data."""
    now_epoch = now_epoch or time.time()
    closes = [c for t, c in bars if t + bar_seconds <= now_epoch]
    vals = [simple_rsi(closes, p) for p in periods]
    if len(closes) < 3 or any(v is None for v in vals):
        return None
    geomean = math.prod(vals) ** (1.0 / len(vals))
    return 100.0 - geomean


def sigma_from_closes(bars, n_bars, now_epoch=None, bar_seconds=UNDBAR_SECONDS):
    """Std dev of bar-to-bar % returns over the last n_bars COMPLETED bars,
    in percent (e.g. 0.06 = 0.06%). None if too little data."""
    now_epoch = now_epoch or time.time()
    closes = [c for t, c in bars if t + bar_seconds <= now_epoch]
    rets = [(b / a - 1.0) * 100 for a, b in zip(closes, closes[1:]) if a][-n_bars:]
    if len(rets) < 5:
        return None
    mean = sum(rets) / len(rets)
    return math.sqrt(sum((r - mean) ** 2 for r in rets) / len(rets))


def und_text(up, nt, dn, extra_pairs=0, arrows=("↓", "↑"), dot="→", sep="  "):
    """'(↓48%)  ·28%  ↑24%' + its color. Brackets on the larger direction only
    (tie = neither): 1 pair, +1 if it also beats neutral, +extra_pairs.
    Neutral gets [ ] when it's 50% or more."""
    d_txt, u_txt = f"{arrows[0]}{dn:.0f}%", f"{arrows[1]}{up:.0f}%"
    if dn != up:
        pairs = 1 + ((dn if dn > up else up) > nt) + extra_pairs
        wrap = lambda t: "(" * pairs + t + ")" * pairs
        if dn > up: d_txt = wrap(d_txt)
        else:       u_txt = wrap(u_txt)
    n_txt = f"{dot}{nt:.0f}%"
    if nt >= 50:                      # neutral is half or more -> [ ] around it
        n_txt = f"[{n_txt}]"
    color = UND_COLOR_UP if up > dn else UND_COLOR_DOWN if dn > up else UND_COLOR_TIE
    return f"{d_txt}{sep}{n_txt}{sep}{u_txt}", color


# Label color: green when up% > down%, red when down% > up%, golden yellow on a tie.
UND_COLOR_UP, UND_COLOR_DOWN, UND_COLOR_TIE = "#27ae60", "#c0392b", "#d4ac0d"

# Parabolic SAR (Wilder), adapted to tick data the same way Aroon/Bollinger
# are above: since self.points is one entry per streamed tick rather than
# an OHLC bar, "high" and "low" both collapse to that tick's single price.
# PARABOLIC_PERIOD ticks (defined up near BACKFILL_LOOKBACK_SECONDS, so the
# backfill fetch can size itself against it) is used two ways: (1) to seed
# the initial trend/EP/SAR off the first window of ticks (same seeding idea
# as Aroon's lookback), and (2) to pace the acceleration factor -- AF ramps
# from PARABOLIC_AF_START to PARABOLIC_AF_MAX over roughly PARABOLIC_PERIOD
# new-extreme ticks, rather than Wilder's original per-bar 0.02 step, which
# would saturate almost instantly against tick-frequency data instead of
# daily bars. See _compute_parabolic_sar().
PARABOLIC_AF_START = 0.02
PARABOLIC_AF_MAX = 0.20
PARABOLIC_AF_STEP = (PARABOLIC_AF_MAX - PARABOLIC_AF_START) / (PARABOLIC_PERIOD - 1)
PARABOLIC_COLOR_UP = "#8e44ad"     # dot color while SAR trails below price (uptrend)
PARABOLIC_COLOR_DOWN = "#e74c3c"   # dot color while SAR trails above price (downtrend)
PARABOLIC_DOT_SIZE = 3.5

# Liquidity guard: if the bid-ask spread on the currently-quoted side gets
# wide, you're more likely to get stuck holding a contract you can't exit
# near what you paid (thin book, no one on the other side near your price).
# SPREAD_BLOCK_CENTS is the spread (in cents) at or above which buying gets
# disabled and a "low betting liquidity" warning shows -- see
# _current_spread_cents() / _update_liquidity_guard().
SPREAD_BLOCK_CENTS = 5

# Limit slider (bottom row): three handles on one 0.5c-99.5c track, 1c steps,
# offset half a cent so a level never ties a whole-cent quote:
#   stop sell  -- sell the held contract once its bid <= this
#   limit buy  -- with [DN]/[UP] armed, buy that side ONCE when its ask <= this
#   limit sell -- sell the held contract once its bid >= this
# Kept in order (stop < buy < sell), spaced by LIMIT_GAP_TIERS -- the gaps
# depend on where the limit buy sits (wider spacing for pricier buys). The
# stop is always live, lowest LIMIT_STOP_MIN; a 0c bid is ignored (that's
# usually an empty book, not a real price). Sell at 99.5c is LIVE: Kalshi
# quotes sub-penny ticks near 100c on many markets (bids like 99.7c, which the
# buttons round to "100c"), so it sells once the bid passes 99.5c; on a market
# with whole-cent ticks only (bid tops out at 99c) it simply never fires and
# the position rides to settlement. Triggers use exact sub-penny prices.
# Sells apply to every position,
# manual or slider-bought. An unfilled arm is cleared at rollover / asset switch.
LIMIT_SLIDER_MIN = 0.5
LIMIT_SLIDER_MAX = 99.5
LIMIT_DEFAULTS = (5.5, 32.5, 99.5)          # (stop sell, limit buy, limit sell)
LIMIT_STOP_MIN = 5.5         # lowest the stop sell can go
LIMIT_BUY_RANGE = (15.5, 90.5)   # limit buy limits (90.5 + 9c gap = 99.5 sell ceiling)
# (buy from, buy below, stop->buy gap, buy->sell gap) -- by the limit buy's level
LIMIT_GAP_TIERS = ((15.5, 33.5, 10, 7),
                   (33.5, 66.5, 13, 8),
                   (66.5, 91.5, 16, 9))
LIMIT_COLORS = ("#c0392b", "#2980b9", "#27ae60")
# Cheap-contract rule: a position bought under PENNY_ENTRY_MAX cents ignores
# the slider's stop/limit sell -- it either sells at a take-profit multiple of
# what you paid or rides to settlement. The multiple slides with the entry:
# 3x at/under 1.5c down to 1.6x at 15.5c, straight line in between
# (e.g. 1c -> 3x, 5c -> 2.65x, 10c -> 2.15x, 15c -> 1.65x). See _tp_multiple.
PENNY_ENTRY_MAX = 15.5
# Lower-third arming: with the limit buy under ARM_RISE_BELOW and the armed
# side's ask already UNDER it, the arm waits for the ask to climb up to the
# level before buying (instead of buying the cheap price straight away). If
# the fill still lands under PENNY_ENTRY_MAX, the take-profit multiple applies.
ARM_RISE_BELOW = 88.5
TP_MULT_LOW = (1.5, 3.0)     # (entry cents, multiple) -- at/under this entry: 3x
TP_MULT_HIGH = (15.5, 1.6)   # ...sliding down to 1.6x at 15.5c
PENNY_RESTING_ORDER = True   # live: post the take-profit as a resting limit sell on Kalshi


def tp_multiple(entry_cents):
    """Take-profit multiple for a cheap entry (see TP_MULT_LOW / TP_MULT_HIGH)."""
    (e0, m0), (e1, m1) = TP_MULT_LOW, TP_MULT_HIGH
    if entry_cents <= e0:
        return m0
    if entry_cents >= e1:
        return m1
    return m0 + (entry_cents - e0) / (e1 - e0) * (m1 - m0)
TP_FILL_CHECK_SECONDS = 2    # how often to check that resting sell for fills
LIMIT_TRACK_HEIGHT = 64      # canvas pixels -- sized for a phone screen
LIMIT_HANDLE_RADIUS = 20     # handle size (bigger = easier to grab)


# ---------------------------------------------------------------------------
# Session boundary math
# ---------------------------------------------------------------------------
# Significant figures shown by format_value_metric: the legend's target
# level and the header price use METRIC_SIGFIGS; the y-axis ticks use
# METRIC_SIGFIGS_AXIS.
METRIC_SIGFIGS = 5
METRIC_SIGFIGS_AXIS = 5


def draw_bubble_logo(ax, text=LOGO_TEXT, colors=LOGO_COLORS):
    """Draws `text` as fat, outlined, multicolor bubble letters filling `ax`:
    each glyph is a vector path (TextPath) layered as drop shadow -> thick
    rounded dark outline -> colored fill with a white rim -> thin highlight,
    with alternate letters bobbed up a touch. Uses matplotlib's bundled
    DejaVu Sans Bold, so it looks the same on any device. Line widths are
    scaled to the axes' current size (outlines stay proportional to the
    letters), so call it again after the figure is resized -- see
    _redraw_logo."""
    ax.cla()
    ax.set_axis_off()
    prop = FontProperties(family="DejaVu Sans", weight="bold")
    size, x = 10.0, 0.0
    letters = []
    for i, ch in enumerate(text):
        tp = TextPath((0, 0), ch, size=size, prop=prop)
        ext = tp.get_extents()
        tp = tp.transformed(Affine2D().translate(x - ext.x0, (i % 2) * 0.35))
        letters.append((tp, colors[i % len(colors)]))
        # letters overlap slightly (bubble look); narrow ones get breathing room
        x += ext.width - min(0.55, 0.12 * ext.width) + (0.35 if ext.width < 2.5 else 0)
    x_lo, x_hi, y_lo, y_hi = -1.2, x + 1.2, -3.2, size + 1.5
    # points per data unit at the axes' current size (aspect is equal, so the
    # tighter of width / height wins)
    pos, fig = ax.get_position(original=True), ax.figure   # the full band, not the aspect-shrunk box
    unit_pt = min(pos.width * fig.get_figwidth() * 72 / (x_hi - x_lo),
                  pos.height * fig.get_figheight() * 72 / (y_hi - y_lo))
    lw_out, lw_rim, lw_shine = 0.9 * unit_pt, 0.25 * unit_pt, 0.12 * unit_pt
    for tp, color in letters:
        shadow = tp.transformed(Affine2D().translate(0.35, -0.45))
        ax.add_patch(PathPatch(shadow, fc="#00000055", ec="#00000055", lw=lw_out,
                               joinstyle="round", capstyle="round"))
        ax.add_patch(PathPatch(tp, fc=LOGO_OUTLINE, ec=LOGO_OUTLINE, lw=lw_out,
                               joinstyle="round", capstyle="round"))
        ax.add_patch(PathPatch(tp, fc=color, ec="white", lw=lw_rim, joinstyle="round"))
        shine = tp.transformed(Affine2D().translate(-0.18, 0.22))
        ax.add_patch(PathPatch(shine, fc="none", ec="#ffffff99", lw=lw_shine, joinstyle="round"))
    ax.set_xlim(x_lo, x_hi)
    ax.set_ylim(y_lo, y_hi)
    ax.set_aspect("equal", anchor="C")


def format_value_metric(value, sigfigs=METRIC_SIGFIGS):
    """Metric-prefix money shorthand to `sigfigs` significant figures, e.g.
    (3 sf) 64957.12 -> '65.0K', 1234567 -> '1.23M', 0.5 -> '50.0c'.
    Accepts a number or a '$'-prefixed string; returns the input
    unchanged if it can't be parsed. Same prefix table as the original
    format_value, but the decimal count adapts to sigfigs."""
    try:
        value = float(str(value).replace("$", "").replace(",", ""))
    except (ValueError, TypeError):
        return value
    prefixes = [
        (1e12, "T"), (1e9, "G"), (1e6, "M"), (1e3, "K"),
        (1e0, ""), (1e-2, "c"), (1e-3, "m"), (1e-6, "\u03bc"), (1e-9, "n")]
    for scale, prefix in prefixes:
        if abs(value) >= scale:
            scaled = value / scale
            int_digits = int(math.floor(math.log10(abs(scaled)))) + 1
            decimals = max(0, sigfigs - int_digits)
            return f"{scaled:.{decimals}f}{prefix}"
    return "0"


def session_bounds(now: datetime):
    """Returns (session_start, session_end) for whichever SESSION_MINUTES
    block `now` falls into, aligned to :00/:15/:30/:45."""
    floored_minute = (now.minute // SESSION_MINUTES) * SESSION_MINUTES
    start = now.replace(minute=floored_minute, second=0, microsecond=0)
    end = start + timedelta(minutes=SESSION_MINUTES)
    return start, end


# ---------------------------------------------------------------------------
# REST backfill (called once at startup, from the background thread)
# ---------------------------------------------------------------------------
def sign_rest_headers(private_key, api_key_id, method, path):
    timestamp = str(int(time.time() * 1000))
    message = f"{timestamp}{method}{path}".encode()
    signature = private_key.sign(
        message,
        padding.PSS(mgf=padding.MGF1(hashes.SHA256()), salt_length=padding.PSS.MAX_LENGTH),
        hashes.SHA256(),
    )
    return {
        "KALSHI-ACCESS-KEY": api_key_id,
        "KALSHI-ACCESS-TIMESTAMP": timestamp,
        "KALSHI-ACCESS-SIGNATURE": base64.b64encode(signature).decode(),
    }


def fetch_backfill(private_key, api_key_id, index_id, session_start, lookback_seconds=0):
    """Pulls recent CF Benchmarks values via REST and returns the
    (datetime, price) points at/after (session_start - lookback_seconds),
    sorted ascending. lookback_seconds > 0 pulls in history from BEFORE the
    session even starts, both so the Bollinger band computation has
    something to chew on immediately and so the chart's pre-session
    lead-in has data to show -- see BACKFILL_LOOKBACK_SECONDS,
    BOLLINGER_LOOKBACK_SECONDS, and self.lookback_points. These points get
    routed into lookback_points; the portion within PRE_SESSION_LEAD_MINUTES
    of session_start is what update_plot displays, the rest is purely to
    warm up the band math."""
    headers = sign_rest_headers(private_key, api_key_id, "GET", REST_VALUES_PATH)
    url = f"{REST_BASE_URL}{REST_VALUES_PATH}"
    resp = requests.get(url, headers=headers, params={"id": index_id}, timeout=15)
    resp.raise_for_status()
    payload = resp.json().get("data", {}).get("payload", [])

    earliest = session_start - timedelta(seconds=lookback_seconds)
    earliest_ms = int(earliest.timestamp() * 1000)
    points = []
    for entry in payload:
        try:
            tick_ms = int(entry["time"])
            price = float(entry["value"])
        except (KeyError, ValueError, TypeError):
            continue
        if tick_ms >= earliest_ms:
            points.append((datetime.fromtimestamp(tick_ms / 1000.0), price))
    points.sort(key=lambda p: p[0])
    return points


def fetch_balance(private_key, api_key_id):
    """GET /portfolio/balance -- returns the available balance in dollars
    (the endpoint reports cents as an int; balance_dollars is also
    available as a fixed-point string if more precision is ever needed)."""
    headers = sign_rest_headers(private_key, api_key_id, "GET", REST_BALANCE_PATH)
    url = f"{REST_BASE_URL}{REST_BALANCE_PATH}"
    resp = requests.get(url, headers=headers, timeout=15)
    resp.raise_for_status()
    data = resp.json()
    return data["balance"] / 100.0


# ---------------------------------------------------------------------------
# Exchange sharding: Kalshi keeps a SEPARATE balance per exchange shard and
# runs collateral checks inside each shard's matching engine. Crypto markets
# live on shard 2, so money sitting on shard 0 gets rejected with
# insufficient_balance even though the account total looks fine. The Kalshi
# app/web auto-moves funds between shards; the API does not -- so
# ensure_shard_funded() tops up the market's shard before every live buy.
# ---------------------------------------------------------------------------
REST_TRANSFER_PATH = "/trade-api/v2/portfolio/intra_exchange_instance_transfer"
SHARD_TOPUP_HEADROOM_DOLLARS = 0.50  # moved on top of the shortfall so the
                                      # retry chase / rounding never comes up
                                      # a few cents short


def fetch_shard_balances(private_key, api_key_id):
    """{exchange_index: dollars} from GET /portfolio/balance's
    balance_breakdown. Falls back to {0: total} if Kalshi doesn't send a
    breakdown (i.e. everything is still on the default shard)."""
    headers = sign_rest_headers(private_key, api_key_id, "GET", REST_BALANCE_PATH)
    resp = requests.get(f"{REST_BASE_URL}{REST_BALANCE_PATH}", headers=headers, timeout=15)
    resp.raise_for_status()
    data = resp.json()
    breakdown = data.get("balance_breakdown")
    if not breakdown:
        return {0: data["balance"] / 100.0}
    out = {}
    for b in breakdown:
        try:
            # NOT cents like the top-level "balance" -- each breakdown entry
            # is a fixed-point dollar string, e.g. "9.7000"
            out[int(b["exchange_index"])] = float(b["balance"])
        except (KeyError, ValueError, TypeError):
            continue
    return out


def transfer_between_shards(private_key, api_key_id, src_shard, dst_shard, dollars):
    """POST /portfolio/intra_exchange_instance_transfer -- moves primary-
    account funds between shards with no clearing delay. amount is in
    centicents (1 cent = 100 centicents). Processed asynchronously."""
    body = {
        "client_transfer_id": str(uuid.uuid4()),
        "source": "event_contract",
        "destination": "event_contract",
        "source_exchange_shard": src_shard,
        "destination_exchange_shard": dst_shard,
        "amount": int(round(dollars * 10000)),
    }
    headers = sign_rest_headers(private_key, api_key_id, "POST", REST_TRANSFER_PATH)
    resp = requests.post(f"{REST_BASE_URL}{REST_TRANSFER_PATH}", headers=headers,
                         json=body, timeout=15)
    if resp.status_code >= 400:
        try:
            detail = resp.json()
        except ValueError:
            detail = resp.text
        raise RuntimeError(f"Kalshi transfer {resp.status_code}: {detail}")
    return resp.json().get("transfer_id")


def ensure_shard_funded(private_key, api_key_id, shard, needed_dollars, on_status=None):
    """Makes sure `shard` holds at least needed_dollars, pulling the
    shortfall (+ SHARD_TOPUP_HEADROOM_DOLLARS) from whichever other shard
    has the most money. Waits up to ~5s for the async transfer to land.
    Returns dollars moved (0.0 if already funded). Raises if the account
    as a whole can't cover it or the transfer never shows up."""
    balances = fetch_shard_balances(private_key, api_key_id)
    have = balances.get(shard, 0.0)
    shortfall = needed_dollars - have
    if shortfall <= 0:
        return 0.0

    others = {i: b for i, b in balances.items() if i != shard and b > 0}
    if not others:
        raise RuntimeError(f"shard {shard} has ${have:.2f}, need ${needed_dollars:.2f}, "
                           f"and no other shard has funds")
    src = max(others, key=others.get)
    amount = min(others[src], shortfall + SHARD_TOPUP_HEADROOM_DOLLARS)
    if amount < shortfall:
        raise RuntimeError(f"not enough total balance: need ${needed_dollars:.2f} on shard "
                           f"{shard}, only ${have + others[src]:.2f} available")

    if on_status:
        on_status(f"moving ${amount:.2f} from shard {src} -> {shard}")
    transfer_between_shards(private_key, api_key_id, src, shard, amount)

    for _ in range(10):
        time.sleep(0.5)
        if fetch_shard_balances(private_key, api_key_id).get(shard, 0.0) >= needed_dollars:
            return amount
    raise RuntimeError(f"transfer to shard {shard} sent but hasn't landed yet -- try again")


def _order_price_cents(action, side, ref_price_cents, extra_cents=0):
    """Computes the (book_side, price_cents) an order should cross at.
    extra_cents stacks on top of ORDER_BUFFER_CENTS -- retries pass a
    growing extra_cents to chase the price more aggressively (higher for
    a buy, lower for a sell) each attempt. Clamped to the 1-99 cent hard
    limits either way, which doubles as the "can't chase this any
    further" signal for the caller."""
    buffer_cents = ORDER_BUFFER_CENTS + extra_cents
    if side == "yes":
        if action == "buy":
            return "bid", min(99, ref_price_cents + buffer_cents)
        else:
            return "ask", max(1, ref_price_cents - buffer_cents)
    else:  # side == "no" -> convert to the YES-leg equivalent
        yes_equiv_cents = 100 - ref_price_cents
        if action == "buy":
            return "ask", max(1, yes_equiv_cents - buffer_cents)
        else:
            return "bid", min(99, yes_equiv_cents + buffer_cents)


def place_market_order(private_key, api_key_id, ticker, action, side, count, ref_price_cents,
                        extra_cents=0, exchange_index=0):
    """Places a real order: an immediate-or-cancel limit that crosses the
    spread (by ORDER_BUFFER_CENTS, plus extra_cents on a retry) to fill
    like a market order would. Ported from
    CryptoClockBot.KalshiClient.place_market_order -- same buffer, same
    yes/no-leg conversion for the 'no' side -- plus
    self_trade_prevention_type, which the V2 create-order schema requires
    and the ported version was missing (this was causing the 400s)."""
    book_side, price_cents = _order_price_cents(action, side, ref_price_cents, extra_cents)

    body = {
        "ticker": ticker,
        "client_order_id": str(uuid.uuid4()),
        "side": book_side,
        "count": f"{count:.2f}",
        "price": f"{price_cents / 100:.2f}",
        "time_in_force": "immediate_or_cancel",
        "self_trade_prevention_type": "taker_at_cross",
        "subaccount": 0,       # primary account -- required now that Kalshi
                                # routes orders across exchange shards; omitting
                                # this is what was causing the user_not_found /
                                # "Exchange Sharding documentation" 404s
        "exchange_index": exchange_index,  # must match the shard the market
                                # itself lives on (see the 'exchange_index'
                                # field on the market object from GET
                                # /markets) -- crypto markets are being
                                # migrated off shard 0, so hardcoding 0 here
                                # is what was causing market_not_found 404s
    }
    headers = sign_rest_headers(private_key, api_key_id, "POST", REST_ORDERS_PATH)
    url = f"{REST_BASE_URL}{REST_ORDERS_PATH}"
    resp = requests.post(url, headers=headers, json=body, timeout=15)
    if resp.status_code >= 400:
        # Surface Kalshi's actual error body (code/message/details) instead
        # of just the generic "400 Client Error" text -- that's the part
        # that actually says what was wrong with the request.
        try:
            detail = resp.json()
        except ValueError:
            detail = resp.text
        raise RuntimeError(f"Kalshi {resp.status_code}: {detail}")
    return resp.json()


def place_resting_sell(private_key, api_key_id, ticker, side, count, price_cents, exchange_index=0):
    """Rests a good-till-canceled limit SELL on Kalshi's book for `count`
    contracts of `side` ('yes'/'no') at price_cents (whole cents). Selling NO
    at P is posted as a YES bid at 100-P, same leg conversion as
    _order_price_cents. Returns the order_id. The exchange cancels it on its
    own when the market closes."""
    book_side, px = ("ask", price_cents) if side == "yes" else ("bid", 100 - price_cents)
    body = {
        "ticker": ticker,
        "client_order_id": str(uuid.uuid4()),
        "side": book_side,
        "count": f"{count:.2f}",
        "price": f"{px / 100:.2f}",
        "time_in_force": "good_till_canceled",
        "self_trade_prevention_type": "taker_at_cross",
        "subaccount": 0,
        "exchange_index": exchange_index,
    }
    headers = sign_rest_headers(private_key, api_key_id, "POST", REST_ORDERS_PATH)
    resp = requests.post(f"{REST_BASE_URL}{REST_ORDERS_PATH}", headers=headers, json=body, timeout=15)
    if resp.status_code >= 400:
        try:
            detail = resp.json()
        except ValueError:
            detail = resp.text
        raise RuntimeError(f"Kalshi {resp.status_code}: {detail}")
    order_id = resp.json().get("order_id")
    if not order_id:
        raise RuntimeError("no order_id returned for resting sell")
    return order_id


def cancel_order(private_key, api_key_id, order_id, ticker, exchange_index=0):
    """DELETE /portfolio/events/orders/{order_id} (V2 cancel). Returns the
    contracts canceled (reduced_by). Raises on HTTP error -- a 404 usually
    means it already filled or the market closed."""
    path = f"{REST_ORDERS_PATH}/{order_id}"
    headers = sign_rest_headers(private_key, api_key_id, "DELETE", path)
    resp = requests.delete(f"{REST_BASE_URL}{path}", headers=headers, timeout=15,
                           params={"market_ticker": ticker, "exchange_index": exchange_index})
    if resp.status_code >= 400:
        try:
            detail = resp.json()
        except ValueError:
            detail = resp.text
        raise RuntimeError(f"Kalshi {resp.status_code}: {detail}")
    return float(resp.json().get("reduced_by", "0") or 0)


def order_fill_totals(private_key, api_key_id, order_id, kalshi_side):
    """(filled_contracts, proceeds_dollars) so far for an order, from its fills."""
    price_field = "yes_price_dollars" if kalshi_side == "yes" else "no_price_dollars"
    filled = proceeds = 0.0
    for f in get_fills_for_order(private_key, api_key_id, order_id):
        c = float(f.get("count_fp", "0") or 0)
        filled += c
        proceeds += c * float(f.get(price_field, "0") or 0)
    return filled, proceeds


def get_fills_for_order(private_key, api_key_id, order_id):
    """GET /portfolio/fills?order_id=... -- ground truth for what an order
    actually did. This is the documented way to confirm a V2 order (the
    legacy GET /portfolio/orders/{id} 404s for orders placed via
    /portfolio/events/orders -- that's what get_order used to hit)."""
    headers = sign_rest_headers(private_key, api_key_id, "GET", REST_FILLS_PATH)
    url = f"{REST_BASE_URL}{REST_FILLS_PATH}"
    resp = requests.get(url, headers=headers, params={"order_id": order_id}, timeout=15)
    if resp.status_code >= 400:
        try:
            detail = resp.json()
        except ValueError:
            detail = resp.text
        raise RuntimeError(f"Kalshi {resp.status_code}: {detail}")
    return resp.json().get("fills", [])


def confirm_order_fill(private_key, api_key_id, order_id, kalshi_side, attempts=5, delay=0.3):
    """Polls get_fills_for_order until at least one fill shows up (IOC
    orders resolve almost immediately) or attempts run out, then returns
    (filled_contracts, filled_cost_dollars).

    kalshi_side is 'yes' or 'no' -- whichever leg WE submitted the order
    for (up=yes, down=no), known from our own call, not inferred from the
    fill. That's what determines which price field is "what we actually
    paid/received": yes_price_dollars and no_price_dollars always sum to
    $1 and represent the market's quote from the YES side regardless of
    whether the order was a buy or a sell, so book_side (bid/ask, which
    only encodes buy-vs-sell direction) is the wrong thing to key off of
    -- that was the earlier bug that showed a sell at the wrong price.
    An empty result after all attempts means "don't assume this filled"
    -- not "confirmed zero"."""
    fills = []
    for _ in range(attempts):
        fills = get_fills_for_order(private_key, api_key_id, order_id)
        if fills:
            break
        time.sleep(delay)

    price_field = "yes_price_dollars" if kalshi_side == "yes" else "no_price_dollars"
    filled = 0.0
    cost = 0.0
    for f in fills:
        count = float(f.get("count_fp", "0") or 0)
        price = float(f.get(price_field, "0") or 0)
        filled += count
        cost += count * price
    return filled, cost


def place_and_confirm_with_retry(private_key, api_key_id, ticker, action, side, count,
                                  ref_price_cents, on_retry=None, exchange_index=0):
    """place_market_order + confirm_order_fill, but if an attempt comes
    back with 0 fills (the IOC order crossed no liquidity) it retries at
    a price 1 cent more aggressive than the last attempt -- higher for a
    buy, lower for a sell -- up to RETRY_MAX_EXTRA_CENTS past
    ORDER_BUFFER_CENTS, or until price_cents hits the 1/99 cent hard
    limit, whichever comes first. This is what lets the UI stop telling
    the user to go check Kalshi for an ordinary missed fill -- it just
    chases the price itself and only gives up once there's genuinely
    nowhere further to chase it.

    on_retry(attempt, price_cents), if given, is called right before
    each retry attempt (i.e. NOT before the first one) so the caller can
    push a live "retrying" status update.

    Returns (filled, amount, order_id, gave_up):
      - filled > 0            -> success, amount is $ paid/received
      - filled == 0, order_id set, gave_up True   -> chased to the limit,
        never filled -- caller should show "try again"
      - filled == 0, order_id None                -> couldn't even
        confirm the order was placed -- caller should tell the user to
        check Kalshi directly, same as before (this is the one case
        retrying can't help with)
    """
    extra_cents = 0
    attempt = 1
    order_id = None
    while True:
        if attempt > 1 and on_retry:
            _, price_cents = _order_price_cents(action, side, ref_price_cents, extra_cents)
            on_retry(attempt, price_cents)

        result = place_market_order(private_key, api_key_id, ticker, action, side, count,
                                     ref_price_cents, extra_cents=extra_cents,
                                     exchange_index=exchange_index)
        order_id = result.get("order_id")
        if not order_id:
            return 0.0, 0.0, None, False

        filled, amount = confirm_order_fill(private_key, api_key_id, order_id, side)
        if filled > 0:
            return filled, amount, order_id, False

        _, price_cents = _order_price_cents(action, side, ref_price_cents, extra_cents)
        boundary_hit = price_cents <= 1 or price_cents >= 99
        if boundary_hit or extra_cents >= RETRY_MAX_EXTRA_CENTS:
            return 0.0, 0.0, order_id, True

        extra_cents += 1
        attempt += 1


def fetch_market(private_key, api_key_id, ticker):
    """GET /markets/{ticker} -- used to poll a closed market for its
    settlement result ('yes'/'no' once resolved, absent/other before)."""
    path = f"{REST_MARKETS_PATH}/{ticker}"
    headers = sign_rest_headers(private_key, api_key_id, "GET", path)
    url = f"{REST_BASE_URL}{path}"
    resp = requests.get(url, headers=headers, timeout=15)
    resp.raise_for_status()
    return resp.json().get("market", {})


def fetch_current_market(private_key, api_key_id, series_ticker):
    """GET /markets?series_ticker=...&status=open, and returns whichever
    market is live right now -- i.e. open_time <= now < close_time -- and
    closes soonest. Markets whose close_time has already passed are
    ignored even if Kalshi still lists them as 'open' (otherwise an expired
    window's floor_strike would be used as the target level). None if
    nothing live."""
    headers = sign_rest_headers(private_key, api_key_id, "GET", REST_MARKETS_PATH)
    url = f"{REST_BASE_URL}{REST_MARKETS_PATH}"
    params = {"series_ticker": series_ticker, "status": "open", "limit": 10}
    resp = requests.get(url, headers=headers, params=params, timeout=15)
    resp.raise_for_status()
    markets = resp.json().get("markets", [])
    if not markets:
        return None
    now_utc = datetime.now(timezone.utc)

    def ts(m, key):
        try:
            return datetime.fromisoformat(m[key].replace("Z", "+00:00"))
        except (KeyError, ValueError, TypeError, AttributeError):
            return None

    live = []
    for m in markets:
        close = ts(m, "close_time")
        opened = ts(m, "open_time")
        if close is None or close <= now_utc:
            continue
        if opened is not None and opened > now_utc:
            continue
        live.append((close, m))
    if not live:
        return None
    return min(live, key=lambda cm: cm[0])[1]


def crossing_events(ticks, strike, band_pct, count_from=None):
    """Datetimes at which price flipped from beyond +band to beyond -band of
    `strike` (or back) across `ticks` ((datetime, price), ascending). The
    first side price lands on isn't a crossing; ticks inside the dead band
    are ignored."""
    band = strike * band_pct / 100.0
    state, events = None, []
    for dt, price in ticks:
        if price >= strike + band:
            s = 1
        elif price <= strike - band:
            s = -1
        else:
            continue
        # state tracks every tick, but only late-window flips are recorded
        if state is not None and s != state and (count_from is None or dt >= count_from):
            events.append(dt)
        state = s
    return events


def fetch_crossing_history(private_key, api_key_id, index_id, series_ticker, session_start):
    """Crossing events (see crossing_events) for the COMPLETED windows inside
    the last CROSSING_ROUNDS windows, each against its own floor_strike /
    cap_strike. Ticks come from the values endpoint (it holds ~60 min);
    strikes from settled/closed markets of the series. The in-progress
    window (>= session_start) is left to live tracking. Raises if no
    markets come back, so the caller doesn't mistake 'no data' for '0'."""
    now = datetime.now()
    cutoff = session_start - timedelta(minutes=SESSION_MINUTES * CROSSING_ROUNDS)
    ticks = fetch_backfill(private_key, api_key_id, index_id, now,
                           lookback_seconds=(now - cutoff).total_seconds())
    markets = {}
    for status in ("settled", "closed"):
        try:
            headers = sign_rest_headers(private_key, api_key_id, "GET", REST_MARKETS_PATH)
            resp = requests.get(f"{REST_BASE_URL}{REST_MARKETS_PATH}", headers=headers,
                                params={"series_ticker": series_ticker, "status": status,
                                        "limit": 20}, timeout=15)
            resp.raise_for_status()
            for m in resp.json().get("markets", []):
                markets[m.get("ticker")] = m
        except Exception:
            continue
    if not markets or not ticks:
        raise RuntimeError("no market/tick history")
    events = []
    for m in markets.values():
        try:
            close = datetime.fromisoformat(m["close_time"].replace("Z", "+00:00"))
            close = close.astimezone().replace(tzinfo=None)
        except (KeyError, ValueError, TypeError, AttributeError):
            continue
        strike = m.get("floor_strike")
        if strike is None:
            strike = m.get("cap_strike")
        if strike is None:
            continue
        start = max(close - timedelta(minutes=SESSION_MINUTES), cutoff)
        if close > session_start + timedelta(seconds=1) or close <= cutoff:
            continue
        window = [p for p in ticks if start <= p[0] < close]
        late_start = close - timedelta(seconds=CROSSING_LATE_SECONDS)
        events.extend(crossing_events(window, float(strike), CROSSING_BAND_PCT,
                                      count_from=late_start))
    return events


# ---------------------------------------------------------------------------
# WebSocket streaming (background thread)
# ---------------------------------------------------------------------------
def sign_ws_headers(private_key, api_key_id):
    timestamp = str(int(time.time() * 1000))
    message = f"{timestamp}GET{WS_SIGN_PATH}".encode()
    signature = private_key.sign(
        message,
        padding.PSS(mgf=padding.MGF1(hashes.SHA256()), salt_length=padding.PSS.MAX_LENGTH),
        hashes.SHA256(),
    )
    return {
        "KALSHI-ACCESS-KEY": api_key_id,
        "KALSHI-ACCESS-TIMESTAMP": timestamp,
        "KALSHI-ACCESS-SIGNATURE": base64.b64encode(signature).decode(),
    }


async def poll_balance_periodically(private_key, api_key_id, balance_queue,
                                     stop_event, status_queue):
    """Runs alongside the websocket connection (own task, not blocked by
    reconnects) and pushes the current available balance onto balance_queue
    every BALANCE_POLL_SECONDS. fetch_balance is a blocking requests call,
    so it's farmed out to the default executor to avoid stalling the loop."""
    loop = asyncio.get_event_loop()
    while not stop_event.is_set():
        try:
            balance = await loop.run_in_executor(None, fetch_balance, private_key, api_key_id)
            balance_queue.put_nowait(balance)
        except Exception as e:
            status_queue.put_nowait(f"balance fetch failed ({type(e).__name__})")
        for _ in range(BALANCE_POLL_SECONDS * 10):
            if stop_event.is_set():
                break
            await asyncio.sleep(0.1)


async def poll_market_periodically(private_key, api_key_id, series_ticker, market_queue,
                                    stop_event, status_queue):
    """Same pattern as poll_balance_periodically, but for the current
    session's up/down contract (yes/no bid & ask, in dollar strings)."""
    loop = asyncio.get_event_loop()
    while not stop_event.is_set():
        try:
            market = await loop.run_in_executor(None, fetch_current_market, private_key,
                                                  api_key_id, series_ticker)
            if market:
                market_queue.put_nowait(market)
        except Exception as e:
            status_queue.put_nowait(f"market fetch failed ({type(e).__name__})")
        for _ in range(int(MARKET_POLL_SECONDS * 10)):
            if stop_event.is_set():
                break
            await asyncio.sleep(0.1)


async def poll_pending_settlements(private_key, api_key_id, pending_tickers_queue,
                                    settlement_queue, stop_event, status_queue):
    """Watches whatever tickers the app hands it (markets that closed while
    a position was still held) and polls each one's result field until it
    settles ('yes'/'no'), then reports (ticker, result) back. Mirrors
    CryptoClockBot's pending_settlement loop."""
    watched = set()
    loop = asyncio.get_event_loop()
    while not stop_event.is_set():
        try:
            while True:
                watched.add(pending_tickers_queue.get_nowait())
        except queue.Empty:
            pass

        for ticker in list(watched):
            try:
                market = await loop.run_in_executor(None, fetch_market, private_key, api_key_id, ticker)
            except Exception as e:
                status_queue.put_nowait(f"settlement check failed for {ticker} ({type(e).__name__})")
                continue
            result = market.get("result")
            if result in ("yes", "no"):
                settlement_queue.put_nowait((ticker, result))
                watched.discard(ticker)

        for _ in range(int(MARKET_POLL_SECONDS * 10)):
            if stop_event.is_set():
                break
            await asyncio.sleep(0.1)


async def stream_index(private_key, api_key_id, index_id, series_ticker, session_start,
                        data_queue, balance_queue, market_queue,
                        pending_tickers_queue, settlement_queue, stop_event, status_queue):
    """Does the one-time REST backfill, then connects to the WebSocket and
    pushes (datetime, price) tuples onto data_queue as they arrive.
    Reconnects with exponential backoff on any error, until stop_event is
    set. Rollover to a new session is handled entirely on the Tkinter side
    (this stream just keeps running and keeps emitting ticks)."""
    try:
        status_queue.put_nowait("backfilling session history...")
        backfill_points = fetch_backfill(private_key, api_key_id, index_id, session_start,
                                          lookback_seconds=BACKFILL_LOOKBACK_SECONDS)
        for point in backfill_points:
            data_queue.put_nowait(point)
    except Exception as e:
        status_queue.put_nowait(f"backfill failed ({type(e).__name__}) -- continuing live-only")

    # Balance and market-price polling each run as their own task so a
    # websocket reconnect/backoff never delays either of them.
    asyncio.create_task(poll_balance_periodically(private_key, api_key_id, balance_queue,
                                                   stop_event, status_queue))
    asyncio.create_task(poll_market_periodically(private_key, api_key_id, series_ticker, market_queue,
                                                  stop_event, status_queue))
    asyncio.create_task(poll_pending_settlements(private_key, api_key_id, pending_tickers_queue,
                                                  settlement_queue, stop_event, status_queue))

    backoff = 1
    while not stop_event.is_set():
        try:
            headers = sign_ws_headers(private_key, api_key_id)
            ssl_context = ssl.create_default_context()
            status_queue.put_nowait("connecting...")
            async with websockets.connect(WS_URL, additional_headers=headers, ssl=ssl_context) as ws:
                subscribe_msg = {
                    "id": 1,
                    "cmd": "subscribe",
                    "params": {
                        "channels": ["cfbenchmarks_value"],
                        "index_ids": [index_id],
                    },
                }
                await ws.send(json.dumps(subscribe_msg))
                status_queue.put_nowait(f"streaming {index_id}".replace('USD_RTI', '').replace('BRTI','BTC'))
                backoff = 1  # reset backoff after a successful connect

                async for raw_message in ws:
                    if stop_event.is_set():
                        break
                    try:
                        outer = json.loads(raw_message)
                    except json.JSONDecodeError:
                        continue
                    if outer.get("type") != "cfbenchmarks_value":
                        continue
                    msg = outer.get("msg", {})
                    if msg.get("index_id") != index_id:
                        continue
                    try:
                        inner = json.loads(msg["data"])
                        price = float(inner["value"])
                        tick_ms = int(inner["time"])
                    except (KeyError, ValueError, TypeError):
                        continue
                    dt = datetime.fromtimestamp(tick_ms / 1000.0)
                    data_queue.put_nowait((dt, price))

        except Exception as e:
            status_queue.put_nowait(f"disconnected ({type(e).__name__}) -- retrying in {backoff}s")
            for _ in range(backoff * 10):
                if stop_event.is_set():
                    break
                time.sleep(0.1)
            backoff = min(backoff * 2, RECONNECT_BACKOFF_MAX)

    status_queue.put_nowait("stopped")


def start_background_thread(session_start, index_id, series_ticker, data_queue,
                             balance_queue, market_queue, pending_tickers_queue,
                             settlement_queue, stop_event, status_queue):
    if "PUT-YOUR" in API_KEY_ID or "PUT-YOUR" in PRIVATE_KEY_PATH:
        status_queue.put_nowait("ERROR: set API_KEY_ID / PRIVATE_KEY_PATH at the top of the script")
        return None

    with open(PRIVATE_KEY_PATH, "rb") as f:
        private_key = serialization.load_pem_private_key(f.read(), password=None)

    def runner():
        asyncio.run(stream_index(private_key, API_KEY_ID, index_id, series_ticker,
                                  session_start, data_queue, balance_queue, market_queue,
                                  pending_tickers_queue, settlement_queue, stop_event, status_queue))

    thread = threading.Thread(target=runner, daemon=True)
    thread.start()
    return thread


# ---------------------------------------------------------------------------
# Tkinter app (main thread)
# ---------------------------------------------------------------------------
class SessionChartApp:
    def __init__(self, root):
        self.root = root
        self.root.title(f"Kalshi Live {DEFAULT_ASSET} -- {SESSION_MINUTES}-min sessions")
        self.root.geometry("900x760")

        # Loaded here (not just in the background thread) so live order
        # placement -- triggered synchronously from a button click -- has
        # a key ready without waiting on the background thread's own copy.
        self.private_key = None
        try:
            with open(PRIVATE_KEY_PATH, "rb") as f:
                self.private_key = serialization.load_pem_private_key(f.read(), password=None)
        except Exception as e:
            print(f"Could not load private key for live orders ({type(e).__name__}: {e})")

        self.data_queue = queue.Queue()
        self.balance_queue = queue.Queue()
        self.market_queue = queue.Queue()
        self.pending_tickers_queue = queue.Queue()
        self.settlement_queue = queue.Queue()
        self.status_queue = queue.Queue()
        self.und15_queue = queue.Queue()   # (symbol, 3m bars) from _start_und15_fetch (name kept)
        self.und15_bars = None             # cached (symbol, bars) for the chart title
        self._last_und15 = None            # last (up, nt, dn, n) shown in the title
        self._last_und3m_rsi = None        # last 3m-bar RSI shown in the title
        self.sigma3m_pct = None            # 3m-bar return sigma, % (flip odds)
        self.stop_event = threading.Event()
        self.points = deque()  # (datetime, price) for the CURRENT session only
        self.lookback_points = deque()  # rolling BACKFILL_LOOKBACK_SECONDS
                                          # window, spans session boundaries
                                          # (unlike self.points) -- feeds
                                          # _compute_bollinger_bands, and the
                                          # PRE_SESSION_LEAD_MINUTES-wide
                                          # tail of it is what update_plot
                                          # displays as the chart's lead-in
        self.current_asset = DEFAULT_ASSET

        # Strike-crossing tracker: live state for the current window, plus
        # the timestamps of every crossing in the rolling lookback.
        self.cross_state = None       # +1 above strike band, -1 below, None unknown
        self.cross_events = []        # datetimes (guarded by _cross_lock)
        self.cross_seeded = False     # True once earlier-hour history is loaded
        self._cross_lock = threading.Lock()
        self._cross_gen = 0           # bumps on asset switch; stale seeds are dropped

        self.session_start, self.session_end = session_bounds(datetime.now())

        # --- top bar: status/session on row 1, price + session % change on row 2 ---
        self.session_open_price = None

        top = ttk.Frame(root, padding=8)
        top.pack(side=tk.TOP, fill=tk.X)

        row1 = ttk.Frame(top)
        row1.pack(side=tk.TOP, fill=tk.X)

        self.status_var = tk.StringVar(value="starting...")
        ttk.Label(row1, textvariable=self.status_var, foreground="#666").pack(side=tk.LEFT)

        self.session_var = tk.StringVar(value=self._session_label())
        ttk.Label(row1, textvariable=self.session_var, foreground="#666").pack(side=tk.LEFT, padx=20)

        # Countdown to session end, sitting to the right of the session label.
        self.countdown_var = tk.StringVar(value="--:--")
        if not (LOGO_ON and PRICE_UNDER_LOGO):
            ttk.Label(row1, textvariable=self.countdown_var, foreground="#c0392b",
                      font=("TkDefaultFont", 10, "bold")).pack(side=tk.LEFT)
        # else: drawn in the chart just right of the under-logo price line

        row2 = ttk.Frame(top)
        row2.pack(side=tk.TOP, fill=tk.X, pady=(4, 0))

        self.price_var = tk.StringVar(value="Price => (--, --)")
        if not (LOGO_ON and PRICE_UNDER_LOGO):
            ttk.Label(row2, textvariable=self.price_var, font=("TkDefaultFont", 14, "bold")).pack(side=tk.LEFT)
        # else: the same text is drawn in the chart under the logo -- see
        # self.price_text below, kept in sync through a trace on price_var

        # Order confirmations (buy/sell stub or real fill messages) live on
        # their own row below price, so they don't crowd the status/session
        # line above. The DRY RUN badge sits to the right on this same row.
        row3 = ttk.Frame(top)
        row3.pack(side=tk.TOP, fill=tk.X, pady=(4, 0))

        self.order_status_var = tk.StringVar(value="")
        ttk.Label(row3, textvariable=self.order_status_var, foreground="#2c3e50",
                  font=("TkDefaultFont", 10), wraplength=860, justify="left").pack(side=tk.LEFT, fill=tk.X)

        # Asset tabs sit above the DRY RUN badge row.
        self._build_asset_tabs(root)

        # Liquidity guard banner -- hidden by default, shown (and buying
        # disabled) when the current market's bid-ask spread gets wide.
        # See _update_liquidity_guard().
        self.liquidity_warning_var = tk.StringVar(value="")
        self.liquidity_warning_label = tk.Label(
            root, textvariable=self.liquidity_warning_var, fg="white", bg="#c0392b",
            font=("TkDefaultFont", 10, "bold"), pady=3)
        # Not packed yet -- _update_liquidity_guard() packs/unpacks it as needed.

        # DRY RUN badge gets its own white-background row below the tabs.
        # Packed outside `top` (which has padding=8) so its white
        # background isn't cut short by top's own bottom padding -- that
        # gap was showing through as a gray streak under this row.
        row4 = tk.Frame(root, bg="white")
        row4.pack(side=tk.TOP, fill=tk.X)

        if DRY_RUN:
            tk.Label(row4, text=" DRY RUN ", fg="white", bg="#e67e22",
                     font=("TkDefaultFont", 9, "bold")).pack(side=tk.RIGHT)

        # --- chart ---
        self.fig = Figure(figsize=(9, 4.5), dpi=100)
        self.ax = self.fig.add_subplot(111)
        if LOGO_ON:
            # Bubble-letter title band across the top (then the price line
            # under it, if PRICE_UNDER_LOGO); the chart and its own title line
            # move down to make room.
            band = PRICE_BAND if PRICE_UNDER_LOGO else 0.0
            self.fig.subplots_adjust(top=0.97 - LOGO_HEIGHT - band - (0.045 if band else 0.06))
            self.logo_ax = self.fig.add_axes([0.02, 0.985 - LOGO_HEIGHT, 0.96, LOGO_HEIGHT])
            draw_bubble_logo(self.logo_ax)
            if PRICE_UNDER_LOGO:
                self.price_text = self.fig.text(
                    PRICE_LINE_X, 0.985 - LOGO_HEIGHT - band / 2, "Price => (--, --)",
                    ha="center", va="center", fontsize=PRICE_FONTSIZE,
                    fontweight="bold", color="#1d1d3b")
                # Countdown rides along the price text's right edge (anchored to
                # its bounding box, so it follows as the price string changes width)
                # (a figure-level artist, so the logo's redraw-on-resize can't wipe it)
                self.countdown_text = Annotation(
                    "--:--", xy=(1, 0.5), xycoords=self.price_text,
                    xytext=(14, 0), textcoords="offset points", ha="left", va="center",
                    fontsize=COUNTDOWN_FONTSIZE, fontweight="bold", color="#c0392b",
                    annotation_clip=False)
                self.fig.add_artist(self.countdown_text)
                self.price_var.trace_add("write", lambda *_a: self._sync_price_text())
                self.countdown_var.trace_add("write", lambda *_a: self._sync_price_text())
        self.ax.set_ylabel("Price (USD)", fontsize=17)
        self.ax.tick_params(axis="both", labelsize=15)
        # Y-axis ticks use the same metric sigfig money shorthand as the
        # legend target level and the header price (see format_value_metric).
        self.ax.yaxis.set_major_formatter(
            FuncFormatter(lambda v, _pos: f"{format_value_metric(v, METRIC_SIGFIGS_AXIS)}\u0253"))
        self.line, = self.ax.plot([], [], linewidth=1.2, color="tab:blue", label="Price")
        self.open_line = self.ax.axhline(y=0, color="blue", linestyle=(0, (8, 4)), linewidth=2.5,
                                          visible=True, label="Target Level")
        # R2/S2 pivot range markers (see _compute_pivot_range) -- same
        # axhline pattern as open_line above, repositioned each poll cycle
        # rather than redrawn. Starts hidden (visible=False) until the
        # first real reading comes in, same as open_line effectively does
        # via y=0 -- explicit here since these two need their own legend
        # entries and shouldn't show a stray line at y=0 before then.
        self.pivot_r2_line = self.ax.axhline(y=0, color="#179988", linestyle=(0, (4, 3)),
                                              linewidth=2.2, alpha=0.85, visible=False, label="Piv R2")
        self.pivot_s2_line = self.ax.axhline(y=0, color="#e74c3c", linestyle=(0, (4, 3)),
                                              linewidth=2.2, alpha=0.85, visible=False, label="Piv S2")
        self.pivot_line = self.ax.axhline(y=0, color="yellow", linestyle=(0, (4, 3)),
                                           linewidth=2.2, alpha=0.85, visible=False, label="Pivot")
        # Marks session_start -- separates the dimmed pre-session lead-in
        # (to its left) from the live 15-min session (to its right).
        # Repositioned in _reset_axes_for_session whenever session_start
        # changes; x gets set there, so the initial value here is a placeholder.
        self.session_start_line = self.ax.axvline(x=0, color="gray", linestyle=(0, (2, 2)),
                                                    linewidth=1.2, alpha=0.7, label="_nolegend_")

        # 6 Bollinger lines spanning mean +/- K*stddev, evenly spaced -> 5 regions.
        # t_values run from -1 (lowest line) to +1 (highest line); inner lines
        # (closest to the mean) are drawn thicker and more opaque, outer lines
        # thinner and lighter, so the band structure reads as "fading out" from
        # the center without needing 6 separate legend entries.
        self._bollinger_t_values = [-1 + 2 * k / (BOLLINGER_NUM_LINES - 1) for k in range(BOLLINGER_NUM_LINES)]

        # Color-grade each line from BOLLINGER_COLOR_BOTTOM (lowest, t=-1) through
        # BOLLINGER_COLOR_MID (middle, t=0) up to BOLLINGER_COLOR_TOP (highest,
        # t=+1) -- same two-segment scheme as the Aroon compass.
        bottom_rgb = mcolors.to_rgb(BOLLINGER_COLOR_BOTTOM)
        mid_rgb = mcolors.to_rgb(BOLLINGER_COLOR_MID)
        top_rgb = mcolors.to_rgb(BOLLINGER_COLOR_TOP)
        self._bollinger_colors = []
        for k, t in enumerate(self._bollinger_t_values):
            if t <= 0:
                frac = t + 1  # 0 at bottom line, 1 at mid
                c1, c2 = bottom_rgb, mid_rgb
            else:
                frac = t  # 0 at mid, 1 at top line
                c1, c2 = mid_rgb, top_rgb
            rgb = tuple(c1[i] + frac * (c2[i] - c1[i]) for i in range(3))
            self._bollinger_colors.append(rgb)

        self.band_lines = []
        for k, t in enumerate(self._bollinger_t_values):
            # Both alpha and linewidth now fade OUT from the mean (t=0) to the
            # outer bands (|t|=1): thick+opaque at the center, thin+faint at
            # the edges. abs(t) drives both so they stay in visual lockstep.
            alpha = 1.0 - 0.33 * abs(t)
            lw = BOLLINGER_LINEWIDTH_INNER + abs(t) * (BOLLINGER_LINEWIDTH_OUTER - BOLLINGER_LINEWIDTH_INNER)
            label = f"Bollinger" if k == 0 else None
            band_line, = self.ax.plot([], [], color=self._bollinger_colors[k], linestyle=":",
                                       linewidth=lw, alpha=alpha, label=label)
            self.band_lines.append(band_line)

        # Parabolic SAR dots, split into two plot objects (rather than one
        # scatter recolored per-point) so each trend gets its own legend
        # entry and its own nan-gapped array -- same trick used elsewhere
        # in this file for two-state series. linestyle="None" so only the
        # markers show, no connecting line between dots.
        self.sar_dots_up, = self.ax.plot([], [], linestyle="None", marker=".",
                                          markersize=PARABOLIC_DOT_SIZE, color=PARABOLIC_COLOR_UP,
                                          label="Parabolic SAR", zorder=2)
        self.sar_dots_down, = self.ax.plot([], [], linestyle="None", marker=".",
                                            markersize=PARABOLIC_DOT_SIZE, color=PARABOLIC_COLOR_DOWN,
                                            label="_nolegend_", zorder=2)

        self.fig.autofmt_xdate()
        self.ax.legend(loc="upper left", fontsize=LEGEND_FONTSIZE)

        # Live price readout, pinned to the top-right corner of the axes
        # (transAxes coords, so it stays put regardless of price range/zoom
        # instead of drifting with the data like a normal ax.text would).
        # Aroon compass: a small inset in the top-right corner of the chart.
        # -100 sits due south, 0 due east, +100 due north -- a needle/dot
        # sweeps the right semicircle rather than a full 360 gauge, since
        # the oscillator only ranges +/-100.
        self.aroon_ax = self.ax.inset_axes([0.80, 0.78, 0.19, 0.26])
        self.aroon_ax.set_xlim(-1.35, 1.35)
        self.aroon_ax.set_ylim(-1.35, 1.35)
        self.aroon_ax.set_aspect("equal")
        self.aroon_ax.axis("off")
        self.aroon_ax.add_patch(Circle((0, 0), 1, fill=True, facecolor="white",
                                        edgecolor="gray", linewidth=1.2, alpha=0.85, zorder=1))
        # Reference ticks at south (-100) / east (0) / north (+100)
        for angle_deg, label in ((-90, "-100"), (0, "0"), (90, "+100")):
            rad = math.radians(angle_deg)
            self.aroon_ax.text(1.2 * math.cos(rad), 1.2 * math.sin(rad), label,
                                fontsize=6, ha="center", va="center", color="gray", zorder=2)

        self.aroon_needle, = self.aroon_ax.plot([0, 0], [0, 0], color="gray", linewidth=2.5, zorder=3)
        self.aroon_dot, = self.aroon_ax.plot([0], [0], marker="o", markersize=9,
                                              color="gray", zorder=4)

        # Second, thinner needle for the faster AROON_PERIOD_B reading --
        # layered on top (higher zorder) of the primary A needle/rings so
        # short-term swings are visible even when they sit close to the
        # slower reading's angle.
        self.aroon_needle_b, = self.aroon_ax.plot([0, 0], [0, 0], color="gray", linewidth=1.2,
                                                    linestyle="--", zorder=5)
        self.aroon_dot_b, = self.aroon_ax.plot([0], [0], marker="o", markersize=5,
                                                color="gray", zorder=6)

        # RSI:PivRange readout moved off the compass -- it now sits right of
        # the 30sec Down/Neutral/Up stats (self.rsi_piv_label, built with und_row).

        # Flip odds (see FLIP_Z_SCALE / _flip_odds): chance price ends the
        # window on the other side of the target line. Center of the compass,
        # between the crossing rate above and the Bollinger zone below.
        self.flip_text = self.aroon_ax.text(
            0, 0.1, "", fontsize=12, ha="center", va="center", zorder=7,
            fontweight="bold", color="#772233")
        self._flip_last_t = 0.0

        # Current Bollinger zone (1A-3C, see _current_bollinger_zone) --
        # sits BELOW the RSI:PivRange readout (y=-0.15) so the center
        # stack reads top to bottom: crossing rate, flip odds, zone.
        # Colored by zone group using the band's own bottom/mid/top
        # colors so it matches the gradient on the chart.
        self.boll_zone_text = self.aroon_ax.text(
            0, -0.3, "", fontsize=12, ha="center", va="center", zorder=7,
            fontweight="bold", color="gray")

        # Average strike crossings per 15 min over the last
        # CROSSING_ROUNDS windows ('N/3rnds') -- sits ABOVE the flip odds.
        # A trailing * means the earlier part of the hour hasn't loaded
        # (yet, or the history fetch failed), so it's a live-only count.
        self.crossing_avg_text = self.aroon_ax.text(
            0, 0.55, "", fontsize=12, ha="center", va="center", zorder=7,
            fontweight="bold", color="#A7C2B3")

        self.canvas = FigureCanvasTkAgg(self.fig, master=root)
        if LOGO_ON:
            self.canvas.mpl_connect("resize_event", lambda _e: self._redraw_logo())
        self.canvas.get_tk_widget().pack(side=tk.TOP, fill=tk.BOTH, expand=True)

        # Up/Neutral/Down row (bottom-left, just above the trade log) -- fixed
        # at the UND_LOOKBACK_DEFAULT (30sec) lookback, see _compute_und.
        self.und_idx = UND_LOOKBACK_STEPS.index(UND_LOOKBACK_DEFAULT)
        und_row = tk.Frame(root)
        und_row.pack(side=tk.TOP, fill=tk.X)
        self.und_label = tk.Label(und_row, text="--", font=("TkDefaultFont", 8, "bold"),
                                  fg="#555555", width=26)
        self.und_label.pack(side=tk.LEFT, padx=2)
        # RSI:PivRange readout (see _compute_rsi / _compute_pivot_range),
        # moved here from the compass center. RSI is the fixed
        # RSI_GEOMEAN_PERIODS geometric mean; PivRange the fixed
        # PIVOT_RANGE_PERIOD_DEFAULT. Refreshed in _update_aroon_compass.
        self.rsi_piv_label = tk.Label(und_row, text="RSI: --  PivPos: --",
                                      font=("TkDefaultFont", 8, "bold"), fg="#772233")
        self.rsi_piv_label.pack(side=tk.LEFT, padx=(8, 2))

        # Trade log box, directly under the chart: each buy/sell writes one
        # line here (see _append_trade_log_line), numbered to match the
        # small trade-number label dropped next to that trade's triangle/
        # circle marker on the chart -- the on-chart labels alone were
        # getting too cluttered/small to actually read once a session had a
        # few trades in it, so the full bracketed detail lives here instead
        # and the chart just carries the number.
        trade_log_frame = ttk.Frame(root)
        trade_log_frame.pack(side=tk.TOP, fill=tk.X)
        self.trade_log_text = tk.Text(trade_log_frame, height=8, wrap=tk.NONE,
                                       font=("Courier", 3), state=tk.DISABLED,
                                       background="#f7f7f7", foreground="#2c3e50")
        trade_log_scroll = ttk.Scrollbar(trade_log_frame, orient=tk.VERTICAL,
                                          command=self.trade_log_text.yview)
        self.trade_log_text.configure(yscrollcommand=trade_log_scroll.set)
        self.trade_log_text.pack(side=tk.LEFT, fill=tk.X, expand=True)
        trade_log_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        # Once a buy/sell pair resolves, both lines get recolored: blue if
        # the pair was a win (sell proceeds >= buy cost), orange if a loss.
        # The buy line is written before its outcome is known, so we track
        # which Text-widget line number each open trade_num's buy landed on
        # and retroactively tag it once the matching sell comes in.
        self.trade_log_text.tag_configure("trade_win", foreground="blue")
        self.trade_log_text.tag_configure("trade_loss", foreground="orange")
        self.trade_log_line_by_trade_num = {}

        self._build_trading_controls(root)

        self._reset_axes_for_session()

        self.thread = start_background_thread(self.session_start, ASSET_CONFIG[self.current_asset]["index_id"],
                                                ASSET_CONFIG[self.current_asset]["series"],
                                                self.data_queue,
                                                self.balance_queue, self.market_queue,
                                                self.pending_tickers_queue, self.settlement_queue,
                                                self.stop_event, self.status_queue)
        self._start_crossing_seed()
        self._start_und15_fetch()

        self.root.protocol("WM_DELETE_WINDOW", self.on_close)
        self.poll()

    def _session_label(self):
        return f"session {self.session_start:%H:%M} - {self.session_end:%H:%M}"

    def _reset_axes_for_session(self):
        self._set_chart_title()
        # Widen the left edge to fit the pre-session lead-in; session_end
        # stays exactly where it is so the live session never gets clipped
        # off the right side as the window rolls forward.
        lead_start = self.session_start - timedelta(minutes=PRE_SESSION_LEAD_MINUTES)
        self.ax.set_xlim(mdates.date2num(lead_start), mdates.date2num(self.session_end))
        self.ax.xaxis.set_major_formatter(mdates.DateFormatter("%H:%M:%S"))
        self.open_line.set_visible(False)
        self.pivot_r2_line.set_visible(False)
        self.pivot_s2_line.set_visible(False)
        self.pivot_line.set_visible(False)
        session_start_x = mdates.date2num(self.session_start)
        self.session_start_line.set_xdata([session_start_x, session_start_x])

    # ------------------------------------------------------------------
    # Asset tabs: one Kalshi-tradeable crypto per button, all sharing the
    # same chart/controls -- switching just tears down and restarts the
    # background thread pointed at the new asset's index_id/series.
    # ------------------------------------------------------------------
    def _build_asset_tabs(self, root):
        tabs = tk.Frame(root, bg="white")
        tabs.pack(side=tk.TOP, fill=tk.X)
        symbols = sorted(ASSET_CONFIG)
        for i in range(len(symbols)):
            tabs.columnconfigure(i, weight=1)

        self.tab_buttons = {}
        for i, symbol in enumerate(symbols):
            btn = tk.Button(tabs, text=symbol, font=("TkDefaultFont", 9, "bold"),
                             relief=tk.FLAT, bd=0, command=lambda s=symbol: self.switch_asset(s))
            btn.grid(row=0, column=i, sticky="nsew")
            self.tab_buttons[symbol] = btn
        self._update_tab_styles()

    def _update_tab_styles(self):
        for symbol, btn in self.tab_buttons.items():
            if symbol == self.current_asset:
                btn.config(bg="#2c3e50", fg="white")
            else:
                btn.config(bg="#ecf0f1", fg="#2c3e50")

    def switch_asset(self, symbol):
        if symbol == self.current_asset or symbol not in ASSET_CONFIG:
            return

        # Tear down the current background thread -- it's subscribed to
        # the old asset's index_id and polling the old series ticker, both
        # of which are baked into the thread at start time.
        self.stop_event.set()
        if self.thread:
            self.thread.join(timeout=2)

        self.current_asset = symbol
        self.root.title(f"Kalshi Live {symbol} -- {SESSION_MINUTES}-min sessions")
        self._update_tab_styles()

        # Reset chart/price state for the new asset. Deliberately NOT
        # touching held_position/pending_settlement -- those belong to
        # whichever asset you actually bought on, not the tab you're
        # looking at, so they keep resolving in the background even while
        # you're tabbed away. The Sell button will just show "--" until
        # you tab back to that asset (current_market is per-tab).
        self.points.clear()
        self.lookback_points.clear()  # different asset -- old prices are meaningless here
        self._last_und15 = None       # bar stats belong to the old asset too
        self._last_und3m_rsi = None
        self.sigma3m_pct = None
        self.session_open_price = None
        self.price_var.set("Price => (--, --)")
        self._update_aroon_compass(None)
        self.order_status_var.set(f"switching to {symbol}...")
        self.current_market = None
        self._set_arm(None)               # an arm belongs to the old asset's market
        self.up_price_var.set("UP\n--\u00a2")
        self.down_price_var.set("DOWN\n--\u00a2")
        self._update_liquidity_guard()
        self._update_sell_equity()

        self.session_start, self.session_end = session_bounds(datetime.now())
        self._reset_axes_for_session()
        self.line.set_data([], [])
        for band_line in self.band_lines:
            band_line.set_data([], [])
        self._clear_trade_markers()
        self.canvas.draw_idle()

        # Fresh queues + stop_event for the new thread. Any pending
        # settlements carry forward -- re-seed the watcher with tickers it
        # was already tracking so a settlement from a previous asset can
        # still resolve after the switch.
        self.data_queue = queue.Queue()
        self.balance_queue = queue.Queue()
        self.market_queue = queue.Queue()
        self.pending_tickers_queue = queue.Queue()
        self.settlement_queue = queue.Queue()
        self.stop_event = threading.Event()
        for ticker in self.pending_settlement:
            self.pending_tickers_queue.put_nowait(ticker)

        self.thread = start_background_thread(self.session_start, ASSET_CONFIG[symbol]["index_id"],
                                                ASSET_CONFIG[symbol]["series"],
                                                self.data_queue, self.balance_queue, self.market_queue,
                                                self.pending_tickers_queue,
                                                self.settlement_queue, self.stop_event, self.status_queue)
        self._start_crossing_seed()
        self._start_und15_fetch()

    # ------------------------------------------------------------------
    # Trading controls: bet-size slider + buy/sell row, packed as fixed-
    # height frames below the chart. Because the canvas above is packed
    # with expand=True, it simply shrinks to make room for these instead
    # of covering them -- pack allocates fixed-size children their
    # natural size first, then hands whatever's left to the expanding
    # one. A blank spacer frame at the bottom is reserved for limit-order
    # controls later; give it more height whenever those get added.
    # ------------------------------------------------------------------
    def _build_trading_controls(self, root):
        # Real balance arrives via balance_queue (polled every
        # BALANCE_POLL_SECONDS from GET /portfolio/balance).
        self.portfolio_balance = 0.00
        # Paper balance used while DRY_RUN is True -- seeded from the first
        # real balance fetch so % sizing feels realistic, then tracked
        # locally as simulated buys/sells happen. Never touches real money.
        self.sim_balance = None
        # Latest polled market dict for the live session (yes/no bid/ask as
        # dollar strings, ticker, close_time) -- see fetch_current_market.
        self.current_market = None
        # {"side": "up"/"down", "ticker": ..., "contracts": n, "entry_cents": c}
        self.held_position = None
        self._stoplim_triggering = False  # re-entrancy guard for auto stop/limit sells
        self.sell_result_queue = queue.Queue()  # results from _live_sell_worker (background thread)
        self.tp_queue = queue.Queue()   # resting 3x sell: placement + fill-check results
        self._tp_check_in_flight = False
        self._tp_last_check = 0.0
        self._sell_in_flight = False  # guards against a second concurrent live sell
        self.buy_result_queue = queue.Queue()  # results from _live_buy_worker (background thread)
        self._buy_in_flight = False  # guards against a second concurrent live buy, and tells
                                      # _update_liquidity_guard() not to re-enable the buttons
        # ticker -> same dict, for positions whose window closed before being
        # sold -- awaiting a settlement result from poll_pending_settlements.
        self.pending_settlement = {}

        # Cached from the most recent update_plot() cycle (runs every poll()
        # that sees new ticks, ~1/sec) so buy/sell handlers -- which can fire
        # off-cycle from a button click -- can read "what the chart is
        # currently showing" without recomputing it. None until the first
        # update_plot() call of the session.
        self._last_aroon_a = None
        self._last_aroon_b = None
        self._last_sar_uptrend = None  # True/False/None ("--" while warming up)

        # Matplotlib artists for buy/sell trade markers (triangles/circles +
        # their annotation text), one entry per marker so start_new_session
        # can clear the prior session's off the axes. See
        # _place_trade_marker() / _clear_trade_markers().
        self.trade_markers = []
        # (side, kind, contract_cents, total_dollars, contracts, timestamp,
        #  underlying_price, aroon_a, aroon_b, sar_uptrend) tuples, one per
        # marker placed -- the actual data behind _dump_trade_snapshot()'s
        # JSON export, kept alongside self.trade_markers rather than trying
        # to reverse-engineer values back out of matplotlib artists.
        self.trade_log = []
        # Session-scoped counter behind each trade's on-chart number label
        # (matches the numbered line it writes to trade_log_text) -- reset
        # in _clear_trade_markers alongside the markers themselves, since
        # both are tied to "this session's chart", not the lifetime record.
        self.trade_seq = 0

        controls = ttk.Frame(root, padding=(8, 6))
        controls.pack(side=tk.TOP, fill=tk.X)

        # --- bet size slider: each notch = BET_ROUND_DOLLARS (50c), shown as ($bet/$balance) ---
        slider_row = ttk.Frame(controls)
        slider_row.pack(side=tk.TOP, fill=tk.X)

        self.bet_pct_var = tk.DoubleVar(value=3.0)   # notches of BET_ROUND_DOLLARS (2 = $1.00);
                                                       # name kept from the old %-of-balance slider
        self.bet_scale = ttk.Scale(slider_row, from_=1, to=100, orient=tk.HORIZONTAL,
                                    variable=self.bet_pct_var, command=self._on_bet_slider)
        self.bet_scale.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(48, 10))

        self.bet_amount_var = tk.StringVar()
        ttk.Label(slider_row, textvariable=self.bet_amount_var,
                  font=("TkDefaultFont", 10, "bold"), width=17, anchor="e").pack(side=tk.LEFT)
        self._update_bet_amount_label()

        # --- buy down / sell / buy up ---
        button_row = ttk.Frame(controls)
        button_row.pack(side=tk.TOP, fill=tk.X, pady=(8, 0))
        button_row.columnconfigure((0, 1, 2), weight=1)

        # TODO: refresh these from the session's actual up/down market
        # tickers (e.g. KXBTC15M...) via REST/WS -- not wired up yet.
        self.down_price_var = tk.StringVar(value="DOWN\n--\u00a2")
        self.sell_equity_var = tk.StringVar(value="SELL\n--")
        self.up_price_var = tk.StringVar(value="     UP     \n--\u00a2")

        self.down_btn = tk.Button(button_row, textvariable=self.down_price_var, bg="#e74c3c",
                                   fg="#99880b", disabledforeground="#4d4d4d",
                                   font=("TkDefaultFont", 11, "bold"),
                                   height=2, command=self.on_buy_down)
        self.down_btn.grid(row=0, column=0, sticky="nsew", padx=(0, 4))

        self.sell_btn = tk.Button(button_row, textvariable=self.sell_equity_var, bg="#95a5a6",
                                   fg="white", disabledforeground="#4d4d4d",
                                   font=("TkDefaultFont", 11, "bold"),
                                   height=2, state=tk.DISABLED, command=self.on_sell)
        self.sell_btn.grid(row=0, column=1, sticky="nsew", padx=4)

        self.up_btn = tk.Button(button_row, textvariable=self.up_price_var, bg="#179988",
                                 fg="#99880b", disabledforeground="#4d4d4d",
                                 font=("TkDefaultFont", 11, "bold"),
                                 height=2, command=self.on_buy_up)
        self.up_btn.grid(row=0, column=2, sticky="nsew", padx=(4, 0))

        # --- reserved space for future limit-order controls ---
        # Sizes to its contents (slider row + cents row) -- a fixed height was
        # clipping the cents row off at phone DPI.
        self.future_controls = ttk.Frame(controls)
        self.future_controls.pack(side=tk.TOP, fill=tk.X, pady=(10, 0))

        # --- Limit slider: [DN] stop---buy----sell [UP], see LIMIT_DEFAULTS ---
        self.limit_levels = list(LIMIT_DEFAULTS)
        self.arm_side = None          # None / "down" / "up" -- see _toggle_arm
        self.arm_mode = "dip"         # "dip" / "rise" -- see _set_arm_mode
        self._limit_drag_idx = None

        limit_row = tk.Frame(self.future_controls)
        limit_row.pack(side=tk.TOP, fill=tk.X, pady=(2, 0))
        arm_font = ("TkDefaultFont", 9, "bold")
        self.arm_dn_btn = tk.Button(limit_row, text="DN", width=3, font=arm_font,
                                     command=lambda: self._toggle_arm("down"))
        self.arm_dn_btn.pack(side=tk.LEFT, padx=(0, 4))
        self.arm_up_btn = tk.Button(limit_row, text="UP", width=3, font=arm_font,
                                     command=lambda: self._toggle_arm("up"))
        self.arm_up_btn.pack(side=tk.RIGHT, padx=(4, 0))
        self.limit_canvas = tk.Canvas(limit_row, height=LIMIT_TRACK_HEIGHT, highlightthickness=0)
        self.limit_canvas.pack(side=tk.LEFT, fill=tk.X, expand=True)
        self.limit_canvas.bind("<Configure>", lambda _e: self._draw_limit_slider())
        self.limit_canvas.bind("<ButtonPress-1>", self._on_limit_press)
        self.limit_canvas.bind("<B1-Motion>", self._on_limit_drag)
        self.limit_canvas.bind("<ButtonRelease-1>", self._on_limit_release)

        # "[ 0.5¢ | 32.5¢ | 99.5¢ ]" under the track, each value in its handle's
        # color (gray while a sell level sits at its "off" end)
        under_row = tk.Frame(self.future_controls)
        under_row.pack(side=tk.TOP, fill=tk.X, pady=(2, 0))
        tk.Button(under_row, text="↻RESET", width=2, font=("TkDefaultFont", 4, "bold"),
                  command=self._reset_limit_levels).pack(side=tk.RIGHT)  # under UP -> LIMIT_DEFAULTS
        value_row = tk.Frame(under_row)
        value_row.pack(side=tk.LEFT, expand=True)
        val_font = ("TkDefaultFont", 10, "bold")
        self.limit_value_labels = []
        for i in range(3):
            tk.Label(value_row, text="[" if i == 0 else "|", font=val_font,
                     fg="#777777").pack(side=tk.LEFT)
            lbl = tk.Label(value_row, text="", font=val_font, fg=LIMIT_COLORS[i], width=6)
            lbl.pack(side=tk.LEFT)
            self.limit_value_labels.append(lbl)
        tk.Label(value_row, text="]", font=val_font, fg="#777777").pack(side=tk.LEFT)
        self._set_arm(None)
        self._refresh_limit_labels()

    # --- limit slider -------------------------------------------------
    _LIMIT_PAD = LIMIT_HANDLE_RADIUS + 4

    def _limit_x(self, value):
        w = max(self.limit_canvas.winfo_width(), 2 * self._LIMIT_PAD + 1)
        frac = (value - LIMIT_SLIDER_MIN) / (LIMIT_SLIDER_MAX - LIMIT_SLIDER_MIN)
        return self._LIMIT_PAD + frac * (w - 2 * self._LIMIT_PAD)

    def _limit_value_at(self, x):
        w = max(self.limit_canvas.winfo_width(), 2 * self._LIMIT_PAD + 1)
        frac = (x - self._LIMIT_PAD) / (w - 2 * self._LIMIT_PAD)
        steps = round(frac * (LIMIT_SLIDER_MAX - LIMIT_SLIDER_MIN))
        return LIMIT_SLIDER_MIN + max(0, min(LIMIT_SLIDER_MAX - LIMIT_SLIDER_MIN, steps))

    def _draw_limit_slider(self):
        c = self.limit_canvas
        c.delete("all")
        h = int(c.winfo_height() or LIMIT_TRACK_HEIGHT)
        y = h // 2
        c.create_line(self._limit_x(LIMIT_SLIDER_MIN), y, self._limit_x(LIMIT_SLIDER_MAX), y,
                      fill="#999999", width=5)
        for v in (25.5, 50.5, 75.5):                       # faint quarter ticks
            x = self._limit_x(v)
            c.create_line(x, y - 8, x, y + 8, fill="#bbbbbb", width=2)
        r = LIMIT_HANDLE_RADIUS
        for i, v in enumerate(self.limit_levels):
            x = self._limit_x(v)
            c.create_oval(x - r, y - r, x + r, y + r, fill=LIMIT_COLORS[i], outline="white", width=2)
            c.create_text(x, y, text="\u2022" * (i + 1), fill="white",
                          font=("TkDefaultFont", 9, "bold"))

    def _on_limit_press(self, event):
        xs = [self._limit_x(v) for v in self.limit_levels]
        self._limit_drag_idx = min(range(3), key=lambda i: abs(xs[i] - event.x))
        self._on_limit_drag(event)

    def _on_limit_drag(self, event):
        i = self._limit_drag_idx
        if i is None:
            return
        # Dragging into a neighbour pushes it along at the LIMIT_GAP_TIERS
        # spacing for wherever the buy ends up; if the target isn't reachable
        # (pushed handles out of track), stop at the nearest spot that is.
        v = self._limit_value_at(event.x)
        cur = self.limit_levels[i]
        step = 1 if v < cur else -1
        new = self._limit_place(i, v)
        while new is None and v != cur:
            v += step
            new = self._limit_place(i, v)
        if new is None:
            return
        if new != self.limit_levels:
            self.limit_levels = new
            self._draw_limit_slider()
            self._refresh_limit_labels()

    @staticmethod
    def _limit_gaps(buy):
        """(stop->buy, buy->sell) minimum gaps for a limit buy at `buy`."""
        for lo, hi, g_stop, g_sell in LIMIT_GAP_TIERS:
            if buy < hi:
                return g_stop, g_sell
        return LIMIT_GAP_TIERS[-1][2], LIMIT_GAP_TIERS[-1][3]

    def _limit_place(self, i, v):
        """New [stop, buy, sell] with handle i moved to v and the others pushed
        just enough to keep the tiered gaps -- or None if that won't fit."""
        stop, buy, sell = self.limit_levels
        b_lo, b_hi = LIMIT_BUY_RANGE
        if i == 1:
            buy = v
        elif i == 0:
            stop = v
            while buy - self._limit_gaps(buy)[0] < stop:      # push buy up
                buy += 1
        else:
            sell = v
            while buy + self._limit_gaps(buy)[1] > sell:      # push buy down
                buy -= 1
        if not (b_lo <= buy <= b_hi):
            return None
        g_stop, g_sell = self._limit_gaps(buy)
        stop = min(stop, buy - g_stop)
        sell = max(sell, buy + g_sell)
        if stop < LIMIT_STOP_MIN or sell > LIMIT_SLIDER_MAX:
            return None
        return [stop, buy, sell]

    def _on_limit_release(self, _event=None):
        """Levels are live: the held position's stop/limit sell and an armed
        limit buy all use the new values. Triggers are held off while a handle
        is being dragged (so sweeping past the price doesn't fire a trade
        mid-drag) and checked right here on release."""
        self._limit_drag_idx = None
        if self.arm_side is not None:
            self._set_arm_mode()         # level moved -- rise/dip depends on where the ask sits now
        self._update_sell_equity()
        self._check_limit_buy()

    def _reset_limit_levels(self):
        self.limit_levels = list(LIMIT_DEFAULTS)
        self._draw_limit_slider()
        self._refresh_limit_labels()
        self.order_status_var.set("order slider reset")
        self._on_limit_release()

    @staticmethod
    def _fmt_level(v):
        return f"{v:g}\u00a2"

    def _refresh_limit_labels(self):
        """Always shows the cents; a sell level parked at its 'off' end
        (0.5c stop) is grayed out instead of colored."""
        stop, buy, sell = self.limit_levels
        off = (False, False, False)                 # nothing is "off" any more
        for i, v in enumerate(self.limit_levels):
            self.limit_value_labels[i].config(text=self._fmt_level(v),
                                              fg="#aaaaaa" if off[i] else LIMIT_COLORS[i])

    def _set_arm(self, side):
        self.arm_side = side
        self._update_sell_equity()       # SELL shows "disarm" while armed
        self.arm_dn_btn.config(bg="#e74c3c" if side == "down" else "#bdc3c7",
                               fg="white" if side == "down" else "#2c3e50",
                               relief=tk.SUNKEN if side == "down" else tk.RAISED)
        self.arm_up_btn.config(bg="#27ae60" if side == "up" else "#bdc3c7",
                               fg="white" if side == "up" else "#2c3e50",
                               relief=tk.SUNKEN if side == "up" else tk.RAISED)

    def _toggle_arm(self, side):
        """[DN]/[UP]: arm that side for one auto-buy at the limit-buy level;
        tapping the armed side again disarms. Can't arm while holding."""
        if self.arm_side == side:
            self._set_arm(None)
            self.order_status_var.set("limit buy disarmed")
            return
        if self.held_position is not None:
            self.order_status_var.set(f"already holding {self.held_position['side'].upper()} -- sell first")
            return
        self._set_arm(side)
        self._set_arm_mode()
        rising = self.arm_mode == "rise"
        self.order_status_var.set(f"armed {side.upper()}: buys once when its ask "
                                  f"{'rises to >=' if rising else '<='} "
                                  f"{self._fmt_level(self.limit_levels[1])}")
        self._check_limit_buy()

    def _armed_ask(self):
        if not self.current_market or self.arm_side is None:
            return None
        return self._to_cents_exact(self.current_market.get(
            "yes_ask_dollars" if self.arm_side == "up" else "no_ask_dollars"))

    def _set_arm_mode(self):
        """'rise' = lower-third level with the ask already under it: wait for
        the ask to climb to the level. 'dip' = everything else: buy once the
        ask is at/under the level (straight away if it already is)."""
        ask, level = self._armed_ask(), self.limit_levels[1]
        if not ask:
            self.arm_mode = None         # no quote yet -- decided on the first one (_check_limit_buy)
            return
        self.arm_mode = "rise" if (level < ARM_RISE_BELOW and ask < level) else "dip"

    def _check_limit_buy(self):
        """Runs on every market update: fires the armed side's buy the first
        time its ask reaches the limit-buy level -- dropping to it ('dip'), or
        for a lower-third level that started under it, climbing to it ('rise'). Disarms only once a buy
        actually starts -- if a guard blocks it (spread, price cap, bet too
        small) the arm stays on and tries again next update."""
        side = self.arm_side
        if side is None or self.held_position is not None or self._buy_in_flight:
            return
        if self._limit_drag_idx is not None:
            return                       # wait for the drag to finish (see _on_limit_release)
        if not self.current_market:
            return
        ask = self._armed_ask()
        if not ask:
            return
        if self.arm_mode is None:
            self._set_arm_mode()
        level = self.limit_levels[1]
        if self.arm_mode == "rise":
            if ask < level:
                return                   # still under the level -- keep waiting for it to climb
        elif ask > level:
            return
        self._start_buy(side)            # clears the arm once the buy starts

    def _effective_balance(self):
        """Balance the slider/bet sizing is computed against: the local
        paper balance while DRY_RUN, otherwise the real fetched balance."""
        if DRY_RUN:
            return self.sim_balance if self.sim_balance is not None else 0.0
        return self.portfolio_balance

    def _update_bet_amount_label(self):
        balance = self._effective_balance()
        # Slider max = the whole balance in 50c notches. Skipped until a real
        # balance arrives so the startup $0 doesn't clamp the slider to 1 notch.
        if balance > 0 and hasattr(self, "bet_scale"):
            max_ticks = max(1, int(balance / self.BET_ROUND_DOLLARS + 1e-9))
            self.bet_scale.configure(to=max_ticks)
            if self.bet_pct_var.get() > max_ticks:
                self.bet_pct_var.set(max_ticks)
        self.bet_amount_var.set(f"(${self._current_bet_amount():.2f}/${balance:.2f})")

    def _on_bet_slider(self, _value):
        # Snap to whole notches (50c each) instead of ttk.Scale's default
        # continuous drag.
        rounded = round(self.bet_pct_var.get())
        if rounded != self.bet_pct_var.get():
            self.bet_pct_var.set(rounded)
        self._update_bet_amount_label()

    BET_ROUND_DOLLARS = 0.50

    def _current_bet_amount(self):
        # Constant 50c per slider notch (notches x BET_ROUND_DOLLARS), never
        # more than the balance itself (floored to 50c).
        bal = self._effective_balance()
        r = self.BET_ROUND_DOLLARS
        bet = round(self.bet_pct_var.get()) * r
        cap = math.floor(bal / r + 1e-9) * r
        return round(max(0.0, min(bet, cap)), 2)

    @staticmethod
    def _to_cents_exact(dollar_str):
        """Like _to_cents but keeps sub-penny precision (e.g. "0.9970" ->
        99.7). Kalshi quotes finer ticks near 0c/100c on many markets, so a
        bid that _to_cents rounds up to "100c" is really 99.5-99.9c -- the
        limit slider compares against these exact values."""
        if dollar_str is None:
            return None
        try:
            return float(dollar_str) * 100
        except (TypeError, ValueError):
            return None

    @staticmethod
    def _to_cents(dollar_str):
        if dollar_str is None:
            return None
        try:
            return round(float(dollar_str) * 100)
        except (TypeError, ValueError):
            return None

    def _current_spread_cents(self):
        """Bid-ask spread (in cents) for whichever side has both a bid and
        ask quoted -- the WIDER of yes/no if both are available, since
        either side could be the one about to get bought into. Returns
        None if there's no live market data yet."""
        m = self.current_market
        if not m:
            return None
        spreads = []
        for ask_key, bid_key in (("yes_ask_dollars", "yes_bid_dollars"),
                                  ("no_ask_dollars", "no_bid_dollars")):
            ask = self._to_cents(m.get(ask_key))
            bid = self._to_cents(m.get(bid_key))
            if ask is not None and bid is not None:
                spreads.append(ask - bid)
        return max(spreads) if spreads else None

    def _update_liquidity_guard(self):
        """Shows/hides the low-liquidity banner and enables/disables the
        UP/DOWN buttons based on the current bid-ask spread (see
        SPREAD_BLOCK_CENTS) and whether a position is currently held --
        already holding one means both buttons are just dead ends (sell
        first), so gray them out instead of leaving them clickable into
        an "already holding" status message."""
        spread = self._current_spread_cents()
        spread_blocked = spread is not None and spread >= SPREAD_BLOCK_CENTS
        holding = self.held_position is not None
        if spread_blocked:
            self.liquidity_warning_var.set(
                f"\u26a0 low bet liquidity -- spread {spread}\u00a2 (buying disabled)")
            self.liquidity_warning_label.pack(side=tk.TOP, fill=tk.X)
        else:
            self.liquidity_warning_label.pack_forget()

        if spread_blocked or holding:
            self.up_btn.config(state=tk.DISABLED, bg="#95a5a6")
            self.down_btn.config(state=tk.DISABLED, bg="#95a5a6")
        elif not self._buy_in_flight:
            # Don't stomp the disabled/gray state _live_buy set while a
            # buy (and its retries) is still working in the background --
            # this runs on every market tick and would otherwise flip the
            # buttons back on mid-retry.
            self.up_btn.config(state=tk.NORMAL, bg="#27ae60")
            self.down_btn.config(state=tk.NORMAL, bg="#e74c3c")

    def _update_contract_prices(self):
        """Refresh the UP/DOWN button labels from self.current_market, and
        re-mark the held position (if any) to the current bid."""
        m = self.current_market
        if not m:
            return
        up_ask = self._to_cents(m.get("yes_ask_dollars"))
        down_ask = self._to_cents(m.get("no_ask_dollars"))
        self.up_price_var.set(f"UP\n{up_ask}\u00a2" if up_ask is not None else "UP\n--\u00a2")
        self.down_price_var.set(f"DOWN\n{down_ask}\u00a2" if down_ask is not None else "DOWN\n--\u00a2")
        self._update_liquidity_guard()
        self._update_sell_equity()
        self._check_limit_buy()

    def _set_sell_enabled(self, enabled):
        """Colors/enables the sell button to match the up/down buttons'
        scheme: blue when there's actually a position (with a live bid)
        to sell, gray+disabled otherwise. Never touches the button while
        a live sell is in flight -- on_sell()/poll() own that gray
        "selling..." state and this would otherwise fight it, since
        _update_sell_equity() runs on every market tick."""
        if self._sell_in_flight:
            return
        if enabled:
            self.sell_btn.config(state=tk.NORMAL, bg="#3498db")
        else:
            self.sell_btn.config(state=tk.DISABLED, bg="#95a5a6")

    def _update_sell_equity(self):
        pos = self.held_position
        if not pos and getattr(self, "arm_side", None) is not None:
            # A limit buy is armed (and nothing's held, since arming requires
            # that) -- SELL becomes the disarm button until it fires or clears.
            self.sell_equity_var.set(f"SELL\ndisarm {'DN' if self.arm_side == 'down' else 'UP'}")
            self._set_sell_enabled(True)
            return
        if not pos or not self.current_market:
            self.sell_equity_var.set("SELL\n--")
            self._set_sell_enabled(False)
            return
        bid_key = "yes_bid_dollars" if pos["side"] == "up" else "no_bid_dollars"
        bid_cents = self._to_cents(self.current_market.get(bid_key))
        if bid_cents is None:
            self.sell_equity_var.set("SELL\n--")
            self._set_sell_enabled(False)
            return
        equity = pos["contracts"] * (bid_cents / 100.0)
        pnl_pct = (bid_cents - pos["entry_cents"]) / pos["entry_cents"] * 100 if pos["entry_cents"] else 0.0
        sign = "+" if pnl_pct >= 0 else ""
        self.sell_equity_var.set(f"SELL\n${equity:.2f} ({sign}{pnl_pct:.1f}%)")
        self._set_sell_enabled(True)

        # Limit-slider auto-exit (see LIMIT_DEFAULTS): stop sell once the bid
        # is at/under the stop level, limit sell once it's at/over the sell
        # level (a 0c bid -- empty book -- never trips the stop; each only
        # applies on the right side of the entry price). _stoplim_triggering guards
        # against re-entering from on_sell()'s own trailing call here.
        if not self._stoplim_triggering and getattr(self, "_limit_drag_idx", None) is None:
            stop, _buy, sell = self.limit_levels
            bid_exact = self._to_cents_exact(self.current_market.get(bid_key))
            if bid_exact is None:
                bid_exact = bid_cents
            # Relative to what you paid: a stop only guards a position bought
            # ABOVE it, and a limit sell only takes profit on one bought BELOW
            # it. (A 1c buy with a 5.5c stop used to sell itself instantly.)
            entry = pos.get("entry_exact") or pos.get("entry_cents") or 0
            if 0 < entry < PENNY_ENTRY_MAX:
                # Cheap-contract rule: no stop, no slider limit -- take profit
                # at tp_multiple(entry) or ride it out. Live, it normally rests
                # on Kalshi's book (tp_order_id); this is the dry-run / fallback path.
                mult = tp_multiple(entry)
                target = min(99, math.ceil(entry * mult - 1e-9))
                if not pos.get("tp_order_id") and not pos.get("tp_pending") and bid_exact >= target:
                    self._fire_stoplim(f"{mult:.2f}x >={target}\u00a2", pnl_pct)
            elif stop < entry and 0 < bid_exact <= stop:
                self._fire_stoplim(f"STOP <={self._fmt_level(stop)}", pnl_pct)
            elif sell > entry and bid_exact >= sell:
                self._fire_stoplim(f"LIM >={self._fmt_level(sell)}", pnl_pct)

    def _fire_stoplim(self, label, pnl_pct):
        self._stoplim_triggering = True
        try:
            prefix = f"[{label} @ {pnl_pct:+.1f}%] "
            self.on_sell(status_prefix=prefix)
        finally:
            self._stoplim_triggering = False

    def _simulate_buy(self, side):
        if self.held_position is not None:
            self.order_status_var.set(f"[DRY RUN] already holding {self.held_position['side'].upper()} -- sell first")
            return
        if not self.current_market:
            self.order_status_var.set("[DRY RUN] no live market data yet -- try again in a moment")
            return
        spread = self._current_spread_cents()
        if spread is not None and spread >= SPREAD_BLOCK_CENTS:
            self.order_status_var.set(f"[DRY RUN] spread too wide ({spread}\u00a2) -- buying disabled")
            return
        ask_key = "yes_ask_dollars" if side == "up" else "no_ask_dollars"
        ask_cents = self._to_cents(self.current_market.get(ask_key))
        if not ask_cents:
            self.order_status_var.set("[DRY RUN] no ask price available right now")
            return
        if ask_cents > MAX_CONTRACT_PRICE_CENTS:
            self.order_status_var.set(
                f"[DRY RUN] ask too high ({ask_cents}\u00a2 > {MAX_CONTRACT_PRICE_CENTS}\u00a2) -- buying disabled")
            return
        bet_amount = self._current_bet_amount()
        contracts = int(bet_amount // (ask_cents / 100.0))
        if contracts <= 0:
            self.order_status_var.set("[DRY RUN] bet amount too small for 1 contract at this price")
            return
        cost = contracts * (ask_cents / 100.0)
        self.sim_balance -= cost
        trade_num = self._place_trade_marker("buy", side, ask_cents, cost, contracts,
                                              ticker=self.current_market.get("ticker"))
        self.held_position = {"side": side, "ticker": self.current_market.get("ticker"),
                               "contracts": contracts, "entry_cents": ask_cents,
                               "trade_num": trade_num,
                               "exchange_index": self.current_market.get("exchange_index", 0)}
        self.order_status_var.set(f"[DRY RUN] bought {contracts} {side.upper()} @ {ask_cents}\u00a2 (${cost:.2f})")
        self._update_bet_amount_label()
        self._update_sell_equity()
        self._update_liquidity_guard()

    def _live_buy(self, side):
        """Validates and kicks off a real buy on a background thread (see
        _live_buy_worker) so retries -- place_and_confirm_with_retry can
        take several seconds chasing a fill -- don't freeze the GUI.
        held_position is built from what actually filled (fill_count_fp /
        taker+maker_fill_cost_dollars), not from what was requested."""
        if self.private_key is None:
            self.order_status_var.set("no private key loaded -- can't place live orders")
            return
        if self.held_position is not None:
            self.order_status_var.set(f"already holding {self.held_position['side'].upper()} -- sell first")
            return
        if not self.current_market:
            self.order_status_var.set("no live market data yet -- try again in a moment")
            return
        spread = self._current_spread_cents()
        if spread is not None and spread >= SPREAD_BLOCK_CENTS:
            self.order_status_var.set(f"spread too wide ({spread}\u00a2) -- buying disabled")
            return
        ask_key = "yes_ask_dollars" if side == "up" else "no_ask_dollars"
        ask_cents = self._to_cents(self.current_market.get(ask_key))
        if not ask_cents:
            self.order_status_var.set("no ask price available right now")
            return
        if ask_cents > MAX_CONTRACT_PRICE_CENTS:
            self.order_status_var.set(
                f"ask too high ({ask_cents}\u00a2 > {MAX_CONTRACT_PRICE_CENTS}\u00a2) -- buying disabled")
            return
        bet_amount = self._current_bet_amount()
        contracts = int(bet_amount // (ask_cents / 100.0))
        if contracts <= 0:
            self.order_status_var.set("bet amount too small for 1 contract at this price")
            return
        if self._buy_in_flight:
            return  # already buying in the background -- don't spam/overwrite

        ticker = self.current_market.get("ticker")
        exchange_index = self.current_market.get("exchange_index", 0)  # which
                                # shard this market lives on -- crypto markets
                                # are being migrated off shard 0, so this MUST
                                # travel with the ticker or orders 404 with
                                # market_not_found
        kalshi_side = "yes" if side == "up" else "no"
        self._buy_in_flight = True
        self.up_btn.config(state=tk.DISABLED, bg="#95a5a6")
        self.down_btn.config(state=tk.DISABLED, bg="#95a5a6")
        self.order_status_var.set(f"buying {contracts} {side.upper()} ...")
        threading.Thread(target=self._live_buy_worker,
                          args=(side, ticker, kalshi_side, contracts, ask_cents,
                                self.order_status_var.get(), exchange_index),
                          daemon=True).start()

    def _live_buy_worker(self, side, ticker, kalshi_side, contracts, ask_cents, base_status,
                          exchange_index=0):
        """Runs OFF the Tkinter main thread. base_status is the "buying
        N SIDE..." message shown the moment the button was pressed --
        that stays on screen (with a retry note tacked on) for the whole
        attempt instead of getting replaced by a generic 'check Kalshi'
        message the moment a fill is missed."""
        def on_retry(attempt, price_cents):
            display_cents = 100 - price_cents if kalshi_side == "no" else price_cents
            self.buy_result_queue.put_nowait({
                "status": f"{base_status} (buy order missed: retrying @ {display_cents}\u00a2)"})

        try:
            # Fund the market's shard first (crypto lives on shard 2, cash
            # usually sits on shard 0) -- sized for the worst-case retry
            # price so a chase can't run out of collateral mid-retry.
            max_price_cents = min(99, ask_cents + ORDER_BUFFER_CENTS + RETRY_MAX_EXTRA_CENTS)
            needed = contracts * max_price_cents / 100.0
            ensure_shard_funded(
                self.private_key, API_KEY_ID, exchange_index, needed,
                on_status=lambda msg: self.buy_result_queue.put_nowait(
                    {"status": f"{base_status} ({msg})"}))

            filled, cost, order_id, gave_up = place_and_confirm_with_retry(
                self.private_key, API_KEY_ID, ticker, "buy", kalshi_side, contracts, ask_cents,
                on_retry=on_retry, exchange_index=exchange_index)
        except Exception as e:
            self.buy_result_queue.put_nowait(
                {"status": f"{base_status} (buy order failed: {type(e).__name__}: {e})", "terminal": True})
            return

        if order_id is None:
            self.buy_result_queue.put_nowait({
                "status": f"{base_status} (order sent but no order_id returned -- can't confirm fill, "
                          f"check Kalshi directly before assuming a position was opened)",
                "terminal": True})
            return

        if gave_up:
            self.buy_result_queue.put_nowait({
                "status": f"{base_status} (buy order missed: try again)", "terminal": True})
            return

        avg_cents = round((cost / filled) * 100)
        note = "" if abs(filled - contracts) < 0.01 else f" (requested {contracts})"
        self.buy_result_queue.put_nowait({
            "status": f"bought {filled:.2f} {side.upper()} @ {avg_cents}\u00a2 avg "
                      f"(${cost:.2f}){note} [Order Confirmed]",
            "position": {"side": side, "ticker": ticker, "contracts": filled, "entry_cents": avg_cents,
                         "entry_exact": cost / filled * 100,   # unrounded avg (penny rule)
                         "exchange_index": exchange_index},
            "marker": {"kind": "buy", "side": side, "contract_cents": avg_cents,
                       "total_dollars": cost, "contracts": filled, "ticker": ticker},
        })

    def on_buy_up(self):
        self._start_buy("up")

    def on_buy_down(self):
        self._start_buy("down")

    def _start_buy(self, side):
        """Every buy -- the big DOWN/UP buttons or an armed limit buy -- goes
        through here, so whichever way a buy starts, any armed limit buy is
        cleared. (Before, a manual buy left the arm on: it sat out the trade
        and could auto-buy again right after you sold.)"""
        self._live_buy(side) if not DRY_RUN else self._simulate_buy(side)
        if self.arm_side is not None and (self._buy_in_flight or self.held_position is not None):
            self._set_arm(None)

    def on_sell(self, status_prefix=""):
        """DRY_RUN sells resolve inline (no network, instant). Live sells
        hand off to _live_sell_worker on a background thread instead of
        blocking here -- this matters because on_sell() isn't only reached
        from a direct button click, it's also called by _fire_stoplim()
        from inside _update_sell_equity(), which runs on every single
        market_queue drain in poll(). A live sell used to run its two
        blocking Kalshi calls (plus confirm_order_fill's own retry
        sleeps) directly on the Tkinter main thread from there -- so
        nudging a stop/lim slider into range would freeze the whole GUI
        for the duration of the order+fill round trip. Now on_sell()
        always returns almost immediately; poll() picks up the real
        result off sell_result_queue once the background thread finishes.

        status_prefix (used by _fire_stoplim) gets prepended to every
        status message this produces, so a StopLim-triggered sell keeps
        its "[StopLim STOP @ -12.3%] ..." context all the way through to
        the final confirmation instead of that getting overwritten by a
        plain "selling..."."""
        pos = self.held_position
        if not pos and self.arm_side is not None:
            self._set_arm(None)                  # SELL doubles as "disarm limit buy"
            self.order_status_var.set("limit buy disarmed")
            return
        if not pos:
            self.order_status_var.set(f"{status_prefix}[DRY RUN] no position to sell" if DRY_RUN
                                       else f"{status_prefix}no position to sell")
            return
        if not self.current_market:
            msg = "no live market data yet -- try again in a moment"
            self.order_status_var.set(f"{status_prefix}[DRY RUN] {msg}" if DRY_RUN else f"{status_prefix}{msg}")
            return
        bid_key = "yes_bid_dollars" if pos["side"] == "up" else "no_bid_dollars"
        bid_cents = self._to_cents(self.current_market.get(bid_key))
        if bid_cents is None:
            msg = "no bid price available right now"
            self.order_status_var.set(f"{status_prefix}[DRY RUN] {msg}" if DRY_RUN else f"{status_prefix}{msg}")
            return

        if DRY_RUN:
            proceeds = pos["contracts"] * (bid_cents / 100.0)
            pnl = proceeds - pos["contracts"] * (pos["entry_cents"] / 100.0)
            self.sim_balance += proceeds
            self.held_position = None
            sign = "+" if pnl >= 0 else ""
            self.order_status_var.set(
                f"{status_prefix}[DRY RUN] sold @ {bid_cents}\u00a2 -> ${proceeds:.2f} ({sign}{pnl:.2f})")
            self._place_trade_marker("sell", pos["side"], bid_cents, proceeds, pos["contracts"],
                                      ticker=pos.get("ticker"), trade_num=pos.get("trade_num"),
                                      win=(pnl >= 0))
            self._update_bet_amount_label()
            self._update_sell_equity()
            self._update_liquidity_guard()
            return

        if self.private_key is None:
            self.order_status_var.set(f"{status_prefix}no private key loaded -- can't place live orders")
            return
        if self._sell_in_flight:
            return  # already selling in the background -- don't spam/overwrite "selling..."

        self._sell_in_flight = True
        self.sell_btn.config(state=tk.DISABLED, bg="#95a5a6")
        # Capture whatever's on screen right now (normally the "bought N
        # SIDE @ X¢..." confirmation from the open) as the base message --
        # that position context stays visible through the whole sell
        # attempt, with a retry note tacked on if a fill gets missed,
        # instead of getting replaced by "selling..." and then possibly a
        # "check Kalshi" message.
        base_status = f"{status_prefix}{self.order_status_var.get()}"
        self.order_status_var.set(f"{status_prefix}selling...")
        kalshi_side = "yes" if pos["side"] == "up" else "no"
        threading.Thread(target=self._live_sell_worker,
                          args=(dict(pos), bid_cents, kalshi_side, status_prefix, base_status),
                          daemon=True).start()

    # --- penny 3x as a resting Kalshi limit sell --------------------------
    def _maybe_place_penny_tp(self):
        pos = self.held_position
        if DRY_RUN or not PENNY_RESTING_ORDER or not pos or pos.get("tp_order_id"):
            return
        entry = pos.get("entry_exact") or pos.get("entry_cents") or 0
        if not (0 < entry < PENNY_ENTRY_MAX):
            return
        # Whole cents (works on every market's tick size), rounded UP so it's
        # always at least the multiple: 1c -> 3c, 1.4c -> 5c, 10c -> 22c.
        mult = tp_multiple(entry)
        price = min(99, math.ceil(entry * mult - 1e-9))
        snap = dict(pos)
        pos["tp_pending"] = True
        kalshi_side = "yes" if snap["side"] == "up" else "no"

        def worker():
            try:
                oid = place_resting_sell(self.private_key, API_KEY_ID, snap["ticker"], kalshi_side,
                                         snap["contracts"], price, snap.get("exchange_index", 0))
                self.tp_queue.put_nowait({"placed": oid, "ticker": snap["ticker"], "price": price,
                                          "contracts": snap["contracts"], "mult": mult})
            except Exception as e:
                self.tp_queue.put_nowait({"place_failed": f"{type(e).__name__}: {e}",
                                          "ticker": snap["ticker"]})

        threading.Thread(target=worker, daemon=True).start()

    def _start_tp_fill_check(self, pos, pending=False):
        oid, ticker = pos["tp_order_id"], pos["ticker"]
        kalshi_side = "yes" if pos["side"] == "up" else "no"
        if not pending:
            self._tp_check_in_flight = True

        def worker():
            try:
                filled, proceeds = order_fill_totals(self.private_key, API_KEY_ID, oid, kalshi_side)
                self.tp_queue.put_nowait({"fills": oid, "ticker": ticker, "filled": filled,
                                          "proceeds": proceeds, "pending": pending})
            except Exception:
                self.tp_queue.put_nowait({"fills": oid, "ticker": ticker, "error": True,
                                          "pending": pending})

        threading.Thread(target=worker, daemon=True).start()

    def _apply_tp_fills(self, pos, filled, proceeds, pending):
        """Book any new fills of the resting 3x sell against pos. Returns True
        once the position is fully sold."""
        delta = filled - pos.get("tp_filled", 0.0)
        if delta <= 1e-6:
            return False
        pos["tp_filled"], pos["tp_proceeds"] = filled, proceeds
        pos["contracts"] = max(0.0, pos["contracts"] - delta)
        total = pos.get("tp_total", filled)
        if pos["contracts"] > 0.01:
            self.order_status_var.set(f"TP limit sold {filled:.2f}/{total:.2f} @ {pos['tp_cents']}\u00a2 "
                                      f"-- {pos['contracts']:.2f} still held")
            return False
        cost = total * ((pos.get("entry_exact") or pos["entry_cents"]) / 100.0)
        pnl = proceeds - cost
        avg = round(proceeds / filled * 100) if filled else pos["tp_cents"]
        self.order_status_var.set(f"[TP limit] sold {filled:.2f} @ {avg}\u00a2 avg -> ${proceeds:.2f} "
                                  f"({'+' if pnl >= 0 else ''}{pnl:.2f}) [Order Confirmed]"
                                  + (" (after window close)" if pending else ""))
        self._place_trade_marker("sell", pos["side"], avg, proceeds, filled,
                                 ticker=pos.get("ticker"), trade_num=pos.get("trade_num"),
                                 win=(pnl >= 0))
        return True

    def _drain_tp_queue(self):
        try:
            while True:
                r = self.tp_queue.get_nowait()
                pos = self.held_position
                if "placed" in r or "place_failed" in r:
                    if pos and pos.get("ticker") == r["ticker"]:
                        pos.pop("tp_pending", None)
                        if "placed" in r:
                            pos.update(tp_order_id=r["placed"], tp_cents=r["price"],
                                       tp_total=r["contracts"], tp_filled=0.0, tp_proceeds=0.0)
                            self.order_status_var.set(f"{self.order_status_var.get()} "
                                                      f"({r['mult']:.2f}x limit sell resting @ {r['price']}\u00a2)")
                        else:
                            self.order_status_var.set(f"{self.order_status_var.get()} (TP resting sell "
                                                      f"failed -- watching locally: {r['place_failed']})")
                    continue
                if r.get("pending"):
                    ppos = self.pending_settlement.get(r["ticker"])
                    if ppos and not r.get("error") and ppos.get("tp_order_id") == r["fills"]:
                        if self._apply_tp_fills(ppos, r["filled"], r["proceeds"], pending=True):
                            self.pending_settlement.pop(r["ticker"], None)
                    continue
                self._tp_check_in_flight = False
                if (pos and not r.get("error") and pos.get("tp_order_id") == r["fills"]
                        and not self._sell_in_flight):
                    if self._apply_tp_fills(pos, r["filled"], r["proceeds"], pending=False):
                        self.held_position = None
                    self._update_sell_equity()
                    self._update_liquidity_guard()
        except queue.Empty:
            pass
        pos = self.held_position
        if (pos and pos.get("tp_order_id") and not self._tp_check_in_flight
                and not self._sell_in_flight and time.time() - self._tp_last_check >= TP_FILL_CHECK_SECONDS):
            self._tp_last_check = time.time()
            self._start_tp_fill_check(pos)

    def _live_sell_worker(self, pos, bid_cents, kalshi_side, status_prefix="", base_status=""):
        """Runs OFF the Tkinter main thread. pos is a snapshot (plain dict
        copy) of self.held_position taken at the moment the sell was
        kicked off, so this doesn't need to touch self.held_position at
        all -- poll() applies whatever this puts on sell_result_queue back
        on the main thread once it's done."""
        def on_retry(attempt, price_cents):
            display_cents = 100 - price_cents if kalshi_side == "no" else price_cents
            self.sell_result_queue.put_nowait({
                "status": f"{base_status} (sell order missed: retrying @ {display_cents}\u00a2)"})

        # A resting 3x limit sell holds these contracts on Kalshi -- cancel it
        # first and count anything it already sold, then sell what's left.
        tp_extra, tp_extra_proceeds = 0.0, 0.0
        if pos.get("tp_order_id"):
            try:
                cancel_order(self.private_key, API_KEY_ID, pos["tp_order_id"], pos["ticker"],
                             pos.get("exchange_index", 0))
            except Exception:
                pass                       # already filled / closed -- fills below tell the story
            try:
                f_tot, p_tot = order_fill_totals(self.private_key, API_KEY_ID,
                                                 pos["tp_order_id"], kalshi_side)
                tp_extra = max(0.0, f_tot - pos.get("tp_filled", 0.0))
                tp_extra_proceeds = max(0.0, p_tot - pos.get("tp_proceeds", 0.0))
            except Exception:
                pass
            pos["contracts"] = max(0.0, pos["contracts"] - tp_extra)
            if pos["contracts"] <= 0.01:
                self.sell_result_queue.put_nowait({
                    "status": f"{status_prefix}already sold by the TP limit "
                              f"(${pos.get('tp_proceeds', 0.0) + tp_extra_proceeds:.2f})",
                    "remaining_contracts": None, "terminal": True,
                    "marker": {"kind": "sell", "side": pos["side"], "contract_cents": pos.get("tp_cents"),
                               "total_dollars": pos.get("tp_proceeds", 0.0) + tp_extra_proceeds,
                               "contracts": pos.get("tp_total", tp_extra), "ticker": pos.get("ticker"),
                               "trade_num": pos.get("trade_num"), "win": True}})
                return

        try:
            filled, proceeds, order_id, gave_up = place_and_confirm_with_retry(
                self.private_key, API_KEY_ID, pos["ticker"], "sell", kalshi_side, pos["contracts"],
                bid_cents, on_retry=on_retry, exchange_index=pos.get("exchange_index", 0))
        except Exception as e:
            self.sell_result_queue.put_nowait(
                {"status": f"{base_status} (sell failed: {type(e).__name__}: {e})", "terminal": True})
            return

        if order_id is None:
            self.sell_result_queue.put_nowait({
                "status": f"{base_status} (sell sent but no order_id returned -- can't confirm fill, "
                          f"check Kalshi directly before assuming the position is closed)",
                "terminal": True})
            return

        if gave_up:
            self.sell_result_queue.put_nowait({
                "status": f"{base_status} (sell order missed: try again)", "terminal": True})
            return

        # Fold in anything the resting 3x limit sold before it was cancelled,
        # so the trade's record covers the whole position.
        tp_done = pos.get("tp_filled", 0.0) + tp_extra
        tp_done_proceeds = pos.get("tp_proceeds", 0.0) + tp_extra_proceeds
        all_filled, all_proceeds = filled + tp_done, proceeds + tp_done_proceeds
        avg_cents = round((proceeds / filled) * 100)
        cost_basis = all_filled * (pos["entry_cents"] / 100.0)
        pnl = all_proceeds - cost_basis
        sign = "+" if pnl >= 0 else ""

        if tp_extra:
            note_tp = f" (+{tp_extra:.2f} sold earlier by the TP limit)"
        else:
            note_tp = ""
        if filled >= pos["contracts"] - 0.01:
            remaining = None
            note = note_tp
        else:
            remaining = pos["contracts"] - filled
            note = f" -- {remaining:.2f} still held{note_tp}"

        self.sell_result_queue.put_nowait({
            "status": f"{status_prefix}sold {filled:.2f} @ {avg_cents}\u00a2 avg -> ${proceeds:.2f} "
                      f"({sign}{pnl:.2f}){note} [Order Confirmed]",
            "remaining_contracts": remaining,
            "terminal": True,
            "marker": {"kind": "sell", "side": pos["side"], "contract_cents": avg_cents,
                       "total_dollars": all_proceeds, "contracts": all_filled, "ticker": pos.get("ticker"),
                       "trade_num": pos.get("trade_num"), "win": (pnl >= 0)},
        })

    def poll(self):
        now = datetime.now()

        # Rollover to a new session?
        if now >= self.session_end:
            self.start_new_session(now)

        # Drain live-sell results (see on_sell/_live_sell_worker -- these run
        # on a background thread precisely so a StopLim-triggered sell fired
        # from inside this same poll() call can't block it).
        try:
            while True:
                result = self.sell_result_queue.get_nowait()
                self.order_status_var.set(result["status"])
                if "marker" in result:
                    self._place_trade_marker(**result["marker"])
                if "remaining_contracts" in result:
                    remaining = result["remaining_contracts"]
                    if remaining is None:
                        self.held_position = None
                    elif self.held_position is not None:
                        self.held_position["contracts"] = remaining
                        self.held_position.pop("tp_order_id", None)   # cancelled before the sell
                if result.get("terminal"):
                    # A "retrying" update (no terminal key) leaves the sell
                    # button disabled and _sell_in_flight True -- only a
                    # real outcome (sold / gave up / hard error) frees it
                    # back up. _update_sell_equity() (via _set_sell_enabled)
                    # recolors it correctly now that _sell_in_flight is
                    # clear -- blue if there's still a position to sell
                    # (e.g. a partial fill), gray+disabled otherwise.
                    self._sell_in_flight = False
                    self._update_sell_equity()
                    self._update_liquidity_guard()
        except queue.Empty:
            pass

        # Drain live-buy results (see _live_buy/_live_buy_worker -- same
        # background-thread pattern as sells, so a retry chase can't
        # freeze the GUI).
        try:
            while True:
                result = self.buy_result_queue.get_nowait()
                self.order_status_var.set(result["status"])
                if "marker" in result:
                    trade_num = self._place_trade_marker(**result["marker"])
                    if "position" in result:
                        result["position"]["trade_num"] = trade_num
                if "position" in result:
                    self.held_position = result["position"]
                    self._maybe_place_penny_tp()
                if "position" in result or result.get("terminal"):
                    # Success, or a terminal non-success result (gave up /
                    # hard error) -- stop showing the in-flight disabled
                    # state and re-enable the buttons. A "retrying" update
                    # has neither key set and leaves buttons disabled.
                    self._buy_in_flight = False
                    self._update_liquidity_guard()
                    self._update_sell_equity()
        except queue.Empty:
            pass

        # Resting 3x sell: placement results, fill checks (see _drain_tp_queue)
        self._drain_tp_queue()

        # Drain 3m-bar fetches for the chart title (stale assets dropped)
        try:
            while True:
                symbol, bars = self.und15_queue.get_nowait()
                if symbol == self.current_asset:
                    self.und15_bars = (symbol, bars)
                    self.sigma3m_pct = sigma_from_closes(bars, PROX_SIGMA_BARS)
                    self._set_chart_title()
                    self.canvas.draw_idle()
        except queue.Empty:
            pass

        # Drain status updates
        try:
            while True:
                self.status_var.set(self.status_queue.get_nowait())
        except queue.Empty:
            pass

        # Drain balance updates (polled roughly every BALANCE_POLL_SECONDS)
        try:
            while True:
                self.portfolio_balance = self.balance_queue.get_nowait()
                if DRY_RUN and self.sim_balance is None:
                    self.sim_balance = self.portfolio_balance  # seed paper balance once
                self._update_bet_amount_label()
        except queue.Empty:
            pass

        # Drain contract-price updates (polled roughly every MARKET_POLL_SECONDS)
        try:
            while True:
                self.current_market = self.market_queue.get_nowait()
                self._update_contract_prices()
        except queue.Empty:
            pass

        # Drain settlement results for any positions whose window closed
        # before they were sold (see start_new_session).
        try:
            while True:
                ticker, result = self.settlement_queue.get_nowait()
                pos = self.pending_settlement.pop(ticker, None)
                if pos is None:
                    continue
                kalshi_side = "yes" if pos["side"] == "up" else "no"
                won = (result == kalshi_side)
                proceeds = pos["contracts"] * 1.00 if won else 0.0
                pnl = proceeds - pos["contracts"] * (pos["entry_cents"] / 100.0)
                if DRY_RUN:
                    self.sim_balance += proceeds
                outcome = "WON" if won else "LOST"
                sign = "+" if pnl >= 0 else ""
                prefix = "[DRY RUN] " if DRY_RUN else ""
                self.order_status_var.set(
                    f"{prefix}{ticker} settled {result.upper()} -> {outcome} "
                    f"(${proceeds:.2f}, {sign}{pnl:.2f})")
                self._update_bet_amount_label()
        except queue.Empty:
            pass

        # Drain price ticks (backfill + live both come through here)
        new_points = False
        try:
            while True:
                dt, price = self.data_queue.get_nowait()
                self.lookback_points.append((dt, price))
                if dt >= self.session_start:  # ignore stragglers from a prior session
                    self.points.append((dt, price))
                    if self.session_open_price is None:
                        self.session_open_price = price  # first point of the session = open
                    self.price_var.set(self._format_price_line(price))
                    self._track_crossing(dt, price)
                    new_points = True
        except queue.Empty:
            pass

        # Trim the lookback buffer to the trailing BOLLINGER_LOOKBACK_SECONDS
        # (wall-clock, not tick-count, so it stays relevant even through a
        # quiet stretch with few ticks) -- but never past what the chart's
        # pre-session lead-in still needs, including the band's own
        # BOLLINGER_LOOKBACK_SECONDS window *at* the t-5min mark itself
        # (see BACKFILL_LOOKBACK_SECONDS). Without the min() here, the
        # now-anchored floor creeps forward as the session runs and starts
        # evicting session_start-adjacent points well before the session
        # (and the lead-in display) is done with them.
        display_floor = self.session_start - timedelta(seconds=BACKFILL_LOOKBACK_SECONDS)
        lookback_floor = min(now - timedelta(seconds=BOLLINGER_LOOKBACK_SECONDS), display_floor)
        while self.lookback_points and self.lookback_points[0][0] < lookback_floor:
            self.lookback_points.popleft()

        if new_points and self.points:
            self.update_plot()

        self.session_var.set(self._session_label())
        remaining_secs = max(0, int((self.session_end - now).total_seconds()))
        self.countdown_var.set(f"({remaining_secs // 60:02d}:{remaining_secs % 60:02d} left)")
        self.root.after(500, self.poll)  # check twice a second; ticks arrive ~1/sec

    def start_new_session(self, now):
        # If still holding a position when the 15-min window rolls over, the
        # market closed out from under it -- move it to pending_settlement
        # and hand the ticker to the background watcher instead of just
        # dropping it.
        if self.held_position is not None:
            ticker = self.held_position.get("ticker")
            if ticker:
                self.pending_settlement[ticker] = self.held_position
                self.pending_tickers_queue.put_nowait(ticker)
                if self.held_position.get("tp_order_id"):
                    # catch any 3x fills from the window's last seconds before settling
                    self._start_tp_fill_check(self.held_position, pending=True)
                self.order_status_var.set(
                    f"{'[DRY RUN] ' if DRY_RUN else ''}window closed while holding "
                    f"{self.held_position['side'].upper()} -- awaiting settlement...")
            self.held_position = None
            self._update_sell_equity()
            self._update_liquidity_guard()

        self.session_start, self.session_end = session_bounds(now)
        self.points.clear()
        self._clear_trade_markers()
        if self.arm_side is not None:            # unfilled limit buy ends with its window
            self._set_arm(None)
        # Refetch the 3m bars UNDBAR_FETCHES_PER_SESSION times this session: once
        # Yahoo has had time to post the bar that just closed, then evenly after
        step_ms = SESSION_MINUTES * 60 * 1000 // UNDBAR_FETCHES_PER_SESSION
        for k in range(UNDBAR_FETCHES_PER_SESSION):
            self.root.after(UND15_ROLLOVER_DELAY_MS + k * step_ms, self._start_und15_fetch)
        # Deliberately NOT clearing self.lookback_points here -- its whole
        # job is to carry the trailing BOLLINGER_LOOKBACK_SECONDS across
        # this exact boundary so the new session's bands start fully grown
        # instead of empty. It keeps rolling on its own in poll().
        self.session_open_price = None
        # Drop the expired window's market so its floor_strike can't linger
        # as the target level; the poller repopulates this within ~1s.
        self.current_market = None
        self.cross_state = None   # new window, new strike -- start fresh
        self.price_var.set("Price => (--, --)")
        self._update_aroon_compass(None)
        self._reset_axes_for_session()
        self.line.set_data([], [])
        for band_line in self.band_lines:
            band_line.set_data([], [])
        self.canvas.draw_idle()

    def _format_price_line(self, price):
        """'Price => (64.957K\u0253, 0.016%)' -- price in metric shorthand to
        METRIC_SIGFIGS significant figures (format_value_metric), followed by the running % change from Kalshi's actual
        settlement target for this window (see _current_strike_price()),
        falling back to the session's opening price only if the strike
        isn't available yet -- same fallback the chart's dashed reference
        line uses, so the header and the line always agree on what
        they're measuring against."""
        price_str = f"{format_value_metric(price)}\u0253"
        strike = self._current_strike_price()
        reference = strike if strike is not None else self.session_open_price
        if reference:
            pct_change = (price - reference) / reference * 100
            pct_str = f"{pct_change:.3f}%"
        else:
            pct_str = "0.000%"
        return f"Price => ({price_str}, {pct_str})"

    def _start_crossing_seed(self):
        """(Re)builds the crossing history for the current asset in a
        background thread: clears old events, then loads the completed
        windows from the last CROSSING_ROUNDS rounds. Stale results (the
        asset was switched meanwhile) are dropped via _cross_gen."""
        with self._cross_lock:
            self._cross_gen += 1
            gen = self._cross_gen
            self.cross_events = []
            self.cross_seeded = False
        self.cross_state = None
        cfg = ASSET_CONFIG[self.current_asset]
        session_start = self.session_start

        def worker():
            try:
                with open(PRIVATE_KEY_PATH, "rb") as f:
                    key = serialization.load_pem_private_key(f.read(), password=None)
                events = fetch_crossing_history(key, API_KEY_ID, cfg["index_id"],
                                                cfg["series"], session_start)
            except Exception as e:
                self.status_queue.put_nowait(
                    f"crossing history unavailable ({type(e).__name__}) -- live count only")
                return
            with self._cross_lock:
                if gen != self._cross_gen:
                    return
                self.cross_events.extend(events)
                self.cross_seeded = True

        threading.Thread(target=worker, daemon=True).start()

    def _track_crossing(self, dt, price):
        """Called for every live tick in the current session. Logs a
        crossing when price flips from beyond +CROSSING_BAND_PCT% of the
        strike to beyond -CROSSING_BAND_PCT% (or back)."""
        strike = self._current_strike_price()
        if strike is None:
            return
        band = strike * CROSSING_BAND_PCT / 100.0
        if price >= strike + band:
            state = 1
        elif price <= strike - band:
            state = -1
        else:
            return
        late_start = self.session_end - timedelta(seconds=CROSSING_LATE_SECONDS)
        if self.cross_state is not None and state != self.cross_state and dt >= late_start:
            with self._cross_lock:
                self.cross_events.append(dt)
        self.cross_state = state

    def _crossing_rate_text(self):
        """'2/3rnds' = late-stage strike crossings in the last CROSSING_ROUNDS
        completed windows. Trailing '*' while the earlier history isn't
        loaded (live-only count)."""
        floor = self.session_start - timedelta(minutes=SESSION_MINUTES * CROSSING_ROUNDS)
        with self._cross_lock:
            self.cross_events = [e for e in self.cross_events if e >= floor]
            n = sum(1 for e in self.cross_events if e < self.session_start)
            seeded = self.cross_seeded
        return f"{n}x:{CROSSING_ROUNDS}rnd" + ("" if seeded else "*")

    def _current_pct_change(self):
        """Running % change of the latest tick from the same reference
        _format_price_line uses (strike if available, else session open).
        Returns None if there's no live price or reference yet."""
        if not self.points:
            return None
        price = self.points[-1][1]
        strike = self._current_strike_price()
        reference = strike if strike is not None else self.session_open_price
        if not reference:
            return None
        return (price - reference) / reference * 100

    def _sigma_left_pct(self):
        """One sigma of the price move still possible before settlement, in
        % of price: 3m-bar sigma scaled by sqrt(time left / 3 min). None
        until the 3m bars for the current asset have loaded."""
        sig = getattr(self, "sigma3m_pct", None)
        if not sig or self.und15_bars is None or self.und15_bars[0] != self.current_asset:
            return None
        secs = max(PROX_MIN_SECONDS, (self.session_end - datetime.now()).total_seconds())
        return sig * math.sqrt(secs / UNDBAR_SECONDS)

    def _target_z(self):
        """Signed distance from the target line in sigma_left units (+ above,
        - below). None if price, target or sigma isn't available yet."""
        pct, sig = self._current_pct_change(), self._sigma_left_pct()
        if pct is None or not sig:
            return None
        return pct / sig

    def _flip_odds(self):
        """Rough % chance price finishes the window on the other side of the
        target line: Phi(-|z| * FLIP_Z_SCALE). None until sigma is known."""
        z = self._target_z()
        if z is None:
            return None
        x = -abs(z) * FLIP_Z_SCALE
        return 50.0 * (1.0 + math.erf(x / math.sqrt(2.0)))

    def _compute_bollinger_bands(self, n_display):
        """Static-window Bollinger Band: at every point, the lookback
        window is a fixed BOLLINGER_LOOKBACK_SECONDS (floored at
        BOLLINGER_MIN_SAMPLES ticks if the window's too sparse). Returns a
        list of BOLLINGER_NUM_LINES series (one per line, outermost to
        outermost, evenly spaced between mean - K*stddev and mean +
        K*stddev), each aligned index-for-index with the last n_display
        points of (pre-session lead-in + self.points) -- see update_plot,
        which builds that same combined x/y series so the bands and the
        price line always share an x-axis. Entries are float('nan')
        wherever there aren't yet enough samples, so matplotlib just
        leaves a gap there.

        The window is computed over self.lookback_points' full pre-session
        tail (retained back to BACKFILL_LOOKBACK_SECONDS before session_start,
        i.e. a full BOLLINGER_LOOKBACK_SECONDS *before* the displayed
        t-PRE_SESSION_LEAD_MINUTES mark) PLUS self.points, so bands are
        already at full width right at the first displayed point instead
        of visibly ramping up -- only the trailing n_display entries of
        the result get returned/plotted.
        """
        num_lines = len(self._bollinger_t_values)
        if n_display == 0:
            return [[] for _ in range(num_lines)]

        pre = [p for p in self.lookback_points if p[0] < self.session_start]
        combined = pre + list(self.points)
        n = len(combined)
        if n < 2:
            return [[float("nan")] * n_display for _ in range(num_lines)]

        elapsed = [(p[0] - self.session_start).total_seconds() for p in combined]
        prices = [p[1] for p in combined]

        # Prefix sums for O(1) window mean/variance lookups.
        prefix_sum = [0.0] * (n + 1)
        prefix_sumsq = [0.0] * (n + 1)
        for i, price in enumerate(prices):
            prefix_sum[i + 1] = prefix_sum[i] + price
            prefix_sumsq[i + 1] = prefix_sumsq[i] + price * price

        series = [[float("nan")] * n for _ in range(num_lines)]

        for i in range(n):
            earliest_time = elapsed[i] - BOLLINGER_LOOKBACK_SECONDS
            # First index whose elapsed time is >= earliest_time (time-based window)
            j_time = bisect.bisect_left(elapsed, earliest_time)
            # Force at least BOLLINGER_MIN_SAMPLES points if available
            j_min_count = max(0, i - BOLLINGER_MIN_SAMPLES + 1)
            j = min(j_time, j_min_count)

            count = i - j + 1
            if count < BOLLINGER_MIN_SAMPLES:
                continue  # not enough history yet -- leave as nan (gap in the band lines)

            window_sum = prefix_sum[i + 1] - prefix_sum[j]
            window_sumsq = prefix_sumsq[i + 1] - prefix_sumsq[j]
            mean = window_sum / count
            variance = max(0.0, (window_sumsq / count) - mean * mean)
            stddev = math.sqrt(variance)

            for line_idx, t in enumerate(self._bollinger_t_values):
                series[line_idx][i] = mean + t * BOLLINGER_K * stddev

        # Trim to the trailing n_display entries -- the displayed lead-in
        # plus session points -- discarding just the deeper warm-up-only
        # portion of the pre-session tail.
        return [s[-n_display:] for s in series]

    def _compute_parabolic_sar(self, n_display):
        """Wilder's Parabolic SAR, adapted to one-price-per-tick data (see
        PARABOLIC_PERIOD comment above): high and low both collapse to
        that tick's price, so the "can't move past the prior two
        highs/lows" clamp uses the prior two tick prices directly.

        Same pre-session lead-in pattern as _compute_bollinger_bands /
        _compute_aroon_oscillator: pulls in lookback_points' pre-session
        tail so the SAR is already warmed up (trend seeded, not cold)
        right at the first displayed point, then trims to the trailing
        n_display entries actually shown.

        Seeding: the first min(PARABOLIC_PERIOD, n) ticks are used purely
        to establish an initial trend direction (compare first vs last
        price in that window) and starting EP/SAR (window extreme /
        opposite extreme) -- mirrors how AROON_PERIOD_A/B seeds off a
        fixed tick window. Everything before the seed window is nan (SAR
        needs a settled starting trend, not a value from tick 1).

        Returns (sar_values, uptrend_flags), each a list aligned index-
        for-index with the trailing n_display points of (pre-session
        lead-in + self.points); uptrend_flags[i] is True/False/None (None
        during warm-up, where sar_values[i] is also nan).
        """
        if n_display == 0:
            return [], []

        pre = [p for p in self.lookback_points if p[0] < self.session_start]
        combined = pre + list(self.points)
        n = len(combined)
        prices = [p[1] for p in combined]

        sar_values = [float("nan")] * n
        uptrend_flags = [None] * n

        seed_len = min(PARABOLIC_PERIOD, n)
        if seed_len < 2:
            return sar_values[-n_display:], uptrend_flags[-n_display:]

        seed_window = prices[:seed_len]
        uptrend = seed_window[-1] >= seed_window[0]
        ep = max(seed_window) if uptrend else min(seed_window)
        sar = min(seed_window) if uptrend else max(seed_window)
        af = PARABOLIC_AF_START

        start_idx = seed_len - 1
        sar_values[start_idx] = sar
        uptrend_flags[start_idx] = uptrend

        for i in range(start_idx + 1, n):
            price = prices[i]
            prior1 = prices[i - 1]
            prior2 = prices[i - 2] if i >= 2 else prior1

            next_sar = sar + af * (ep - sar)

            if uptrend:
                next_sar = min(next_sar, prior1, prior2)
                if price < next_sar:
                    # Flip to downtrend: prior EP becomes the new SAR,
                    # this tick's price seeds the new (falling) EP.
                    uptrend = False
                    next_sar = ep
                    ep = price
                    af = PARABOLIC_AF_START
                elif price > ep:
                    ep = price
                    af = min(af + PARABOLIC_AF_STEP, PARABOLIC_AF_MAX)
            else:
                next_sar = max(next_sar, prior1, prior2)
                if price > next_sar:
                    uptrend = True
                    next_sar = ep
                    ep = price
                    af = PARABOLIC_AF_START
                elif price < ep:
                    ep = price
                    af = min(af + PARABOLIC_AF_STEP, PARABOLIC_AF_MAX)

            sar = next_sar
            sar_values[i] = sar
            uptrend_flags[i] = uptrend

        return sar_values[-n_display:], uptrend_flags[-n_display:]

    def _compute_aroon_oscillator(self, period_setting):
        """Aroon Up minus Aroon Down over the last period_setting ticks:
        Up = (period - ticks since the period's highest price) / period * 100
        Down = (period - ticks since the period's lowest price) / period * 100
        Ranges -100 (fresh new low, no recent high) to +100 (fresh new
        high, no recent low). Returns None until there are at least 2
        points to compare. period_setting is AROON_PERIOD_A or
        AROON_PERIOD_B, passed in by the caller for each needle.

        Same pre-session lead-in fix as _compute_bollinger_bands: self.points
        alone is session-only (cleared at session_start), so right at the
        open a lookback of AROON_PERIOD_A/B ticks would be tick-starved and
        the needle would read as an artifact of "not enough session data"
        rather than actual price action. Pulling in self.lookback_points'
        pre-session tail (same source Bollinger uses) lets the window
        reach back before session_start just like the bands do."""
        pre = [p for p in self.lookback_points if p[0] < self.session_start]
        combined = pre + list(self.points)
        n = len(combined)
        if n < 2:
            return None
        period = min(period_setting, n - 1)
        window = combined[-(period + 1):]
        prices = [p[1] for p in window]
        last_idx = len(prices) - 1
        hi_idx = max(range(len(prices)), key=lambda i: prices[i])
        lo_idx = min(range(len(prices)), key=lambda i: prices[i])
        aroon_up = (period - (last_idx - hi_idx)) / period * 100
        aroon_down = (period - (last_idx - lo_idx)) / period * 100
        return aroon_up - aroon_down

    def _compute_und(self, n_ticks):
        """(up%, neutral%, down%, n_used) over the last n_ticks tick-to-tick
        moves. Threshold = UND_THRESH_SIGMA x std of every move in the
        lookback buffer (pre-session tail + session), so it adapts to each
        asset's pace. Same pre-session lead-in as the Aroon/RSI readouts.
        None until there are at least 3 ticks."""
        pre = [p for p in self.lookback_points if p[0] < self.session_start]
        prices = [p[1] for p in pre + list(self.points)]
        if len(prices) < 3:
            return None
        deltas = [b - a for a, b in zip(prices, prices[1:])]
        mean = sum(deltas) / len(deltas)
        sd = math.sqrt(sum((d - mean) ** 2 for d in deltas) / len(deltas))
        th = UND_THRESH_SIGMA * sd
        window = deltas[-n_ticks:]
        n = len(window)
        up = sum(1 for d in window if d > th) / n * 100
        dn = sum(1 for d in window if d < -th) / n * 100
        return up, 100.0 - up - dn, dn, n

    def _target_in_pivot_range(self):
        """True when the target price (strike, else session open -- same
        fallback as the Target Level line) is between the S2 and R2 of the
        PIVOT_RANGE_PERIOD_DEFAULT pivot range."""
        piv = self._compute_pivot_range(PIVOT_RANGE_PERIOD_DEFAULT)
        strike = self._current_strike_price()
        target = strike if strike is not None else self.session_open_price
        if piv is None or target is None:
            return False
        _, r2, s2, _ = piv
        return s2 <= float(target) <= r2

    def _und_now(self):
        return self._compute_und(UND_LOOKBACK_STEPS[self.und_idx])

    def _refresh_und_label(self):
        n_set = UND_LOOKBACK_STEPS[self.und_idx]
        und = self._und_now()
        if und is None:
            self.und_label.config(text=f"{n_set}sec:  ↓--  → --  ↑--", fg="#555555")
            return
        up, nt, dn, n = und
        short = "" if n >= n_set else f" ({n})"           # buffer shorter than the setting
        # +1 bracket pair when the target price sits inside the S2-R2 pivot range
        txt, color = und_text(up, nt, dn, extra_pairs=int(self._target_in_pivot_range()))
        self.und_label.config(text=f"{n_set}sec: {short}  {txt}", fg=color)

    # --- 3-minute bar Down/Neutral/Up in the chart title (Yahoo 1m -> 3m) ---
    def _start_und15_fetch(self):
        symbol = self.current_asset

        def worker():
            try:
                bars = fetch_yahoo_bar_closes(symbol)
                self.und15_queue.put_nowait((symbol, bars))
            except Exception as e:
                self.status_queue.put_nowait(f"{UNDBAR_INTERVAL} bars unavailable ({type(e).__name__})")

        threading.Thread(target=worker, daemon=True).start()

    def _und15_title_part(self):
        """('⇓60% → 20% ⇑20%' or placeholders, color) from the cached bars."""
        if self.und15_bars is None or self.und15_bars[0] != self.current_asset:
            return "⇓-- ⇒-- ⇑--  RSI: --", "#555555"
        bars = self.und15_bars[1]
        rsi = rsi_from_closes(bars)
        self._last_und3m_rsi = rsi
        rsi_txt = f"  RSI: {self._fmt_rounded(rsi, 5)}"
        und = und_from_closes(bars, UNDBAR_COUNT)
        if und is None:
            return "⇓-- ⇒-- ⇑--" + rsi_txt, "#555555"
        self._last_und15 = und
        txt, color = und_text(und[0], und[1], und[2], arrows=("⇓", "⇑"), dot="⇒ ", sep=" ")
        return txt + rsi_txt, color

    def _sync_price_text(self):
        """Mirror price_var into the under-logo price line (redrawn with the
        chart's next draw_idle)."""
        if getattr(self, "price_text", None) is not None:
            self.price_text.set_text(self.price_var.get())
            self.countdown_text.set_text(self.countdown_var.get())
            if hasattr(self, "canvas"):
                self.canvas.draw_idle()

    def _redraw_logo(self):
        """Re-lay the bubble logo for the figure's new size (Tk resizes the
        figure to the window, so outline widths are recomputed to match)."""
        if LOGO_ON and getattr(self, "logo_ax", None) is not None:
            draw_bubble_logo(self.logo_ax)

    def _set_chart_title(self):
        part, color = self._und15_title_part()
        self.ax.set_title(f"{self.current_asset} -- {part} -- {self._session_label()}",
                          fontsize=TITLE_FONTSIZE, color=color)

    RSI_GEOMEAN_PERIODS = (36, 49, 64)

    def _compute_rsi_single(self, period_setting):
        """Simple-average RSI over the trailing period_setting ticks (same
        tick-based 'period' convention as AROON_PERIOD_A/B). Ranges 0-100.
        Same pre-session lead-in as _compute_aroon_oscillator so it isn't
        tick-starved right at session open. Returns None until there are
        at least 2 points. Building block for the geometric-mean RSI in
        _compute_rsi below."""
        pre = [p for p in self.lookback_points if p[0] < self.session_start]
        combined = pre + list(self.points)
        n = len(combined)
        if n < 2:
            return None
        prices = [p[1] for p in combined]
        period = min(period_setting, n - 1)
        window = prices[-(period + 1):]
        deltas = [window[i] - window[i - 1] for i in range(1, len(window))]
        gains  = [d if d > 0 else 0.0 for d in deltas]
        losses = [-d if d < 0 else 0.0 for d in deltas]
        avg_gain = sum(gains) / len(gains)
        avg_loss = sum(losses) / len(losses)
        if avg_loss == 0:
            return 100.0 if avg_gain > 0 else 50.0
        rs = avg_gain / avg_loss
        return 100 - (100 / (1 + rs))

    def _compute_rsi(self):
        """RSI readout = 100 minus the geometric mean of single-period RSI
        values at RSI_GEOMEAN_PERIODS (36, 49, 64 ticks back), rather than
        one adjustable period. The inversion is deliberate (not standard
        RSI) -- high readings correspond to downward momentum and low
        readings to upward momentum. Returns None if any component RSI
        isn't available yet (i.e. fewer than 2 points)."""
        rsi_values = [self._compute_rsi_single(p) for p in self.RSI_GEOMEAN_PERIODS]
        if any(v is None for v in rsi_values):
            return None
        product = 1.0
        for v in rsi_values:
            product *= v
        geomean = product ** (1.0 / len(rsi_values))
        return 100.0 - geomean

    def _compute_pivot_range(self, period_setting):
        """Classic pivot point (H+L+C)/3 over the trailing period_setting
        ticks -- H/L collapse to max/min tick price and C to the latest
        tick, the same tick-as-degenerate-bar convention Parabolic SAR
        uses elsewhere in this file. R2/S2 sit a full period-range above/
        below: R2 = Pivot + (H-L), S2 = Pivot - (H-L). Returns (position,
        r2, s2, pivot) where position is the current price's placement
        between S2 (-5) and R2 (+5), 0 at the pivot itself -- can run
        outside [-5,+5] if price is currently beyond either level, which
        is itself useful signal (an active breakout of the range). Same
        pre-session lead-in as _compute_aroon_oscillator. None until
        there are at least 2 points."""
        pre = [p for p in self.lookback_points if p[0] < self.session_start]
        combined = pre + list(self.points)
        n = len(combined)
        if n < 2:
            return None
        period = min(period_setting, n)
        window = [p[1] for p in combined[-period:]]
        high, low, close = max(window), min(window), window[-1]
        pivot = (high + low + close) / 3.0
        rng = high - low
        r2 = pivot + rng
        s2 = pivot - rng
        position = 0.0 if r2 == s2 else (close - s2) / (r2 - s2) * 14.0 - 7.0
        return position, r2, s2, pivot

    @staticmethod
    def _fmt_rounded(value, step, signed=False):
        """Rounds value to the nearest multiple of step and formats as an
        integer -- e.g. step=5: 43 -> '45', 37 -> '35', 2 -> '0'.
        signed=True prefixes '+' on positive results (zero stays '0').
        Returns '--' for None."""
        if value is None:
            return "--"
        rounded = round(value / step) * step
        return f"{rounded:+.0f}" if signed and rounded > 0 else f"{rounded:.0f}"

    @staticmethod
    def _aroon_color(aroon):
        """Two-segment interpolation across the Aroon oscillator range:
        #e74c3c (red) at -100 -> #3498db (blue) at 0 -> #179988 (teal)
        at +100."""
        aroon = max(-100, min(100, aroon))
        red = (0xe7, 0x4c, 0x3c)
        blue = (0x34, 0x98, 0xdb)
        teal = (0x17, 0x99, 0x88)
        if aroon <= 0:
            t = (aroon + 100) / 100  # 0.0 at -100, 1.0 at 0
            c1, c2 = red, blue
        else:
            t = aroon / 100  # 0.0 at 0, 1.0 at +100
            c1, c2 = blue, teal
        r = round(c1[0] + (c2[0] - c1[0]) * t)
        g = round(c1[1] + (c2[1] - c1[1]) * t)
        b = round(c1[2] + (c2[2] - c1[2]) * t)
        return f"#{r:02x}{g:02x}{b:02x}"

    def _update_aroon_compass(self, aroon_a, aroon_b=None, boll_zone=None):
        """Moves the A needle/dot (primary, thick) and B needle/dot
        (secondary, thin) to their points on the circle for the given
        Aroon values: -100 -> south, 0 -> east, +100 -> north, linear in
        angle across the right semicircle. None parks the corresponding
        needle at dead center with no color, meaning "not enough data
        yet". Also refreshes the RSI:PivRange readout and the reversal-
        magnitude proximity marks at compass center (both independent of
        either aroon value) -- RSI is the fixed RSI_GEOMEAN_PERIODS
        geometric mean, PivRange the fixed PIVOT_RANGE_PERIOD_DEFAULT."""
        rsi = self._compute_rsi()
        piv = self._compute_pivot_range(PIVOT_RANGE_PERIOD_DEFAULT)
        piv_pos = piv[0] if piv is not None else None
        if getattr(self, "rsi_piv_label", None) is not None:
            fg = "#772233"
            if rsi is not None:
                rounded_rsi = round(rsi / 5) * 5
                if rounded_rsi < 50:
                    fg = "green"
                elif rounded_rsi > 50:
                    fg = "red"
            self.rsi_piv_label.config(
                text=f"RSI: {self._fmt_rounded(rsi, 5)}  "
                     f"PivPos: {self._fmt_rounded(piv_pos, 1, signed=True)}",
                fg=fg)

        # Flip odds, refreshed every FLIP_UPDATE_SECONDS (immediately on a
        # reset -- session rollover / asset switch pass aroon_a=None).
        if aroon_a is None or time.time() - self._flip_last_t >= FLIP_UPDATE_SECONDS:
            self._flip_last_t = time.time()
            flip = self._flip_odds()
            self.flip_text.set_text(f"flip {flip:.0f}%" if flip is not None else "flip --%")
        self.crossing_avg_text.set_text(self._crossing_rate_text())

        # Bollinger zone readout: color keyed to the zone group (1 = low
        # band color, 2 = mid, 3 = high) to match the chart's gradient.
        if boll_zone is None:
            self.boll_zone_text.set_text("--")
            self.boll_zone_text.set_color("gray")
        else:
            self.boll_zone_text.set_text(boll_zone)
            self.boll_zone_text.set_color(
                {"1": BOLLINGER_COLOR_BOTTOM, "2": BOLLINGER_COLOR_MID,
                 "3": BOLLINGER_COLOR_TOP}[boll_zone[0]])

        def _place(needle, dot, aroon):
            if aroon is None:
                needle.set_data([0, 0], [0, 0])
                dot.set_data([0], [0])
                dot.set_color("gray")
                needle.set_color("gray")
                return
            angle = math.radians(max(-100, min(100, aroon)) / 100 * 90)
            x, y = math.cos(angle), math.sin(angle)
            color = self._aroon_color(aroon)
            needle.set_data([0, x], [0, y])
            needle.set_color(color)
            dot.set_data([x], [y])
            dot.set_color(color)

        _place(self.aroon_needle, self.aroon_dot, aroon_a)
        _place(self.aroon_needle_b, self.aroon_dot_b, aroon_b)

    def _current_strike_price(self):
        """The actual price threshold Kalshi settles this market against
        (floor_strike for a 'greater than' market, cap_strike for a 'less
        than' one -- these 15-min crypto markets are single-sided, so only
        one is ever populated). Returns None if there's no live market yet
        or neither field is present, so callers can fall back to something
        else (session open)."""
        m = self.current_market
        if not m:
            return None
        floor_strike = m.get("floor_strike")
        cap_strike = m.get("cap_strike")
        return floor_strike if floor_strike is not None else cap_strike

    def _sar_trend_label(self):
        """'UP'/'DOWN' from the cached self._last_sar_uptrend (set each
        update_plot() cycle), or '--' while the SAR seed window is still
        warming up (see _compute_parabolic_sar)."""
        if self._last_sar_uptrend is True:
            return "UP"
        if self._last_sar_uptrend is False:
            return "DOWN"
        return "--"

    def _current_underlying_price(self):
        """Latest streamed tick price, falling back to the most recent
        pre-session lookback point if a session just rolled over and
        self.points is momentarily empty. None if there's truly nothing
        yet."""
        if self.points:
            return self.points[-1][1]
        if self.lookback_points:
            return self.lookback_points[-1][1]
        return None

    def _countdown_label(self):
        """mm:ss remaining in the current session -- same formula as the
        countdown_var display in poll()."""
        remaining_secs = max(0, int((self.session_end - datetime.now()).total_seconds()))
        return f"{remaining_secs // 60:02d}:{remaining_secs % 60:02d}"

    @staticmethod
    def _fmt_contracts(contracts):
        """Whole-number contracts print without decimals; fractional (a
        live partial fill) keep 2 places."""
        return f"{contracts:g}" if float(contracts).is_integer() else f"{contracts:.2f}"

    def _current_bollinger_zone(self):
        """Where the latest price sits among the live Bollinger band lines,
        as a compact zone code like '2B'. The BOLLINGER_NUM_LINES lines
        split the band into BOLLINGER_NUM_LINES-1 zones bottom to top;
        with BOLLINGER_NUM_LINES == 10 that's exactly 9 zones, grouped in
        threes and labeled 1A,1B,1C,2A,2B,2C,3A,3B,3C. Prices at/below the
        lowest line clamp to 1A; at/above the highest line clamp to 3C.
        Returns None if there isn't a live price or full band yet."""
        if not self.points:
            return None
        price = self.points[-1][1]
        bands = self._compute_bollinger_bands(1)
        if not bands or not bands[0]:
            return None
        return self._zone_from_boundaries(price, [b[-1] for b in bands])

    @staticmethod
    def _zone_from_boundaries(price, boundaries):
        """Zone code ('1A'-'3C') for price given the band line values,
        lowest to highest. Split out of _current_bollinger_zone so
        update_plot can reuse the band values it already computed
        instead of running _compute_bollinger_bands a second time."""
        if price is None or any(v is None or math.isnan(v) for v in boundaries):
            return None
        num_zones = len(boundaries) - 1
        if num_zones <= 0:
            return None
        zone_idx = None
        for i in range(num_zones):
            if price <= boundaries[i + 1]:
                zone_idx = i
                break
        if zone_idx is None:
            zone_idx = num_zones - 1
        group = zone_idx // 3 + 1
        letter = "ABC"[zone_idx % 3]
        return f"{group}{letter}"

    def _format_trade_annotation(self, side, contracts, contract_cents, underlying_price,
                                  pct_from_target, aroon_a, aroon_b, sar_label, total_dollars,
                                  boll_zone=None):
        """Builds the bracketed label shown next to both buy and sell
        markers: [contracts SIDEs @ (contract¢, underlying$, %fromtarget,
        bollZone) | (ARPTP: aroonA, aroonB, sarTrend) | (Cost: $total,
        Time: mm:ss)]. bollZone is the 1A-3C code from
        _current_bollinger_zone()."""
        price_str = f"{underlying_price:.5g}" if underlying_price is not None else "--"
        pct_str = f"{pct_from_target:+.3f}%" if pct_from_target is not None else "--"
        a_str = f"{aroon_a:+.0f}" if aroon_a is not None else "--"
        b_str = f"{aroon_b:+.0f}" if aroon_b is not None else "--"
        zone_str = boll_zone if boll_zone is not None else "--"
        return (f"[{self._fmt_contracts(contracts)} {side.upper()}s @ "
                f"({contract_cents}\u00a2, {price_str}, {pct_str}, {zone_str}) | "
                f"(ARPTP: {a_str}, {b_str}, {sar_label}) | "
                f"(Cost: ${total_dollars:.2f}, Time: {self._countdown_label()})]")

    def _append_trade_log_line(self, line, tags=None):
        """Appends one line to the trade log box under the chart and
        scrolls to show it -- the box is otherwise read-only (state=
        DISABLED) so the person can't accidentally edit trading history in
        place. Returns the 1-indexed Text-widget line number the line
        landed on, so a later win/loss color (see _place_trade_marker)
        can be applied retroactively to a buy line once its matching sell
        resolves the pair."""
        self.trade_log_text.configure(state=tk.NORMAL)
        line_num = int(self.trade_log_text.index(tk.END).split(".")[0])
        self.trade_log_text.insert(tk.END, line + "\n", tags or ())
        self.trade_log_text.see(tk.END)
        self.trade_log_text.configure(state=tk.DISABLED)
        return line_num

    def _place_trade_marker(self, kind, side, contract_cents, total_dollars, contracts,
                             ticker=None, trade_num=None, win=None):
        """Drops a buy (triangle, pointed with the side) or sell (solid
        circle, same color as its paired buy so the two visually pair up)
        marker at (now, latest underlying price), labeled on-chart with
        just a small trade number rather than the full bracketed detail --
        that used to get unreadable fast once a session had more than one
        or two trades in it. The full detail instead goes to
        trade_log_text as one numbered line (see _append_trade_log_line),
        so the chart number is a lookup key into that box. trade_num is
        auto-assigned (self.trade_seq + 1) for a buy; a sell MUST be
        passed the trade_num of its paired buy (pulled from the held
        position dict by the caller) so the two entries share a number.
        Returns the trade_num used, so buy callers can stash it on the
        position dict for the eventual sell to pass back in.

        win, only meaningful (and only ever passed) on a sell, is True if
        that trade's proceeds covered its buy's cost and False otherwise;
        when set, both the buy line and this sell line get retroactively
        colored blue (win) or orange (loss) in trade_log_text.

        Every call also appends a full record to self.trade_log (used by
        _dump_trade_snapshot on sells) regardless of whether a marker
        could actually be drawn (underlying price momentarily
        unavailable)."""
        if trade_num is None:
            self.trade_seq += 1
            trade_num = self.trade_seq

        now = datetime.now()
        price = self._current_underlying_price()
        aroon_a, aroon_b = self._last_aroon_a, self._last_aroon_b
        sar_label = self._sar_trend_label()
        pct_from_target = self._current_pct_change()
        boll_zone = self._current_bollinger_zone()
        ticker = ticker or ((self.current_market or {}).get("ticker"))
        text = self._format_trade_annotation(side, contracts, contract_cents, price,
                                              pct_from_target, aroon_a, aroon_b, sar_label,
                                              total_dollars, boll_zone)
        und = self._und_now()
        und_n = UND_LOOKBACK_STEPS[self.und_idx]
        if und is not None:
            text += f" [UND{und_n} d/n/u: {und[2]:.0f}/{und[1]:.0f}/{und[0]:.0f}]"

        color = "green" if side == "up" else "red"
        if price is not None:
            if kind == "buy":
                marker_char = "^" if side == "up" else "v"
                y_offset, va = 12, "bottom"
            else:
                marker_char = "o"
                y_offset, va = -12, "top"
            artist, = self.ax.plot([now], [price], marker=marker_char, markersize=12,
                                    color=color, linestyle="None", zorder=5)
            ann = self.ax.annotate(str(trade_num), xy=(now, price), xytext=(4, y_offset),
                                    textcoords="offset points", fontsize=11, color=color,
                                    fontweight="bold", ha="left", va=va, zorder=6)
            self.trade_markers.append((artist, ann))
            self.canvas.draw_idle()

        line_tag = None
        if kind == "sell" and win is not None:
            line_tag = "trade_win" if win else "trade_loss"
        line_num = self._append_trade_log_line(f"{trade_num}) {kind.upper()} {text}",
                                                 tags=(line_tag,) if line_tag else None)
        if kind == "buy":
            self.trade_log_line_by_trade_num[trade_num] = line_num
        elif line_tag is not None:
            buy_line_num = self.trade_log_line_by_trade_num.pop(trade_num, None)
            if buy_line_num is not None:
                self.trade_log_text.configure(state=tk.NORMAL)
                self.trade_log_text.tag_add(line_tag, f"{buy_line_num}.0", f"{buy_line_num}.end")
                self.trade_log_text.configure(state=tk.DISABLED)

        self.trade_log.append({
            "trade_num": trade_num,
            "timestamp": now.isoformat(),
            "ticker": ticker,
            "kind": kind,
            "side": side,
            "contracts": contracts,
            "contract_cents": contract_cents,
            "total_dollars": total_dollars,
            "underlying_price": price,
            "pct_from_target": pct_from_target,
            "sigma_left_pct": self._sigma_left_pct(),   # 1 sigma of move left, % of price
            "target_z": self._target_z(),               # pct_from_target / sigma_left_pct
            "flip_odds": self._flip_odds(),             # model % chance of ending on the other side
            "aroon_a": aroon_a,
            "aroon_b": aroon_b,
            "sar_trend": sar_label,
            "bollinger_zone": boll_zone,
            "und_lookback": und_n,
            "und_up": und[0] if und else None,
            "und_neutral": und[1] if und else None,
            "und_down": und[2] if und else None,
            # 3m x 60 bar stats (title). Earlier snapshots used 15m bars
            # (und15_*) then 5m bars (und5m_*) -- new keys so they never get
            # mixed when analyzing.
            "und3m_up": self._last_und15[0] if self._last_und15 else None,
            "und3m_neutral": self._last_und15[1] if self._last_und15 else None,
            "und3m_down": self._last_und15[2] if self._last_und15 else None,
            "und3m_rsi": self._last_und3m_rsi,   # inverted geomean, UNDBAR_RSI_PERIODS
            "countdown": self._countdown_label(),
            "label": text,
            "win": win,
        })

        if kind == "sell":
            self._dump_trade_snapshot(ticker)

        return trade_num

    def _clear_trade_markers(self):
        """Removes this session's trade marker artists from the axes --
        called on session rollover, since the x-axis frame itself resets
        and old markers would just sit off in stale territory. Also resets
        trade_seq and wipes trade_log_text to match (both are "this
        session's chart" state). trade_log itself (the underlying JSON-
        exportable record) is deliberately NOT cleared here -- it
        accumulates across sessions."""
        for artist, ann in self.trade_markers:
            artist.remove()
            ann.remove()
        self.trade_markers = []
        self.trade_seq = 0
        self.trade_log_text.configure(state=tk.NORMAL)
        self.trade_log_text.delete("1.0", tk.END)
        self.trade_log_text.configure(state=tk.DISABLED)

    def _current_chart_series(self):
        """Recomputes the same combined xs/ys/band/SAR series update_plot()
        would currently be showing, for _dump_trade_snapshot() -- built
        fresh (rather than pulled back off the Line2D artists) so the JSON
        export doesn't depend on matplotlib's internal data storage."""
        lead_floor = self.session_start - timedelta(minutes=PRE_SESSION_LEAD_MINUTES)
        pre_display = [p for p in self.lookback_points if lead_floor <= p[0] < self.session_start]
        combined = pre_display + list(self.points)
        xs = [p[0] for p in combined]
        ys = [p[1] for p in combined]
        band_series = self._compute_bollinger_bands(len(combined))
        sar_values, uptrend_flags = self._compute_parabolic_sar(len(combined))
        return xs, ys, band_series, sar_values, uptrend_flags

    @staticmethod
    def _nan_to_none(value):
        """Recursively swaps float('nan') for None so json.dump produces
        strict, RFC-8259 JSON -- Python's json module happily emits a bare
        NaN token by default, which round-trips fine in Python but breaks
        stricter parsers (e.g. JS JSON.parse) reading the export."""
        if isinstance(value, float) and math.isnan(value):
            return None
        if isinstance(value, list):
            return [SessionChartApp._nan_to_none(v) for v in value]
        return value

    def _dump_trade_snapshot(self, ticker):
        """Writes the chart state as of this sell -- price line, Bollinger
        bands, Parabolic SAR, and the full trade_log so far -- to a JSON
        file under TRADE_SNAPSHOT_DIR. Best-effort: an IO failure here
        shouldn't take down the trading GUI, so it's caught and surfaced
        via order_status_var rather than raised."""
        try:
            xs, ys, band_series, sar_values, uptrend_flags = self._current_chart_series()
            strike = self._current_strike_price()
            reference_price = strike if strike is not None else self.session_open_price
            now = datetime.now()
            snapshot = {
                "dumped_at": now.isoformat(),
                "ticker": ticker,
                "session_start": self.session_start.isoformat(),
                "session_end": self.session_end.isoformat(),
                "reference_price": reference_price,
                "reference_price_source": "strike" if strike is not None else "session_open",
                "chart": {
                    "timestamps": [t.isoformat() for t in xs],
                    "price": self._nan_to_none(ys),
                    "bollinger_bands": self._nan_to_none(band_series),
                    "parabolic_sar": self._nan_to_none(sar_values),
                    "parabolic_sar_uptrend": uptrend_flags,
                },
                "trade_log": self.trade_log,
            }
            os.makedirs(TRADE_SNAPSHOT_DIR, exist_ok=True)
            safe_ticker = (ticker or "unknown").replace("/", "-")
            filename = f"{safe_ticker}_{now:%Y%m%d_%H%M%S}.json"
            path = os.path.join(TRADE_SNAPSHOT_DIR, filename)
            with open(path, "w") as f:
                json.dump(snapshot, f, indent=2, allow_nan=False)
        except Exception as e:
            self.order_status_var.set(f"{self.order_status_var.get()} (snapshot save failed: "
                                       f"{type(e).__name__}: {e})")

    def update_plot(self):
        # Combined x/y series: the PRE_SESSION_LEAD_MINUTES lead-in (from
        # lookback_points, which already carries this pre-session history
        # -- see fetch_backfill/poll) followed by the live session's own
        # points, so price and Bollinger bands both extend back to t-5
        # rather than starting cold at session_start.
        lead_floor = self.session_start - timedelta(minutes=PRE_SESSION_LEAD_MINUTES)
        pre_display = [p for p in self.lookback_points if lead_floor <= p[0] < self.session_start]
        combined = pre_display + list(self.points)
        xs = [p[0] for p in combined]
        ys = [p[1] for p in combined]
        self.line.set_data(xs, ys)

        # Horizontal reference line: Kalshi's actual settlement target for
        # this window when available (floor_strike/cap_strike), falling
        # back to the session's opening price if the market hasn't loaded
        # yet -- see _current_strike_price().
        strike = self._current_strike_price()
        open_price = strike if strike is not None else self.session_open_price
        self.open_line.set_ydata([open_price, open_price])
        self.open_line.set_visible(True)

        # Legend entry shows the actual target level on a second line
        # beneath "Target Level". The legend is built once at startup, so
        # its Text objects are updated in place (matched by prefix since
        # the label now changes every window).
        target_label = f"Target Level\n{format_value_metric(open_price)}\u0253"
        self.open_line.set_label(target_label)
        legend = self.ax.get_legend()
        if legend is not None:
            for txt in legend.get_texts():
                if txt.get_text().startswith("Target Level"):
                    txt.set_text(target_label)
                    break

        # R2/S2 pivot range markers (see _compute_pivot_range) -- same
        # fixed-period readout the compass center shows, drawn here too
        # so the actual price levels are visible against the chart, not
        # just the 0-10 position number.
        piv = self._compute_pivot_range(PIVOT_RANGE_PERIOD_DEFAULT)
        if piv is not None:
            _, r2, s2, pivot = piv
            self.pivot_r2_line.set_ydata([r2, r2])
            self.pivot_s2_line.set_ydata([s2, s2])
            self.pivot_line.set_ydata([pivot, pivot])
            self.pivot_r2_line.set_visible(True)
            self.pivot_s2_line.set_visible(True)
            self.pivot_line.set_visible(True)
        else:
            self.pivot_r2_line.set_visible(False)
            self.pivot_s2_line.set_visible(False)
            self.pivot_line.set_visible(False)

        band_series = self._compute_bollinger_bands(len(combined))
        for band_line, series in zip(self.band_lines, band_series):
            band_line.set_data(xs, series)

        # Split SAR values into up/down arrays, nan-ing out the entries
        # that belong to the other trend (or are still warming up) so
        # each plot object only draws its own dots -- same nan-gap trick
        # matplotlib already leans on for the Bollinger bands above.
        sar_values, uptrend_flags = self._compute_parabolic_sar(len(combined))
        sar_up = [v if flag is True else float("nan") for v, flag in zip(sar_values, uptrend_flags)]
        sar_down = [v if flag is False else float("nan") for v, flag in zip(sar_values, uptrend_flags)]
        self.sar_dots_up.set_data(xs, sar_up)
        self.sar_dots_down.set_data(xs, sar_down)
        # Cache the latest SAR trend for _place_trade_marker/_format_trade_
        # annotation to read outside this cycle -- uptrend_flags[-1] is
        # None during warm-up, True/False once seeded (see
        # _compute_parabolic_sar).
        self._last_sar_uptrend = uptrend_flags[-1] if uptrend_flags else None

        aroon_a = self._compute_aroon_oscillator(AROON_PERIOD_A)
        aroon_b = self._compute_aroon_oscillator(AROON_PERIOD_B)
        live_price = self.points[-1][1] if self.points else None
        boll_zone = self._zone_from_boundaries(
            live_price, [series[-1] for series in band_series]) if band_series and band_series[0] else None
        self._update_aroon_compass(aroon_a, aroon_b, boll_zone)
        self._refresh_und_label()
        self._last_aroon_a = aroon_a
        self._last_aroon_b = aroon_b

        # Y-axis autoscales to the data (price, open line, bands, and the
        # R2/S2 pivot markers); X-axis stays fixed to the session frame
        # set in _reset_axes_for_session.
        y_values = ys + [open_price]
        for series in band_series:
            y_values += [v for v in series if not math.isnan(v)]
        if YZOOM_FIT_SAR:
            y_values += [v for v in sar_values if not math.isnan(v)]
        if piv is not None and YZOOM_FIT_PIVOTS:
            y_values += [piv[1], piv[2]]  # r2, s2 -- often wider than the
                                           # Bollinger-band window since the
                                           # pivot period can run much longer
                                           # than BOLLINGER_LOOKBACK_SECONDS,
                                           # so these need to be in here or
                                           # the expand-to-fit check below
                                           # never sees them and they'd draw
                                           # silently off the visible chart.
        data_min, data_max = min(y_values), max(y_values)

        # Base window is sized off the Bollinger bands themselves: take the
        # widest top-to-bottom band spread seen across the displayed points
        # and use 1.5x that as the total window height, centered on the
        # open/strike price. This scales naturally with each ticker's own
        # volatility (tight bands -> tight window) instead of a flat
        # percentage of price. Falls back to the old +/-0.1% pad if the
        # bands haven't warmed up yet (all-nan).
        band_widths = [
            top - bottom
            for top, bottom in zip(band_series[-1], band_series[0])
            if not math.isnan(top) and not math.isnan(bottom)
        ]
        max_band_width = max(band_widths) if band_widths else open_price * 0.002
        band_half_width = YZOOM_BAND_MULT * max_band_width
        lo = open_price - band_half_width
        hi = open_price + band_half_width

        # If actual price/band data pokes outside that 5% window, expand to
        # fit it (with a small proportional cushion) rather than clipping.
        if data_min < lo or data_max > hi:
            span = data_max - data_min
            pad = span * YZOOM_PAD_FRAC   # was max(.., 0.1% of price): ~$90 per
                                           # side on BTC, which zoomed way out
            lo = min(lo, data_min - pad)
            hi = max(hi, data_max + pad)

        self.ax.set_ylim(lo, hi)

        self.canvas.draw_idle()

    def on_close(self):
        self.stop_event.set()
        self.root.destroy()


def main():
    root = tk.Tk()
    SessionChartApp(root)
    root.mainloop()


if __name__ == "__main__":
    main()
