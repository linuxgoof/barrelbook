#!/usr/bin/env python3
"""barrelbook.py - view everything about a barrel: velocity, break-in, per-case
analysis, load development, brass life, scale health, with Xero imports and an
optional one-way sync to a Google Sheet.

Everything is bound to a BARREL. Each barrel has its own folder:
    ~/loadbench/barrels/<barrel-id>/
        barrel.json      name, install date, gunsmith, chamber specs, notes
        sessions.csv     one row per imported chrono session
        shots.csv        every shot: speed, status, string, case ID, round number
        adjustments.csv  rounds fired without shot data (e.g. before tracking)
        groups.csv       group sizes you enter
        throat.csv       lands CBTO measurements
        cleanings.csv    cleanings
"Install new barrel" archives the current one (read-only, still viewable and
comparable) and starts a new one at round 0.

LoadBench's data (~/loadbench/charges.csv, measurements.csv, lot.json) belongs to
whichever barrel was installed on the date it was written, and is joined to shots
by lot + firing + case ID.

Tabs
  Overview   barrel card, round count, suggested MV, break-in curve (velocity vs
             round count), lands CBTO vs round count, compare with an old barrel
  Velocity   shot-by-shot, rolling SD, first shot vs the rest, velocity vs
             temperature; tables of strings and sets of 10
  Per-case   each shot's velocity vs charge, CBTO, tension, headspace, case length,
             primer depth; "what matters" ranking; outliers
  Load dev   velocity and SD per test value (charge or CBTO); group sizes
  Brass      length / headspace / tension across firings per lot; anneals,
             trims, retired cases
  Scale      check-weight history and calibration results
  Import     Xero CSV import with shot alignment: mark foulers, excluded shots,
             missed shots; assign case IDs; enter temperatures
  Barrel     barrels list, new barrel (archives current), cleanings, throat,
             rounds without shot data
  Settings   Google Sheet key + sheet, test, preview, sync; analysis settings

Install (Ubuntu):  sudo apt install python3-tk python3-matplotlib
Google Sheet sync (optional):  pip install --user --break-system-packages gspread
Run:  python3 barrelbook.py
"""
import bisect, csv, json, math, os, re, shutil, statistics, sys, uuid
from datetime import datetime, date, timedelta
import tkinter as tk
import tkinter.font as tkfont
from tkinter import ttk, messagebox, filedialog, simpledialog

try:
    import matplotlib
    matplotlib.use("TkAgg")
    from matplotlib.figure import Figure
    from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg, NavigationToolbar2Tk
    from matplotlib.backends.backend_pdf import PdfPages
    from matplotlib.ticker import MaxNLocator
except ImportError:
    sys.exit("matplotlib is missing: sudo apt install python3-matplotlib")

__version__ = "0.4.2"

ROOT = os.path.expanduser("~/loadbench")
BARRELS = os.path.join(ROOT, "barrels")
ACTIVE = os.path.join(BARRELS, "active.json")
CONFIG = os.path.expanduser("~/.config/barrelbook.json")
LB_CHARGES = os.path.join(ROOT, "charges.csv")
LB_MEASURES = os.path.join(ROOT, "measurements.csv")
LB_LOT = os.path.join(ROOT, "lot.json")


def set_lb_dir(path):
    """Where LoadBench's charges.csv / measurements.csv / lot.json are read from (e.g. a synced copy)."""
    global LB_CHARGES, LB_MEASURES, LB_LOT
    d = os.path.expanduser(path or ROOT)
    LB_CHARGES, LB_MEASURES, LB_LOT = (os.path.join(d, n) for n in ("charges.csv", "measurements.csv", "lot.json"))
CHECKWEIGHTS = os.path.join(ROOT, "checkweights.csv")
RETIRED = os.path.join(ROOT, "retired.csv")
TRX_CAL = os.path.expanduser("~/trx_calibration.csv")

GR_PER_G = 15.4323584
CHECK_WEIGHTS_G = [2, 10, 50]
COUNTED = ("ok", "fouler", "missed")          # statuses that put a round down the barrel

SESSION_HDR = ["session_id", "date", "start_time", "location", "file", "load_id", "lot", "firing",
               "temps", "notes", "imported"]
SHOT_HDR = ["shot_uid", "session_id", "seq", "xero_no", "time", "fps", "status", "string_no",
            "case_id", "lot", "firing", "load_id", "test_value", "temp_f"]
ADJ_HDR = ["date", "rounds", "avg_fps", "sd_fps", "lot", "firing", "note"]
GROUP_HDR = ["group_id", "date", "load_id", "test_value", "distance_yd", "size_in", "shots", "notes"]
THROAT_HDR = ["date", "lands_cbto", "bullet", "notes"]
CLEAN_HDR = ["date", "method", "notes"]
CHECK_HDR = ["date", "weight_g", "reading_gr", "note"]
RETIRED_HDR = ["date", "lot", "case_id", "reason"]

CFG_DEFAULTS = {"key_path": "", "sheet": "", "lb_dir": "~/loadbench", "string_gap_min": 4, "roll_n": 10, "mv_n": 30,
                "sync_tabs": {"BB Barrels": True, "BB Strings": True, "BB Cases": True, "BB Groups": True}}

BARREL_FIELDS = [("name", "Name"), ("installed", "Install date (YYYY-MM-DD)"), ("gunsmith", "Gunsmith"),
                 ("caliber", "Caliber"), ("twist", "Twist"), ("chamber_neck", "Chamber neck dia"),
                 ("freebore", "Freebore / reamer"), ("lands_new", "Lands CBTO when new"),
                 ("start_rounds", "Rounds before tracking"), ("notes", "Notes")]


# ================================================================ small helpers
def read_csv(path):
    if not os.path.exists(path):
        return []
    with open(path, newline="", encoding="utf-8-sig") as f:
        return list(csv.DictReader(f))


def write_csv(path, header, rows):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=header, extrasaction="ignore")
        w.writeheader()
        for r in rows:
            w.writerow(r)
    os.replace(tmp, path)


def append_csv(path, header, row):
    rows = read_csv(path)
    rows.append(row)
    write_csv(path, header, rows)


def load_json(path, default):
    try:
        with open(path) as f:
            d = json.load(f)
        if isinstance(default, dict):
            out = json.loads(json.dumps(default))
            out.update(d)
            return out
        return d
    except Exception:
        return json.loads(json.dumps(default))


def save_json(path, data):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(data, f, indent=2)
    os.replace(tmp, path)


def fnum(x):
    try:
        return float(str(x).replace(",", ""))
    except (TypeError, ValueError):
        return None


def mean(v):
    return statistics.mean(v) if v else None


def sd(v):
    return statistics.stdev(v) if len(v) > 1 else 0.0 if v else None


def fmt(x, nd=1, dash="–"):
    return dash if x is None else f"{x:.{nd}f}"


def pearson(xs, ys):
    n = len(xs)
    if n < 3:
        return None, None
    mx, my = statistics.mean(xs), statistics.mean(ys)
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    if sxx == 0 or syy == 0:
        return None, None
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    return sxy / math.sqrt(sxx * syy), sxy / sxx


def parse_dt(s):
    for f in ("%Y-%m-%dT%H:%M:%S", "%Y-%m-%dT%H:%M", "%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M", "%Y-%m-%d"):
        try:
            return datetime.strptime(s.strip(), f)
        except (ValueError, AttributeError):
            pass
    return None


def case_index(cid, box):
    m = re.fullmatch(r"\s*[Bb]?(\d+)\s*-\s*(\d+)\s*", cid or "")
    if not m:
        return None
    return (int(m.group(1)) - 1) * box + int(m.group(2)) - 1


def case_id(idx, box):
    return f"B{idx // box + 1}-{idx % box + 1:03d}"


def parse_temps(text):
    """'7:61 8:64 9:67' or '07:30=62' -> sorted [(minutes since midnight, temp)]."""
    out = []
    for tok in re.split(r"[,\s]+", text or ""):
        m = re.fullmatch(r"(\d{1,2})(?::(\d{2}))?[:=](-?\d+(?:\.\d+)?)", tok)
        if m:
            h, mi, t = int(m.group(1)), int(m.group(2) or 0), float(m.group(3))
            out.append((h * 60 + mi, t))
    return sorted(out)


def temp_at(temps, hhmmss):
    if not temps or not hhmmss:
        return None
    try:
        h, m, *_ = [int(x) for x in hhmmss.split(":")]
    except ValueError:
        return None
    t = h * 60 + m
    xs = [p[0] for p in temps]
    i = bisect.bisect_left(xs, t)
    if i <= 0:
        return temps[0][1]
    if i >= len(temps):
        return temps[-1][1]
    (x0, y0), (x1, y1) = temps[i - 1], temps[i]
    return y0 + (y1 - y0) * (t - x0) / (x1 - x0) if x1 != x0 else y0


# ================================================================ Xero CSV
def parse_xero(path):
    """Garmin Xero export -> (date 'YYYY-MM-DD' or '', start time, [shot dicts])."""
    shots, day, start = [], "", ""
    with open(path, newline="", encoding="utf-8-sig") as f:
        for row in csv.reader(f):
            if not row:
                continue
            first = row[0].strip().lstrip("﻿")
            if first.isdigit() and len(row) > 1 and fnum(row[1]) is not None:
                shots.append({"xero_no": int(first), "fps": fnum(row[1]),
                              "time": row[5].strip() if len(row) > 5 else ""})
            elif first.upper() == "DATE" and len(row) > 1:
                for fmt_ in ("%B %d, %Y %H:%M", "%B %d, %Y"):
                    try:
                        d = datetime.strptime(row[1].strip().title(), fmt_)
                        day, start = d.strftime("%Y-%m-%d"), d.strftime("%H:%M")
                        break
                    except ValueError:
                        pass
    return day, start, shots


def split_strings(shots, gap_min):
    """Number strings: a new string after a gap longer than gap_min minutes."""
    n, last = 0, None
    for s in shots:
        t = s.get("time") or ""
        try:
            cur = datetime.strptime(t, "%H:%M:%S")
        except ValueError:
            cur = None
        if last is None or (cur and last and (cur - last).total_seconds() > gap_min * 60):
            n += 1
        s["string_no"] = n
        if cur:
            last = cur
    return shots


# ================================================================ store
class Store:
    def __init__(self):
        os.makedirs(BARRELS, exist_ok=True)
        self.active = load_json(ACTIVE, {"active": ""}).get("active", "")

    def bdir(self, bid):
        return os.path.join(BARRELS, bid)

    def f(self, bid, name):
        return os.path.join(self.bdir(bid), name)

    def barrels(self):
        out = []
        for d in sorted(os.listdir(BARRELS)):
            p = os.path.join(BARRELS, d, "barrel.json")
            if os.path.isfile(p):
                b = load_json(p, {})
                b["id"] = d
                out.append(b)
        return sorted(out, key=lambda b: b.get("installed", ""))

    def barrel(self, bid):
        b = load_json(self.f(bid, "barrel.json"), {})
        b["id"] = bid
        return b

    def save_barrel(self, b):
        data = {k: v for k, v in b.items() if k != "id"}
        save_json(self.f(b["id"], "barrel.json"), data)

    def create_barrel(self, info):
        bid = re.sub(r"[^A-Za-z0-9_-]+", "-", info.get("name") or "barrel").strip("-") or "barrel"
        base, n = bid, 2
        while os.path.exists(self.bdir(bid)):
            bid, n = f"{base}-{n}", n + 1
        b = dict(info, id=bid, status="active", removed="")
        self.save_barrel(b)
        if self.active and self.active != bid and os.path.exists(self.bdir(self.active)):
            old = self.barrel(self.active)
            old["status"] = "archived"
            old["removed"] = info.get("installed") or date.today().isoformat()
            self.save_barrel(old)
        self.active = bid
        save_json(ACTIVE, {"active": bid})
        return bid

    def is_archived(self, bid):
        return self.barrel(bid).get("status") == "archived"

    # rows
    def sessions(self, bid):
        return sorted(read_csv(self.f(bid, "sessions.csv")), key=lambda s: (s["date"], s["start_time"]))

    def shots(self, bid):
        return read_csv(self.f(bid, "shots.csv"))

    def rows(self, bid, name):
        return read_csv(self.f(bid, name))

    def add_session(self, bid, session, shots):
        sess = self.sessions(bid)
        sess.append(session)
        write_csv(self.f(bid, "sessions.csv"), SESSION_HDR, sess)
        allshots = self.shots(bid) + shots
        write_csv(self.f(bid, "shots.csv"), SHOT_HDR, allshots)

    def delete_session(self, bid, sid):
        write_csv(self.f(bid, "sessions.csv"), SESSION_HDR,
                  [s for s in self.sessions(bid) if s["session_id"] != sid])
        write_csv(self.f(bid, "shots.csv"), SHOT_HDR, [s for s in self.shots(bid) if s["session_id"] != sid])

    def date_range(self, bid):
        b = self.barrel(bid)
        return b.get("installed") or "0000", b.get("removed") or "9999"

    # ---------- the barrel's timeline: every counted round in order, with round numbers
    def timeline(self, bid):
        b = self.barrel(bid)
        start = int(fnum(b.get("start_rounds")) or 0)
        sess = {s["session_id"]: s for s in self.sessions(bid)}
        shots = [s for s in self.shots(bid) if s["session_id"] in sess]
        shots.sort(key=lambda s: (sess[s["session_id"]]["date"], sess[s["session_id"]]["start_time"],
                                  s["session_id"], int(s["seq"])))
        events = []
        for a in self.rows(bid, "adjustments.csv"):
            events.append((a["date"], "", 0, "adj", a))
        for s in shots:
            events.append((sess[s["session_id"]]["date"], sess[s["session_id"]]["start_time"], 1, "shot", s))
        events.sort(key=lambda e: (e[0], e[1], e[2]))
        rnd, out, adj_points = start, [], []
        for d, _, _, kind, r in events:
            if kind == "adj":
                n = int(fnum(r["rounds"]) or 0)
                if fnum(r.get("avg_fps")):
                    adj_points.append({"round": rnd + n / 2, "avg": fnum(r["avg_fps"]), "n": n,
                                       "sd": fnum(r.get("sd_fps")), "date": d, "note": r.get("note", ""),
                                       "lot": r.get("lot", ""), "firing": r.get("firing", "")})
                rnd += n
            else:
                s = dict(r)
                s["date"] = d
                ss = sess[r["session_id"]]
                s["s_lot"] = r.get("lot") or ss.get("lot", "")
                s["s_firing"] = r.get("firing") or ss.get("firing", "")
                if s["status"] in COUNTED:
                    rnd += 1
                s["round_no"] = rnd
                s["fps_v"] = fnum(s["fps"])
                out.append(s)
        return out, adj_points, rnd

    def round_count(self, bid):
        return self.timeline(bid)[2]


def strings_of(shots):
    """Group good shots by (session, string) -> list of dicts with stats."""
    groups = {}
    for s in shots:
        if s["status"] != "ok" or s["fps_v"] is None:
            continue
        groups.setdefault((s["session_id"], s["string_no"]), []).append(s)
    out = []
    for (sid, sn), ss in groups.items():
        v = [x["fps_v"] for x in ss]
        temps = [fnum(x["temp_f"]) for x in ss if fnum(x["temp_f"]) is not None]
        out.append({"session_id": sid, "string_no": sn, "date": ss[0]["date"], "time": ss[0]["time"],
                    "n": len(v), "avg": mean(v), "sd": sd(v), "es": max(v) - min(v),
                    "first_round": min(x["round_no"] for x in ss), "last_round": max(x["round_no"] for x in ss),
                    "mid_round": (min(x["round_no"] for x in ss) + max(x["round_no"] for x in ss)) / 2,
                    "load_id": ss[0]["load_id"], "test_value": ss[0]["test_value"],
                    "temp": mean(temps) if temps else None})
    return sorted(out, key=lambda r: r["first_round"])


# ================================================================ LoadBench data
def lb_case_table(lo, hi):
    """(lot, firing, case_id) -> {field: value} from LoadBench, rows dated lo <= d < hi."""
    table = {}

    def in_range(ts):
        return lo <= (ts or "")[:10] < hi

    for r in read_csv(LB_CHARGES):
        if r.get("case_id") and in_range(r.get("timestamp")):
            k = (r["lot"], r["firing"], r["case_id"])
            v = fnum(r.get("plateau_avg_gr")) or fnum(r.get("weight_gr"))
            table.setdefault(k, {})["Charge (gr)"] = v
    for r in read_csv(LB_MEASURES):
        if r.get("case_id") and in_range(r.get("timestamp")):
            k = (r["lot"], r["firing"], r["case_id"])
            table.setdefault(k, {})[r["measurement"]] = fnum(r.get("value_in"))
    for k, d in table.items():
        if d.get("Loaded neck OD") is not None and d.get("Sized neck OD") is not None:
            d["Neck tension"] = d["Loaded neck OD"] - d["Sized neck OD"]
    return table


def per_step(var, slope):
    """Slope as fps per sensible step: 0.1 gr for charge, 0.001 in for everything else."""
    if slope is None:
        return "–"
    return f"{slope * 0.1:+.1f} per 0.1 gr" if var.startswith("Charge") else f"{slope * 0.001:+.1f} per .001"


CASE_VARS = ["Charge (gr)", "CBTO", "Neck tension", "Loaded neck OD", "Sized neck OD",
             "Headspace sized", "Case length", "Primer depth", "Runout"]


# ================================================================ external ballistics (point-mass)
# Standard drag tables (Mach, Cd), copied from the public G1/G7 tables as shipped in py-ballisticcalc 3.1.1.
# The solver below was checked against py-ballisticcalc: same drop, velocity and time of flight to 1000 yd
# within 0.02 in / 0.1 fps / 0.0001 s.
G7_TABLE = [(0.0, 0.1198), (0.05, 0.1197), (0.1, 0.1196), (0.15, 0.1194), (0.2, 0.1193), (0.25, 0.1194), (0.3, 0.1194), (0.35, 0.1194), (0.4, 0.1193), (0.45, 0.1193), (0.5, 0.1194), (0.55, 0.1193), (0.6, 0.1194), (0.65, 0.1197), (0.7, 0.1202), (0.725, 0.1207), (0.75, 0.1215), (0.775, 0.1226), (0.8, 0.1242), (0.825, 0.1266), (0.85, 0.1306), (0.875, 0.1368), (0.9, 0.1464), (0.925, 0.166), (0.95, 0.2054), (0.975, 0.2993), (1.0, 0.3803), (1.025, 0.4015), (1.05, 0.4043), (1.075, 0.4034), (1.1, 0.4014), (1.125, 0.3987), (1.15, 0.3955), (1.2, 0.3884), (1.25, 0.381), (1.3, 0.3732), (1.35, 0.3657), (1.4, 0.358), (1.5, 0.344), (1.55, 0.3376), (1.6, 0.3315), (1.65, 0.326), (1.7, 0.3209), (1.75, 0.316), (1.8, 0.3117), (1.85, 0.3078), (1.9, 0.3042), (1.95, 0.301), (2.0, 0.298), (2.05, 0.2951), (2.1, 0.2922), (2.15, 0.2892), (2.2, 0.2864), (2.25, 0.2835), (2.3, 0.2807), (2.35, 0.2779), (2.4, 0.2752), (2.45, 0.2725), (2.5, 0.2697), (2.55, 0.267), (2.6, 0.2643), (2.65, 0.2615), (2.7, 0.2588), (2.75, 0.2561), (2.8, 0.2533), (2.85, 0.2506), (2.9, 0.2479), (2.95, 0.2451), (3.0, 0.2424), (3.1, 0.2368), (3.2, 0.2313), (3.3, 0.2258), (3.4, 0.2205), (3.5, 0.2154), (3.6, 0.2106), (3.7, 0.206), (3.8, 0.2017), (3.9, 0.1975), (4.0, 0.1935), (4.2, 0.1861), (4.4, 0.1793), (4.6, 0.173), (4.8, 0.1672), (5.0, 0.1618)]
G1_TABLE = [(0.0, 0.2629), (0.05, 0.2558), (0.1, 0.2487), (0.15, 0.2413), (0.2, 0.2344), (0.25, 0.2278), (0.3, 0.2214), (0.35, 0.2155), (0.4, 0.2104), (0.45, 0.2061), (0.5, 0.2032), (0.55, 0.202), (0.6, 0.2034), (0.7, 0.2165), (0.725, 0.223), (0.75, 0.2313), (0.775, 0.2417), (0.8, 0.2546), (0.825, 0.2706), (0.85, 0.2901), (0.875, 0.3136), (0.9, 0.3415), (0.925, 0.3734), (0.95, 0.4084), (0.975, 0.4448), (1.0, 0.4805), (1.025, 0.5136), (1.05, 0.5427), (1.075, 0.5677), (1.1, 0.5883), (1.125, 0.6053), (1.15, 0.6191), (1.2, 0.6393), (1.25, 0.6518), (1.3, 0.6589), (1.35, 0.6621), (1.4, 0.6625), (1.45, 0.6607), (1.5, 0.6573), (1.55, 0.6528), (1.6, 0.6474), (1.65, 0.6413), (1.7, 0.6347), (1.75, 0.628), (1.8, 0.621), (1.85, 0.6141), (1.9, 0.6072), (1.95, 0.6003), (2.0, 0.5934), (2.05, 0.5867), (2.1, 0.5804), (2.15, 0.5743), (2.2, 0.5685), (2.25, 0.563), (2.3, 0.5577), (2.35, 0.5527), (2.4, 0.5481), (2.45, 0.5438), (2.5, 0.5397), (2.6, 0.5325), (2.7, 0.5264), (2.8, 0.5211), (2.9, 0.5168), (3.0, 0.5133), (3.1, 0.5105), (3.2, 0.5084), (3.3, 0.5067), (3.4, 0.5054), (3.5, 0.504), (3.6, 0.503), (3.7, 0.5022), (3.8, 0.5016), (3.9, 0.501), (4.0, 0.5006), (4.2, 0.4998), (4.4, 0.4995), (4.6, 0.4992), (4.8, 0.499), (5.0, 0.4988)]
DRAG_TABLES = {"G7": G7_TABLE, "G1": G1_TABLE}

# Manufacturer data (Berger catalog / product listings, checked Dec 2026). Add your own on the Loads tab.
BULLETS = {
    "Berger 6mm 105 Hybrid Target (24433)": {"bc": 0.275, "model": "G7", "weight": 105, "diameter": 0.243, "length": 1.256},
    "Berger 6mm 105 VLD Target (24429)": {"bc": 0.265, "model": "G7", "weight": 105, "diameter": 0.243, "length": 1.222},
}
LOADS = os.path.join(ROOT, "loads.csv")
LOAD_HDR = ["load_id", "name", "bullet", "bc", "model", "weight", "diameter", "length", "powder", "powder_lot",
            "charge_gr", "primer", "brass", "cbto", "coal", "case_h2o", "mv_fps", "mv_temp_f", "temp_sens",
            "notes"]


def _cd(table, m):
    i = bisect.bisect_left([t[0] for t in table], m)
    if i <= 0:
        return table[0][1]
    if i >= len(table):
        return table[-1][1]
    (x0, y0), (x1, y1) = table[i - 1], table[i]
    return y0 + (y1 - y0) * (m - x0) / (x1 - x0)


def air(temp_f, press_inhg, humidity):
    """Air density (kg/m3) and speed of sound (m/s) from temperature, STATION pressure and humidity."""
    tc = (temp_f - 32) / 1.8
    tk = tc + 273.15
    p = press_inhg * 3386.389
    pv = humidity / 100 * 610.78 * math.exp(17.27 * tc / (tc + 237.3))
    return (p - pv) / (287.058 * tk) + pv / (461.495 * tk), math.sqrt(1.4 * 287.058 * tk)


def station_pressure(alt_ft):
    """Standard-atmosphere station pressure for an altitude (when you only know elevation)."""
    return 29.92 * (1 - 6.8754e-6 * alt_ft) ** 5.2559


def fly(mv_fps, bc, model, angle, rho, c, wind_mph=0.0, clock=3.0, max_yd=1000, dt=0.0005):
    """RK4 point-mass flight. Returns [(x m, y m, z m, v m/s, t s)]; z>0 = right of line."""
    table = DRAG_TABLES[model]
    k0 = rho * math.pi / (8 * bc * 703.0696)
    v = mv_fps * 0.3048
    vx, vy, vz = v * math.cos(angle), v * math.sin(angle), 0.0
    x = y = z = t = 0.0
    w = wind_mph * 0.44704
    th = math.radians(clock * 30)
    wx, wz = -w * math.cos(th), -w * math.sin(th)           # wind FROM 3 o'clock pushes left

    def acc(vx, vy, vz):
        rx, rz = vx - wx, vz - wz
        sp = math.sqrt(rx * rx + vy * vy + rz * rz)
        k = k0 * sp * _cd(table, sp / c)
        return -k * rx, -k * vy - 9.80665, -k * rz

    out = [(0.0, 0.0, 0.0, v, 0.0)]
    xmax = max_yd * 0.9144
    while x < xmax and t < 8 and vx > 0:
        a1 = acc(vx, vy, vz)
        a2 = acc(vx + a1[0] * dt / 2, vy + a1[1] * dt / 2, vz + a1[2] * dt / 2)
        a3 = acc(vx + a2[0] * dt / 2, vy + a2[1] * dt / 2, vz + a2[2] * dt / 2)
        a4 = acc(vx + a3[0] * dt, vy + a3[1] * dt, vz + a3[2] * dt)
        nvx = vx + dt / 6 * (a1[0] + 2 * a2[0] + 2 * a3[0] + a4[0])
        nvy = vy + dt / 6 * (a1[1] + 2 * a2[1] + 2 * a3[1] + a4[1])
        nvz = vz + dt / 6 * (a1[2] + 2 * a2[2] + 2 * a3[2] + a4[2])
        x += dt * (vx + nvx) / 2
        y += dt * (vy + nvy) / 2
        z += dt * (vz + nvz) / 2
        vx, vy, vz = nvx, nvy, nvz
        t += dt
        out.append((x, y, z, math.sqrt(vx * vx + vy * vy + vz * vz), t))
    return out


def traj_at(traj, yd):
    xm = yd * 0.9144
    xs = [p[0] for p in traj]
    i = min(max(bisect.bisect_left(xs, xm), 1), len(traj) - 1)
    a, b = traj[i - 1], traj[i]
    f = (xm - a[0]) / (b[0] - a[0]) if b[0] != a[0] else 0
    return tuple(a[k] + (b[k] - a[k]) * f for k in range(5))


def zero_angle(mv, bc, model, sight_in, zero_yd, rho, c):
    lo, hi, sh = -0.01, 0.03, sight_in * 0.0254
    for _ in range(40):
        mid = (lo + hi) / 2
        y = traj_at(fly(mv, bc, model, mid, rho, c, max_yd=zero_yd + 5), zero_yd)[1]
        lo, hi = (mid, hi) if y < sh else (lo, mid)
    return (lo + hi) / 2


def miller_sg(weight, diameter, length, twist_in, mv_fps, temp_f, press_inhg):
    """Miller stability factor with velocity and air-density corrections."""
    t, l = twist_in / diameter, length / diameter
    sg = 30 * weight / (t * t * diameter ** 3 * l * (1 + l * l))
    return sg * (mv_fps / 2800) ** (1 / 3) * ((temp_f + 460) / 519) * (29.92 / press_inhg)


def solve(p):
    """p: dict of inputs. Returns rows per step plus the trajectory and SG."""
    if p.get("press") is None:
        p["press"] = station_pressure(p.get("alt", 0))
    rho, c = air(p["temp"], p["press"], p["hum"])
    mv = p["mv"]
    ang = zero_angle(mv, p["bc"], p["model"], p["sight"], p["zero"], rho, c)
    tr = fly(mv, p["bc"], p["model"], ang, rho, c, p["wind"], p["clock"], p["max"] + 1)
    sg = None
    if p.get("twist") and p.get("length") and p.get("weight") and p.get("diameter"):
        sg = miller_sg(p["weight"], p["diameter"], p["length"], p["twist"], mv, p["temp"], p["press"])
    rows = []
    sh = p["sight"] * 0.0254
    for yd in range(0, int(p["max"]) + 1, int(p["step"])):
        x, y, z, v, t = traj_at(tr, yd)
        drop_in = (y - sh) / 0.0254
        wind_in = z / 0.0254
        spin_in = 1.25 * (sg + 1.2) * t ** 1.83 if sg else 0.0
        tot_w = wind_in + spin_in
        rng_in = yd * 36
        mil = (lambda inch: inch / rng_in * 1000) if yd else (lambda inch: 0.0)
        moa = (lambda inch: inch / (yd * 1.04720) * 1) if yd else (lambda inch: 0.0)
        v_fps = v / 0.3048
        rows.append({"yd": yd, "drop": drop_in, "up_mil": -mil(drop_in), "up_moa": -moa(drop_in) * 100 / 100 if yd else 0,
                     "wind": tot_w, "w_mil": mil(tot_w), "w_moa": moa(tot_w) if yd else 0, "spin": spin_in,
                     "fps": v_fps, "mach": v / c, "ftlb": p.get("weight", 0) * v_fps ** 2 / 450240, "tof": t})
    for r in rows:                    # MOA: inches / (1.0472 in per 100 yd)
        if r["yd"]:
            r["up_moa"] = -r["drop"] / (1.0472 * r["yd"] / 100)
            r["w_moa"] = r["wind"] / (1.0472 * r["yd"] / 100)
    return rows, tr, sg, (rho, c, ang)


def hit_sim(p, rng_yd, mv_sd, disp_moa, wind_sd, range_sd, tgt_w, tgt_h, n=4000, seed=1):
    """Monte Carlo hits on a w x h inch target, aimed with a perfect hold for the nominal conditions.
    Uses sensitivities from the solver (linear around the nominal shot)."""
    import random
    if p.get("press") is None:
        p["press"] = station_pressure(p.get("alt", 0))
    rho, c = air(p["temp"], p["press"], p["hum"])
    ang = zero_angle(p["mv"], p["bc"], p["model"], p["sight"], p["zero"], rho, c)
    base = traj_at(fly(p["mv"], p["bc"], p["model"], ang, rho, c, 0, 3, rng_yd + 30), rng_yd)
    hi = traj_at(fly(p["mv"] + 10, p["bc"], p["model"], ang, rho, c, 0, 3, rng_yd + 30), rng_yd)
    wnd = traj_at(fly(p["mv"], p["bc"], p["model"], ang, rho, c, 1.0, 3, rng_yd + 30), rng_yd)
    far = traj_at(fly(p["mv"], p["bc"], p["model"], ang, rho, c, 0, 3, rng_yd + 30), rng_yd + 5)
    d_mv = (hi[1] - base[1]) / 0.0254 / 10          # in per fps
    d_wind = (wnd[2] - base[2]) / 0.0254            # in per mph (full value)
    d_rng = (far[1] - base[1]) / 0.0254 / 5         # in per yd of range error
    moa_in = 1.0472 * rng_yd / 100
    rnd = random.Random(seed)
    pts, hits = [], 0
    for _ in range(n):
        dy = d_mv * rnd.gauss(0, mv_sd) + d_rng * rnd.gauss(0, range_sd) + rnd.gauss(0, disp_moa * moa_in)
        dx = d_wind * rnd.gauss(0, wind_sd) + rnd.gauss(0, disp_moa * moa_in)
        pts.append((dx, dy))
        if abs(dx) <= tgt_w / 2 and abs(dy) <= tgt_h / 2:
            hits += 1
    return hits / n, pts, {"in_per_fps": d_mv, "in_per_mph": d_wind, "in_per_yd": d_rng, "moa_in": moa_in}


def parse_twist(s):
    m = re.search(r"(\d+(?:\.\d+)?)\s*$", str(s or ""))
    return float(m.group(1)) if m else None


# ================================================================ app
class App:
    def __init__(self, root):
        self.root = root
        self.cfg = load_json(CONFIG, CFG_DEFAULTS)
        set_lb_dir(self.cfg.get("lb_dir"))
        self._editing = {}
        self.store = Store()
        self.view = self.store.active          # barrel being viewed
        root.title(f"BarrelBook v{__version__}")
        root.protocol("WM_DELETE_WINDOW", self.on_close)
        lh = tkfont.nametofont("TkDefaultFont").metrics("linespace")
        st = ttk.Style()
        st.configure("Treeview", rowheight=int(lh * 1.5))
        st.configure("Treeview.Heading", padding=(4, int(lh * 0.25)))
        self.figs = {}
        self.build()
        if not self.store.barrels():
            self.root.after(200, self.first_run)
        else:
            if not self.view or not os.path.exists(self.store.bdir(self.view)):
                self.view = self.store.barrels()[-1]["id"]
            self.refresh_all()

    # ------------------------------------------------------------ shared UI bits
    def build(self):
        r = self.root
        r.columnconfigure(0, weight=1)
        r.rowconfigure(1, weight=1)
        top = ttk.Frame(r, padding=(8, 6))
        top.grid(row=0, column=0, sticky="ew")
        ttk.Label(top, text="Barrel:", font=("DejaVu Sans", 11, "bold")).pack(side="left")
        self.barrel_var = tk.StringVar()
        self.barrel_cb = ttk.Combobox(top, textvariable=self.barrel_var, state="readonly", width=34)
        self.barrel_cb.pack(side="left", padx=6)
        self.barrel_cb.bind("<<ComboboxSelected>>", self.on_barrel_pick)
        self.top_info = ttk.Label(top, text="", font=("DejaVu Sans", 11))
        self.top_info.pack(side="left", padx=12)
        ttk.Button(top, text="Refresh", command=self.refresh_all).pack(side="right")
        ttk.Label(top, text=f"v{__version__}", foreground="#888").pack(side="right", padx=8)

        nb = ttk.Notebook(r)
        nb.grid(row=1, column=0, sticky="nsew", padx=6, pady=(0, 6))
        self.nb = nb
        self.tabs = {}
        for name in ("Overview", "Velocity", "Per-case", "Load dev", "Loads", "Ballistics", "Brass", "Scale", "Import",
                     "Barrel", "Settings"):
            f = ttk.Frame(nb, padding=6)
            nb.add(f, text=f"  {name}  ")
            self.tabs[name] = f
        self.build_overview()
        self.build_velocity()
        self.build_percase()
        self.build_loaddev()
        self.build_loads()
        self.build_ballistics()
        self.build_brass()
        self.build_scale()
        self.build_import()
        self.build_barrel()
        self.build_settings()
        nb.bind("<<NotebookTabChanged>>", lambda e: self.refresh_current())

    def figure(self, parent, key, rows=1, cols=1, height=4.2):
        fig = Figure(figsize=(9, height), dpi=90, layout="constrained")
        canvas = FigureCanvasTkAgg(fig, master=parent)
        tb = NavigationToolbar2Tk(canvas, parent, pack_toolbar=False)
        tb.update()
        self.figs[key] = (fig, canvas)
        return fig, canvas, tb

    def table(self, parent, cols, height=8):
        frame = ttk.Frame(parent)
        tv = ttk.Treeview(frame, columns=[c[0] for c in cols], show="headings", height=height)
        for key, title, w in cols:
            tv.heading(key, text=title)
            tv.column(key, width=w, anchor="e")
        sb = ttk.Scrollbar(frame, orient="vertical", command=tv.yview)
        tv.configure(yscrollcommand=sb.set)
        tv.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        return frame, tv

    def fill(self, tv, rows, tags=None):
        tv.delete(*tv.get_children())
        for i, r in enumerate(rows):
            tv.insert("", "end", values=r, tags=(tags[i],) if tags and tags[i] else ())

    def writable(self):
        if not self.view:
            messagebox.showinfo("BarrelBook", "Set up a barrel first (Barrel tab).")
            return False
        if self.store.is_archived(self.view):
            messagebox.showinfo("BarrelBook", "This barrel is archived (read-only). Switch to the active barrel "
                                              "at the top to add data.")
            return False
        return True

    # ------------------------------------------------------------ barrel picker
    def refresh_barrels(self):
        bs = self.store.barrels()
        labels = [f"{b.get('name') or b['id']}  ({'active' if b.get('status') != 'archived' else 'archived'})"
                  for b in bs]
        self._barrel_ids = [b["id"] for b in bs]
        self.barrel_cb["values"] = labels
        if self.view in self._barrel_ids:
            self.barrel_cb.current(self._barrel_ids.index(self.view))
        self.compare_cb["values"] = ["(none)"] + labels

    def on_barrel_pick(self, e=None):
        i = self.barrel_cb.current()
        if 0 <= i < len(self._barrel_ids):
            self.view = self._barrel_ids[i]
            self.refresh_all()

    def refresh_all(self):
        self.refresh_barrels()
        if not self.view:
            return
        self.tl, self.adj_points, self.rounds = self.store.timeline(self.view)
        self.strs = strings_of(self.tl)
        b = self.store.barrel(self.view)
        arch = " · ARCHIVED (read-only)" if b.get("status") == "archived" else ""
        self.top_info.config(text=f"{self.rounds} rounds · {len(self.store.sessions(self.view))} sessions{arch}")
        self.refresh_session_list()
        self.refresh_current()

    def refresh_current(self):
        if not self.view or not hasattr(self, "tl"):
            return
        name = self.nb.tab(self.nb.select(), "text").strip()
        fn = {"Overview": self.refresh_overview, "Velocity": self.refresh_velocity,
              "Per-case": self.refresh_percase, "Load dev": self.refresh_loaddev, "Brass": self.refresh_brass,
              "Scale": self.refresh_scale, "Loads": self.refresh_loads, "Barrel": self.refresh_barrel_tab}.get(name)
        if fn:
            try:
                fn()
            except Exception as ex:          # a view must never take the app down
                messagebox.showerror("BarrelBook", f"Couldn't draw {name}: {ex}")

    # ------------------------------------------------------------ first run
    def first_run(self):
        messagebox.showinfo("BarrelBook", "Welcome. Set up your current barrel first. Everything you import "
                                          "will belong to it.")
        self.new_barrel_dialog(first=True)

    # ================================================================ Overview
    def build_overview(self):
        f = self.tabs["Overview"]
        f.columnconfigure(1, weight=1)
        f.rowconfigure(1, weight=1)
        card = ttk.LabelFrame(f, text="Barrel", padding=8)
        card.grid(row=0, column=0, rowspan=2, sticky="nsw", padx=(0, 8))
        self.ov_card = tk.Label(card, text="", justify="left", anchor="nw", font=("DejaVu Sans Mono", 10))
        self.ov_card.pack(anchor="nw")
        self.ov_mv = tk.Label(card, text="", justify="left", anchor="nw", font=("DejaVu Sans", 11, "bold"),
                              fg="#1a5fb4", wraplength=300)
        self.ov_mv.pack(anchor="nw", pady=(10, 0))
        ttk.Button(card, text="Session report (PDF)…", command=self.export_report).pack(anchor="w", pady=(12, 0))
        bar = ttk.Frame(f)
        bar.grid(row=0, column=1, sticky="ew")
        ttk.Label(bar, text="Compare with:").pack(side="left")
        self.compare_var = tk.StringVar(value="(none)")
        self.compare_cb = ttk.Combobox(bar, textvariable=self.compare_var, state="readonly", width=30)
        self.compare_cb.pack(side="left", padx=6)
        self.compare_cb.bind("<<ComboboxSelected>>", lambda e: self.refresh_overview())
        holder = ttk.Frame(f)
        holder.grid(row=1, column=1, sticky="nsew")
        fig, canvas, tb = self.figure(holder, "overview", height=6)
        tb.pack(side="bottom", fill="x")
        canvas.get_tk_widget().pack(fill="both", expand=True)

    def mv_suggestion(self):
        """Latest stable MV: last mv_n good shots, skipping each string's first shot."""
        n = int(self.cfg.get("mv_n", 30))
        good = [s for s in self.tl if s["status"] == "ok" and s["fps_v"] is not None]
        firsts = set()
        seen = set()
        for s in good:
            k = (s["session_id"], s["string_no"])
            if k not in seen:
                seen.add(k)
                firsts.add(s["shot_uid"])
        pool = [s for s in good if s["shot_uid"] not in firsts][-n:]
        if len(pool) < 5:
            return None
        v = [s["fps_v"] for s in pool]
        # trend: slope of string averages over the last ~100 rounds
        recent = [x for x in self.strs if x["mid_round"] >= self.rounds - 100]
        slope = None
        if len(recent) >= 3:
            r, slope = pearson([x["mid_round"] for x in recent], [x["avg"] for x in recent])
        return mean(v), sd(v), len(v), (slope * 100 if slope is not None else None)

    def refresh_overview(self):
        b = self.store.barrel(self.view)
        lines = []
        for k, label in BARREL_FIELDS:
            if k == "notes":
                continue
            lines.append(f"{label.split(' (')[0][:22]:<22} {b.get(k) or '–'}")
        if b.get("removed"):
            lines.append(f"{'Removed':<22} {b['removed']}")
        cleans = self.store.rows(self.view, "cleanings.csv")
        lines += ["", f"{'Round count':<22} {self.rounds}",
                  f"{'Sessions':<22} {len(self.store.sessions(self.view))}",
                  f"{'Strings':<22} {len(self.strs)}",
                  f"{'Last cleaning':<22} {cleans[-1]['date'] if cleans else '–'}"]
        if b.get("notes"):
            lines += ["", f"Notes: {b['notes']}"]
        self.ov_card.config(text="\n".join(lines))
        mv = self.mv_suggestion()
        if mv:
            m, s_, n, slope = mv
            trend = ""
            if slope is not None:
                trend = (f"\nTrend last 100 rds: {slope:+.0f} fps per 100 rds" +
                         (" · still climbing, re-check next session" if abs(slope) > 5 else " · looks stable"))
            self.ov_mv.config(text=f"Suggested MV for your solver:\n{m:.0f} fps (SD {s_:.1f}, last {n} shots){trend}")
        else:
            self.ov_mv.config(text="Suggested MV: import a session first.")

        fig, canvas = self.figs["overview"]
        fig.clear()
        ax1, ax2 = fig.subplots(2, 1, sharex=True, height_ratios=[2, 1])
        if self.adj_points:
            ax1.errorbar([p["round"] for p in self.adj_points], [p["avg"] for p in self.adj_points],
                         yerr=[p["sd"] or 0 for p in self.adj_points], fmt="s", color="#888",
                         label="before tracking (string avg)", capsize=3)
        if self.strs:
            ax1.scatter([x["mid_round"] for x in self.strs], [x["avg"] for x in self.strs], color="#1a5fb4",
                        label=f"{b.get('name') or self.view}: string avg", zorder=3)
        ci = self.compare_cb.current()
        if ci and ci > 0:
            cid = self._barrel_ids[ci - 1]
            if cid != self.view:
                tl2, adj2, _ = self.store.timeline(cid)
                s2 = strings_of(tl2)
                ax1.scatter([x["mid_round"] for x in s2] + [p["round"] for p in adj2],
                            [x["avg"] for x in s2] + [p["avg"] for p in adj2], color="#e66100", marker="^",
                            label=f"{self.store.barrel(cid).get('name') or cid}", alpha=0.8)
        ax1.set_ylabel("String average (fps)")
        ax1.set_title("Break-in: velocity vs barrel round count")
        ax1.grid(alpha=0.3)
        if ax1.get_legend_handles_labels()[0]:
            ax1.legend(loc="lower right", fontsize=8)
        throat = self.store.rows(self.view, "throat.csv")
        pts = []
        for t in throat:
            v = fnum(t["lands_cbto"])
            rn = self.rounds_at(t["date"])
            if v is not None:
                pts.append((rn, v))
        if fnum(b.get("lands_new")) is not None:
            pts.insert(0, (0, fnum(b["lands_new"])))
        if pts:
            pts.sort()
            ax2.plot([p[0] for p in pts], [p[1] for p in pts], "o-", color="#26a269")
            ax2.set_ylabel("Lands CBTO (in)")
        else:
            ax2.text(0.5, 0.5, "No lands measurements yet (Barrel tab → Throat)", ha="center", va="center",
                     transform=ax2.transAxes, color="#888")
        ax2.set_xlabel("Barrel round count")
        ax2.set_title("Throat: lands CBTO vs round count", fontsize=10)
        ax2.grid(alpha=0.3)
        canvas.draw_idle()

    def rounds_at(self, day):
        """Barrel round count at the end of a date."""
        rn = int(fnum(self.store.barrel(self.view).get("start_rounds")) or 0)
        last = rn
        for s in self.tl:
            if s["date"] <= day:
                last = s["round_no"]
        return last

    # ================================================================ Velocity
    def build_velocity(self):
        f = self.tabs["Velocity"]
        f.columnconfigure(1, weight=1)
        f.rowconfigure(1, weight=1)
        left = ttk.Frame(f)
        left.grid(row=0, column=0, rowspan=3, sticky="ns", padx=(0, 8))
        ttk.Label(left, text="Sessions (Ctrl-click for several)").pack(anchor="w")
        self.sess_lb = tk.Listbox(left, selectmode="extended", width=30, height=14, exportselection=False)
        self.sess_lb.pack(fill="y", expand=True)
        self.sess_lb.bind("<<ListboxSelect>>", lambda e: self.refresh_velocity())
        ttk.Label(left, text="Chart").pack(anchor="w", pady=(8, 0))
        self.vel_chart = tk.StringVar(value="Shot by shot")
        for c in ("Shot by shot", "Rolling SD", "First shot vs rest", "Velocity vs temperature"):
            ttk.Radiobutton(left, text=c, value=c, variable=self.vel_chart,
                            command=self.refresh_velocity).pack(anchor="w")
        ttk.Label(left, text="Table").pack(anchor="w", pady=(8, 0))
        self.vel_table = tk.StringVar(value="Strings")
        for c in ("Strings", "Sets of 10"):
            ttk.Radiobutton(left, text=c, value=c, variable=self.vel_table,
                            command=self.refresh_velocity).pack(anchor="w")
        self.vel_stats = tk.Label(f, text="", font=("DejaVu Sans Mono", 10), anchor="w", justify="left")
        self.vel_stats.grid(row=0, column=1, sticky="ew")
        holder = ttk.Frame(f)
        holder.grid(row=1, column=1, sticky="nsew")
        fig, canvas, tb = self.figure(holder, "velocity", height=4)
        tb.pack(side="bottom", fill="x")
        canvas.get_tk_widget().pack(fill="both", expand=True)
        tf, self.vel_tv = self.table(f, [("a", "Set / string", 110), ("b", "Rounds", 110), ("c", "Time", 80),
                                         ("d", "n", 50), ("e", "Avg fps", 90), ("f", "SD", 70), ("g", "ES", 70),
                                         ("h", "Load", 90), ("i", "Temp °F", 70)], height=7)
        tf.grid(row=2, column=1, sticky="nsew", pady=(6, 0))

    def refresh_session_list(self):
        self._sessions = self.store.sessions(self.view)
        sel = [self.sess_lb.get(i) for i in self.sess_lb.curselection()]
        self.sess_lb.delete(0, "end")
        for s in self._sessions:
            n = sum(1 for x in self.tl if x["session_id"] == s["session_id"] and x["status"] in COUNTED)
            label = f"{s['date']} {s['start_time']}  ({n} rds)"
            self.sess_lb.insert("end", label)
            if label in sel:
                self.sess_lb.selection_set("end")
        if self._sessions and not self.sess_lb.curselection():
            self.sess_lb.selection_set("end")

    def selected_shots(self):
        ids = {self._sessions[i]["session_id"] for i in self.sess_lb.curselection()} if self._sessions else set()
        return [s for s in self.tl if s["session_id"] in ids]

    def refresh_velocity(self):
        shots = self.selected_shots()
        good = [s for s in shots if s["status"] == "ok" and s["fps_v"] is not None]
        fig, canvas = self.figs["velocity"]
        fig.clear()
        ax = fig.add_subplot(111)
        v = [s["fps_v"] for s in good]
        if v:
            fouls = sum(1 for s in shots if s["status"] == "fouler")
            missed = sum(1 for s in shots if s["status"] == "missed")
            self.vel_stats.config(text=f"{len(v)} good shots · avg {mean(v):.1f} · SD {sd(v):.1f} · "
                                       f"ES {max(v) - min(v):.1f}   ({fouls} foulers, {missed} missed, "
                                       f"rounds {good[0]['round_no']}–{good[-1]['round_no']})")
        else:
            self.vel_stats.config(text="No shots in the selected sessions.")
        chart = self.vel_chart.get()
        firsts = {}
        for s in good:
            firsts.setdefault((s["session_id"], s["string_no"]), s)
        if chart == "Shot by shot" and good:
            ax.plot([s["round_no"] for s in good], v, ".", color="#1a5fb4", ms=5)
            for st_ in strings_of(good):
                ax.hlines(st_["avg"], st_["first_round"], st_["last_round"], color="#e66100", lw=2)
            ax.set_xlabel("Barrel round number")
            ax.set_ylabel("fps")
            ax.set_title("Every shot (orange = string average)")
        elif chart == "Rolling SD" and len(good) >= 3:
            n = int(self.cfg.get("roll_n", 10))
            xs, ys = [], []
            for i in range(n - 1, len(good)):
                win = v[i - n + 1:i + 1]
                xs.append(good[i]["round_no"])
                ys.append(sd(win))
            ax.plot(xs, ys, "-", color="#1a5fb4")
            ax.set_xlabel("Barrel round number")
            ax.set_ylabel(f"SD of last {n} shots (fps)")
            ax.set_title(f"Rolling {n}-shot SD (jumps in average inflate it)")
        elif chart == "First shot vs rest" and good:
            f1 = [s["fps_v"] for s in firsts.values()]
            rest = [s["fps_v"] for s in good if s not in firsts.values()]
            data_, labs = ([f1, rest], ["First shot of each string", "All other shots"]) if rest else ([f1], ["First shots"])
            try:
                ax.boxplot(data_, tick_labels=labs)
            except TypeError:                     # matplotlib older than 3.9
                ax.boxplot(data_, labels=labs)
            ax.set_ylabel("fps")
            dif = (mean(f1) - mean(rest)) if rest else None
            ax.set_title(f"First shot avg {mean(f1):.1f} vs rest {fmt(mean(rest))}"
                         + (f"  (difference {dif:+.1f} fps)" if dif is not None else ""))
        elif chart == "Velocity vs temperature":
            pts = [(fnum(s["temp_f"]), s["fps_v"]) for s in good if fnum(s["temp_f"]) is not None]
            if len(pts) >= 3:
                ax.scatter([p[0] for p in pts], [p[1] for p in pts], s=10, color="#1a5fb4")
                r, slope = pearson([p[0] for p in pts], [p[1] for p in pts])
                if slope is not None:
                    xs = sorted(p[0] for p in pts)
                    mx, my = mean([p[0] for p in pts]), mean([p[1] for p in pts])
                    ax.plot([xs[0], xs[-1]], [my + slope * (xs[0] - mx), my + slope * (xs[-1] - mx)], "--", color="#e66100")
                    ax.set_title(f"{slope:+.2f} fps per °F (r = {r:.2f}). Barrel heat and break-in also move speed.")
                ax.set_xlabel("Temperature °F")
                ax.set_ylabel("fps")
            else:
                ax.text(0.5, 0.5, "No temperatures for these shots (enter them when importing).",
                        ha="center", va="center", transform=ax.transAxes, color="#888")
        else:
            ax.text(0.5, 0.5, "Not enough shots", ha="center", va="center", transform=ax.transAxes, color="#888")
        ax.grid(alpha=0.3)
        canvas.draw_idle()

        rows = []
        if self.vel_table.get() == "Strings":
            for st_ in strings_of(good):
                rows.append((f"{st_['date']} #{st_['string_no']}", f"{st_['first_round']}–{st_['last_round']}",
                             st_["time"][:5], st_["n"], f"{st_['avg']:.1f}", f"{st_['sd']:.1f}",
                             f"{st_['es']:.1f}", st_["load_id"] or "", fmt(st_["temp"], 0, "")))
        else:
            for i in range(0, len(good), 10):
                g = good[i:i + 10]
                vv = [s["fps_v"] for s in g]
                t = [fnum(s["temp_f"]) for s in g if fnum(s["temp_f"]) is not None]
                rows.append((f"Set {i // 10 + 1}", f"{g[0]['round_no']}–{g[-1]['round_no']}", g[0]["time"][:5],
                             len(g), f"{mean(vv):.1f}", f"{sd(vv):.1f}", f"{max(vv) - min(vv):.1f}",
                             g[0]["load_id"] or "", fmt(mean(t), 0, "") if t else ""))
        self.fill(self.vel_tv, rows)

    # ================================================================ Per-case
    def build_percase(self):
        f = self.tabs["Per-case"]
        f.columnconfigure(0, weight=1)
        f.rowconfigure(1, weight=1)
        bar = ttk.Frame(f)
        bar.grid(row=0, column=0, columnspan=2, sticky="ew")
        ttk.Label(bar, text="Velocity vs").pack(side="left")
        self.pc_var = tk.StringVar(value="Charge (gr)")
        cb = ttk.Combobox(bar, textvariable=self.pc_var, values=CASE_VARS, state="readonly", width=18)
        cb.pack(side="left", padx=6)
        cb.bind("<<ComboboxSelected>>", lambda e: self.refresh_percase())
        self.pc_detrend = tk.BooleanVar(value=True)
        ttk.Checkbutton(bar, text="Compare within each string (removes drift between strings)",
                        variable=self.pc_detrend, command=self.refresh_percase).pack(side="left", padx=12)
        self.pc_info = ttk.Label(bar, text="", foreground="#555")
        self.pc_info.pack(side="left", padx=8)
        holder = ttk.Frame(f)
        holder.grid(row=1, column=0, sticky="nsew")
        fig, canvas, tb = self.figure(holder, "percase", height=4)
        tb.pack(side="bottom", fill="x")
        canvas.get_tk_widget().pack(fill="both", expand=True)
        right = ttk.Frame(f)
        right.grid(row=1, column=1, rowspan=2, sticky="ns", padx=(8, 0))
        ttk.Label(right, text="What matters (strongest first)", font=("DejaVu Sans", 11, "bold")).pack(anchor="w")
        tf, self.pc_rank = self.table(right, [("v", "Variable", 130), ("n", "n", 45), ("r", "r", 60),
                                              ("s", "fps per step", 130)], height=9)
        tf.pack(fill="x")
        ttk.Label(right, foreground="#555", wraplength=360, justify="left", text=(
            "r: -1 to +1, how closely velocity follows the variable. Under about 0.3 with "
            "small n means no real link yet.")).pack(anchor="w", pady=(4, 0))
        ttk.Label(f, text="Outliers (more than 2 SD from their string)", font=("DejaVu Sans", 11, "bold")).grid(
            row=2, column=0, sticky="w", pady=(6, 0))
        tf2, self.pc_out = self.table(f, [("c", "Case", 80), ("r", "Round", 60), ("v", "fps", 70), ("d", "vs string", 80),
                                          ("ch", "Charge", 70), ("cb", "CBTO", 70), ("t", "Tension", 70),
                                          ("h", "Headspace", 80)], height=5)
        tf2.grid(row=3, column=0, sticky="nsew")

    def case_rows(self):
        lo, hi = self.store.date_range(self.view)
        table = lb_case_table(lo, hi)
        good = [s for s in self.tl if s["status"] == "ok" and s["fps_v"] is not None and s["case_id"]]
        smeans = {(x["session_id"], x["string_no"]): x["avg"] for x in self.strs}
        rows = []
        for s in good:
            d = table.get((s["lot"], s["firing"], s["case_id"]), {})
            rows.append({"shot": s, "vals": d, "dev": s["fps_v"] - smeans.get((s["session_id"], s["string_no"]), s["fps_v"])})
        return rows

    def refresh_percase(self):
        rows = self.case_rows()
        detr = self.pc_detrend.get()
        yname = "fps vs string avg" if detr else "fps"
        self.pc_info.config(text=f"{len(rows)} shots with case IDs")
        rank = []
        for var in CASE_VARS:
            pts = [(r["vals"][var], r["dev"] if detr else r["shot"]["fps_v"]) for r in rows
                   if r["vals"].get(var) is not None]
            rr, slope = pearson([p[0] for p in pts], [p[1] for p in pts]) if len(pts) >= 3 else (None, None)
            rank.append((var, len(pts), rr, slope))
        rank.sort(key=lambda t: -abs(t[2]) if t[2] is not None else 1)
        self.fill(self.pc_rank, [(v, n, fmt(r, 2), per_step(v, s)) for v, n, r, s in rank])
        var = self.pc_var.get()
        pts = [(r["vals"][var], r["dev"] if detr else r["shot"]["fps_v"]) for r in rows if r["vals"].get(var) is not None]
        fig, canvas = self.figs["percase"]
        fig.clear()
        ax = fig.add_subplot(111)
        if len(pts) >= 2:
            ax.scatter([p[0] for p in pts], [p[1] for p in pts], s=14, color="#1a5fb4")
            rr, slope = pearson([p[0] for p in pts], [p[1] for p in pts])
            if slope is not None:
                xs = sorted(p[0] for p in pts)
                mx, my = mean([p[0] for p in pts]), mean([p[1] for p in pts])
                ax.plot([xs[0], xs[-1]], [my + slope * (xs[0] - mx), my + slope * (xs[-1] - mx)], "--", color="#e66100")
                ax.set_title(f"{var}: r = {rr:.2f}, {per_step(var, slope)} fps, n = {len(pts)}")
            ax.set_xlabel(var)
            ax.set_ylabel(yname)
        else:
            ax.text(0.5, 0.5, "No shots matched to LoadBench cases yet.\nImport a session with case IDs "
                              "(Import tab) after loading in LoadBench.", ha="center", va="center",
                    transform=ax.transAxes, color="#888")
        ax.grid(alpha=0.3)
        canvas.draw_idle()
        devs = [r["dev"] for r in rows]
        out = []
        if len(devs) >= 5:
            s_ = sd(devs) or 1
            for r in rows:
                if abs(r["dev"]) > 2 * s_:
                    v = r["vals"]
                    out.append((r["shot"]["case_id"], r["shot"]["round_no"], f"{r['shot']['fps_v']:.1f}",
                                f"{r['dev']:+.1f}", fmt(v.get("Charge (gr)"), 3, ""), fmt(v.get("CBTO"), 4, ""),
                                fmt(v.get("Neck tension"), 4, ""), fmt(v.get("Headspace sized"), 4, "")))
        self.fill(self.pc_out, out)

    # ================================================================ Load dev
    def build_loaddev(self):
        f = self.tabs["Load dev"]
        f.columnconfigure(0, weight=1)
        f.rowconfigure(1, weight=1)
        bar = ttk.Frame(f)
        bar.grid(row=0, column=0, columnspan=2, sticky="ew")
        ttk.Label(bar, text="Strings get a load ID and a test value (charge or CBTO) when you import them. "
                            "Group sizes are entered on the right.", foreground="#555").pack(side="left")
        holder = ttk.Frame(f)
        holder.grid(row=1, column=0, sticky="nsew")
        fig, canvas, tb = self.figure(holder, "loaddev", height=5)
        tb.pack(side="bottom", fill="x")
        canvas.get_tk_widget().pack(fill="both", expand=True)
        right = ttk.LabelFrame(f, text="Add a group", padding=8)
        right.grid(row=1, column=1, sticky="nsew", padx=(8, 0))
        self.gv = {}
        for i, (k, label) in enumerate((("date", "Date"), ("load_id", "Load ID"), ("test_value", "Test value"),
                                        ("distance_yd", "Distance (yd)"), ("size_in", "Group (in)"),
                                        ("shots", "Shots"), ("notes", "Notes"))):
            ttk.Label(right, text=label).grid(row=i, column=0, sticky="e", padx=4, pady=2)
            self.gv[k] = tk.StringVar(value=date.today().isoformat() if k == "date" else ("100" if k == "distance_yd" else ""))
            ttk.Entry(right, textvariable=self.gv[k], width=14).grid(row=i, column=1, sticky="w")
        ttk.Button(right, text="Add group", command=self.add_group).grid(row=7, column=1, sticky="w", pady=6)
        pf = ttk.LabelFrame(right, text="Velocity fit (from your shots)", padding=6)
        pf.grid(row=8, column=0, columnspan=2, sticky="ew", pady=(10, 0))
        ttk.Label(pf, text="Load ID").grid(row=0, column=0, sticky="e", padx=4)
        self.fit_load = tk.StringVar()
        self.fit_cb = ttk.Combobox(pf, textvariable=self.fit_load, state="readonly", width=12)
        self.fit_cb.grid(row=0, column=1, sticky="w")
        self.fit_cb.bind("<<ComboboxSelected>>", lambda e: self.refresh_loaddev())
        ttk.Label(pf, text="Predict at").grid(row=1, column=0, sticky="e", padx=4)
        self.fit_x = tk.StringVar()
        ttk.Entry(pf, textvariable=self.fit_x, width=12).grid(row=1, column=1, sticky="w")
        ttk.Button(pf, text="Predict", command=self.refresh_loaddev).grid(row=2, column=1, sticky="w", pady=4)
        self.fit_lbl = tk.Label(pf, text="", justify="left", anchor="w", wraplength=240, fg="#1a5fb4")
        self.fit_lbl.grid(row=3, column=0, columnspan=2, sticky="w")
        tf, self.ld_tv = self.table(f, [("lid", "Load", 90), ("tv", "Test value", 90), ("n", "Strings", 60),
                                        ("sh", "Shots", 60), ("avg", "Avg fps", 80), ("sd", "SD", 60),
                                        ("g", "Groups", 60), ("moa", "Avg MOA", 80)], height=6)
        tf.grid(row=2, column=0, columnspan=2, sticky="nsew", pady=(6, 0))

    def add_group(self):
        if not self.writable():
            return
        g = {k: v.get().strip() for k, v in self.gv.items()}
        if fnum(g["size_in"]) is None or fnum(g["distance_yd"]) is None:
            messagebox.showerror("Group", "Group (in) and Distance (yd) must be numbers.")
            return
        g["group_id"] = uuid.uuid4().hex[:10]
        append_csv(self.store.f(self.view, "groups.csv"), GROUP_HDR, g)
        for k in ("size_in", "notes"):
            self.gv[k].set("")
        self.refresh_loaddev()

    def refresh_loaddev(self):
        by = {}
        for s in self.tl:
            if s["status"] == "ok" and s["fps_v"] is not None and (s["load_id"] or s["test_value"]):
                by.setdefault((s["load_id"], s["test_value"]), []).append(s)
        groups = self.store.rows(self.view, "groups.csv")
        gby = {}
        for g in groups:
            moa = fnum(g["size_in"]) / (fnum(g["distance_yd"]) / 100 * 1.047) if fnum(g["distance_yd"]) else None
            gby.setdefault((g["load_id"], g["test_value"]), []).append(moa)
        keys = sorted(set(by) | set(gby), key=lambda k: (k[0], fnum(k[1]) if fnum(k[1]) is not None else 1e9, k[1]))
        rows = []
        pts = []
        for k in keys:
            ss = by.get(k, [])
            v = [s["fps_v"] for s in ss]
            ms = [m for m in gby.get(k, []) if m is not None]
            nstr = len({(s["session_id"], s["string_no"]) for s in ss})
            rows.append((k[0] or "–", k[1] or "–", nstr, len(v), fmt(mean(v)), fmt(sd(v)), len(ms), fmt(mean(ms), 2)))
            if fnum(k[1]) is not None:
                pts.append((fnum(k[1]), mean(v), sd(v), mean(ms), k[0]))
        self.fill(self.ld_tv, rows)
        # ---- straight-line fit of every shot's speed vs test value, for one load
        fit_loads = sorted({k[0] for k in by if fnum(k[1]) is not None and k[0]})
        self.fit_cb["values"] = fit_loads
        if self.fit_load.get() not in fit_loads and fit_loads:
            self.fit_load.set(fit_loads[0])
        fit = None
        lid = self.fit_load.get()
        xy = [(fnum(k[1]), s["fps_v"]) for k, ss in by.items() if k[0] == lid and fnum(k[1]) is not None for s in ss]
        if len({x for x, _ in xy}) >= 3:
            r, slope = pearson([x for x, _ in xy], [y for _, y in xy])
            if slope is not None:
                mx, my = mean([x for x, _ in xy]), mean([y for _, y in xy])
                lo, hi = min(x for x, _ in xy), max(x for x, _ in xy)
                charge = lo > 5                         # charges are grains (~30), seating tests are inches (~1.8)
                step, unit = (0.1, "0.1 gr") if charge else (0.001, ".001 in")
                fit = (slope, mx, my, lo, hi)
                txt = (f"{lid}: {slope * step:+.1f} fps per {unit}, r² = {r * r:.2f}\n"
                       f"{len(xy)} shots, tested {lo:g} – {hi:g}")
                xq = fnum(self.fit_x.get())
                if xq is not None:
                    if lo <= xq <= hi:
                        txt += f"\nPredicted at {xq:g}: {my + slope * (xq - mx):.0f} fps"
                    else:
                        txt += f"\n{xq:g} is outside what you tested: no prediction (straight lines don't hold " \
                               "outside the data, and pressure rises faster than speed)."
                self.fit_lbl.config(text=txt)
        else:
            self.fit_lbl.config(text="Needs 3+ test values for one load (set test values when importing).")
        fig, canvas = self.figs["loaddev"]
        fig.clear()
        if pts:
            ax1, ax2 = fig.subplots(2, 1, sharex=True)
            vp = [p for p in pts if p[1] is not None]
            ax1.errorbar([p[0] for p in vp], [p[1] for p in vp], yerr=[p[2] for p in vp], fmt="o-", capsize=4, color="#1a5fb4")
            ax1.set_ylabel("Avg fps (bars = SD)")
            ax1.set_title("Velocity per test value: look for flat spots")
            if fit:
                sl, mx, my, lo, hi = fit
                ax1.plot([lo, hi], [my + sl * (lo - mx), my + sl * (hi - mx)], "--", color="#e66100", label=f"fit {lid}")
                ax1.legend(fontsize=8)
            ax1.grid(alpha=0.3)
            gp = [p for p in pts if p[3] is not None]
            if gp:
                ax2.plot([p[0] for p in gp], [p[3] for p in gp], "s-", color="#26a269")
            ax2.set_ylabel("Avg group (MOA)")
            ax2.set_xlabel("Test value (charge gr or CBTO in)")
            ax2.grid(alpha=0.3)
        else:
            ax = fig.add_subplot(111)
            ax.text(0.5, 0.5, "No test values yet.\nWhen importing a ladder or seating test, give each string "
                              "its test value.", ha="center", va="center", transform=ax.transAxes, color="#888")
        canvas.draw_idle()

    # ================================================================ Loads
    def build_loads(self):
        f = self.tabs["Loads"]
        f.columnconfigure(0, weight=1)
        f.rowconfigure(0, weight=1)
        tf, self.lo_tv = self.table(f, [("id", "Load ID", 90), ("n", "Name", 160), ("b", "Bullet", 220), ("bc", "BC", 70),
                                        ("p", "Powder", 90), ("c", "Charge", 70), ("cb", "CBTO", 70), ("mv", "MV", 70),
                                        ("s", "Strings", 60), ("a", "Avg fps", 80)], height=14)
        tf.grid(row=0, column=0, sticky="nsew")
        self.lo_tv.bind("<<TreeviewSelect>>", self.pick_load)
        form = ttk.LabelFrame(f, text="Load recipe", padding=8)
        form.grid(row=0, column=1, sticky="ns", padx=(8, 0))
        self.lv = {}
        labels = {"load_id": "Load ID (as in LoadBench)", "name": "Name", "bullet": "Bullet", "bc": "BC",
                  "model": "Drag model (G7/G1)", "weight": "Bullet weight (gr)", "diameter": "Diameter (in)",
                  "length": "Bullet length (in)", "powder": "Powder", "powder_lot": "Powder lot",
                  "charge_gr": "Charge (gr)", "primer": "Primer", "brass": "Brass", "cbto": "CBTO (in)",
                  "coal": "COAL (in)", "case_h2o": "Case capacity (gr H2O)", "mv_fps": "MV override (blank = measured)",
                  "mv_temp_f": "MV measured at (°F)", "temp_sens": "Temp sensitivity (fps per °F)", "notes": "Notes"}
        for i, k in enumerate(LOAD_HDR):
            ttk.Label(form, text=labels[k]).grid(row=i, column=0, sticky="e", padx=4, pady=1)
            self.lv[k] = tk.StringVar(value="G7" if k == "model" else "")
            if k == "bullet":
                cb = ttk.Combobox(form, textvariable=self.lv[k], values=list(BULLETS), width=30)
                cb.grid(row=i, column=1, sticky="w")
                cb.bind("<<ComboboxSelected>>", self.bullet_picked)
            else:
                ttk.Entry(form, textvariable=self.lv[k], width=32).grid(row=i, column=1, sticky="w")
        b = ttk.Frame(form)
        b.grid(row=len(LOAD_HDR), column=1, sticky="w", pady=6)
        ttk.Button(b, text="Save load", command=self.save_load).pack(side="left")
        ttk.Button(b, text="New", command=lambda: [v.set("G7" if k == "model" else "") for k, v in self.lv.items()]).pack(side="left", padx=4)
        ttk.Button(b, text="Delete", command=self.delete_load).pack(side="left")
        ttk.Label(form, foreground="#555", wraplength=330, justify="left", text=(
            "Picking a Berger bullet fills BC, weight, diameter and length from Berger's published numbers. "
            "Temp sensitivity: enter it only if you have measured it or have a figure you trust; blank = no "
            "temperature adjustment.")).grid(row=len(LOAD_HDR) + 1, column=0, columnspan=2, sticky="w")

    def loads(self):
        return read_csv(LOADS)

    def bullet_picked(self, e=None):
        d = BULLETS.get(self.lv["bullet"].get())
        if d:
            for k in ("bc", "model", "weight", "diameter", "length"):
                self.lv[k].set(str(d[k]))

    def pick_load(self, e=None):
        sel = self.lo_tv.selection()
        if not sel:
            return
        lid = self.lo_tv.item(sel[0], "values")[0]
        for r in self.loads():
            if r["load_id"] == lid:
                for k in LOAD_HDR:
                    self.lv[k].set(r.get(k, ""))

    def save_load(self):
        r = {k: v.get().strip() for k, v in self.lv.items()}
        if not r["load_id"]:
            messagebox.showerror("Load", "Give it a Load ID (use the same ID you type in LoadBench and at import).")
            return
        for k in ("bc", "weight", "diameter", "length", "charge_gr", "cbto", "coal", "case_h2o", "mv_fps",
                  "mv_temp_f", "temp_sens"):
            if r[k] and fnum(r[k]) is None:
                messagebox.showerror("Load", f"{k} must be a number.")
                return
        if r["model"] not in DRAG_TABLES:
            messagebox.showerror("Load", "Drag model must be G7 or G1.")
            return
        rows = [x for x in self.loads() if x["load_id"] != r["load_id"]] + [r]
        write_csv(LOADS, LOAD_HDR, sorted(rows, key=lambda x: x["load_id"]))
        self.refresh_loads()

    def delete_load(self):
        lid = self.lv["load_id"].get().strip()
        if lid and messagebox.askyesno("Load", f"Delete load {lid}? (Sessions keep their data.)"):
            write_csv(LOADS, LOAD_HDR, [x for x in self.loads() if x["load_id"] != lid])
            self.refresh_loads()

    def load_velocity(self, lid):
        good = [s for s in self.tl if s["status"] == "ok" and s["fps_v"] is not None and s["load_id"] == lid]
        nstr = len({(s["session_id"], s["string_no"]) for s in good})
        return nstr, mean([s["fps_v"] for s in good[-30:]])

    def refresh_loads(self):
        rows = []
        for r in self.loads():
            n, a = self.load_velocity(r["load_id"])
            rows.append((r["load_id"], r["name"], r["bullet"], r["bc"], r["powder"], r["charge_gr"], r["cbto"],
                         r["mv_fps"], n, fmt(a)))
        self.fill(self.lo_tv, rows)
        if hasattr(self, "ba_load_cb"):
            self.ba_load_cb["values"] = ["(manual)"] + [r["load_id"] for r in self.loads()]

    # ================================================================ Ballistics
    def build_ballistics(self):
        f = self.tabs["Ballistics"]
        f.columnconfigure(1, weight=1)
        f.rowconfigure(0, weight=1)
        left = ttk.Frame(f)
        left.grid(row=0, column=0, rowspan=2, sticky="ns", padx=(0, 8))
        top = ttk.Frame(left)
        top.pack(fill="x")
        ttk.Label(top, text="Load").pack(side="left")
        self.ba_load = tk.StringVar(value="(manual)")
        self.ba_load_cb = ttk.Combobox(top, textvariable=self.ba_load, state="readonly", width=16)
        self.ba_load_cb.pack(side="left", padx=4)
        self.ba_load_cb.bind("<<ComboboxSelected>>", self.ba_from_load)
        ttk.Button(top, text="Use suggested MV", command=self.ba_use_mv).pack(side="left")
        g = ttk.LabelFrame(left, text="Rifle and bullet", padding=6)
        g.pack(fill="x", pady=4)
        self.bv = {}

        def field(parent, row, key, label, default):
            ttk.Label(parent, text=label).grid(row=row, column=0, sticky="e", padx=4, pady=1)
            self.bv[key] = tk.StringVar(value=default)
            ttk.Entry(parent, textvariable=self.bv[key], width=10).grid(row=row, column=1, sticky="w")

        hyb = BULLETS["Berger 6mm 105 Hybrid Target (24433)"]
        for i, (k, label, d) in enumerate((("mv", "Muzzle velocity (fps)", ""), ("bc", "BC", str(hyb["bc"])),
                                           ("model", "Drag model", "G7"), ("weight", "Bullet weight (gr)", "105"),
                                           ("diameter", "Diameter (in)", "0.243"), ("length", "Bullet length (in)", str(hyb["length"])),
                                           ("twist", "Barrel twist (in)", ""), ("sight", "Sight height (in)", ""),
                                           ("zero", "Zero (yd)", "100"))):
            field(g, i, k, label, d)
        a = ttk.LabelFrame(left, text="Conditions", padding=6)
        a.pack(fill="x", pady=4)
        for i, (k, label, d) in enumerate((("temp", "Air temp (°F)", "59"), ("powder", "Powder temp (°F, blank = air)", ""),
                                           ("press", "Station pressure (inHg)", ""), ("alt", "…or altitude (ft)", "300"),
                                           ("hum", "Humidity (%)", "50"), ("wind", "Wind (mph, held for)", "10"),
                                           ("clock", "Wind from (o'clock)", "3"))):
            field(a, i, k, label, d)
        o = ttk.LabelFrame(left, text="Table", padding=6)
        o.pack(fill="x", pady=4)
        for i, (k, label, d) in enumerate((("max", "Out to (yd)", "1800"), ("step", "Every (yd)", "50"))):
            field(o, i, k, label, d)
        ttk.Button(left, text="Calculate", command=self.ba_calc).pack(fill="x", pady=4)
        self.ba_info = tk.Label(left, text="", justify="left", anchor="w", wraplength=300, fg="#1a5fb4")
        self.ba_info.pack(fill="x")

        nb = ttk.Notebook(f)
        nb.grid(row=0, column=1, sticky="nsew")
        t1 = ttk.Frame(nb, padding=4)
        t2 = ttk.Frame(nb, padding=4)
        nb.add(t1, text="  Come-ups  ")
        nb.add(t2, text="  Hit simulator  ")
        t1.columnconfigure(0, weight=1)
        t1.rowconfigure(1, weight=1)
        holder = ttk.Frame(t1)
        holder.grid(row=0, column=0, sticky="nsew")
        fig, canvas, tb = self.figure(holder, "ballistics", height=2.6)
        tb.pack(side="bottom", fill="x")
        canvas.get_tk_widget().pack(fill="both", expand=True)
        tf, self.ba_tv = self.table(t1, [("y", "Yards", 60), ("d", "Drop in", 75), ("um", "Up MIL", 70), ("uo", "Up MOA", 70),
                                         ("w", "Wind in", 75), ("wm", "Wind MIL", 75), ("wo", "Wind MOA", 75),
                                         ("v", "fps", 65), ("m", "Mach", 55), ("e", "ft-lb", 65), ("t", "TOF s", 60)], height=14)
        tf.grid(row=1, column=0, sticky="nsew")
        self.ba_tv.tag_configure("trans", background="#fff4e0")
        self.ba_tv.tag_configure("sub", background="#fde2e2")

        t2.columnconfigure(1, weight=1)
        t2.rowconfigure(0, weight=1)
        sf = ttk.LabelFrame(t2, text="What will my rounds do?", padding=6)
        sf.grid(row=0, column=0, sticky="ns")
        self.sv = {}
        for i, (k, label, d) in enumerate((("range", "Target distance (yd)", "1000"), ("w", "Target width (in)", "12"),
                                           ("h", "Target height (in)", "12"), ("mv_sd", "MV SD (fps)", ""),
                                           ("disp", "Rifle + ammo dispersion, 1 SD (MOA)", "0.25"),
                                           ("wind_sd", "Wind call error, 1 SD (mph)", "1.5"),
                                           ("range_sd", "Range error, 1 SD (yd)", "0"))):
            ttk.Label(sf, text=label).grid(row=i, column=0, sticky="e", padx=4, pady=1)
            self.sv[k] = tk.StringVar(value=d)
            ttk.Entry(sf, textvariable=self.sv[k], width=8).grid(row=i, column=1, sticky="w")
        ttk.Button(sf, text="Simulate 4000 shots", command=self.ba_sim).grid(row=8, column=1, sticky="w", pady=6)
        ttk.Label(sf, foreground="#555", wraplength=290, justify="left", text=(
            "MV SD blank = your average string SD from this barrel. Dispersion is the rifle's precision with "
            "perfect conditions; as a rough guide it is about a third of your typical 5-shot group size "
            "(approximate - better from many groups). Wind and range errors are how far off your calls "
            "usually are. Assumes the hold was right for the average shot.")).grid(row=9, column=0, columnspan=2, sticky="w")
        self.sim_lbl = tk.Label(sf, text="", justify="left", anchor="w", wraplength=290, font=("DejaVu Sans Mono", 10))
        self.sim_lbl.grid(row=10, column=0, columnspan=2, sticky="w", pady=6)
        holder2 = ttk.Frame(t2)
        holder2.grid(row=0, column=1, sticky="nsew", padx=(8, 0))
        fig2, canvas2, tb2 = self.figure(holder2, "hitsim", height=5)
        tb2.pack(side="bottom", fill="x")
        canvas2.get_tk_widget().pack(fill="both", expand=True)

    def ba_from_load(self, e=None):
        lid = self.ba_load.get()
        r = next((x for x in self.loads() if x["load_id"] == lid), None)
        if not r:
            return
        for k in ("bc", "model", "weight", "diameter", "length"):
            if r.get(k):
                self.bv[k].set(r[k])
        if r.get("mv_fps"):
            self.bv["mv"].set(r["mv_fps"])
        else:
            n, a = self.load_velocity(lid)
            if a:
                self.bv["mv"].set(f"{a:.0f}")
            else:
                self.ba_use_mv()

    def ba_use_mv(self):
        mv = self.mv_suggestion() if hasattr(self, "tl") else None
        if mv:
            self.bv["mv"].set(f"{mv[0]:.0f}")

    def ba_inputs(self):
        g = {k: v.get().strip() for k, v in self.bv.items()}
        need = {"mv": "Muzzle velocity", "bc": "BC", "sight": "Sight height", "zero": "Zero", "temp": "Air temp",
                "max": "Out to", "step": "Every"}
        p = {}
        for k in ("mv", "bc", "weight", "diameter", "length", "twist", "sight", "zero", "temp", "powder", "press",
                  "alt", "hum", "wind", "clock", "max", "step"):
            p[k] = fnum(g[k]) if g[k] else None
        missing = [label for k, label in need.items() if p[k] is None]
        if missing:
            raise ValueError("Fill in: " + ", ".join(missing))
        if g["model"] not in DRAG_TABLES:
            raise ValueError("Drag model must be G7 or G1")
        p["model"] = g["model"]
        p["hum"] = p["hum"] or 0
        p["wind"] = p["wind"] or 0
        p["clock"] = 3 if p["clock"] is None else p["clock"]
        p["alt"] = p["alt"] or 0
        p["max"] = min(max(p["max"], 100), 3000)
        p["step"] = max(p["step"], 10)
        notes = []
        lid = self.ba_load.get()
        r = next((x for x in self.loads() if x["load_id"] == lid), None)
        if r and fnum(r.get("temp_sens")) and fnum(r.get("mv_temp_f")):
        # temperature: shift MV by the load's sensitivity, from the temp the MV was measured at
            pt = p["powder"] if p["powder"] is not None else p["temp"]
            dv = fnum(r["temp_sens"]) * (pt - fnum(r["mv_temp_f"]))
            p["mv"] += dv
            notes.append(f"MV adjusted {dv:+.0f} fps for powder at {pt:.0f}°F (load's {r['temp_sens']} fps/°F)")
        if p["twist"] is None:
            p["twist"] = parse_twist(self.store.barrel(self.view).get("twist")) if self.view else None
        return p, notes

    def ba_calc(self):
        try:
            p, notes = self.ba_inputs()
            rows, tr, sg, (rho, c, ang) = solve(p)
        except Exception as ex:
            self.ba_info.config(text=str(ex), fg="#c62828")
            return
        trans = next((r["yd"] for r in rows if r["mach"] < 1.2), None)
        sub = next((r["yd"] for r in rows if r["mach"] < 1.0), None)
        info = [f"MV {p['mv']:.0f} fps · air {rho:.3f} kg/m³ · {p['press']:.2f} inHg"]
        if sg:
            info.append(f"Stability (Miller) SG {sg:.2f}" + ("  ⚠ under 1.4, marginal" if sg < 1.4 else "") +
                        " · spin drift included (right twist)")
        else:
            info.append("No spin drift: needs twist and bullet length")
        info.append(f"Transonic (Mach 1.2) at ~{trans} yd" if trans else "Stays above Mach 1.2 to the end of the table")
        if sub:
            info.append(f"Subsonic at ~{sub} yd: accuracy usually falls apart past here")
        self.ba_info.config(text="\n".join(info + notes), fg="#1a5fb4")
        tags = ["sub" if r["mach"] < 1.0 else "trans" if r["mach"] < 1.2 else "" for r in rows]

        def side(x, nd=1):
            return f"{abs(x):.{nd}f} {'R' if x > 0 else 'L'}" if abs(x) >= 0.05 else "0"
        def nz(x, nd=1):                       # no "-0.0"
            return f"{0.0 if abs(x) < 0.5 * 10 ** -nd else x:.{nd}f}"
        self.fill(self.ba_tv, [(r["yd"], nz(r['drop']), nz(r['up_mil']), nz(r['up_moa']), side(r["wind"]),
                                side(r["w_mil"], 2), side(r["w_moa"], 1), f"{r['fps']:.0f}", f"{r['mach']:.2f}",
                                f"{r['ftlb']:.0f}", f"{r['tof']:.3f}") for r in rows], tags)
        fig, canvas = self.figs["ballistics"]
        fig.clear()
        ax = fig.add_subplot(111)
        ax.plot([r["yd"] for r in rows], [r["up_mil"] for r in rows], "-", color="#1a5fb4", label="Elevation (MIL)")
        ax.plot([r["yd"] for r in rows], [r["w_mil"] for r in rows], "-", color="#e66100",
                label=f"Wind {p['wind']:.0f} mph (MIL, + = right)")
        if trans:
            ax.axvline(trans, color="#c88a00", ls="--", lw=1)
        if sub:
            ax.axvline(sub, color="#c62828", ls="--", lw=1)
        ax.set_xlabel("Yards")
        ax.set_ylabel("MIL")
        ax.grid(alpha=0.3)
        ax.legend(fontsize=8)
        canvas.draw_idle()

    def ba_sim(self):
        try:
            p, notes = self.ba_inputs()
            s = {k: fnum(v.get()) for k, v in self.sv.items()}
            if s["mv_sd"] is None:
                sds = [x["sd"] for x in self.strs if x["n"] >= 5] if hasattr(self, "strs") else []
                s["mv_sd"] = mean(sds) if sds else 10.0
                self.sv["mv_sd"].set(f"{s['mv_sd']:.1f}")
            for k in ("range", "w", "h", "disp", "wind_sd", "range_sd"):
                if s[k] is None:
                    raise ValueError(f"'{k}' must be a number")
            p["max"] = s["range"] + 50
            rate, pts, sens = hit_sim(p, s["range"], s["mv_sd"], s["disp"], s["wind_sd"], s["range_sd"], s["w"], s["h"])
        except Exception as ex:
            self.sim_lbl.config(text=str(ex), fg="#c62828")
            return
        vert = sd([q[1] for q in pts])
        horiz = sd([q[0] for q in pts])
        mv_part = abs(sens["in_per_fps"]) * s["mv_sd"]
        wind_part = abs(sens["in_per_mph"]) * s["wind_sd"]
        disp_part = s["disp"] * sens["moa_in"]
        rng_part = abs(sens["in_per_yd"]) * s["range_sd"]
        self.sim_lbl.config(fg="#1a5fb4", text=(
            f"Hit rate: {rate * 100:.0f}%\n"
            f"Wind speed itself is held for;\nmisses come from the errors\nbelow, mostly the wind call.\n\n"
            f"Spread, 1 SD at {s['range']:.0f} yd:\n"
            f"  vertical   {vert:5.1f} in\n  horizontal {horiz:5.1f} in\n\n"
            f"Where it comes from (1 SD):\n"
            f"  MV SD {s['mv_sd']:.1f} fps  {mv_part:5.1f} in vert\n"
            f"  wind call         {wind_part:5.1f} in horiz\n"
            f"  rifle dispersion  {disp_part:5.1f} in each\n"
            f"  range error       {rng_part:5.1f} in vert"))
        fig, canvas = self.figs["hitsim"]
        fig.clear()
        ax = fig.add_subplot(111)
        from matplotlib.patches import Rectangle
        hit = [q for q in pts if abs(q[0]) <= s["w"] / 2 and abs(q[1]) <= s["h"] / 2]
        miss = [q for q in pts if not (abs(q[0]) <= s["w"] / 2 and abs(q[1]) <= s["h"] / 2)]
        ax.scatter([q[0] for q in miss], [q[1] for q in miss], s=3, color="#c62828", alpha=0.35)
        ax.scatter([q[0] for q in hit], [q[1] for q in hit], s=3, color="#1a5fb4", alpha=0.35)
        ax.add_patch(Rectangle((-s["w"] / 2, -s["h"] / 2), s["w"], s["h"], fill=False, lw=2, color="#222"))
        ax.set_aspect("equal")
        ax.set_xlabel("inches (+ = right)")
        ax.set_ylabel("inches")
        ax.set_title(f"{s['w']:.0f}×{s['h']:.0f} in at {s['range']:.0f} yd: {rate * 100:.0f}% hits")
        ax.grid(alpha=0.3)
        canvas.draw_idle()

    # ================================================================ Brass
    def build_brass(self):
        f = self.tabs["Brass"]
        f.columnconfigure(0, weight=1)
        f.rowconfigure(1, weight=1)
        bar = ttk.Frame(f)
        bar.grid(row=0, column=0, columnspan=2, sticky="ew")
        ttk.Label(bar, text="Lot").pack(side="left")
        self.br_lot = tk.StringVar()
        self.br_lot_cb = ttk.Combobox(bar, textvariable=self.br_lot, state="readonly", width=16)
        self.br_lot_cb.pack(side="left", padx=6)
        self.br_lot_cb.bind("<<ComboboxSelected>>", lambda e: self.refresh_brass())
        holder = ttk.Frame(f)
        holder.grid(row=1, column=0, sticky="nsew")
        fig, canvas, tb = self.figure(holder, "brass", height=5)
        tb.pack(side="bottom", fill="x")
        canvas.get_tk_widget().pack(fill="both", expand=True)
        right = ttk.Frame(f)
        right.grid(row=1, column=1, rowspan=2, sticky="ns", padx=(8, 0))
        ttk.Label(right, text="Process marks (from LoadBench)", font=("DejaVu Sans", 11, "bold")).pack(anchor="w")
        self.br_marks = tk.Label(right, text="", font=("DejaVu Sans Mono", 10), justify="left", anchor="nw")
        self.br_marks.pack(anchor="w")
        rf = ttk.LabelFrame(right, text="Retire a case", padding=6)
        rf.pack(fill="x", pady=8)
        self.rv = {}
        for i, (k, label) in enumerate((("case_id", "Case ID"), ("reason", "Reason"))):
            ttk.Label(rf, text=label).grid(row=i, column=0, sticky="e", padx=4)
            self.rv[k] = tk.StringVar()
            ttk.Entry(rf, textvariable=self.rv[k], width=18).grid(row=i, column=1, sticky="w", pady=2)
        ttk.Button(rf, text="Retire", command=self.retire_case).grid(row=2, column=1, sticky="w", pady=4)
        tf, self.br_ret = self.table(right, [("d", "Date", 90), ("l", "Lot", 80), ("c", "Case", 70), ("r", "Reason", 150)], height=6)
        tf.pack(fill="both", expand=True)
        tf2, self.br_tv = self.table(f, [("f", "Firing", 60), ("n", "Cases", 60), ("cl", "Case length", 90),
                                          ("hs", "Headspace sized", 110), ("sn", "Sized neck", 90),
                                          ("ln", "Loaded neck", 90), ("t", "Tension", 80), ("cb", "CBTO", 80),
                                          ("pd", "Primer depth", 90)], height=5)
        tf2.grid(row=2, column=0, sticky="nsew", pady=(6, 0))
        tf3, self.br_vel = self.table(f, [("f", "Firing", 110), ("r", "Rounds", 70), ("s", "Strings", 70),
                                           ("d", "Dates", 170), ("a", "Avg fps", 80), ("sd", "Avg string SD", 110),
                                           ("lo", "Slowest string", 110), ("hi", "Fastest string", 110)], height=3)
        tf3.grid(row=3, column=0, sticky="nsew", pady=(6, 0))

    def velocity_by_firing(self, lot):
        """firing -> rounds, string averages/SDs, weighted avg, dates; from sessions and 'rounds without shot data'."""
        out = {}
        counted = {}
        for s in self.tl:
            if s["s_lot"] != lot or fnum(s["s_firing"]) is None:
                continue
            fi = int(fnum(s["s_firing"]))
            if s["status"] in COUNTED:
                counted[fi] = counted.get(fi, 0) + 1
        for x in self.strs:
            sh = next((s for s in self.tl if s["session_id"] == x["session_id"] and s["string_no"] == x["string_no"]), None)
            if not sh or sh["s_lot"] != lot or fnum(sh["s_firing"]) is None:
                continue
            d = out.setdefault(int(fnum(sh["s_firing"])), {"str_avgs": [], "str_sds": [], "w": [], "dates": set(), "rounds": 0})
            d["str_avgs"].append(x["avg"])
            d["str_sds"].append(x["sd"])
            d["w"].append(x["n"])
            d["dates"].add(x["date"])
        for p in self.adj_points:
            if p["lot"] != lot or fnum(p["firing"]) is None:
                continue
            fi = int(fnum(p["firing"]))
            d = out.setdefault(fi, {"str_avgs": [], "str_sds": [], "w": [], "dates": set(), "rounds": 0})
            d["str_avgs"].append(p["avg"])
            if p["sd"] is not None:
                d["str_sds"].append(p["sd"])
            d["w"].append(p["n"])
            d["dates"].add(p["date"])
            counted[fi] = counted.get(fi, 0) + p["n"]
        for a in self.store.rows(self.view, "adjustments.csv"):      # rounds with no avg still count
            if a.get("lot") == lot and fnum(a.get("firing")) is not None and fnum(a.get("avg_fps")) is None:
                fi = int(fnum(a["firing"]))
                out.setdefault(fi, {"str_avgs": [], "str_sds": [], "w": [], "dates": set(), "rounds": 0})
                counted[fi] = counted.get(fi, 0) + int(fnum(a["rounds"]) or 0)
        for fi, d in out.items():
            d["rounds"] = counted.get(fi, 0)
            d["avg"] = (sum(a * w for a, w in zip(d["str_avgs"], d["w"])) / sum(d["w"])) if d["w"] else None
        return {k: v for k, v in out.items() if v["str_avgs"] or v["rounds"]}

    def retire_case(self):
        lot = self.br_lot.get()
        if not lot or not self.rv["case_id"].get().strip():
            messagebox.showerror("Retire", "Pick the lot and type the case ID (or a note such as 'no ID').")
            return
        append_csv(RETIRED, RETIRED_HDR, {"date": date.today().isoformat(), "lot": lot,
                                          "case_id": self.rv["case_id"].get().strip(),
                                          "reason": self.rv["reason"].get().strip()})
        self.rv["case_id"].set("")
        self.rv["reason"].set("")
        self.refresh_brass()

    def refresh_brass(self):
        meas = read_csv(LB_MEASURES)
        lots = sorted(({r["lot"] for r in meas} | {str(load_json(LB_LOT, {}).get("lot", ""))}
                       | {s["s_lot"] for s in self.tl} | {p["lot"] for p in self.adj_points}) - {""})
        self.br_lot_cb["values"] = lots
        if self.br_lot.get() not in lots and lots:
            self.br_lot.set(lots[-1])
        lot = self.br_lot.get()
        per = {}
        for r in meas:
            if r["lot"] != lot:
                continue
            per.setdefault(r["firing"], {}).setdefault(r["case_id"], {})[r["measurement"]] = fnum(r["value_in"])
        names = ["Case length", "Headspace sized", "Sized neck OD", "Loaded neck OD", "Neck tension", "CBTO", "Primer depth"]
        rows, series = [], {n: [] for n in names}
        for firing in sorted(per, key=lambda x: int(fnum(x) or 0)):
            cases = per[firing]
            for c in cases.values():
                if c.get("Loaded neck OD") is not None and c.get("Sized neck OD") is not None:
                    c["Neck tension"] = c["Loaded neck OD"] - c["Sized neck OD"]
            avgs = {}
            for n in names:
                v = [c[n] for c in cases.values() if c.get(n) is not None]
                avgs[n] = mean(v)
                if v:
                    series[n].append((int(fnum(firing) or 0), mean(v), sd(v)))
            rows.append((firing, len(cases)) + tuple(fmt(avgs[n], 4, "") for n in names))
        self.fill(self.br_tv, rows)
        fig, canvas = self.figs["brass"]
        fig.clear()
        axs = fig.subplots(1, 4)
        vel = self.velocity_by_firing(lot)
        ax = axs[3]
        for fi, d in sorted(vel.items()):
            ax.scatter([fi] * len(d["str_avgs"]), d["str_avgs"], s=14, color="#1a5fb4", alpha=0.6)
        if vel:
            ax.plot(sorted(vel), [vel[k]["avg"] for k in sorted(vel)], "D-", color="#e66100", label="lot average")
            ax.legend(fontsize=7)
        ax.set_title("Velocity (each dot = a string)", fontsize=10)
        ax.set_xlabel("Firing #  (1 = virgin brass)")
        ax.grid(alpha=0.3)
        ax.xaxis.set_major_locator(MaxNLocator(integer=True))
        self.fill(self.br_vel, [(f"{fi} (virgin)" if fi == 1 else fi, d["rounds"], len(d["str_avgs"]),
                                 f"{min(d['dates'])} – {max(d['dates'])}" if d["dates"] else "",
                                 fmt(d["avg"]), fmt(mean(d["str_sds"])) if d["str_sds"] else "–",
                                 fmt(min(d["str_avgs"])), fmt(max(d["str_avgs"])))
                                for fi, d in sorted(vel.items())])
        for ax, n in zip(axs, ("Case length", "Headspace sized", "Neck tension")):
            pts = series[n]
            if pts:
                ax.errorbar([p[0] for p in pts], [p[1] for p in pts], yerr=[p[2] for p in pts], fmt="o-", capsize=4)
            ax.set_title(n, fontsize=10)
            ax.set_xlabel("Firing #")
            ax.grid(alpha=0.3)
            ax.ticklabel_format(useOffset=False, axis="y")
            ax.xaxis.set_major_locator(MaxNLocator(integer=True))
        allf = sorted({p[0] for v in series.values() for p in v} | set(vel))
        if allf:
            for ax in axs:
                ax.set_xticks(allf)
                ax.set_xlim(allf[0] - 0.5, allf[-1] + 0.5)
        if not any(series.values()):
            axs[0].set_xlabel("Firing #")
            axs[1].text(0.5, 0.5, f"No LoadBench measurements for lot {lot or '?'} yet", ha="center",
                        va="center", transform=axs[1].transAxes, color="#888")
        canvas.draw_idle()
        lotj = load_json(LB_LOT, {})
        marks = []
        names_ = {"0": "fired ref", "1": "clean", "2": "anneal", "3": "size", "4": "mandrel", "5": "trim",
                  "6": "lube off", "7": "prime", "8": "charge", "9": "seat"}
        if str(lotj.get("lot")) == lot:
            for firing, m in sorted(lotj.get("process", {}).items(), key=lambda kv: int(fnum(kv[0]) or 0)):
                done = ", ".join(names_.get(k, k) for k in sorted(m, key=lambda x: int(x)))
                marks.append(f"Firing {firing}: {done or '–'}")
                for k in ("2", "5"):
                    if k in m:
                        marks.append(f"   {names_[k]}: {m[k].replace('T', ' ')}")
        self.br_marks.config(text="\n".join(marks) or "No process marks for this lot.")
        self.fill(self.br_ret, [(r["date"], r["lot"], r["case_id"], r["reason"]) for r in read_csv(RETIRED)
                                if r["lot"] == lot])

    # ================================================================ Scale
    def build_scale(self):
        f = self.tabs["Scale"]
        f.columnconfigure(0, weight=1)
        f.rowconfigure(0, weight=1)
        holder = ttk.Frame(f)
        holder.grid(row=0, column=0, sticky="nsew")
        fig, canvas, tb = self.figure(holder, "scale", height=5)
        tb.pack(side="bottom", fill="x")
        canvas.get_tk_widget().pack(fill="both", expand=True)
        right = ttk.LabelFrame(f, text="Add a check-weight reading", padding=8)
        right.grid(row=0, column=1, sticky="n", padx=(8, 0))
        self.cw = {"date": tk.StringVar(value=date.today().isoformat()), "weight_g": tk.StringVar(value="2"),
                   "reading_gr": tk.StringVar(), "note": tk.StringVar()}
        for i, (k, label) in enumerate((("date", "Date"), ("weight_g", "Weight (g)"), ("reading_gr", "Reading (gr)"),
                                        ("note", "Note"))):
            ttk.Label(right, text=label).grid(row=i, column=0, sticky="e", padx=4, pady=2)
            if k == "weight_g":
                ttk.Combobox(right, textvariable=self.cw[k], values=[str(g) for g in CHECK_WEIGHTS_G], width=6).grid(row=i, column=1, sticky="w")
            else:
                ttk.Entry(right, textvariable=self.cw[k], width=14).grid(row=i, column=1, sticky="w")
        ttk.Button(right, text="Add", command=self.add_check).grid(row=4, column=1, sticky="w", pady=6)
        ttk.Label(right, foreground="#555", wraplength=260, justify="left", text=(
            "Also read automatically: LoadBench charges logged without a case ID that are within 0.3 gr "
            "of a check weight, and ~/trx_calibration.csv from the TRX app.")).grid(row=5, column=0, columnspan=2, sticky="w")
        tf, self.sc_tv = self.table(f, [("w", "Weight", 70), ("t", "True gr", 80), ("n", "n", 50), ("m", "Avg reading", 90),
                                        ("e", "Avg error", 80), ("s", "SD", 70), ("lo", "Min", 70), ("hi", "Max", 70)], height=4)
        tf.grid(row=1, column=0, columnspan=2, sticky="nsew", pady=(6, 0))

    def add_check(self):
        g, r = fnum(self.cw["weight_g"].get()), fnum(self.cw["reading_gr"].get())
        if g is None or r is None:
            messagebox.showerror("Check weight", "Weight (g) and reading (gr) must be numbers.")
            return
        append_csv(CHECKWEIGHTS, CHECK_HDR, {k: v.get().strip() for k, v in self.cw.items()})
        self.cw["reading_gr"].set("")
        self.refresh_scale()

    def check_readings(self):
        out = []          # (date, grams, reading, source)
        for r in read_csv(CHECKWEIGHTS):
            g, v = fnum(r["weight_g"]), fnum(r["reading_gr"])
            if g is not None and v is not None:
                out.append((r["date"][:10], g, v, "manual"))
        for r in read_csv(LB_CHARGES):
            if r.get("case_id"):
                continue
            v = fnum(r.get("plateau_avg_gr")) or fnum(r.get("weight_gr"))
            for g in CHECK_WEIGHTS_G:
                if v is not None and abs(v - g * GR_PER_G) <= 0.3:
                    out.append((r["timestamp"][:10], g, v, "LoadBench"))
        for r in read_csv(TRX_CAL):
            g = fnum(r.get("weight_g"))
            for v in (fnum(x) for x in (r.get("readings") or "").split()):
                if g is not None and v is not None:
                    out.append((r["timestamp"][:10], g, v, "TRX cal"))
        return sorted(out)

    def refresh_scale(self):
        data = self.check_readings()
        fig, canvas = self.figs["scale"]
        fig.clear()
        ax = fig.add_subplot(111)
        rows = []
        colors = {2: "#1a5fb4", 10: "#26a269", 50: "#e66100"}
        for g in CHECK_WEIGHTS_G:
            pts = [d for d in data if d[1] == g]
            if not pts:
                continue
            true = g * GR_PER_G
            errs = [p[2] - true for p in pts]
            xs = [datetime.strptime(p[0], "%Y-%m-%d") for p in pts]
            ax.plot(xs, errs, "o", color=colors.get(g, "#555"), label=f"{g} g ({true:.2f} gr)", alpha=0.75)
            vals = [p[2] for p in pts]
            rows.append((f"{g} g", f"{true:.3f}", len(vals), f"{mean(vals):.3f}", f"{mean(errs):+.3f}",
                         f"{sd(vals):.3f}", f"{min(vals):.2f}", f"{max(vals):.2f}"))
        ax.axhline(0, color="#999", lw=1)
        for y in (-0.02, 0.02):
            ax.axhline(y, color="#ccc", lw=1, ls="--")
        ax.set_ylabel("Reading − true (gr)  ·  dashed = ±1 kernel")
        ax.set_title("Check-weight error over time")
        ax.grid(alpha=0.3)
        if rows:
            ax.legend(fontsize=8)
        else:
            ax.text(0.5, 0.5, "No check-weight readings yet", ha="center", va="center", transform=ax.transAxes, color="#888")
        fig.autofmt_xdate()
        canvas.draw_idle()
        self.fill(self.sc_tv, rows)

    # ================================================================ Import
    def build_import(self):
        f = self.tabs["Import"]
        f.columnconfigure(0, weight=1)
        f.rowconfigure(1, weight=1)
        bar = ttk.Frame(f)
        bar.grid(row=0, column=0, columnspan=2, sticky="ew")
        ttk.Button(bar, text="Open Xero CSV…", command=self.open_xero).pack(side="left")
        ttk.Button(bar, text="Import history file…", command=self.import_history).pack(side="left", padx=6)
        self.imp_info = ttk.Label(bar, text="  Export a session from Garmin ShotView as CSV, then open it here.")
        self.imp_info.pack(side="left")
        tf, self.imp_tv = self.table(f, [("seq", "#", 50), ("x", "Xero #", 60), ("t", "Time", 80), ("v", "fps", 80),
                                         ("st", "Status", 80), ("s", "String", 60), ("c", "Case", 80),
                                         ("tv", "Test value", 90)], height=18)
        self.imp_tv.configure(selectmode="extended")
        self.imp_tv.tag_configure("fouler", foreground="#b35900")
        self.imp_tv.tag_configure("excluded", foreground="#999")
        self.imp_tv.tag_configure("missed", foreground="#c62828")
        tf.grid(row=1, column=0, sticky="nsew")
        side = ttk.Frame(f)
        side.grid(row=1, column=1, sticky="ns", padx=(8, 0))
        sf = ttk.LabelFrame(side, text="Selected shots", padding=6)
        sf.pack(fill="x")
        for text, st in (("OK", "ok"), ("Fouler", "fouler"), ("Exclude", "excluded")):
            ttk.Button(sf, text=text, command=lambda st=st: self.set_status(st)).pack(fill="x", pady=1)
        ttk.Button(sf, text="Insert missed shot after", command=self.insert_missed).pack(fill="x", pady=(6, 1))
        ttk.Button(sf, text="Remove missed shot", command=self.remove_missed).pack(fill="x", pady=1)
        ttk.Button(sf, text="Set test value…", command=self.set_test_value).pack(fill="x", pady=(6, 1))
        af = ttk.LabelFrame(side, text="Session", padding=6)
        af.pack(fill="x", pady=8)
        self.iv = {}
        for i, (k, label, default) in enumerate((
                ("date", "Date", ""), ("location", "Location", ""), ("load_id", "Load ID", ""),
                ("lot", "Brass lot", ""), ("firing", "Firing # (1 = virgin)", ""), ("start_case", "First case ID", ""),
                ("box_size", "Box size", "100"), ("temps", "Temps (7:61 8:64 …)", ""), ("notes", "Notes", ""))):
            ttk.Label(af, text=label).grid(row=i, column=0, sticky="e", padx=4, pady=1)
            self.iv[k] = tk.StringVar(value=default)
            ttk.Entry(af, textvariable=self.iv[k], width=20).grid(row=i, column=1, sticky="w")
        lotj = load_json(LB_LOT, {})
        if lotj:
            self.iv["lot"].set(lotj.get("lot", ""))
            self.iv["firing"].set(lotj.get("firing", ""))
            self.iv["load_id"].set(lotj.get("load_id", ""))
            self.iv["box_size"].set(lotj.get("box_size", 100))
        self.fouler_lot = tk.BooleanVar(value=True)
        ttk.Checkbutton(af, text="Foulers are rounds from this lot (they use case IDs)", variable=self.fouler_lot,
                        command=lambda: self.imp_shots and self.redraw_import()).grid(
            row=9, column=0, columnspan=2, sticky="w", pady=(4, 0))
        ttk.Label(af, foreground="#555", wraplength=260, justify="left", text=(
            "Case IDs go to every round fired from the lot, in order, from First case ID (blank = no case "
            "IDs). Foulers and excluded shots keep their case but their speeds stay out of the stats.")).grid(
            row=10, column=0, columnspan=2, sticky="w", pady=4)
        ttk.Button(side, text="Save session to this barrel", command=self.save_import).pack(fill="x")
        self.imp_shots = []

    def open_xero(self):
        path = filedialog.askopenfilename(filetypes=[("Xero CSV", "*.csv"), ("All", "*")])
        if not path:
            return
        with open(path, encoding="utf-8-sig") as fh:
            if fh.readline().startswith("type,"):      # a BarrelBook history file, not a Xero export
                return self.import_history(path)
        day, start, shots = parse_xero(path)
        if not shots:
            messagebox.showerror("Import", "No shots found in that file. Is it a Garmin Xero CSV export?")
            return
        for i, s in enumerate(shots):
            s.update(status="ok", seq=i + 1, test_value="")
        split_strings(shots, int(self.cfg.get("string_gap_min", 4)))
        self.imp_shots, self.imp_file, self.imp_start = shots, os.path.basename(path), start
        self.iv["date"].set(day or date.today().isoformat())
        dup = [s for s in self.store.sessions(self.view) if s["file"] == self.imp_file] if self.view else []
        note = "  ⚠ a session from this file is already in this barrel" if dup else ""
        self.imp_info.config(text=f"  {self.imp_file}: {len(shots)} shots, {day} {start}, "
                                  f"{shots[-1]['string_no']} strings{note}")
        self.redraw_import()

    def import_history(self, path=None):
        """BarrelBook history CSV: one row per shot (type=shot) or per batch of untracked rounds (type=rounds).
        Columns: type,session,date,start_time,seq,xero_no,time,fps,status,string_no,rounds,avg_fps,sd_fps,
                 lot,firing,load_id,case_id,note[,temp_f]  (temp_f optional, air temperature for that shot)"""
        if not self.writable():
            return
        path = path or filedialog.askopenfilename(filetypes=[("BarrelBook history", "*.csv"), ("All", "*")])
        if not path:
            return
        rows = read_csv(path)
        if not rows or "type" not in rows[0]:
            messagebox.showerror("Import", "That isn't a BarrelBook history file (no 'type' column).")
            return
        have = {(s["date"], s["start_time"]) for s in self.store.sessions(self.view)} | \
               {s["file"] for s in self.store.sessions(self.view)}
        have_adj = {(a["date"], a["rounds"], a.get("note", "")) for a in self.store.rows(self.view, "adjustments.csv")}
        groups, adds, skipped = {}, 0, []
        for r in rows:                         # clear_rounds: replace earlier untracked-round entries for a date
            if r["type"] == "clear_rounds":
                adj = self.store.rows(self.view, "adjustments.csv")
                keep = [a for a in adj if a["date"] != r["date"]]
                adds -= sum(int(fnum(a["rounds"]) or 0) for a in adj if a["date"] == r["date"])
                write_csv(self.store.f(self.view, "adjustments.csv"), ADJ_HDR, keep)
                have_adj = {(a["date"], a["rounds"], a.get("note", "")) for a in keep}
        for r in rows:
            if r["type"] == "clear_rounds":
                continue
            if r["type"] == "rounds":
                key = (r["date"], r["rounds"], r.get("note", ""))
                if key in have_adj:
                    skipped.append(f"{r['date']} {r['rounds']} rounds (already there)")
                    continue
                append_csv(self.store.f(self.view, "adjustments.csv"), ADJ_HDR,
                           {k: r.get(k, "") for k in ADJ_HDR})
                adds += int(fnum(r["rounds"]) or 0)
            elif r["type"] == "shot":
                groups.setdefault(r["session"], []).append(r)
        for name, shots in groups.items():
            d, st = shots[0]["date"], shots[0]["start_time"]
            if (d, st) in have or name in have:
                skipped.append(f"{name} (already imported)")
                continue
            sid = f"{d}-{st.replace(':', '')}-{uuid.uuid4().hex[:4]}"
            out = []
            for i, r in enumerate(sorted(shots, key=lambda r: int(fnum(r["seq"]) or 0))):
                out.append({"shot_uid": f"{sid}-{i + 1}", "session_id": sid, "seq": i + 1,
                            "xero_no": r.get("xero_no", ""), "time": r.get("time", ""), "fps": r.get("fps", ""),
                            "status": r.get("status") or "ok", "string_no": r.get("string_no") or 1,
                            "case_id": r.get("case_id", ""), "lot": r.get("lot", ""), "firing": r.get("firing", ""),
                            "load_id": r.get("load_id", ""), "test_value": "", "temp_f": r.get("temp_f", "")})
            self.store.add_session(self.view, {
                "session_id": sid, "date": d, "start_time": st, "file": name, "location": "",
                "load_id": shots[0].get("load_id", ""), "lot": shots[0].get("lot", ""),
                "firing": shots[0].get("firing", ""), "temps": "", "notes": shots[0].get("note", ""),
                "imported": datetime.now().isoformat(timespec="seconds")}, out)
            adds += sum(1 for r in out if r["status"] in COUNTED)
        self.refresh_all()
        messagebox.showinfo("Import", f"Net change {adds:+d} rounds. Barrel is now at {self.rounds}." +
                            ("\n\nSkipped:\n" + "\n".join(skipped) if skipped else ""))

    def assign_cases(self):
        box = int(fnum(self.iv["box_size"].get()) or 100)
        idx = case_index(self.iv["start_case"].get(), box)
        for i, s in enumerate(self.imp_shots):
            s["seq"] = i + 1
            uses_case = s["status"] in ("ok", "missed", "excluded") or \
                (s["status"] == "fouler" and self.fouler_lot.get())
            if idx is not None and uses_case:
                s["case_id"] = case_id(idx, box)
                idx += 1
            else:
                s["case_id"] = ""

    def redraw_import(self):
        for i, s in enumerate(self.imp_shots):
            s["seq"] = i + 1
        self.assign_cases()
        rows, tags = [], []
        for s in self.imp_shots:
            rows.append((s["seq"], s.get("xero_no") or "–", s.get("time") or "", fmt(s.get("fps")), s["status"],
                         s.get("string_no", ""), s.get("case_id", ""), s.get("test_value", "")))
            tags.append(s["status"] if s["status"] != "ok" else "")
        self.fill(self.imp_tv, rows, tags)

    def sel_idx(self):
        return sorted(self.imp_tv.index(i) for i in self.imp_tv.selection())

    def set_status(self, st):
        for i in self.sel_idx():
            if self.imp_shots[i]["status"] != "missed":
                self.imp_shots[i]["status"] = st
        self.redraw_import()

    def insert_missed(self):
        sel = self.sel_idx()
        if not sel:
            messagebox.showinfo("Import", "Select the shot that came just before the missed one.")
            return
        i = sel[-1]
        prev = self.imp_shots[i]
        self.imp_shots.insert(i + 1, {"xero_no": "", "fps": None, "time": prev.get("time", ""), "status": "missed",
                                      "string_no": prev.get("string_no", 1), "test_value": prev.get("test_value", "")})
        self.redraw_import()

    def remove_missed(self):
        for i in reversed(self.sel_idx()):
            if self.imp_shots[i]["status"] == "missed":
                del self.imp_shots[i]
        self.redraw_import()

    def set_test_value(self):
        sel = self.sel_idx()
        if not sel:
            messagebox.showinfo("Import", "Select the shots (e.g. a whole string) first.")
            return
        v = simpledialog.askstring("Test value", "Charge (gr) or CBTO (in) for the selected shots:", parent=self.root)
        if v is None:
            return
        for i in sel:
            self.imp_shots[i]["test_value"] = v.strip()
        self.redraw_import()

    def save_import(self):
        if not self.imp_shots:
            messagebox.showinfo("Import", "Open a Xero CSV first.")
            return
        if not self.writable():
            return
        day = self.iv["date"].get().strip()
        if not parse_dt(day):
            messagebox.showerror("Import", "Date must be YYYY-MM-DD.")
            return
        self.assign_cases()
        sid = f"{day}-{(self.imp_start or '0000').replace(':', '')}-{uuid.uuid4().hex[:4]}"
        temps = parse_temps(self.iv["temps"].get())
        rows = []
        for s in self.imp_shots:
            rows.append({"shot_uid": f"{sid}-{s['seq']}", "session_id": sid, "seq": s["seq"],
                         "xero_no": s.get("xero_no", ""), "time": s.get("time", ""),
                         "fps": "" if s.get("fps") is None else f"{s['fps']:.1f}", "status": s["status"],
                         "string_no": s.get("string_no", 1), "case_id": s.get("case_id", ""),
                         "lot": self.iv["lot"].get().strip() if s.get("case_id") else "",
                         "firing": self.iv["firing"].get().strip() if s.get("case_id") else "",
                         "load_id": self.iv["load_id"].get().strip(), "test_value": s.get("test_value", ""),
                         "temp_f": fmt(temp_at(temps, s.get("time")), 1, "")})
        session = {"session_id": sid, "date": day, "start_time": self.imp_start or "", "file": self.imp_file,
                   "location": self.iv["location"].get().strip(), "load_id": self.iv["load_id"].get().strip(),
                   "lot": self.iv["lot"].get().strip(), "firing": self.iv["firing"].get().strip(),
                   "temps": self.iv["temps"].get().strip(), "notes": self.iv["notes"].get().strip(),
                   "imported": datetime.now().isoformat(timespec="seconds")}
        self.store.add_session(self.view, session, rows)
        counted = sum(1 for r in rows if r["status"] in COUNTED)
        messagebox.showinfo("Import", f"Saved: {len(rows)} rows, {counted} rounds counted on the barrel.")
        last = [s.get("case_id") for s in self.imp_shots if s.get("case_id")]
        if last:                                  # next session carries on from the next case
            box = int(fnum(self.iv["box_size"].get()) or 100)
            self.iv["start_case"].set(case_id(case_index(last[-1], box) + 1, box))
        self.imp_shots = []
        self.redraw_import()
        self.imp_info.config(text="  Saved. Open another file, or look at Overview and Velocity.")
        self.refresh_all()

    # ================================================================ Barrel tab
    def build_barrel(self):
        f = self.tabs["Barrel"]
        f.columnconfigure(0, weight=1)
        f.columnconfigure(1, weight=1)
        f.rowconfigure(1, weight=1)
        top = ttk.LabelFrame(f, text="Barrels", padding=6)
        top.grid(row=0, column=0, columnspan=2, sticky="ew")
        tf, self.bl_tv = self.table(top, [("n", "Name", 160), ("s", "Status", 80), ("i", "Installed", 100),
                                          ("r", "Removed", 100), ("c", "Rounds", 70), ("ch", "Chamber neck", 100),
                                          ("g", "Gunsmith", 140)], height=4)
        tf.pack(fill="x")
        b = ttk.Frame(top)
        b.pack(fill="x", pady=4)
        ttk.Button(b, text="Install new barrel… (archives current)", command=self.new_barrel_dialog).pack(side="left")
        ttk.Button(b, text="Edit barrel being viewed…", command=self.edit_barrel_dialog).pack(side="left", padx=6)
        ttk.Button(b, text="Edit a session (lot, firing, load)…", command=self.edit_session).pack(side="left", padx=6)
        ttk.Button(b, text="Delete a session…", command=self.delete_session).pack(side="left", padx=6)

        def form(parent, title, fields, cmd, col, row):
            lf = ttk.LabelFrame(parent, text=title, padding=6)
            lf.grid(row=row, column=col, sticky="nsew", padx=3, pady=6)
            vars_ = {}
            for i, (k, label) in enumerate(fields):
                ttk.Label(lf, text=label).grid(row=i, column=0, sticky="e", padx=4, pady=1)
                vars_[k] = tk.StringVar(value=date.today().isoformat() if k == "date" else "")
                ttk.Entry(lf, textvariable=vars_[k], width=18).grid(row=i, column=1, sticky="w")
            ttk.Button(lf, text="Add", command=lambda: cmd(vars_)).grid(row=len(fields), column=1, sticky="w", pady=4)
            return lf, vars_

        forms = ttk.Frame(f)
        forms.grid(row=1, column=0, columnspan=2, sticky="nsew")
        for c in range(3):
            forms.columnconfigure(c, weight=1)
        lf, cv = form(forms, "Cleaning", [("date", "Date"), ("method", "Method"), ("notes", "Notes")],
                      lambda v: self.add_row("cleanings.csv", CLEAN_HDR, v), 0, 0)
        self.cl_tv_f, self.cl_tv = self.table(lf, [("d", "Date", 90), ("m", "Method", 110), ("n", "Notes", 120)], height=5)
        self.cl_tv_f.grid(row=10, column=0, columnspan=2, sticky="nsew")
        self.row_buttons(lf, self.cl_tv, "cleanings.csv", CLEAN_HDR, cv)
        lf, tv = form(forms, "Throat (lands CBTO)", [("date", "Date"), ("lands_cbto", "Lands CBTO"),
                                                    ("bullet", "Bullet"), ("notes", "Notes")],
                      lambda v: self.add_row("throat.csv", THROAT_HDR, v, numeric="lands_cbto"), 1, 0)
        self.th_tv_f, self.th_tv = self.table(lf, [("d", "Date", 90), ("r", "Rounds", 60), ("l", "Lands", 80),
                                                   ("b", "Bullet", 100)], height=5)
        self.th_tv_f.grid(row=10, column=0, columnspan=2, sticky="nsew")
        self.row_buttons(lf, self.th_tv, "throat.csv", THROAT_HDR, tv)
        lf, av = form(forms, "Rounds without shot data", [("date", "Date"), ("rounds", "Rounds"),
                                                          ("avg_fps", "Avg fps (optional)"), ("sd_fps", "SD (optional)"),
                                                          ("lot", "Brass lot (optional)"), ("firing", "Firing # (optional)"),
                                                          ("note", "Note")],
                      lambda v: self.add_row("adjustments.csv", ADJ_HDR, v, numeric="rounds"), 2, 0)
        self.ad_tv_f, self.ad_tv = self.table(lf, [("d", "Date", 90), ("r", "Rounds", 60), ("a", "Avg", 70),
                                                   ("n", "Note", 120)], height=5)
        self.ad_tv_f.grid(row=10, column=0, columnspan=2, sticky="nsew")
        self.row_buttons(lf, self.ad_tv, "adjustments.csv", ADJ_HDR, av)

    def row_buttons(self, parent, tv, fname, hdr, vars_):
        b = ttk.Frame(parent)
        b.grid(row=11, column=0, columnspan=2, sticky="w", pady=(4, 0))
        ttk.Button(b, text="Edit selected", command=lambda: self.edit_row(tv, fname, vars_)).pack(side="left")
        ttk.Button(b, text="Delete selected", command=lambda: self.delete_row(tv, fname, hdr)).pack(side="left", padx=4)

    def edit_row(self, tv, fname, vars_):
        if not self.writable():
            return
        sel = tv.selection()
        if not sel:
            messagebox.showinfo("BarrelBook", "Click a row in the table first.")
            return
        i = tv.index(sel[0])
        rows = self.store.rows(self.view, fname)
        if not 0 <= i < len(rows):
            return
        for k, v in vars_.items():
            v.set(rows[i].get(k, ""))
        self._editing[fname] = i
        messagebox.showinfo("BarrelBook", "Loaded into the form above. Change what you need and press Add "
                                          "to save over that row.")

    def delete_row(self, tv, fname, hdr):
        if not self.writable():
            return
        sel = tv.selection()
        if not sel:
            messagebox.showinfo("BarrelBook", "Click a row in the table first.")
            return
        i = tv.index(sel[0])
        rows = self.store.rows(self.view, fname)
        if not 0 <= i < len(rows):
            return
        r = rows[i]
        if messagebox.askyesno("Delete", "Delete this row?\n\n" + ", ".join(f"{k}: {v}" for k, v in r.items() if v)):
            del rows[i]
            write_csv(self.store.f(self.view, fname), hdr, rows)
            self._editing.pop(fname, None)
            self.refresh_all()

    def add_row(self, fname, hdr, vars_, numeric=None):
        if not self.writable():
            return
        row = {k: v.get().strip() for k, v in vars_.items()}
        if numeric and fnum(row.get(numeric)) is None:
            messagebox.showerror("BarrelBook", f"{numeric} must be a number.")
            return
        if not parse_dt(row.get("date", "")):
            messagebox.showerror("BarrelBook", "Date must be YYYY-MM-DD.")
            return
        path = self.store.f(self.view, fname)
        i = self._editing.pop(fname, None)
        if i is not None:                         # saving an edit: replace the row in place
            rows = self.store.rows(self.view, fname)
            if 0 <= i < len(rows):
                rows[i] = row
                write_csv(path, hdr, rows)
            else:
                append_csv(path, hdr, row)
        else:
            append_csv(path, hdr, row)
        for k, v in vars_.items():
            if k != "date":
                v.set("")
        self.refresh_all()

    def refresh_barrel_tab(self):
        rows = []
        for b in self.store.barrels():
            rows.append((b.get("name") or b["id"], b.get("status", ""), b.get("installed", ""), b.get("removed", ""),
                         self.store.round_count(b["id"]), b.get("chamber_neck", ""), b.get("gunsmith", "")))
        self.fill(self.bl_tv, rows)
        self.fill(self.cl_tv, [(r["date"], r["method"], r["notes"]) for r in self.store.rows(self.view, "cleanings.csv")])
        self.fill(self.th_tv, [(r["date"], self.rounds_at(r["date"]), r["lands_cbto"], r["bullet"])
                               for r in self.store.rows(self.view, "throat.csv")])
        self.fill(self.ad_tv, [(r["date"], r["rounds"], r["avg_fps"], r["note"])
                               for r in self.store.rows(self.view, "adjustments.csv")])

    def barrel_dialog(self, title, initial):
        w = tk.Toplevel(self.root)
        w.title(title)
        w.transient(self.root)
        w.grab_set()
        f = ttk.Frame(w, padding=10)
        f.pack(fill="both", expand=True)
        vars_ = {}
        for i, (k, label) in enumerate(BARREL_FIELDS):
            ttk.Label(f, text=label).grid(row=i, column=0, sticky="e", padx=4, pady=2)
            vars_[k] = tk.StringVar(value=initial.get(k, ""))
            ttk.Entry(f, textvariable=vars_[k], width=32).grid(row=i, column=1, sticky="w")
        result = {}

        def ok():
            d = {k: v.get().strip() for k, v in vars_.items()}
            if not d["name"]:
                messagebox.showerror(title, "Give the barrel a name.", parent=w)
                return
            if d["installed"] and not parse_dt(d["installed"]):
                messagebox.showerror(title, "Install date must be YYYY-MM-DD.", parent=w)
                return
            if d["start_rounds"] and fnum(d["start_rounds"]) is None:
                messagebox.showerror(title, "Rounds before tracking must be a number.", parent=w)
                return
            result.update(d)
            w.destroy()

        b = ttk.Frame(f)
        b.grid(row=len(BARREL_FIELDS), column=1, sticky="w", pady=8)
        ttk.Button(b, text="Save", command=ok).pack(side="left")
        ttk.Button(b, text="Cancel", command=w.destroy).pack(side="left", padx=6)
        w.wait_window()
        return result

    def new_barrel_dialog(self, first=False):
        if not first and self.store.active:
            cur = self.store.barrel(self.store.active)
            if not messagebox.askyesno("New barrel", f"Install a new barrel?\n\n{cur.get('name') or cur['id']} "
                                                     f"({self.store.round_count(cur['id'])} rounds) will be ARCHIVED: "
                                                     "read-only, still viewable and comparable."):
                return
        d = self.barrel_dialog("Install new barrel" if not first else "Your current barrel",
                               {"installed": date.today().isoformat(), "start_rounds": "0"})
        if not d:
            return
        self.view = self.store.create_barrel(d)
        self.refresh_all()

    def edit_barrel_dialog(self):
        if not self.view:
            return
        b = self.store.barrel(self.view)
        d = self.barrel_dialog("Edit barrel", b)
        if d:
            b.update(d)
            self.store.save_barrel(b)
            self.refresh_all()

    def edit_session(self):
        if not self.writable():
            return
        sess = self.store.sessions(self.view)
        if not sess:
            return
        labels = [f"{s['date']} {s['start_time']} {s['file']}  lot={s.get('lot') or '-'} firing={s.get('firing') or '-'} "
                  f"load={s.get('load_id') or '-'}" for s in sess]
        pick = simpledialog.askstring("Edit session", "Number of the session to edit:\n\n" +
                                      "\n".join(f"{i + 1}. {l}" for i, l in enumerate(labels)), parent=self.root)
        if not pick or not pick.strip().isdigit() or not 1 <= int(pick) <= len(sess):
            return
        s = sess[int(pick) - 1]
        for k, q in (("lot", "Brass lot"), ("firing", "Firing # (1 = virgin brass)"), ("load_id", "Load ID"),
                     ("location", "Location"), ("notes", "Notes")):
            v = simpledialog.askstring("Edit session", f"{q}:", initialvalue=s.get(k, ""), parent=self.root)
            if v is None:
                return
            s[k] = v.strip()
        write_csv(self.store.f(self.view, "sessions.csv"), SESSION_HDR, sess)
        shots = self.store.shots(self.view)                 # shots without their own case data follow the session
        for r in shots:
            if r["session_id"] == s["session_id"]:
                r["load_id"] = s["load_id"]
                if not r.get("case_id"):
                    r["lot"], r["firing"] = s["lot"], s["firing"]
        write_csv(self.store.f(self.view, "shots.csv"), SHOT_HDR, shots)
        self.refresh_all()

    def delete_session(self):
        if not self.writable():
            return
        sess = self.store.sessions(self.view)
        if not sess:
            return
        labels = [f"{s['date']} {s['start_time']} {s['file']}" for s in sess]
        pick = simpledialog.askstring("Delete session", "Type the number of the session to delete:\n\n" +
                                      "\n".join(f"{i + 1}. {l}" for i, l in enumerate(labels)), parent=self.root)
        if not pick or not pick.strip().isdigit() or not 1 <= int(pick) <= len(sess):
            return
        s = sess[int(pick) - 1]
        if messagebox.askyesno("Delete session", f"Delete {labels[int(pick) - 1]} and all its shots?"):
            self.store.delete_session(self.view, s["session_id"])
            self.refresh_all()

    # ================================================================ Settings + Google Sheet
    def build_settings(self):
        f = self.tabs["Settings"]
        g = ttk.LabelFrame(f, text="Google Sheet", padding=8)
        g.pack(fill="x")
        self.key_var = tk.StringVar(value=self.cfg.get("key_path", ""))
        self.sheet_var = tk.StringVar(value=self.cfg.get("sheet", ""))
        ttk.Label(g, text="Service-account key file").grid(row=0, column=0, sticky="e", padx=4, pady=2)
        ttk.Entry(g, textvariable=self.key_var, width=50).grid(row=0, column=1, sticky="w")
        ttk.Button(g, text="Browse…", command=self.browse_key).grid(row=0, column=2, padx=4)
        ttk.Label(g, text="Sheet link or ID").grid(row=1, column=0, sticky="e", padx=4, pady=2)
        ttk.Entry(g, textvariable=self.sheet_var, width=50).grid(row=1, column=1, sticky="w")
        ttk.Button(g, text="Test connection", command=self.test_sheet).grid(row=1, column=2, padx=4)
        ttk.Label(g, foreground="#555", justify="left", text=(
            "The app stores the key's path, never a copy. Keep the key outside any git folder, chmod 600.\n"
            "Sync is one way (app → Sheet) into its own tabs, so your hand-made tabs are never touched.")).grid(
            row=2, column=0, columnspan=3, sticky="w", pady=4)
        tabs = ttk.Frame(g)
        tabs.grid(row=3, column=0, columnspan=3, sticky="w")
        self.tab_vars = {}
        for t in CFG_DEFAULTS["sync_tabs"]:
            self.tab_vars[t] = tk.BooleanVar(value=self.cfg.get("sync_tabs", {}).get(t, True))
            ttk.Checkbutton(tabs, text=t, variable=self.tab_vars[t]).pack(side="left", padx=4)
        b = ttk.Frame(g)
        b.grid(row=4, column=0, columnspan=3, sticky="w", pady=6)
        ttk.Button(b, text="Preview sync", command=lambda: self.sync(dry=True)).pack(side="left")
        ttk.Button(b, text="Sync now", command=lambda: self.sync(dry=False)).pack(side="left", padx=6)
        self.sync_lbl = tk.Label(g, text="", justify="left", anchor="w", font=("DejaVu Sans Mono", 10))
        self.sync_lbl.grid(row=5, column=0, columnspan=3, sticky="w")

        a = ttk.LabelFrame(f, text="Analysis", padding=8)
        a.pack(fill="x", pady=8)
        self.av = {}
        for i, (k, label) in enumerate((("string_gap_min", "New string after a gap of (min)"),
                                        ("roll_n", "Rolling SD window (shots)"),
                                        ("mv_n", "Suggested MV uses last (shots)"))):
            ttk.Label(a, text=label).grid(row=i, column=0, sticky="e", padx=4, pady=2)
            self.av[k] = tk.StringVar(value=self.cfg.get(k))
            ttk.Entry(a, textvariable=self.av[k], width=8).grid(row=i, column=1, sticky="w")
        ttk.Button(a, text="Apply", command=self.apply_analysis).grid(row=3, column=1, sticky="w", pady=4)
        lb = ttk.LabelFrame(f, text="LoadBench data", padding=8)
        lb.pack(fill="x")
        ttk.Label(lb, text="Folder with charges.csv, measurements.csv, lot.json").grid(row=0, column=0, sticky="e", padx=4)
        self.lbdir_var = tk.StringVar(value=self.cfg.get("lb_dir", "~/loadbench"))
        ttk.Entry(lb, textvariable=self.lbdir_var, width=40).grid(row=0, column=1, sticky="w")
        ttk.Button(lb, text="Browse…", command=self.browse_lbdir).grid(row=0, column=2, padx=4)
        ttk.Button(lb, text="Apply", command=self.apply_lbdir).grid(row=0, column=3)
        self.lbdir_lbl = ttk.Label(lb, text="", foreground="#555")
        self.lbdir_lbl.grid(row=1, column=0, columnspan=4, sticky="w", pady=(4, 0))
        self.show_lbdir()
        ttk.Label(f, foreground="#555", text=f"Barrels folder: {BARRELS}").pack(anchor="w", pady=8)

    def show_lbdir(self):
        found = [os.path.basename(p) for p in (LB_CHARGES, LB_MEASURES, LB_LOT) if os.path.exists(p)]
        self.lbdir_lbl.config(text=("Found: " + ", ".join(found)) if found else
                              "None of the LoadBench files are there yet (that's fine before your first cycle).")

    def browse_lbdir(self):
        d = filedialog.askdirectory(initialdir=os.path.expanduser(self.lbdir_var.get() or "~"))
        if d:
            self.lbdir_var.set(d)

    def apply_lbdir(self):
        d = self.lbdir_var.get().strip() or "~/loadbench"
        if not os.path.isdir(os.path.expanduser(d)):
            messagebox.showerror("LoadBench data", f"Folder not found: {d}")
            return
        self.cfg["lb_dir"] = d
        set_lb_dir(d)
        self.save_cfg()
        self.show_lbdir()
        self.refresh_all()

    def apply_analysis(self):
        for k, v in self.av.items():
            n = fnum(v.get())
            if n is not None and n > 0:
                self.cfg[k] = int(n)
        self.save_cfg()
        self.refresh_all()

    def browse_key(self):
        try:                                  # Tk's file dialog hides dot-folders like ~/.config by default
            self.root.tk.call("catch", "tk_getOpenFile -badoption")
            self.root.tk.call("set", "::tk::dialog::file::showHiddenBtn", "1")
            self.root.tk.call("set", "::tk::dialog::file::showHiddenVar", "1")
        except tk.TclError:
            pass
        cur = os.path.expanduser(self.key_var.get().strip())
        start = os.path.dirname(cur) if cur and os.path.isdir(os.path.dirname(cur)) else os.path.expanduser("~/.config")
        p = filedialog.askopenfilename(initialdir=start, filetypes=[("JSON key", "*.json"), ("All", "*")])
        if p:
            self.key_var.set(p)

    def save_cfg(self):
        self.cfg["key_path"] = self.key_var.get().strip()
        self.cfg["sheet"] = self.sheet_var.get().strip()
        self.cfg["sync_tabs"] = {t: v.get() for t, v in self.tab_vars.items()}
        save_json(CONFIG, self.cfg)

    def sheet_id(self):
        s = self.sheet_var.get().strip()
        m = re.search(r"/d/([A-Za-z0-9_-]+)", s)
        return m.group(1) if m else s

    def open_sheet(self):
        try:
            import gspread
        except ImportError:
            raise RuntimeError("gspread isn't installed: pip install --user --break-system-packages gspread")
        key = os.path.expanduser(self.key_var.get().strip())
        if not os.path.isfile(key):
            raise RuntimeError(f"Key file not found: {key}")
        try:
            gc = gspread.service_account(filename=key)
            return gc.open_by_key(self.sheet_id())
        except Exception as e:
            msg = f"{e} {getattr(e, '__cause__', '')}"
            if "has not been used" in msg or "is disabled" in msg:
                raise RuntimeError("Google Sheets API isn't enabled for this key's project.")
            if "PERMISSION_DENIED" in msg or "403" in msg or isinstance(e, PermissionError) \
                    or isinstance(getattr(e, "__cause__", None), PermissionError):
                email = json.load(open(key)).get("client_email", "the service account")
                raise RuntimeError(f"The sheet isn't shared with {email} (share it as Editor).")
            if "404" in msg or "not found" in msg.lower():
                raise RuntimeError("Sheet not found: check the link or ID.")
            raise RuntimeError(msg.strip())

    def test_sheet(self):
        self.save_cfg()
        try:
            sh = self.open_sheet()
            tabs = [ws.title for ws in sh.worksheets()]
            self.sync_lbl.config(text=f"Connected to '{sh.title}'. Tabs: {', '.join(tabs)}", fg="#1a7f37")
        except Exception as e:
            self.sync_lbl.config(text=f"Not connected: {e}", fg="#c62828")

    def sync_payload(self):
        """tab -> (header, rows keyed by first column)."""
        out = {}
        bars = []
        for b in self.store.barrels():
            bars.append([b["id"], b.get("name", ""), b.get("status", ""), b.get("installed", ""), b.get("removed", ""),
                         self.store.round_count(b["id"]), b.get("gunsmith", ""), b.get("chamber_neck", ""),
                         b.get("freebore", ""), b.get("twist", ""), b.get("notes", "")])
        out["BB Barrels"] = (["barrel_id", "name", "status", "installed", "removed", "rounds", "gunsmith",
                              "chamber_neck", "freebore", "twist", "notes"], bars)
        strs, cases, groups = [], [], []
        for b in self.store.barrels():
            tl, _, _ = self.store.timeline(b["id"])
            for x in strings_of(tl):
                strs.append([f"{b['id']}|{x['session_id']}|{x['string_no']}", b["id"], x["date"], x["time"][:5],
                             x["string_no"], x["n"], round(x["avg"], 1), round(x["sd"], 1), round(x["es"], 1),
                             x["first_round"], x["last_round"], x["load_id"], x["test_value"],
                             "" if x["temp"] is None else round(x["temp"], 1)])
            lo, hi = self.store.date_range(b["id"])
            table = lb_case_table(lo, hi)
            for s in tl:
                if s["case_id"]:
                    d = table.get((s["lot"], s["firing"], s["case_id"]), {})
                    cases.append([s["shot_uid"], b["id"], s["date"], s["time"], s["round_no"], s["lot"], s["firing"],
                                  s["case_id"], s["load_id"], s["status"], s["fps"],
                                  *("" if d.get(v) is None else round(d[v], 4) for v in CASE_VARS)])
            for g in self.store.rows(b["id"], "groups.csv"):
                moa = fnum(g["size_in"]) / (fnum(g["distance_yd"]) / 100 * 1.047) if fnum(g["distance_yd"]) else ""
                groups.append([g["group_id"], b["id"], g["date"], g["load_id"], g["test_value"], g["distance_yd"],
                               g["size_in"], g["shots"], "" if moa == "" else round(moa, 3), g["notes"]])
        out["BB Strings"] = (["string_id", "barrel_id", "date", "time", "string", "shots", "avg_fps", "sd", "es",
                              "first_round", "last_round", "load_id", "test_value", "temp_f"], strs)
        out["BB Cases"] = (["shot_uid", "barrel_id", "date", "time", "round", "lot", "firing", "case_id", "load_id",
                            "status", "fps", *CASE_VARS], cases)
        out["BB Groups"] = (["group_id", "barrel_id", "date", "load_id", "test_value", "distance_yd", "size_in",
                             "shots", "moa", "notes"], groups)
        return out

    def sync(self, dry):
        self.save_cfg()
        try:
            sh = self.open_sheet()
        except Exception as e:
            self.sync_lbl.config(text=f"Not connected: {e}", fg="#c62828")
            return
        payload = self.sync_payload()
        report = []
        try:
            existing_tabs = {ws.title: ws for ws in sh.worksheets()}
            for tab, (hdr, rows) in payload.items():
                if not self.tab_vars[tab].get():
                    continue
                ws = existing_tabs.get(tab)
                cur = ws.get_all_values() if ws else []
                index = {r[0]: i + 1 for i, r in enumerate(cur) if r}      # id -> sheet row number
                new, changed = [], []
                for r in rows:
                    sr = [("" if v is None else str(v)) for v in r]
                    if sr[0] in index:
                        old = cur[index[sr[0]] - 1]
                        if old[:len(sr)] + [""] * (len(sr) - len(old)) != sr:
                            changed.append((index[sr[0]], sr))
                    else:
                        new.append(sr)
                report.append(f"{tab:<11} {len(new):>4} new  {len(changed):>4} changed  "
                              f"{len(rows) - len(new) - len(changed):>4} unchanged" + ("  (tab will be created)" if not ws else ""))
                if dry:
                    continue
                if not ws:
                    ws = sh.add_worksheet(title=tab, rows=max(100, len(rows) + 10), cols=len(hdr) + 2)
                    ws.update(range_name="A1", values=[hdr])
                    ws.format("A1:Z1", {"textFormat": {"bold": True}})
                elif not cur or cur[0][:len(hdr)] != hdr:
                    ws.update(range_name="A1", values=[hdr])
                if changed:
                    ws.batch_update([{"range": f"A{rn}", "values": [sr]} for rn, sr in changed])
                if new:
                    ws.append_rows(new, value_input_option="USER_ENTERED")
        except Exception as e:
            self.sync_lbl.config(text=f"Sync stopped: {e}", fg="#c62828")
            return
        head = "Preview (nothing written):" if dry else f"Synced {datetime.now():%Y-%m-%d %H:%M}:"
        self.sync_lbl.config(text=head + "\n" + "\n".join(report), fg="#1a5fb4" if dry else "#1a7f37")

    # ================================================================ report
    def export_report(self):
        if not self.view:
            return
        path = filedialog.asksaveasfilename(defaultextension=".pdf", initialfile=f"barrelbook-{date.today()}.pdf",
                                            filetypes=[("PDF", "*.pdf")])
        if not path:
            return
        b = self.store.barrel(self.view)
        with PdfPages(path) as pdf:
            fig = Figure(figsize=(8.5, 11))
            ax = fig.add_subplot(111)
            ax.axis("off")
            mv = self.mv_suggestion()
            lines = [f"BarrelBook report — {date.today()}", "", f"Barrel: {b.get('name') or self.view}"]
            for k, label in BARREL_FIELDS:
                if k != "name":
                    lines.append(f"  {label}: {b.get(k) or '–'}")
            lines += ["", f"Round count: {self.rounds}", f"Sessions: {len(self.store.sessions(self.view))}"]
            if mv:
                lines.append(f"Suggested MV: {mv[0]:.0f} fps (SD {mv[1]:.1f}, last {mv[2]} shots)")
            lines += ["", "Strings:"]
            for x in self.strs[-30:]:
                lines.append(f"  {x['date']} #{x['string_no']:<3} rds {x['first_round']}-{x['last_round']}  n {x['n']:<3} "
                             f"avg {x['avg']:.1f}  SD {x['sd']:.1f}  ES {x['es']:.1f}")
            ax.text(0, 1, "\n".join(lines), va="top", family="monospace", fontsize=8)
            pdf.savefig(fig)
            for key, fn in (("overview", self.refresh_overview), ("velocity", self.refresh_velocity)):
                fn()
                pdf.savefig(self.figs[key][0])
        messagebox.showinfo("Report", f"Saved {path}")

    def on_close(self):
        try:
            self.save_cfg()
        except Exception:
            pass
        self.root.destroy()


def main():
    import argparse
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--version", action="version", version=f"barrelbook {__version__}")
    p.parse_args()
    root = tk.Tk()
    root.geometry("1400x900")
    App(root)
    root.mainloop()


if __name__ == "__main__":
    main()
