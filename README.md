# BarrelBook

A desktop viewer for everything that happens to one rifle barrel: chronograph sessions, break-in, per-case reloading data, load development, brass life, scale checks and ballistics. Everything is tied to a barrel. Installing a new barrel archives the old one (read-only, still viewable and comparable) and starts the new one at round 0.

Companion to [LoadBench](https://github.com/linuxgoof/loadbench) (per-case reloading log) and [trx925](https://github.com/linuxgoof/trx925) (TRX-925 scale logger).

## Tabs

- **Overview**: barrel card, round count, suggested muzzle velocity with a trend flag, break-in curve (velocity vs. round count), lands CBTO vs. round count, compare with an archived barrel, PDF report
- **Velocity**: shot by shot, rolling SD, first shot vs. the rest, velocity vs. temperature; tables by string or sets of 10
- **Per-case**: each shot's velocity against that case's charge, CBTO, neck tension, headspace, length and primer depth from LoadBench; ranks what matters; lists outliers
- **Load dev**: velocity and SD per test value, a straight-line fit (prediction only inside the tested range), group sizes in MOA
- **Loads**: one recipe per load ID (bullet, BC, powder lot, charge, primer, CBTO, case capacity, MV, temperature sensitivity)
- **Ballistics**: point-mass G7/G1 solver with come-ups in MIL and MOA, wind, spin drift, stability, transonic and subsonic ranges; a hit simulator that fires a few thousand virtual shots using your velocity SD, rifle dispersion, wind-call error and range error
- **Brass**: length, headspace and neck tension across firings, velocity by firing, process marks, retired cases
- **Scale**: check-weight readings over time (manual, LoadBench, TRX calibration file)
- **Import**: Garmin Xero C1 CSV exports, with foulers, excluded and missed shots, string splits, case IDs and temperatures; also BarrelBook history files
- **Barrel**: barrels list, new barrel, cleanings, throat measurements, rounds fired without shot data (each table has Edit and Delete)
- **Settings**: where LoadBench's files are (any folder, e.g. a synced copy from another computer); optional one-way sync to a Google Sheet through a service account, into the app's own tabs (BB Barrels, BB Strings, BB Cases, BB Groups)

## Screenshots

![Overview: break-in curve](screenshots/overview.png)
![Ballistics: come-ups](screenshots/ballistics.png)
![Hit simulator](screenshots/hit-simulator.png)

## Install (Ubuntu / Debian)

```
sudo apt install python3-tk python3-matplotlib
pip install --user --break-system-packages gspread   # only for Google Sheet sync
python3 barrelbook.py
```

## Data

Plain CSV and JSON files, nothing online unless you turn on Sheet sync:

- `~/loadbench/barrels/<barrel>/` holds barrel.json, sessions.csv, shots.csv, adjustments.csv, groups.csv, throat.csv, cleanings.csv
- `~/loadbench/loads.csv`, `checkweights.csv`, `retired.csv`
- Reads LoadBench's `charges.csv`, `measurements.csv` and `lot.json` from `~/loadbench` or the folder set in Settings
- Settings: `~/.config/barrelbook.json` (stores the key file's path, never the key)

## Notes

- Ballistics use published G7/G1 drag tables and manufacturer BCs. Check long-range dope against your own impacts and a full solver such as Applied Ballistics.
- The app does not predict chamber pressure.
