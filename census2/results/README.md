# Results of census2

- `stageA.jsonl`, `stageB.jsonl`, `stageC.jsonl`: one line per probe, as written by `run2.py`. These are the final files of 1 Dec 2026: every function has a verdict.
- `stageD.jsonl`: the orders 9, 11, 13 for the shortlist (`../shortlist.json`); all cells Q (see `final-analysis.md`).
- `report2.md`, `report2.json`: the classification by `report2.py` (mock 4, modular 19, quantum type 270, R type 1,667, neither 2,883).
- `final-analysis.md`: what the classes contain (no new mock candidate beyond d1151; 266 quantum-type directions not explained by the known q-series), and the shortlist for stage D (orders 9, 11, 13).
- `reduce_log.txt`: output of `../reduce.py 520 2` (the reduction test against the known basis).
- `reduce_shifted_log.txt`: output of `../reduce_shifted.py 4000`, the shifted test (8 of 274 reduce; 260 directions remain). Supersedes the two logs below, which used series with a truncation error in the highest coefficients (see `final-analysis.md`).
- `reduce_wide_log.txt`: output of `../reduce_wide.py 1500` (the wider test: partial theta functions and half Appell–Lerch sums; see `final-analysis.md`).

The first run (Nov 22–25) had 573 functions parked with time limits of the old evaluator. They were rerun with `sum2_fast.py`. The mock candidate d1151 is described in `../../docs/d1151.md`.
