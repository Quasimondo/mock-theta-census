# v223: the side where the exponential is small, with the constant 0.0265

Script for `docs/addendum-v223.md`.

    python3 side.py        # about 10 seconds; python-flint, numpy, mpmath

Parts:

- A (certified): Lemma P283. The two explicit functions N_0, N_1 of (y, s) are at most 0.0265 (1 + s^2) on 3 <= s <= 20, 0.005 <= y <= pi: 8500 x 1569 cells; on a cell the bound uses that N is concave in y and increasing in s; the y-dependent quantities are computed in ball arithmetic.
- B: the pieces of the proof outside the grid (arithmetic), and the largest value 0.026324 (numerical).
- C: Observation M89, the arithmetic of the cut at q = -1 on the circle of the radius sqrt(V)/(6 sqrt n) with R = 0.48: one J does not suffice, two cuts do.

`run_log.txt` is the complete output (4 checks, "all checks passed: True").
- `check_v223.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v223.txt`.
