# v220: P and v_1 on the circle by their partial products; -2 p(n) = C_J(n) + O(e^{0.4999 sqrt n})

Addendum: `docs/addendum-v220.md` (Lemmas P274 to P276, Theorem 233, Corollaries 85, 86).

- `pbound.py` with `run_log.txt`: 7 checks, about 19 seconds. Needs python-flint, numpy, mpmath.
  - Part A (numerical): Lemma P274, the partial products of 1 + q^(2k+1) and 1 + q^(2k) near eight roots of unity against the dilogarithm formula.
  - Part B (certified: ball arithmetic at the corners of 1500 x 374 cells, with the bounds for the derivatives proved in the addendum): Lemma P275 (a), (b); the value pi^2/20 of (c).
  - Part C (numerical): t log|P| near roots of unity and on the arc outside the sector of the width 10 at q = -1; t log|v_1| near q = 1.
  - Part D: the thresholds of Lemma P276 and the exponents of Theorem 233.

Run: `python3 pbound.py > run_log.txt`. The log ends with "all checks passed: True". The numbers for p(n) and V_1(n) themselves are in `../v219/run_log.txt` (part D).
- `check_v220.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v220.txt`.
