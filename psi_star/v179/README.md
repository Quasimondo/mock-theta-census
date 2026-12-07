# psi_star/v179

Script of `docs/addendum-v179.md`: two factors 1/(-q) at a root of unity of even order, both quadratic coefficients odd.

- `twoalt.py` (1 minute; python-flint, numpy; reads `../../census2/cands2.json`, `results/stage*.jsonl`; writes nothing). Run: `python3 twoalt.py > run_log.txt` (one run at a time).
  - Part 0: the 12 census classes (126 functions) and their cells.
  - Part 1 (Lemma P173): the inequalities S_HH, W < 0 for the seven forms, and S < pi^2/15 for the S of v178 with alpha = 3, by bounds on the 10^6 cells of a grid (h = 0.004 on [0, 4]^2; grid values in ball arithmetic) and a bound outside the square; the monotonicity of the three functions R on the grid.
  - Part 2 (Theorem 183): the sum minus its terms at the negative indices -1, ..., -NJ, for J = 1, 2, 3 and with 40N or 60N terms, at N^2 t = 0.04, 0.02, 0.01; five samples in one variable (three of them sigma(q)), six in two variables.
  - Part 3 (Theorem 184): all 126 functions at q = -e^{-t}, t = 0.0025, against the terms with j, j' <= 6 and against f^flat(-1) = +-4.
  - Part 4: eight functions at roots of order 4, 6, 8, 10.
  - Part 5: f^flat(zeta) for all 126 functions and N <= 20 (no zero); sigma(q): the identity with 1 + sum (-1)^n q^{n+1} (q)_n to q^80, and the equality of the two finite sums at the roots of even order N <= 40.
  - Part 6: the coefficients of one function of each class for n < 1000.
- `run_log.txt`: the complete output; ends with `all checks passed: True`.

Independent check (Claude Opus, 7 Dec 2026): `check_v179.py` (own code; log `run_log_check_v179.txt`); see the note at the top of the addendum.
