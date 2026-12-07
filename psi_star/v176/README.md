# psi_star/v176

Script of `docs/addendum-v176.md`: a sign on a variable with the factor (-q)_m, at q = e^{-t}.

- `boundary.py` (1 minute; python-flint, scipy; reads `../../census2/cands2.json`, `results/report2.json`, `results/stage*.jsonl`; writes nothing). Run: `python3 boundary.py > run_log.txt`.
  - Part 0: the two families of 19 classes (194 functions each) and the two hypotheses.
  - Part 1 (Lemma P170, Theorem 175): P(s) at integers and its bound on a grid; for four samples the alternating sum I_n against the contour integral L_n (trapezoidal rule) and against 1/(1 + 2e^{-bnt}).
  - Part 2 (Theorems 176, 177): all 388 functions at t = 0.02, 0.01, 0.005 in ball arithmetic (the inner sums are shared by the members with the same (a, b, d)); the limits, and the exponents against the census.
  - Part 3: the count of the census at q = 1 and of the class "neither".
- `run_log.txt`: the complete output; ends with `all checks passed: True`.

Independent check (Claude Opus, 7 Dec 2026): `check_v176.py` (own code; log `run_log_check_v176.txt`); see the note at the top of the addendum.
