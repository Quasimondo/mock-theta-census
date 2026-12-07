# psi_star/v178

Script of `docs/addendum-v178.md`: two factors 1/(-q) at a root of unity of even order, one variable with an odd quadratic coefficient.

- `alternating.py` (2 minutes; python-flint, scipy, mpmath; reads `../../census2/cands2.json`, `results/stage*.jsonl`; writes nothing). Run: `python3 alternating.py > run_log.txt` (one run at a time).
  - Part 0: the 15 census classes (144 functions) and their cells at roots of even order.
  - Part 1: the hypothesis S < pi^2/15 of Theorem 182 on a grid, and the bound of Lemma P172 (c) on a grid.
  - Part 2 (Theorem 181): the alternating sum I_g plus its terms continued to the indices -1, ..., -NJ, for J = 1, 2, 3 and N^2 t = 0.04, 0.02, 0.01, at zeta = -1 and i.
  - Part 3 (Theorem 182): all 144 functions at q = -e^{-t} and six at zeta = i against the constants; the twelve limits of Corollary 34 of v167 for the classes A and B; the constants for N <= 20.
- `run_log.txt`: the complete output; ends with `all checks passed: True`.

Independent check (Claude Opus, 7 Dec 2026): `check_v178.py` (own code; log `run_log_check_v178.txt`); see the note at the top of the addendum.
