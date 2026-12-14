# v215: the odd-even partitions at the fourth roots of unity

Addendum: `docs/addendum-v215.md` (Lemmas P256 to P259, Theorem 227, Corollary 77).

- `fourth.py` with `run_log.txt`: 10 checks, 40 seconds. Needs mpmath only.
  - Part A: i^(m(m+1)/2); the decomposition of O(i e^(-tau)) into four sums G_c; the integral of Lemma P256 (c) by quadrature.
  - Part B: the product 1/(w; -Q)_inf against Lemma P257 (c), K = 1, 2, 3.
  - Part C: the inequalities of Lemma P258 on grids.
  - Part D: the recipe (R4) (b_j for c = z, -z; d_j^+, d_j^-), the closed forms of d_0^+-, and the closed forms of v48 for j <= 3.
  - Part E: Lemma P259 (a) for J <= 5 in the sector, and the bound (b).
  - Part F: Corollary 77 for J <= 5 at t = 0.04, 0.02, 0.01.

Run: `python3 fourth.py > run_log.txt`. The log ends with "all checks passed: True".
- `check_v215.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v215.txt`.
