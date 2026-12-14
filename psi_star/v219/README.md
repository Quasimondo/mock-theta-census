# v219: the series of the fourth roots cut at sqrt(n)/8 terms; the comparison with Folsom, Males, Rolen, Storzer

Addendum: `docs/addendum-v219.md` (Lemmas P272, P273, Theorem 232, Corollaries 83, 84).

- `fourth_cut.py` with `run_log.txt`: 9 checks, about 36 seconds. Needs mpmath and numpy; it imports `engine` from `../v214/large_orders.py` (python-flint) for the exact beta_j.
  - Part A (numerical): Lemma P272, the Laplace form of 1/(w; -Q)_inf, with the integral computed from the definition of rhohat.
  - Part B: the recipe (R_4) of v215 to the order 12 (own implementation): b_j^+-, d_j^+-, their growth.
  - Part C (numerical): G_c against its expansion, |tau| = 0.03, four directions.
  - Part D: Ramanujan's identity for n <= 6500; (-1)^n times the main term of FMRS (as recorded in v47) equals F_4; c(n), V_1(n), p(n) against the cut series C_J (J = floor(sqrt n/2)) and C4_{J_4} (J_4 = floor(sqrt n/8)).
  - Part E: the exponents of Theorem 232.

Run: `python3 fourth_cut.py > run_log.txt`. The log ends with "all checks passed: True".
- `check_v219.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v219.txt`.
