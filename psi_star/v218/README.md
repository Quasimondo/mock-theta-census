# v218: the series at q = -1 cut at sqrt(n)/2 terms, and c(n) down to the fourth roots of unity

Addendum: `docs/addendum-v218.md` (Lemmas P268 to P271, Theorem 231, Corollary 82).

- `cut.py` with `run_log.txt`: 11 checks, about 26 seconds. Needs python-flint, numpy, mpmath; it imports `engine` from `../v214/large_orders.py` (and with it `../v45/formal.py`) for the exact beta_j.
  - Part A (numerical): Lemma P268, the rotated Laplace integral and the dual factor of the infinite product.
  - Part B (certified: ball arithmetic at grid points, Lipschitz constants proved in the addendum): Lemma P269.
    B1 the boundary of G_i (the computation C1 of v212, here for 0.3855); B2 the points x_b and p; B3 the ray Gamma_R;
    B4 the statement K on the region Z; B5 the inequalities in sigma.
  - Part C (numerical): the expansion of g_i at |tau| = 0.07 in five directions; c(n) against the cut series C_J(n), J = floor(sqrt(n)/2), and the term F_4(n) of the fourth roots, n up to 6403.
  - Part D: the exponents in the proof of Theorem 231.

Run: `python3 cut.py > run_log.txt`. The log ends with "all checks passed: True".
- `check_v218.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v218.txt`.
