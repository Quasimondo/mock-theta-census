# v213: the two recipes for the coefficients of the odd-even partitions agree

Addendum: `docs/addendum-v213.md` (Lemmas P251 to P254, Theorem 226, Corollaries 74 to 76).

- `recipes.py` with `run_log.txt`: 6 checks, 18 seconds. Needs mpmath; imports `../v190/recipe.py` (the recipe (R)) and `../v45/formal.py` (the recipe (S), by which the coefficients of the note are defined).
  - Part A: Theorem 226, c_j(y0) = 2^j a_j(1/2, 1/4; 1/y0), in exact rational arithmetic for j <= 10 at ten rational y0.
  - Part B: Lemma P252 (b) numerically (the sum with positive terms against the recipe (S)) at y = 2 and y = 1/2, h = 0.08, 0.04, 0.02.
  - Part C: Lemma P252 (a), the bound for the terms.
  - Part D: Corollary 74 (A = B = 0, the product 1/(s; Q)_inf), exact, j <= 10, six points.
  - Part E: Lemma P254 (the duality) exact for j <= 8 in 24 cases; the parity of Corollary 76 for j <= 12.

Run: `python3 recipes.py > run_log.txt`. The log ends with "all checks passed: True".

The checks are tests of the statements at points; the proofs are in the addendum and use no computation.
- `check_v213.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v213.txt`.
