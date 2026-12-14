# v216: the odd-even partitions at the roots of unity of the orders 3 and 6

Addendum: `docs/addendum-v216.md` (Lemmas P260 to P264, Theorems 228, 229, Corollaries 78 to 80).

- `orders36.py` with `run_log.txt`: 16 checks, 28 seconds. Needs mpmath only.
  - Part A: the characters of Lemma P261 and the two decompositions by direct sums.
  - Part B: the product 1/(w; xi Q)_inf for xi of the order 3 against Lemma P260, K = 1, 2, 3.
  - Part C: the recipe (R_N) in general form (function `recipe`): N' = 1 gives alpha_1, alpha_2, beta_1; N' = 2 gives the b_j of v215.
  - Part D: the order 6: Lemma P263, Theorem 229 on the radius, d+_0 = 0 and the closed forms of v48, the identity behind d+_0 = 0.
  - Part E: the order 3: Lemma P264, Theorem 228 on the radius, the closed forms of v48.

Run: `python3 orders36.py > run_log.txt`. The log ends with "all checks passed: True".
- `check_v216.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v216.txt`.
