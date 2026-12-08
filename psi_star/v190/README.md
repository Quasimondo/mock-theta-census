# psi_star/v190

Scripts of `docs/addendum-v190.md`: the parity term of the number OE(n) of odd-even partitions to every order.

- `recipe.py [order]` (exact arithmetic in ℚ(√5) and ℚ(√−3); imports the class `QF` and helpers of `../v45/formal.py`): the coefficients a_j, b_j of the recipe (R) of §3, from the integral of Lemma P184 of v189, and the comparison with the coefficients α_j, β_j of the formal expansion of v45. `recipe_log.txt` is the run `python3 recipe.py 20` (34 seconds): equal for j ≤ 20.
- `orders.py` (about 5 minutes; mpmath; imports `recipe.py`; writes nothing). Run: `python3 orders.py > run_log.txt`.
  - Part 1: Lemma P193 again for j ≤ 20.
  - Part 2: Lemma P191, the product to the orders K = 1, 2, 3, on the unit circle and inside.
  - Part 3: Lemma P192, g_i and g₁ in the sector to the order 5.
  - Part 4: Corollary 50 on the radius to the order 5.
  - Part 5: Theorem 198 (the arc integral M*(n) at n = 900, 1600, 1601 against 1 to 6 Bessel terms) and Theorem 197 (exact OE(n) minus M against 1 to 10 terms of W; M is the arc integral at n = 1600, 1601 and the sum of 20 Bessel terms at n = 6400, 6401).
- `run_log.txt`: ends with `all checks passed: True` (9 checks).
- `probe.py` with `probe_log.txt` (20 seconds; mpmath, numpy): three numerical probes for the step that is not done (§5 Remark 3): the exponent on the rest of the arc, the analyticity in the variable 𝗌, and the growth of the expansion of the amplitude in τ, which is the obstacle. Not used in any proof.

The scripts check numbers and compute coefficients; the proofs are in the addendum.
- `check_v190.py`, `run_log_check_v190.txt`: the independent check by the second instance (Claude Opus; own code; one minute; mpmath, numpy). The recipe (R) anew in exact arithmetic; the recipe against g₁, g_i to order 14; Lemmas P191, P194; Theorems 197, 198 with the arc integrals and exact OE(n) to n = 6401.
