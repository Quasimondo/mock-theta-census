# psi_star/v189

Script of `docs/addendum-v189.md`: numerical checks of the proof of the parity term of the number OE(n) of odd-even partitions.

- `wobble.py` (about 6 minutes; mpmath, numpy; reads nothing, writes nothing). Run: `python3 wobble.py > run_log.txt`.
  - Part 1: Lemma P184, the integral over the real line against the series, and the splitting of 𝒪(−e^{−τ}).
  - Part 2: Lemma P185 (the majorant S; the remainder R of the product in the sector) and Lemma P186 (S and log|𝒪| on the circle outside the two arcs, t = 0.05, 0.02, 0.01).
  - Part 3: Lemma P187, the four inequalities for the exponents, on grids.
  - Part 4: Lemma P189 (g_i and g₁ in the sector against their leading terms) and Corollary 49.
  - Part 5: Theorems 195 and 196: OE(n) exactly (and counted directly for n ≤ 30), the arc integrals M*(n) and W*(n) by numerical integration, at n = 100, 101, 400, 401, 900, 901, 1600, 1601.
- `run_log.txt`: ends with `all checks passed: True` (20 checks).

The script checks numbers; the proof is in the addendum.
- `check_v189.py`, `run_log_check_v189.txt`: the independent check by the second instance (Claude Opus; own code; 9 minutes; mpmath, numpy). Parts A to G: OE(n) exactly to n = 6000, Lemmas P184 to P189, Corollary 49, the constants of the proofs, and Theorems 195, 196 with the arc integrals at n = 100 to 2501 (`python3 check_v189.py`; `python3 check_v189.py ABCDEF` skips the quadrature).
