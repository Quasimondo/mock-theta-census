# psi_star/v192

Script of `docs/addendum-v192.md`: the coefficients c(n) of θ₄(q)·𝒪(q) and p(n) of Ramanujan's P(q), and the series with the tetrahedron volume.

- `theta.py` (10 seconds; mpmath; imports `../v190/recipe.py` for the exact coefficients b_j; writes nothing). Run: `python3 theta.py > run_log.txt`.
  - Part 1: the integer sequences OE(n), c(n), V₁(n), p(n) for n ≤ 6401, and Ramanujan's identity c(n) = (−1)ⁿV₁(n) − 2p(n).
  - Part 2: Lemma P198 (θ₃, θ₄ near q = 1 in the sector) and the size of θ₄·𝒪 on the arc at q = 1.
  - Part 3: Lemma P199 (the Bessel terms of half-integer order; the integral over the segment against the Bessel term).
  - Part 4: Theorem 201 (c(n) against 1 to 10 terms of the series, n = 100 to 6401) and Corollary 53 (−2p(n); the remainder of c(n) is V₁(n)).
- `run_log.txt`: ends with `all checks passed: True` (10 checks).

The script checks numbers; the proofs are in the addendum.
- `check_v192.py`, `run_log_check_v192.txt`: the independent check by the second instance (Claude Opus; own code; 41 seconds; mpmath, numpy; uses the recipe of `../v190/check_v190.py`). The integers c(n), V₁(n), p(n) and Ramanujan's identity to n = 6401; Lemmas P198, P199; Theorem 201 to ten orders; Corollaries 52, 53.
- `stress_v17_neon.py`, `run_log_stress_v17_neon.txt`: Round 17 adversarial stress test by **Gemini Neon (high)** (10 Dec 2026; own code; 422 seconds; python-flint, mpmath, numpy; report in `docs/psi-star-stress-test-v17_neon.md`). Covers the full odd-even partitions proof chain `v189`, `v190`, `v192`: certified 128-bit Arb-ball audit of all 49 printed constants (4 harmless wrong-way printed roundings found); exact `flint.fmpq` match of Recipe `(R)` vs `v45` formal saddle expansion extended to `j = 25`; exact-edge tests of Lemmas P184, P185, P186, P187, P189, P191, P192, P194, P198, P199 and Corollary 50 (through `J = 15` at 180 dps); exact integers and `(L1)` to `n = 10 001`; adversarial near-zero checks (`n = 2528` for `W`, `n = 9496` for `c`) and `V₁(n)` floor emergence in `c(n) − C₂₀(n)`.
