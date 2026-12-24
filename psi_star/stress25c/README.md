# Stress test round 25c

Brief: `docs/psi-star-stress-test-brief-v25c.md`. Report: `docs/psi-star-stress-test-v25c.md`.

Own code only. Nothing from `psi_star/v238` … `v243` was imported, copied or opened. Tools: python-flint (fmpz_poly, nmod_poly), mpmath, numpy. Fixed seed 25.

| script | block | time |
|---|---|---|
| `pade.py` | library: the Padé data of Lemmas P320–P322 (G_a) and P323 (H_{u0}) as integer polynomials; the claimed cyclotomic divisors; content and valuations | — |
| `p1_pade.py 60 24` | Theorems 252–257, 261 (e): the Padé identities exactly at random rational points (M ≤ 20); g_M ∣ A_M, B_M and deg ≤ D for M ≤ 60; the extra common content at M = 10…60; the linear forms at b = 2, 3, 5, 7 for M ≤ 24 computed directly (nonvanishing, normalised sizes, finite-M exponents); the constants recomputed | ~65 min |
| `p1_g3.py 24` | v238 Theorem 250 modulo primes (m ≤ 24); radial limits of g₃ at k ≤ 12 for six families (Theorem 251, Corollary 103, v242 Theorem 260) | ~1.5 h |
| `p1_cor102.py` | v238 Corollary 102 (3.1)–(3.3) modulo primes, and the misprint of Conjecture 2.8 | seconds |

`./run_all.sh` writes `run_log.txt`.
