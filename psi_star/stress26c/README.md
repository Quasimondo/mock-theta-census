# Stress test 26c: v243 (Theorems 261, 262, Lemma P328) and the paper Part I at the edges

Brief: `docs/psi-star-stress-test-brief-v26c.md`. Report: `docs/psi-star-stress-test-v26c.md`.
Own code throughout: nothing from `psi_star/v231` … `v246`, the paper's `anc/` and `review/`, `psi_star/stress24c`,
`stress24d`, `stress25c`, `stress25d` (my own code of rounds 25c, 25d was not reused either; Faddeev's function and the
integrals were written again).

| file | what |
|---|---|
| `zw.py` | polynomials over ℤ[ω₃] as pairs of fmpz_poly |
| `pade262.py` | v243 Lemma P328 (b): Q_M, P_M, B_{M,k}, A_{M,k} for F_c(z; Q) from the closed forms; the divisors of Theorem 262 |
| `p1_thm262.py` | Lemma P328 (c) (exact Φ_d-valuations against the bounds; control without resonance) and Theorem 262 (g_M ∣ B, A; the full gcd; degrees), M ≤ 36 |
| `p1_forms262.py` | Theorem 262 / 261 (f): the linear forms at b = 2, −2, 3, −3, −5, −7, exactly (b^D B(1/b) as integers); Rogers–Fine forms |
| `p1_cert261.py` | Theorem 261 (a)–(e): interval certificate (arb) of the global minimum of μ(κ); C(κ) against a direct count at M = 4000 |
| `p1_neg261.py` | Theorem 261 (f) for (a) Euler's product and (b) σ\* at negative bases, with the linear forms of v239 Lemma P320 |
| `fad26.py`, `zcommon26.py` | Faddeev's function at x = 1/X (Faddeev's integral, functional equation, residue series, inversion), the integrals I, J on lines; P, Π, the finite sum of Theorem 2.4 |
| `p0_fad26.py`, `p0_thm24.py` | checks of fad26; Theorem 2.4 reproduced with all three integrals computed (X ≤ 80) |
| `p1_edge26.py` | Theorem 2.5 at a = 0.002, 0.005 (X ≤ 4000) and a = 0.95, 0.98 (X ≤ 1600), with Π(1 + ρ₁) from Theorem 2.4 |
| `p1_thm23.py` | Theorem 2.3 (ii) at complex x, ∣x∣ down to 0.002, via the bilinear form of Theorem 2.2 |

`run_all.sh` reruns everything (about 20 minutes). `run_log.txt` was assembled from the individual runs.
