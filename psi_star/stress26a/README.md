# Stress test 26a: the circle method for OE(n) (v210–v213) and the constants

Brief: `docs/psi-star-stress-test-brief-v26a.md`. Report: `docs/psi-star-stress-test-v26a.md`.
Own code throughout: nothing from `psi_star/v210` … `v232`, `stress23c`, `stress24a`, `stress24b`, `stress25a`, or any
earlier stress folder. `p1_coeffs_note.py` reads the *printed numbers* of `psi_star/v45/run_log.txt` (data, not code).

| file | what |
|---|---|
| `coeffs26.py` | the recipes (R) (v190 §3) and (S) (v45, v213) modulo a prime: graded exponential in s = τ^{1/2} with polynomial coefficients in the Gaussian variable, then the Gaussian average; CRT and rational reconstruction |
| `oe26.py` | exact OE(n) and the coefficients R_k + iI_k of g_i up to N = 200 000 (26 primes below 2⁴⁰, strided prefix sums, CRT); checked against an fmpz_poly computation for n < 2000 and by R_k − I_k = (−1)^k OE(k) |
| `p1_coeffs.py` | Theorem 226: (R) against (S) for j < 170, both embeddings, 170 primes of 62 bits; the exact α_j, β_j ∈ ℚ(√5), ℚ(√−3) (two reconstructions agree); Corollary 76 parity. Writes `coeffs_a.pkl`, `coeffs_b.pkl` |
| `p1_coeffs_note.py` | the exact values against v45's printed α_j, β_j (j ≤ 14); the large-order rates |
| `p1_cor74.py` | Theorem 226 as an identity of rational functions, Corollary 74, Lemma P254, Corollary 76 at random points of 𝔽_p, j < 160 |
| `bessel26.py` | B_j(A, n), M_J(n), W_J(n); the arc integrals M\*(n), W\*(n) in closed form from the exact coefficients |
| `p1_thm225.py` | Theorem 225 at 23 values of n from 10³ to 10⁵ |
| `p1_arc.py` | Theorem 221, Theorems 222/224, Corollary 73 at n = 400 … 15 000 |
| `p2_remainders.py` | the constants K of Lemmas P243 (a), P250 (c), P271 (a), and the remainders of Lemmas P243 (b), P250 (c), P271 (b) against their bounds |

`run_all.sh` reruns everything (about 40 minutes on two cores). `run_log.txt` was assembled from the individual runs with
the same arguments. The `*.pkl` files are not committed; `oe26.py` and `p1_coeffs.py` regenerate them.
