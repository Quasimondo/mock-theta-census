# Stress test 25d: the z-family paper (Part I) at the edges, Section 11, and v233

Brief: `docs/psi-star-stress-test-brief-v25d.md`. Report: `docs/psi-star-stress-test-v25d.md`.
Own code throughout: nothing from `psi_star/v231` … `v246`, `census3/psi1_amp.py`, the paper's `anc/` and `review/`,
`psi_star/stress24c`, `stress24d`, and nothing from earlier stress folders.

| file | what |
|---|---|
| `zlib25.py` | Faddeev's function Λ = log Φ_b (trapezoid rule on Im s = ½, functional equation for large Im w; at real x = 1/X, X ≥ 10, the residue series for Re w ≤ −3 and the inversion relation for Re w ≥ 3); the paper's contour 𝖢 (C1…C5, closed-form erfc tail on C1) for I((a−1)/b), the horizontal line through w₁ for I(a/b), L for J; the finite sum F(z; e^{2πi/X}) of Theorem 2.4 at 30 + X/3 digits |
| `p0_faddeev.py` | Λ against the product formula at complex x; \|Φ_b\| = 1, inversion relation, series against core at X = 10, 100, 400 |
| `p1_complex.py` | Theorem 2.2 (H form against the double series); Theorem 2.3 (ii) at complex x, a = 0.02, 0.05, 0.95, 0.98, arg x = π/12, π/6, π/3, \|x\| = 0.3 … 0.01 (via the bilinear form) |
| `p1_edge.py` | Theorem 2.5 at a = 0.01, 0.02, 0.05, 0.95, 0.98, X = 10 … 400; every row checked against Theorem 2.4 |
| `p1_edge_large.py` | the same at a = 0.01, 0.02, 0.05 up to X = 1600, with ρ₁ complex |
| `p1_edge_bump.py` | the bump of X\|ρ₁\| near a = 0: (ρ₁ − (e^{t/6} − 1))/(W e^{−2κ}) |
| `p1_sec11.py` | Theorems 2.1 (both formulas), 2.2, 2.6 (i)–(iii) at three new complex points, all integrals by quadrature along L |
| `p2_v233.py` | v233 Theorem 244 and the table of Lemma P307 (in modulus) at m = 3, 5, 7, 9, 15, 25, all h; the bounded cases against −f₁/2, −f₀/2 |

`run_all.sh` reruns everything (about 75 minutes on two cores). `run_log.txt` was assembled from the individual runs
(same scripts, same arguments); NumPy overflow warnings from the discarded branch of `np.where` in the kernel were
removed from it (the `np.seterr` line in `zlib25.py`, added afterwards, silences them; values are unchanged).
