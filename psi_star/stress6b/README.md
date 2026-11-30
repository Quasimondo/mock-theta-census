# Stress test, round 6b (brief `docs/psi-star-stress-test-brief-v6b.md`)

Own code only. Nothing from `psi_star/v38`, `v45/formal.py`, `v48/roots.py`, `v50/habiro_lib.py` or `v49`–`v66`
(including the other instance's check scripts there) is imported or read for numbers. Reused: my own round-4 code in
`psi_star/stress4/` (kernel and state integrals by quadrature, Φ_b, and `h_block.NM`, the matrix N, M of the sign-twist law
of v39 from those quadratures).

Requirements: Python 3, mpmath (and python-flint, used by the round-4 quadrature). No random sampling; all points are fixed.

| script | block | what |
|---|---|---|
| `core.py` | – | V±, the tails t = 𝔗_ε′ and s₀ = 𝔗_ε, 𝔪(q) = m(1, q, −1) (Lambert series), m(x, q, z) of Hickerson–Mortenson, McIntosh's μ and A, g₂ with its S-law near the cusp, Π₂ by quadrature; N, M from round 4 |
| `sign.py a, b, c` | P1 | at 25 τ below the axis with N, M from the round-4 quadratures: the eigen-relations, ρ₋ρ₋′ = −1, S1 (Theorem 45), n₋ (Theorem 41), Observation T, S2 (v57, Theorem 52) with Π₂, Theorem 50 (G with 𝔪), the same with Theorem 39's Y, and the principal power as a control |
| `sign.py d` | P1 | 8 points near the real axis, where the round-4 lines are too long: N, M from my Theorems 37, 38 (`thm3738.py`) |
| `thm47.py` | P1 | v64: Step A for general z (also near p^ℤ), Step B, Lemma P19 near the poles of a, a(−1/p) − a(−1), Theorem 47 |
| `p2.py a, b, f` | P1 | Theorems 51, 49 near the real axis, small and large \|u\|, \|Re u\| > 1; the worst points again at 40 digits |
| `p2.py c` | P2 | (L), (L1), (L3) at 14 α, including \|α\| = 0.05 and 40 and arg α = ±1.45, ±1.5 |
| `p2.py d` | P2 | Corollary H below the axis on both sides of the imaginary axis, N₂ continued across the positive real axis (turned ray, and period integral with the root continued by hand) |
| `p2.py e` | P2 | the homogeneous solution h of v58 §2, and Y + h in the sign-twist law |
| `thm3738.py 37, 37b` | P3 | Theorem 37 (J and I) and Corollary F against quadrature along b·L\*, at a near ℤ + ℤx and ½ + ℤ + ℤx, large \|a\|, \|x\| small and large, Im x near 0 |
| `thm3738.py 38, 38b` | P3 | Theorem 38 and Corollary E with κ̂ from −0.49 to 1.49; refined quadrature at the ends of the range |
| (name) | – | `thm3738.py` is named so as not to clash with `stress4/p3.py`, which is on the path; `sign.py d` imports it |
| `run_all.sh` | – | runs everything and writes `run_log.txt` |

Conventions: R = e^{−πiτ}, P = R̃ = e^{πi/τ}, R^α = e^{−πiατ}, P^α = e^{πiα/τ} (v59's convention); c(τ) = e^{πi/4}τ^{−1/2}
principal. Precision: 20 digits for the sign-twist law (the round-4 quadratures), 25–40 elsewhere.
