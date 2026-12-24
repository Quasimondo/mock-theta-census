# Stress test 27: the statements Lean still assumes (certificates P362–P365, saddle lemmas, Theorem 183 (b), Theorem 2.4 near a = 0)

Brief: `docs/psi-star-stress-test-brief-v27.md`. Report: `docs/psi-star-stress-test-v27.md`.
Own code throughout. Nothing from `psi_star/v179`, `v182`, `v230` … `v232`, `v267` … `v270` (scripts), the paper's `anc/` and
`review/`, `stress23b`, `stress24a`, `stress24d`, `stress25d`, `stress26c` was run, imported or copied. The tables
`v267/contours.json`, `v268/contours2.json`, `v269/windows.json`, `v269/high.json`, `v270/z1.json` are read for the boxes of a and
the contour parameters (direction θ, η_L, case, h, ε); every contour point, every enclosure and every geometric condition is
computed here. `p2_P304.py` imports the exact procedure of `p2_P298.py` (same round).

| file | what |
|---|---|
| `cert27.py` | ball certifier (python-flint arb/acb, 80 bits): saddle W₀ with the square-root cut moved away from each box, V, V′, V″, D = V − V(w₀); core certificate via d²V″, pieces by mean-value enclosures in (u, a) with bisection, fixed points |
| `p1_P362.py` | Lemma P362 (v267), Lemma P364 (c) (v269, a ≥ 0.95), Lemma P365 (v270); `sweep`: the largest constant each certificate accepts |
| `p1_P363.py` | Lemma P363 (v268, a ∈ [0.05, 0.30]) and Lemma P364 (b) (the two windows; both versions of s₂); `sweep` |
| `p2_P298.py` | v230 Lemma P298 (a): the procedure of the proof exactly over ℚ[w, 1/w] (w = 1 + y/2) for j ≤ 20; independently T_j at the conjugate saddle from the functions themselves (Cauchy sums, 110 digits, two settings); rationality, β₁ at y = e^{2πi/3}, (b), (c) |
| `p2_P304.py` | v232 Lemma P304 (b): the graph of P303, the pieces of Γ, H on the exit line, Lemma P241 (a); the path integral against g₁; ε₁ and the whole formula against their bounds at nine τ |
| `p3_thm183.py` | v179 Theorem 183 (b): |c_{j,j′}|/t^{k(j)+k(j′)} at N = 4, 6, t = 10⁻², 10⁻³, 10⁻⁴, five forms; the limits at q = ζ |
| `p4_thm24.py` | the paper's Theorem 2.4 at a = 0.002, 0.005, 0.01, X = 50 … 1600 (I((a−1)/b) over the contour 𝖢 of §8.1); `validate`: a = 0.3, 0.1 |

`run_all.sh` reruns everything (about 2 hours; `p2_P304.py` is most of it); `run_log.txt` was assembled from the individual runs.
