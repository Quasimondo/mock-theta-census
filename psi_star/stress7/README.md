# Stress test, round 7 (brief `docs/psi-star-stress-test-brief-v7.md`)

Own code only. Nothing from `psi_star/v38`, `v45/formal.py`, `v48/roots.py`, `v50/habiro_lib.py` or `v49`–`v69`
(including the other instance's check scripts there). Reused: my own code of rounds 4, 6, 6b (`stress4/` kernel and
state integrals and N, M of the sign twist; `stress6/` period integrals P(τ) and N₃; `stress6b/` tails, 𝔪, V±, Theorems
37, 38).

Requirements: Python 3, mpmath (python-flint for the round-4 quadratures). No random sampling; all points are fixed.

| script | block | what |
|---|---|---|
| `core7.py` | – | Weber's functions with v68's branch convention (𝔣^a through the sum of principal logarithms of the factors), θ₃, χ₀, Z, s^h, y_{λ,σ}, W, ω, φ₀, φ₁, ρ₊, the Rogers–Ramanujan generators of v69 (D by numerical differentiation) |
| `law.py a` | P1 | homogeneous laws for E(Z)s^h (E = Z⁷, e^{3Z}, cos 5Z, Z¹² − 7Z³ + 1) and y_{λ,σ}, \|Re u\| up to 7, Im u down to 0.03; principal-power control |
| `law.py b` | P1 | the full sign-twist law for W + E(Z)s^h with N, M from the round-4 quadratures |
| `law.py c, d` | P1 | Corollaries I, J: Ŷ + E(Z)𝔣³θ₃χ₀ in Theorem 51's law (own N₂), F₃₃ + E(Z)θ₃χ₀𝔣^{−16} in (W3) (own N₃) |
| `law.py e` | P1 | v69: (H) for E₁(Z)u + E₂(Z)Zũ, and Theorem 28 (i) for Φ̃ + those with my round-6 period integral |
| `growth.py a, e` | P1 | radial growth ε·log\|f\| toward eight boundary points for W, 𝔪(−R), ω(−R), φ₀; \|W\|/(¼\|ρ₊\|) at R → +1; the radius to −1 down to y = 0.003 |
| `growth.py b` | P1 | the bounds of Lemma P27, Corollaries I, J, Theorem 58 (a) on full circles \|R\| = 0.8 … 0.98 (120 angles) |
| `growth.py c, d, f` | P1 | the cusp 1: Lemma P28's inequality at Im w = 1 for all Re w; Theorem 55 (c)'s constant; Z^d s^h against the predicted rate on and off the radius; Lemma P30's constants |
| `far.py` | P4 | the sign-twist law at \|τ\| > 10 near the axis (N, M from my Theorems 37, 38 of round 6b) |
| `run_all.sh`, `merge.sh` | – | run everything; merge the outputs into `run_log.txt` |
