# Stress test, round 15b (brief `docs/psi-star-stress-test-brief-v15b.md`)

Own code only; nothing from `psi_star/v108` … `v127`. Reused: my round 14a core (Φ_b, F, ω, the closed form of Theorem 120). Requirements: Python 3, mpmath. `./run_all.sh` writes `run_log.txt` (about 8 minutes).

| script | what |
|---|---|
| `t121.py a` | Lemma P91 (i) (the equation) and (iii) (the lattice values, against the double sums of Theorem 94 (b)) for the three solutions of k = 1 off the lattice, at two x |
| `t121.py b` | Theorem 121 on Γ(δ₁, δ₂) at two x (arg x = 53°, 30°), k = 1, 2, 3: the integral of F·G_k against ℛ(u) + 𝒞_k(u), 𝒞_k by residues on small circles |
| `p92.py` | Lemma P92 (i), (ii) at three x |

The three solutions are G^(k) = 𝒰_{μ_k} (Theorem 92 of v90, tested in round 15a), with K, R_μ, K₁ of v89 summed through the quasi-periodicity of θ₁.
