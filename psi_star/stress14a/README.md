# Stress test, round 14a (brief `docs/psi-star-stress-test-brief-v14a.md`)

Own code only; nothing from `psi_star/v109` … `v127` (check scripts included). Φ_b, ω, the blocks and the closed form of Theorem 120 are written anew in `core14a.py` from the text of v110, v118, v120. Requirements: Python 3, mpmath, python-flint (arb for the constants). No random sampling. `./run_all.sh` writes `run_log.txt` and `constants.md` (about 6 minutes).

| script | what |
|---|---|
| `core14a.py` | Φ_b = N/D (product formula), F, the closed form of Theorem 120, ω and its even/odd parts, the blocks A_c, B_c, M_c, N_c |
| `t120.py` | a the inversion relation of Φ_b; b Theorem 120 on C(y₀; θ₁, θ₂) at six new (x, u) (arg x = 1°, 1.7°; \|u\| = 4; 80°; \|x\| = 1.2; \|x\| = 0.05), control Y → −Y, contour–pole distance; c on Γ(δ₁, δ₂) at three x (the 1° case: decay too slow, not integrated) |
| `t122.py` | a Theorems 122, 123: M_c, N_c for c ∈ {−0.2/\|t\|, −1, 0, 0.7, 2}, arg x ∈ {0.3°, 1°, 10°, 26.5°}, \|t\| = 0.4 … 0.05, the O(\|t\|) constant, control A_c alone; b Corollaries 12, 13 (n = −1, 0, 3, 10); c Lemma P99 (i) at 15 (p, Y), (iii) at 9 points; d Lemma P102 (ii) bounds for −0.2/\|t\| ≤ c ≤ 0 |
| `p90.py` | Lemma P90: a (i) on 2688 (q, v); b (ii) along 14 rays, h(R) = log\|F\| + c₁R² + 2 log ρ; c δ ≥ c·ρ in region (b) |
| `const14a.py` | the constants of Theorems 122, 123, Step 4 (b), Lemma P102 (ii) in ball arithmetic → `constants.md` |
| `readcheck.py` | single steps met in reading: poles in w, V and V″ at the saddles, the roots, the functional equation and \|ξ²\|, the prefactors |
