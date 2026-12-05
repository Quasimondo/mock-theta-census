# Stress test, round 14c (brief `docs/psi-star-stress-test-brief-v14c.md`)

Own code only; nothing from `psi_star/v101` … `v108`, `v125`, `v128`, `v131` … `v141`. Reused, my own code of round 13d (`stress13d/`: Laurent polynomials, the sums K, J, K°, the sequences of Theorems 131–134, the terms of the rule built from v101). Requirements: Python 3, python-flint. `./run_all.sh` writes `run_log.txt` (about 1.5 minutes).

| script | what |
|---|---|
| `t136.py a` | summability (Theorem 136 (a)): for N = 50, 100, 200 the largest s whose rule terms reach below Q^N, against Lemma P113 (a) |
| `t136.py c` | Observation M28 (a) for all sixteen series to Q¹⁰⁰⁰, (b) det = Q⁻¹ to Q⁶⁰⁰, control; Theorem 136 (d) minors |
| `t136.py b` | the collapse of Theorem 136 (c): for every κ < 60, Σ_s T_ℓ[s, κ] from the rule against h_κ(ℓ) from the sixteen Λ's, to Q²⁰⁰, ℓ = 1 … 4 |
