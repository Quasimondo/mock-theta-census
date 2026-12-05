# Stress test, round 13c (brief `docs/psi-star-stress-test-brief-v13c.md`)

Own code only; nothing from `psi_star/v94`–`v99`. Requirements: Python 3, mpmath. Random points with fixed seeds (1305, 7).

| script | what |
|---|---|
| `vec13.py a` | Theorem 108 for k = 2, 3: the K₀-series of all components from my own lattice enumeration (weights 1, ½, 0 of Lemma P79), U(−1/τ) = W_kU(τ), U(τ+1) = D_kU(τ) at five τ; W² = 1; controls (sin, D flipped, weight 1 on the boundary) |
| `vec13.py b` | the eigenvalue ¼ by an eighth-order Laplacian at 50 digits |
| `vec13.py c` | Lemma P79 (ii) at random rational a, and the vanishing on a₁ or a₂ ∈ ½ + ℤ |
| `run_all.sh` | runs all into `logs/` and writes `run_log.txt` |
