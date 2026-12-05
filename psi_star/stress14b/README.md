# Stress test, round 14b (brief `docs/psi-star-stress-test-brief-v14b.md`)

Own code only; nothing from `psi_star/v85` … `v99`. Reused, my own code of earlier rounds: `stress13c/vec13.py` (the lattice sums of the vector U_k, terms()), `stress13d/lp.py` (exact Gaussian binomials). F₁, F₃ are built from BLR (1.1), (1.4) as quoted in v101, with χ_i = [ℓ > i]; (P) of v99 checks this exactly. Requirements: Python 3, numpy, mpmath, python-flint. No random sampling. `./run_all.sh` writes `run_log.txt` (about 3 minutes).

| script | what |
|---|---|
| `cor6.py a` | (P) of v99 exactly to q¹²⁰ for k = 1, 2, 3, all ℓ, F₁ and F₃ (12 identities) |
| `cor6.py b` | Corollary 6 for k = 2, 3: Q^{Q(a)}N_a^−(Q) → −F₁(ζ⁻¹), +F₃(ζ⁻¹) at ζ = −1, i, e(1/3), e(1/5), e(2/7), radially and along arg = 0.6 (non-tangential); Richardson orders 5–7 in s = s₀/1.3ʲ, s₀ = 0.03/(N²(2k+1)) |
| `cor6.py c` | Theorem 104 (k = 1): limits from below and from above at x₀ = 0, ½, ⅓, 2/5, −3/7, 5/8 |
| `cor6.py d` | Lemma P76: radial limits of 𝒢(−qʲ; q), j = 0, 1, at ten roots of unity |
| `exp106.py` | Theorems 106, 109: the residues r_m(s) = (v(s) − Σ_{d<m} c_d s^d)/s^m against c_m, m = 0 … 4, six cases (k = 1, 2; F₁, F₃; ζ = 1, −1, e(1/3), i) |
| `run_all.sh`, `run_log.txt` | everything; complete output |
