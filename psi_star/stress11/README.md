# Stress test, round 11 (brief `docs/psi-star-stress-test-brief-v11.md`)

Own code only. Nothing from `psi_star/v85`–`v96` (including the other instance's `v96/check_v93_96.py`), `v55`, `v24`, `v35`,
nor from `v38`, `v45/formal.py`, `v48/roots.py`, `v50/habiro_lib.py`, `v49`–`v84`, `psi_star/resurgence/`, is imported or read
for numbers. Reused, my own code of earlier rounds:
- `stress4/core4.py`: kernel integral J and state integral I above the axis (round 4 quadratures);
- `stress6b/thm3738.py`: Theorems 37, 38 below the axis (series route) and the direct line quadrature `quad_line`;
- `stress10/law_up.py`: B0 above the axis, the member series, Theorem Y conventions.

Requirements: Python 3, mpmath, python-flint (round-4 quadratures). No random sampling; all points are fixed.

| script | what |
|---|---|
| `maass11.py a` | exact integer series to Q⁴⁰⁰: cone sums 2P₁, 2P₃ against the double sums (M8, M9); Zwegers' lattice sums with ρ_A, ρ_A^⊥ against q^{11/60}𝒢(−1;q), q^{59/60}𝒢(−q;q) and the cone sums (Lemma P74 (iii), (iv)) to \|m\| = 118 |
| `maass11.py b` | Theorem 98: U(−1/τ) = N·U(τ) and the T-relation from K₀ series with coefficients from the q-series and the double sums (40 digits), six τ, one with v = 0.6; control with the other sign of the negative halves |
| `maass11.py c` | û_a = 0 for a₁ or a₂ ∈ ½ + ℤ from the lattice definition (exact rational weights) |
| `law11.py a` | Theorem 101: I(0), I(1/b), I(b), I(b + 1/b) against Proposition M, above (round 4) and below (round 6, two routes); relation (R) at generic v |
| `law11.py b` | Theorem 100 with ℬ₀′(½) by Cauchy's formula (radius 0.02 with 16 nodes, 0.05 with 24 nodes) |
| `law11.py c` | Theorem 102 (a) above the axis, \|x\| from 0.30 to 2.92, Re x of both signs |
| `law11.py d i j` | Theorem 102 (b) / Corollary 3 below the axis: ψ from round 6's integrals against −f + x⁻¹N·f(−1/x) (cone sums); control +f; Lemma P70 (points i … j−1) |
| `cut11.py` | Corollary 3 near the real axis with q-series only: continuity across the positive axis; extrapolation from above with node halving; the cut (−∞, 0] |
| `run_all.sh`, `merge.sh` | run everything into `logs/`; merge into `run_log.txt` |
