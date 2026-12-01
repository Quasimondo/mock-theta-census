# psi_star/v84

Numerical checks for `docs/addendum-v84.md`: the q-Borel sums in every direction (the duality of v81–v83 for all directions, the law of the pair for all directions, and the behaviour at the cusp 1 that singles out the canonical solution).

Requires: Python 3 with mpmath. Uses `psi_star/v72/cusp1.py` (the canonical solution of the pair at a nome, the frames) and `psi_star/v55/k1_below.py` (the integrals J, I below the axis).

| file | content | time |
|---|---|---|
| `directions.py` | 30 digits. (1) Theorem 83: f_μ = c_a[J − I·g_ν(−T) + P⁻¹T·I·g_ν(−T/P²)] for μ = e^{2πiα}, ν = e^{2πiα/x} at three general α, three a, two x; and the control with ν = e^{−2πiα/x} (the control of v81), which fails. (2) Lemma P52: the constants ε(ν) and ĉ − c_Q·T_Q(−μ)² as values of S_B(ν) = Σ νBⁿ/(1 − νBⁿ)²; the change of base; the factor between the two sides. (3) Theorem 84: ε[β](u) = ρ₊·ε[β/u](−1/u) with ε computed from the Borel sums and the canonical solutions at the nomes e^{πiu} and e^{−πi/u}, at two u and five β (two general, three of order two). (4) Lemma P53 and Theorem 85 (b): Π⁶J/s^h = 𝔣₂(w)⁸/(𝔣(w)⁸ + 𝔣₁(w)⁸) at u = 1 − 1/w, the leading term of s^h, and the sizes of ¼Π⁶J and ¼s^h. | 4 min |
| `run_log.txt` | complete output of `directions.py` | |
