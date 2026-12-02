# psi_star/v89

Scripts for `docs/addendum-v89.md`: the member y = q below the axis as the limit c₀ → ½ of Theorem 89 of v88.

- `limit_q.py` (mpmath, 30 digits, 22 minutes), output `run_log.txt`:
  1. Lemma P61: the sums of neighbouring members;
  2. the parts R_μ, K₁ of the sums at E = −1; the regularised sums 𝒢̃_μ, 𝒰_μ and the equation of the member; the finite part of the family; the poles;
  3. Theorem 90: 𝒢̃_μ = 𝒢̃_{1/μ}, 𝒢̃_μ − 𝒢̃_μ′ = [S(μ′) − S(μ)]n/J, the closed form of μ∂_μR_μ;
  4. Theorem 91: R^Q_μ = x·L_h[R^P_ν], 𝒰^Q_μ = L[𝒰^P_ν], 𝒢̃^Q_μ = L[𝒢̃^P_ν] with ν = e^{2πiα/x}, and the control ν → 1/ν; ℬ₀(½) = 0 (Lemma P63). ℬ₀′(½) by the trapezoidal rule on a circle around c₀ = ½;
  5. Observation M7: Ĝ_d of v86 = 𝒰_μ + τ(d)R_μ, and Ĝ^{(k)} = 𝒰_{μ_k} for the three sets of v86.
- `flat_q.py` (1 minute), output `flat_log.txt`: Theorem 91 (c): the image of the flat solution, and S_Q(μ) − S_{P²}(ν)/x² = i/(2πx).

Uses `psi_star/v56/y1_below.py` and `psi_star/v55/k1_below.py` for the integrals below the axis (Theorems 38, 37). The sums, their parts at E = −1 (class `Reg`) and the solutions of v86 (class `Side`, rewritten from the formulas of v86) are computed here.

Run: `python3 limit_q.py > run_log.txt; python3 flat_q.py > flat_log.txt`.
