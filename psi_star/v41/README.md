# Scripts of addendum v41 (the sign twist as two single sums: Theorem 31 and the two scalar laws)

Python 3; `t1_series.py` needs no external module, `t2_laws.py` needs mpmath and the folder `../v39`. Run from inside this folder. `run_log.txt` is the output of `python3 t1_series.py 300` followed by `python3 t2_laws.py` (2 seconds, then about 2 minutes at 20 digits).

- `t1_series.py [order]` (default 200): exact power series with Gaussian-integer coefficients.
  - the equations of U_j and of G(i·r^j), j = 0 … 5;
  - Theorem 31 (a): G(ir)·u − i·r·G(i)·v = Σ (−i)^j r^{j(j+1)/2} G(i·r^{j+1}) = 𝒯(−i);
  - Theorem 31 (b) at J = 0: G(i)·G(−ir) + G(ir)·G(−i) = 2;
  - Theorem 31 (c): the single sums for μ₊ and μ₋, A₁·A₃ + A₂·B₁ = 2, the formulas for u and v;
  - the symmetry of the two sign patterns under n → −1 − n;
  - the growth of μ₊ and μ₋, and μ₋ times and divided by simple infinite products.
- `t2_laws.py [digits]`: at three τ above the axis: the single sums against m_±·w, m_±·M = λ_±·m_±′, the laws μ_± = n_± + λ_±·μ_±(r̃), λ_±·λ_±′ = ±1, and μ₋ = ½(n₋ + λ₋·n₋′).
