# Scripts of addendum v38 (the other side of the real axis: false theta functions from the kernel integrals)

Python 3 with mpmath and numpy. Run from inside this folder. `run_log.txt` is the output of `python3 o1_other.py` (about 12 minutes, 20 digits).

- `o1_other.py [a b c d] [digits]`
  - a: N(i) against v36; the solution G = (N(τ) + (−iτ)^{−1/2}·𝒮·N(−1/τ))/2 of the continued law at five τ below the axis against ½·Θ₁, −½·Θ₇.
  - b: N(τ) in double precision with Faddeev's integral for Φ_b against the 20-digit values (below the axis these use Φ_b(s) = 1/conj Φ_{b̄}(s̄)); N at two real points.
  - c: the other side of ψ₁, ψ₀: coefficients in Q = 1/q from eight points; the formula above the axis against the series; below the axis against −½·Q·B(Q²), −½·A(Q²).
  - d: the sine matrix of level 60 on the combinations u₁, u₇, against −𝒮; the search over sign patterns.
- `other.py`: `Nvec` (the kernel integrals of Theorem 28 at a modulus in either half-plane), `cfac`, `Gvec`, the characters `CH1`, `CH7`, `false_theta`, `LZ` (A and B), `psi_formula`, the series `phis`, `psis`.
- `fad.py`, `common.py`, `a1_formula.py`: from v30, unchanged.
