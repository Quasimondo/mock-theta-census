# psi_star/v57: scripts of `docs/addendum-v57.md`

The sign twist at the fixed point (the pair u, v of v39) below the real axis, with the explicit entries of v55, v56: the rigid half is an explicit series, the free half is the mock partner of a false theta function.

Requirements: Python 3, mpmath. Uses `../v56/y1_below.py`, `../v55/k1_below.py` (the formulas of Theorems 37, 38) and `../v39/twist.py` (the Nahm-type sums and, with `quad`, the kernel integrals by quadrature).

| script | what it does | run time |
|---|---|---|
| `w1_twist.py [p e r m f s] [quad]` | (p) the product formulas for A₁, A₀ and A₁B₀ + A₀B₁ = 2 as exact power series to R¹²⁰; (e) the two eigen-relations of M and E² = 1; (r) the rigid half: N + M·N′ = t(R)·V₋(R); (m) the Mordell integrals of N lie along V₊; (f) the free half against the period integral of g₂; (s) the law for the explicit solution with the non-holomorphic Y. Three τ; with `quad` a fourth run at τ = 0.3 − 0.6i with N, M from the quadratures of v39. 22 digits. | 12 min with `quad` |

`run_log.txt` is the complete output of `python3 w1_twist.py p e r m f s quad`.

How the series t(R) was found: the V₋-component of N + M·N′ was sampled at 32 points of one period on the line Im τ = −0.55, its Fourier coefficients were integers to about R¹⁷, and they matched the tails of the termwise image of μ₊ (v41) under r → 1/R. The check in (r) is then to full precision.
