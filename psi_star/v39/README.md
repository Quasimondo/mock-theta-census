# Scripts of addendum v39 (the sign twist at the fixed point z = −1, y = −q^{1/2}, on both sides of the real axis)

Python 3 with mpmath and numpy. Run from inside this folder. `run_log.txt` is the output of `python3 s1_twist.py` (about 3 minutes, 20 digits); `fit_log.txt` is the output of `python3 s2_fit.py` (about 1 minute).

- `s1_twist.py [a b] [digits]`
  - a: above the axis, three τ: the law w = N + M·w(r̃); trace and determinant of E = M·M′; the homogeneous solution D₊; the doubled law; the solvability condition; the solution w_c; the scalar f from both components and at −1/τ.
  - b: below the axis, three τ: trace and determinant of E; the solvability condition; w_c in the continued law; M·V(R̃) = ρ·V(R).
- `s2_fit.py`: exploratory least-squares fit of power-series solutions in R below the axis (degrees 4, 6, 8).
- `twist.py`: `uv` (the series), `NM` (the kernel integrals N and the matrix M of state integrals at a modulus in either half-plane), `nahm`, `Dplus`, `Vlow`.
- `other.py`: from v38 (only its dilogarithm and break points are used). `common.py`, `a1_formula.py`: from v30, unchanged.
