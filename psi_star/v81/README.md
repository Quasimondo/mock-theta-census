# psi_star/v81: script of `docs/addendum-v81.md`

q-Borel sums for the equation with a parameter (Theorem 78); for the dual pair: the canonical solution G of v67 is the mean of the sums in the directions −1 and R, and the direction −R is the solution W − ¼s^h; the duality through the integrals at general z, direction by direction at the points of order two, and for the means.

Requirements: Python 3, mpmath; imports `psi_star/v72/cusp1.py` and `psi_star/v55/k1_below.py`.

| script | what it does | run time |
|---|---|---|
| `duality.py` | 30 digits. (1) The equation for the sum at three (B, s). For x = 0.3 − 0.6i and −0.4 − 0.7i: (2) g_ν − G on the lattice in the basis V₊, V₋ at four ν; ε(−1) + ε(R); ε(−R) + s^h(R)/8. (3) f_μ(z) against the integrals with g_ν at five general a, for the three pairs of directions and for the means; one control with general directions. | 2 min |

`run_log.txt` is the complete output.
