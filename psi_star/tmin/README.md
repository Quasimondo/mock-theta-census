# psi_star/tmin: scripts of `docs/related-tmin.md`

The z-family compared with the minimal theory T_min (U(1) Chern–Simons theory at level −3/2 with one chiral multiplet).

Requirements: Python 3; mpmath for `bilateral.py`.

| script | what it does | run time |
|---|---|---|
| `index_tmin.py [order]` | The superconformal index of T_min from formula (3.7) of arXiv:2103.09283, expanded exactly (rational exponents, integer coefficients) to the given order in q (default 6; the log is for 12). Controls: the terms printed in the paper at ν = 0, ±1; the η⁰ part at ν = 0 against G₀ of the figure-eight knot; the constant term of the square against the index of 4₁ at (0, 0). | 2 s at order 12 |
| `bilateral.py` | 30 digits: the bilateral sum Σ_{n∈ℤ} zⁿq^{n(n+1)/2}(y;q)ₙ in its two forms; its homogeneous q-difference equation at y = −q against the inhomogeneous one of 𝔉; y = −q, z = 1: ψ₁ + ½f₁; y → 1: the Rogers–Ramanujan sum. | 2 s |

`index_tmin_log.txt`, `bilateral_log.txt`: complete output.
