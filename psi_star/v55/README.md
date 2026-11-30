# psi_star/v55: scripts of `docs/addendum-v55.md`

The kernel integral J and the state integral I of the type y = −q below the real axis, for general z = e^{2πia}: an exact evaluation by Rogers–Ramanujan-type sums in Q = 1/q, series in P = 1/p, and two Mordell integrals in the Jacobi variable a.

Requirements: Python 3, mpmath. Uses `../v38/other.py` (Faddeev's dilogarithm below the axis by unitarity, and the line of integration of v38).

| script | what it does | run time |
|---|---|---|
| `k1_below.py [p f m e j c]` | (p) the product formula of Φ_b below the axis against the continuation of v38; (f) the two partial fraction expansions; (m) the two rules for the Mordell integral μ; (e) Lemmas P9, P10; (j) Theorem 37: J and I by quadrature against the formulas at six (x, a), among them a = 1, ½, 1 + x and complex a; (c) the classical point a = 1: the pure powers of Proposition M, the cancellation of μ(½), and the power-series identity to q²⁰⁰. 22 digits. | 8 min |

`run_log.txt` is the complete output of `python3 k1_below.py`. The class `Below(x)` holds all ingredients (`J_formula`, `I_formula`, `J_direct`).

Numerical notes: the Mordell integrals μ(c) are computed by quadrature on the real line and cached; the sums over k (P-side) and j (Q-side) are truncated at 40 and 30 terms, far beyond the precision used.
