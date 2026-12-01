# psi_star/v77: script of `docs/addendum-v77.md`

The sums with the signed weights: m(1, q, −z) as a mock constant plus an elliptic function (Theorem 74); the canonical other side of f₁\*, f₀\* as Laurent coefficients of a theta quotient, with an explicit formula in the Rogers–Ramanujan sums (Theorem 75).

Requirements: Python 3; mpmath for part b. Part a needs no library.

| script | what it does | run time |
|---|---|---|
| `signed.py [a b] [order]` | (a) exact power series with rational coefficients to q⁴⁰ (default): Ψ̂_i from the definitions against the formula of Theorem 75 (c) for i = 0 … 3; −Ψ̂₀/(−q;q)∞ and Ψ̂₁/(−q;q)∞ against the coefficients of 2Ψ₁ and 2Ψ₀/Q printed in v72; integrality. (b) 30 digits at three (q, z), one outside the annulus: m(1, q, −1) = 𝔪(q); Theorem 74 (b); the constant of Theorem 75 as a mean, in both forms; the Laurent series of T. | 1 s |

`run_log.txt` is the complete output of `python3 signed.py`.
