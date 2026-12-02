# psi_star/v74: scripts of `docs/addendum-v74.md`

W at the cusp R = −1 on the radius R = −e^{−ε}: the exact formula through the Fourier coefficients of a positive density (Theorem 68), the constant √2ϕ/5^{1/4} and the asymptotic series in ε with exact coefficients in ℚ(√5) (Theorem 69).

Requirements: Python 3, mpmath. `radial.py` imports `psi_star/v72/cusp1.py` (for W, 𝔐, the sums of tails; that file imports `psi_star/v55/k1_below.py` and `psi_star/v38/other.py`).

| script | what it does | run time |
|---|---|---|
| `laplace.py [K]` | the Laplace expansion at the golden-ratio saddle with exact arithmetic in ℚ(√5) (pairs of fractions): a_k and b_k for k ≤ K (default 12). `expansion(K)` is imported by `radial.py`. Numerical values are formed with 400 guard digits because the two parts of b_k cancel. | 0.6 s (K = 12), 45 s (K = 40) |
| `constant.py [K]` | added 2 Dec 2026: c_k = b_k(−11π²/30)ᵏ/Γ(k + ½) to k = K (default 60), its maximum, and estimates of the limit (least squares and two-point). Output in `constant_log.txt`. | 4 min |
| `radial.py [a b c d e f]` | (a) Theorem 68 at ε = 3, 2, 1. (b) W against 𝒞ρ̂₀ and the bound of the Corollary. (c) Lemma P42. (d) the partial sums of the series against W·e^{−π²/(20ε)}/C₀ at six ε, 40 digits. (e) the large-order behaviour of b_k. (f) 𝔱 on the same radius. | 5 min |

`run_log.txt` is the complete output of `python3 radial.py`; `laplace_log.txt` that of `python3 laplace.py 12`.
