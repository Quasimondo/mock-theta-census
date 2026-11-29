# Scripts of addendum v47 (the relation to Folsom–Males–Rolen–Storzer; the theta-weighted sums of OE(n))

Python 3 with mpmath; `c1_theta.py` also uses `../v44/o1_coeffs.py` and `../v45/formal.py`. Run from inside this folder. `run_log.txt` is the output of `python3 f1_fmrs.py` followed by `python3 c1_theta.py` (5 seconds).

- `gen.py`: module. The formal saddle-point expansion for Σ_k s^k 𝒬^{Ak²/2+Bk}/Π_f (c_f 𝒬^{a_f};𝒬)_k, numeric (the exact program of v45 covers one factor).
- `f1_fmrs.py`: (1) the coefficients of v45 from `gen.py`; (2) the constants of Theorem 1.2 (3) of arXiv:2305.16654v5: exponents, leading constants γ^±, and the coefficients of z and z².
- `c1_theta.py`: c(n) = Σ_j (−1)^j OE(n − j²) exactly; against the prediction C(n) (15 terms, 1 term, leading cosine form); Ramanujan's identity c(n) = (−1)ⁿV₁(n) − 2p(n); p(n) against −C(n)/2; c(n) − C(n) against (−1)ⁿV₁(n); V₁(n) against the main term of Theorem 1.3 of the paper.
