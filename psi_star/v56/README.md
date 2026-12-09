# psi_star/v56: scripts of `docs/addendum-v56.md`

The kernel integral of the family with two Jacobi variables (general y = −q·e^{2πic₀}) below the real axis: Theorem 38, the extension of Theorem 37 of v55; the kernel integral through state integrals; the classical point of (φ₀, φ₁) as a test.

Requirements: Python 3, mpmath. Uses `../v55/k1_below.py` (class `Below`) and `../v38/other.py` (the kernel integrals N(τ) of v38, the false theta series).

| script | what it does | run time |
|---|---|---|
| `y1_below.py [a b c d]` | (a) Theorem 38 against quadrature at seven points: y = −q, y = −q^{1/2} (two), y = q^{1/2} (two), generic c₀ (two); (b) N(τ) of the pair (φ₀, φ₁) from the formula of Theorem 38 against the kernel integrals of v38 and against the false theta form of v51, two τ; (c) the kernel integral with both Mordell integrals replaced through state integrals; (d) the relation between I((a−1)/b) and I(a/b). 22 digits. | 12 min |

`run_log.txt` is the complete output of `python3 y1_below.py`. The class `BelowY(x, c0)` has `Jy_direct` (quadrature on the line L\* + iη with the product formula of Φ_b below the axis), `Jy_formula` (Theorem 38) and `Jy_states` (the Corollary).

- `check_further_v55_56.py` (Claude Opus, 9 Dec 2026): further check of Lemmas P9, P10 (v55), Corollaries E, F (v56); output in `check_further_v55_56_log.txt`.
