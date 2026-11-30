# psi_star/v58: scripts of `docs/addendum-v58.md`

The function Y of v57 (the mock partner in the free half of the sign-twist law below the axis) is the second-order mock theta function Y = R^{−1/8}·[¼μ(−R) − A(R)].

Requirements: Python 3, mpmath. Uses `../v57/w1_twist.py` (g₂, the period integral, the series t and s₀, V₊, V₋, and N, M by the formulas of v55, v56), which in turn uses `../v56`, `../v55`, `../v39`.

| script | what it does | run time |
|---|---|---|
| `y2_identify.py [a b c d e f g]` | (a) exact power series to q¹²⁰: μ(q) + 4A(−q) = (q;q²)⁵(q²;q²), U₀ − 2U₁ = μ; first terms of 4y and of the termwise images at 1/q; (b) the three transformation formulas quoted by McIntosh, at real and complex α; (c) Lemma P11: the period integral of g₂ as a Mordell integral, its symmetry, and McIntosh's K; (d) Theorem 39: the law of Y and its two halves; (e) the continued law of the sign-twist pair for the explicit q-series solution; (f) Corollary H: the false theta function below the axis; (g) a solution of the homogeneous law. 30 digits ((e): 22). | 15 s |
| `fit_search.py` | how the combination was found: the defect of the law for 22 single functions (second order, and S₀ … V₁, at ±R), and least-squares fits of μ(−R) with one weight-½ eta quotient of exponent −1/8. 25 digits. | 3 s |

`run_log.txt` is the complete output of `python3 y2_identify.py`; `fit_log.txt` that of `python3 fit_search.py`.
