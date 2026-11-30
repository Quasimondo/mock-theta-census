# psi_star/v52: scripts of `docs/addendum-v52.md`

Observation F2 of v38 as a theorem: below the real axis ψ₀, ψ₁ become −½A(Q²), −½Q·B(Q²). The kernel integrals of the type y = −q are, below the axis, the period integral of the theta pair g^{AB} on its second sheet.

Requirements: Python 3, mpmath, sympy. Uses `../v38/other.py` (Faddeev's dilogarithm below the axis, the characters).

| script | what it does | run time |
|---|---|---|
| `f2_other.py [f g m y]` | (f) the finite identity (F3), exactly in ℚ(e^{2πi/240}); (g) Lemma P4, the law of g^{AB} under z → −4/z, both sides by their series; (m) Lemma P5: M = (M₁, M₀) from the kernel integrals against the period-integral form, one x above and three below the axis; (y) the last step of Theorem 34 at five x below the axis. 22 digits. | 2 min |

`run_log.txt` is the complete output of `python3 f2_other.py`.

Numerical notes: g^{AB} is evaluated by its series for |z| ≥ 2 and through Lemma P4 for |z| < 2 (part (g) tests the lemma with the series on both sides). The segment integral Y uses the substitution z = −(1 − s²)τ′, which removes the square-root singularity at the end point.
