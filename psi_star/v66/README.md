# psi_star/v66: script of `docs/addendum-v66.md`

The second Mordell law (Theorem 51: Theorem 39 (III) of v58 without the literature) and Observation S2 of v57 in its original wording (Theorem 52). The script checks every step numerically.

Requirements: Python 3, mpmath; for part (b) `../v57/w1_twist.py` (with `../v56`, `../v55`, `../v39`).

| script | what it does | run time |
|---|---|---|
| `second_law.py [a b]` | (a) 30 digits at three u: Lemma P23 (the two relations of the integral K), Lemma P24 and its Corollary (the shifts of the Appell-type sums), the theta transformation (J″), Proposition M₂ at five w (one next to a pole of the two sums), Theorem 51. The differences that involve K are limited by the quadrature (10⁻²⁶ to 10⁻³¹). (b) 22 digits at three τ: Theorem 52 with the kernel integrals of v57. | (a) 5 s, (b) 6 s |

`run_log.txt` is the complete output of `python3 second_law.py`.
