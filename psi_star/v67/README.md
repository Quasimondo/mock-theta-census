# psi_star/v67: script of `docs/addendum-v67.md`

All solutions of the continued law of the sign twist below the axis (Theorem 53) and the one of slowest growth (Theorem 54).

Requirements: Python 3, mpmath; for part (b) `../v57/w1_twist.py` (with `../v56`, `../v55`, `../v39`).

| script | what it does | run time |
|---|---|---|
| `canonical.py [a b]` | (a) 30 digits: the identities of Weber's functions used, s^h in Weber's functions and its law, the invariance of Z, X(i) = 64, the asymptotics of s^h and Z at the cusp 1 (Lemma P28), the bounds of Lemma P27 at seven points, the growth of W and of s^h on the radius to R = −1. (b) 22 digits at three τ: the continued law for W + E(Z)·s^h with E = 1, Z, e^Z − 3Z², against the kernel integrals of v57. | (a) 3 s, (b) 3 s |

`run_log.txt` is the complete output of `python3 canonical.py`.
