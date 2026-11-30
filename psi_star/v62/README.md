# psi_star/v62: scripts of `docs/addendum-v62.md`

The identity (I4) of v59 is not proved. The script checks its reformulations and the simple form of the proved solution of Theorem 46.

Requirements: Python 3; for part (b) mpmath and `../v57/w1_twist.py` (with `../v56`, `../v55`, `../v39`).

| script | what it does | run time |
|---|---|---|
| `i4_notes.py [a b] [order]` | (a) exact integer power series (default order 400): the identity (B) for the odd part of B (to half the order), (I4′), and the form of s₀ with Galois numbers. (b) 22 digits at three τ: G\* = 𝐪₀/(−R;R²)∞ + ½Ω₀V₊ against the form of v61, and the law. | (a) 5 s, (b) 8 s |

`run_log.txt` is the complete output of `python3 i4_notes.py`.
