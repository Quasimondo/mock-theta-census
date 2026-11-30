# psi_star/v60: scripts of `docs/addendum-v60.md`

Proofs of three of the five identities of v59: the product formulas (P), the identity (I3) (the tail series 𝔱 as a sum with the denominators 1 − p^{2k+1}, Theorem 42), and (I1) (Theorem 43, from Theorems 20 and 37). The scripts check the steps.

Requirements: Python 3; for part (b) mpmath and `../v57/w1_twist.py` (with `../v56`, `../v55`, `../v39`).

| script | what it does | run time |
|---|---|---|
| `p1_proofs.py [a b] [order]` | (a) exact: the sign rules of the base p = −t; the recurrence of w_m; Gauss's identity and the finite identity of Theorem 42 as polynomials in p for N ≤ 40; (P), the rewriting of 𝔱, Theorem 42 and (I2−) as integer power series (default order 600). (b) 22 digits at three τ: the two forms of Step A against Theorem 37 as coded in v55, the two forms of Step B against M. | (a) 20 s, (b) 10 s |

`run_log.txt` is the complete output of `python3 p1_proofs.py`.
