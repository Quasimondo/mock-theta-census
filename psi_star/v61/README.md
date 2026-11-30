# psi_star/v61: scripts of `docs/addendum-v61.md`

Proof of the identity (I2) of v59 by a Wronskian of sequences that satisfy the Rogers–Ramanujan-type recurrence with explicit sources (Lemmas P15, P16, Theorem 44); with it Observation S1 of v57 and Observation T of v39 are theorems (Theorem 45), and the sign-twist law below the axis has a proved q-series solution (Theorem 46).

Requirements: Python 3; for parts (b), (c) mpmath; for (c) `../v57/w1_twist.py` (with `../v56`, `../v55`, `../v39`).

| script | what it does | run time |
|---|---|---|
| `w1_wronskian.py [a b c] [order]` | (a) exact integer power series (default order 600): (I2−) and p·(I2+) in the base p = −t; the q-binomial sums behind (Z). (b) 30 digits at three p: the recurrences with sources (Lemma P15, i ≤ 5), the finite Wronskian identity (Lemma P16, I = 7) for Y = n and Y = Υ, and (Z). (c) 22 digits at three τ: n₊ + ρ₊n₊′ = 0; the law for the solution G\* of Theorem 46; W\* − W (the open identity (I4)). | (a) 5 s, (b) 35 s, (c) 8 s |

`run_log.txt` is the complete output of `python3 w1_wronskian.py`.
