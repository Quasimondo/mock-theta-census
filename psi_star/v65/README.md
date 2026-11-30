# psi_star/v65: script of `docs/addendum-v65.md`

The Mordell law of the Lambert series 𝔪(q) = m(1, q, −1) (Theorem 49), proved directly, and Observation S2 of v57 without formulas from the literature (Theorem 50). The script checks every step numerically.

Requirements: Python 3, mpmath; for part (b) `../v57/w1_twist.py` (with `../v56`, `../v55`, `../v39`).

| script | what it does | run time |
|---|---|---|
| `mordell_law.py [a b]` | (a) 30 digits at three τ: Lemma P20 (the two relations of the Mordell integral), Lemma P21 (the shifts of the two Appell-type sums), Jacobi's transformation, Proposition M at four w, Lemma P22, Theorem 49 in its forms, the Corollary, and the remark on Theorem 39. (b) 22 digits at three τ: N = G(R) − M·G(P) and n₊ = ½[W(R) − ρ₊W(P)] with the kernel integrals of v57. | (a) 5 s, (b) 6 s |

`run_log.txt` is the complete output of `python3 mordell_law.py`.
