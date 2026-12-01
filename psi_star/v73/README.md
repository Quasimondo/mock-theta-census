# psi_star/v73: script of `docs/addendum-v73.md`

Proofs of Observations E and S3 of v72 (Theorems 64, 65, 67) and of Proposition L; the identities between series in Q behind them (Lemmas P37–P41, Proposition U, Theorem 66). The script checks every step of the proofs: the power-series identities exactly, the rest numerically.

Requirements: Python 3, mpmath. Parts b–e import `psi_star/v72/cusp1.py` (and through it the class `Below` of `psi_star/v55/k1_below.py`, which uses `psi_star/v38/other.py`). Part a needs no library.

| script | what it does | run time |
|---|---|---|
| `proofs.py [a b c d e] [order]` | (a) exact power series in Q, default order 240: Lemmas P37, P38, P39, Proposition U, Theorem 66, the classical theta identities, and the finite identities as polynomials (n ≤ 22). (b) the steps of Theorem 66 at three (q, z), 30 digits. (c) the steps of Theorem 64 at three x, 22 digits. (d) Lemma P41 (Theorem 37 at a = ½, ½ + x and the values on the P-side). (e) Theorems 65, 67: n₋, n₊, the Mordell law, Ψ = X·U₊ + Y·U₋. | a: 1 s; b: 6 s; c–e: 25 s |

`run_log.txt` is the complete output of `python3 proofs.py`.
