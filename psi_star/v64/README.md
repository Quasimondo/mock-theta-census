# psi_star/v64: script of `docs/addendum-v64.md`

The identity (I4) of v59 is proved: Theorem 47 gives the Appell–Lerch form of s₀ − Δ, Theorem 48 the consequences. The script checks the theorems as exact power series and every step of the proof numerically.

Requirements: Python 3; for part (b) mpmath.

| script | what it does | run time |
|---|---|---|
| `al_proof.py [a b] [order]` | (a) exact integer power series in p = −t (default order 300): Theorem 47; 𝔪 in terms of μ and A; the Lambert series of μ; the two classical Lambert series used; (I4′) of v62; (I4) of v59 (to half the order). (b) 30 digits at three p: Steps A and B of the proof and their intermediate steps, Lemma P17, the closed form of 𝒢(y), Lemma P19 with the residue of the remark, Theorem 47, and the functional equation of the family T(c). | (a) 2 s, (b) 8 s |

`run_log.txt` is the complete output of `python3 al_proof.py 300`.
