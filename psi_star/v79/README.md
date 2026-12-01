# psi_star/v79: script of `docs/addendum-v79.md`

q-Borel sums of the two divergent series on the other side: the sums from z = ∞ in the direction μ are the solutions with the constant c·T(−μ)², that is Ψ − m(1, Q, μ)·ν (Theorem 77); the canonical solution is the mean of the directions ±Q^{1/2}, the product candidate is the direction −1; the sums from z = 0 (numerical).

Requirements: Python 3, mpmath.

| script | what it does | run time |
|---|---|---|
| `qborel.py` | Q = 0.2, 40 digits. (1) The functional equation for f_μ at a general z; on the lattice, b = 0 and a = −m(1, Q, μ) at five μ. (2) The directions ±Q^{1/2} and their mean against ĉ; the direction −1. (3) Lemma P48 and Kronecker's formula. (4) The sums from zero with the direction moving with the lattice: (R), b(λ) = T(−λ) at five λ, and the two directions with b = 0. | 15 s |

`run_log.txt` is the complete output.
