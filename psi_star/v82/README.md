# psi_star/v82: script of `docs/addendum-v82.md`

Numerical checks of the statements proved in v82: the generating function of the lattice values of the q-Borel sums for general (B, s) and their form as sums with Appell–Lerch weights (Theorem 79); ε(ν) for the pair in closed form (Theorem 80, which is Observation D1 of v81); the relation between the constants on the two sides for the three pairs of directions (Theorem 81).

Requirements: Python 3, mpmath; imports `psi_star/v72/cusp1.py`.

| script | what it does | run time |
|---|---|---|
| `proofs.py` | 30 digits. (1, 2) Three pairs (B, s): the generating function (to 10⁻¹², limited by the truncation of the sums over the lattice) and the Appell–Lerch form of f_μ(z) at a general z. For x = 0.3 − 0.6i and −0.4 − 0.7i: (3) ε(ν) against Π⁶J/8 − c_B·T_B(−ν)²/Π² at four ν; s^h = J(2a⁸ − b⁸)/b². (4) ε(ν)κ₊ = ½(Q;Q²)²∞[ĉ − c_Q·T_Q(−μ)²] for the three pairs. | 3 min |

`run_log.txt` is the complete output.
