# psi_star/v83: script of `docs/addendum-v83.md`

Numerical checks of the steps in the proof of the duality at general z (Theorem 82): the relations of the kernel and state integrals below the axis in the normalisation used; Lemma P50 (the integrals carry the flat solution of the pair to the flat solution of F); the equality of the two elliptic factors; the product form of f_μ₁ − f_μ₂.

Requirements: Python 3, mpmath; imports `psi_star/v72/cusp1.py` and `psi_star/v55/k1_below.py`.

| script | what it does | run time |
|---|---|---|
| `general_z.py` | 30 digits, x = 0.3 − 0.6i and −0.4 − 0.7i. (1) The six relations of Lemma P49's proof at two general a. (2) Lemma P50 at three a. (3) κ·e_P(−T) = e_Q(z) for the pairs of directions (1, 2), (1, 3). (4) f_μ₁ − f_μ₂ = e_Q·n_Q at a general z. | 30 s |

`run_log.txt` is the complete output. The statement of Theorem 82 itself is checked in `psi_star/v81/duality.py`.
