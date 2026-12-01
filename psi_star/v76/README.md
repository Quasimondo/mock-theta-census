# psi_star/v76: script of `docs/addendum-v76.md`

The weighted sums on the two lattices: closed forms for ν_i, Υ_i (i ∈ ℤ, base q) and for 𝔑(t^{2I+1}), Θ_I (I ∈ ℤ, base t) from their generating functions (Theorems 72, 73), with Proposition U of v73 and (P), (I1) of v59 as special cases; the two theta quotients of Lemma P45.

Requirements: Python 3; mpmath for parts b, c. Part a needs no library.

| script | what it does | run time |
|---|---|---|
| `lattice.py [a b c] [order]` | (a) exact Laurent series with integer coefficients to order 160 (default): the closed forms for −6 ≤ i ≤ 8 on both lattices; Proposition U in the form of v73; (P) and (I1) in the form of v59. (b) 30 digits: Lemma P45 at three points (one outside the annulus), its symmetries; the generating functions of Υ_i and Θ_I summed from the definitions. (c) the generating function of the sums with the signed weights α (Remark 3) and their recurrence for negative i. | a: 1 s; b: 25 s; c: 45 s |

`run_log.txt` is the complete output of `python3 lattice.py`.
