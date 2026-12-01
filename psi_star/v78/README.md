# psi_star/v78: script of `docs/addendum-v78.md`

The lattice sums as the solutions of the image, at 1/q, of the functional equation of F in z; the two divergent expansions (of F at z → 0 and of the other half at z → ∞) and the rigidity of the component along Υ (Theorem 76); the constants of the candidates as multiples of ĉ (Proposition V).

Requirements: Python 3, mpmath.

| script | what it does | run time |
|---|---|---|
| `image.py` | Q = 0.2, 300 digits (the sums at negative indices are differences of large terms). (1) The functional equation for F and for the other half at q = 0.3. (2) The image equation for Ψ + aν + bΥ, −9 ≤ i ≤ 8. (3) i → +∞: the remainders of the expansion Σ c_n zⁿ after 1, 2, 3 terms, divided by the next term. (4) i → −∞: z·G_i against −½ + (−1)ⁱbJ₁/(2(−Q;Q)∞); for b = 0 the remainders of the expansion of the other half. (5) 2(−Q;Q)²∞σ^h = −4ĉ. | 8 s |

`run_log.txt` is the complete output.
