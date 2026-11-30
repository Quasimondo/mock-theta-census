# psi_star/v50: scripts of `docs/addendum-v50.md`

The integrality test of `docs/related-arithmetic.md` §3.3 (the Habiro ring of Garoufalidis–Scholze–Wheeler–Zagier) for the saddle series of the project.

Requirements: Python 3, mpmath, python-flint, sympy. Uses `../v48/roots.py`.

| script | what it does | run time |
|---|---|---|
| `habiro_lib.py` | Library: saddle series to any order (from `roots.series`), exact coefficients in ℚ(√d) by rational reconstruction from 1200 digits, power series over ℚ(√d), re-expansion in u = q − 1, primes in the denominators. | – |
| `h1_habiro.py [M]` | The test for the figure-eight knot (validation), R₀ and R₁ (ψ₁\*, ψ₀\*), G(i) and G(ir) (the sign twist at y = −q^{1/2}; 𝒪(−q)), G(1) = 𝒪(q) (golden saddle), and the Rogers–Ramanujan sum (control). Default order 30. | 1.5 min |
| `h2_trace.py [M]` | The same by traces for Σ sᵏq^{k²}/(q;q)_k with s a primitive root of unity of order N = 2, 3, 4, 6, 5, 8, 12. Default order 16. | 40 s |

`run_log.txt` is the complete output of `python3 h1_habiro.py 30` and `python3 h2_trace.py 16`.

How exactness is ensured: every coefficient is computed in ball arithmetic at 6000 bits and reconstructed as a rational number by continued fractions from 1200 digits, with the denominator required to be below 10⁵⁹⁵. The denominators found have at most 114 digits.
