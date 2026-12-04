# psi_star/v129

Script of `docs/addendum-v129.md` (the residues of the kernel integral for non-real x; Proposition Q (iv) of v30).

- `residues.py` — mpmath, 34 digits; imports `../v30/fad.py` for Faddeev's integral. 1. The product formula of Φ_b for Im x < 0 against Faddeev's integral. 2. The functional equation Φ_b(y − ib/2) = (1 + e^{2πby})Φ_b(y + ib/2). 3. The residues of the integrand of J at the kernel poles y_k, k = −5, …, 5, by contour integrals, against Lemma P105, at two x below the axis. 4. The growth of the two families of terms.
- `run_log.txt` — complete output (about a minute).

Run from inside this folder.
