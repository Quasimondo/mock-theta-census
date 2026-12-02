# psi_star/v95

Scripts of `docs/addendum-v95.md`.

- `zwegers.py` — the two Maass forms of the member y = q as K-Bessel series over the cones of the form (5r₁² − 3r₂²)/2 (Zwegers' functions as quoted by Bringmann, Lovejoy and Rolen, arXiv:1603.01783).
  - A: positive halves against q^{11/60}𝒢(−1; q), q^{59/60}𝒢(−q; q); negative halves against Q^{−11/60}P₁, Q^{1/60}P₃ (Lemma P74).
  - B: the matrix of S from the 15-term formula against N (proof of Theorem 98).
  - C: U(−1/τ) = N·U(τ), U(τ + 1) = diag·U(τ) directly from the series (Theorem 98, independent of the quoted formula).
  - D: the period function continues across the positive real axis (Corollary 3; contour integrals, with a control).
- `run_log.txt` — complete output of `python3 zwegers.py` (about one minute; mpmath, numpy).
