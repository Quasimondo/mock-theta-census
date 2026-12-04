# psi_star/v130

Script of `docs/addendum-v130.md` (Theorem 69 (b) of v74: the asymptotic series of W at the cusp R = −1).

- `expansion.py` — mpmath, 30 digits. 1. Lemma P106: the Euler–Maclaurin remainder of log(−Pe^u; P²)∞ on a grid −30 ≤ u ≤ 30 against the uniform bound, N = 2, 4, 6, three ε. 2. ρ̂₀ by quadrature against the partial sums of its expansion with the closed forms a₁, a₂, a₃ of v74. 3. The inequality f(u) ≤ f(u₀) − (u − u₀)²/2.
- `run_log.txt` — complete output (half a minute).

Run from inside this folder.
