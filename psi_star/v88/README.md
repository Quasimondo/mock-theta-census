# psi_star/v88

Scripts for `docs/addendum-v88.md`: the formula of Theorem Y below the axis for every member y of the family, with q-Borel sums in corresponding directions on both sides (Theorem 89), and the lemmas behind it.

- `family.py` (mpmath, 25 digits, 6 minutes): for x = 0.3 − 0.6i, −0.4 − 0.7i and seven values of c₀ (three generic, 0, −x/2, ½ − x/2, 1):
  1. Theorem 89 at two a and two directions, and the control with the inverse direction on the dual side;
  2. Lemma P57 (a), (b): the six relations of j₀, i₀, i₁;
  3. Lemma P59: 𝒦_y[n_P] = κ_y·n_Q, the constant against its two formulas;
  4. λ = 1, that is κ_y·e_P(−T) = e_Q(z);
  5. Lemma P58: J₀ and I by quadrature along a turned line (a line of v35) against the formulas of Theorems 38 and 37;
  6. Lemma P56: the shift of the line by i·b on the lines of v56: one kernel pole is crossed, and the shifted integral is the combination of the two shifted terms.
- `run_log.txt`: complete output.

Uses `psi_star/v56/y1_below.py` (class `BelowY`: the formula of Theorem 38 for the kernel integral) and `psi_star/v55/k1_below.py` (class `Below`: Theorem 37); the q-Borel sums are computed here from Theorem 78.

Run: `python3 family.py > run_log.txt`.
- `check_v88.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v88.txt`. With `check_lib_v88.py`.
