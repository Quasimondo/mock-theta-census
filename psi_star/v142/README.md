# psi_star/v142

Script of `docs/addendum-v142.md` (k = 4: the coefficients of the collapse are the finitized characters of M(4,5); Observation M28 proved).

- `bailey.py` — six groups.
  1. Lemma P114: the functions Y_L(u, v) and X_L(r, s): the symmetries, the walls, the recurrence (R1), X₀, the consequences (e), (f). Exact.
  2. Theorem 137: the sixteen coefficient sequences of Theorem 136 (b) against the monomials times X_s(ℓ, ρ), in one formula and sequence by sequence; the first-order relations; Corollary 18 from the double sums; K(0, m) = X_{2m}(1, 1). Exact.
  3. Lemma P115: Σ_L Q^{L²/4}·X_L(r, s)/(Q)_L against the characters, 99 pairs (r, s), power series.
  4. Theorem 138: the sixteen series from the definition of Λ_{ℓ,j}, power series.
  5. Theorem 139: the exponents and signs; the determinant as power series; the determinant form of the Macdonald identity of type C_n numerically (n ≤ 4, mpmath, 40 digits); the count of the classes; the determinants for M(k+1, 2k+1), k ≤ 5.
  6. The weighted generating functions of §6: the factors p, p° and the four equations, coefficient by coefficient. Exact.
- `run_log.txt` — complete output (a second).

The definitions of the sequences (Theorems 131 to 134) and the table of Theorem 136 (b) are those of `psi_star/v141/coeffs.py`.

Run from inside this folder. Needs python-flint and mpmath.
- `check_v142.py` — independent check by the second model (Claude Opus), own code: Lemmas P114, P115, Theorem 137 (c) against the rule, Theorem 139 and its general form, Corollary 18 (15 seconds); `run_log_check.txt`.

- `check_further_v142.py` (Claude Opus, 9 Dec 2026): further independent check; output in `check_further_v142_log.txt`.
