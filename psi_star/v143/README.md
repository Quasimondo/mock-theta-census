# psi_star/v143

Script of `docs/addendum-v143.md` (every k: the terms of the rules for F₁(k, ℓ) and F₃(k, ℓ) as bilinear forms in the finitized characters of M(k, k+1); Observation M29, Theorem 140, Lemmas P116, P117).

- `allk.py` — six groups.
  1. Lemma P116: X^{(k)}_L(r, s) for k = 2, …, 7: symmetries, walls, the recurrence, X₀; k = 2 in closed form; X^{(4)} against v142. Exact.
  2. Observation M29 (a): the terms of the rule for F₁(k, ℓ), summed from the tuples of v101, against the bilinear form, k = 2, …, 7. Exact.
  3. Observation M29 (b): the same for F₃(k, ℓ). Exact.
  4. Theorem 140 (b): the weights K(i, 0), J(i, 0), U_i, V_i − (1 + Q)U_i of k = 4 as finitized characters at 1/Q; the monomials η in closed form. Exact.
  5. Lemma P117 for k = 2, 3, 5, 6, power series.
  6. The determinant of the matrix of the collapse for k = 2, …, 5, power series.
- `run_log.txt` — complete output (3 seconds).

The sums K, J, K°, U, V of k = 4 are those of `psi_star/v141/coeffs.py`.

Run from inside this folder. Needs python-flint.
- `check_v143.py` — independent check by the second model (Claude Opus), own code: Observation M29 (a), (b) for k = 2 … 8 against the rules of v101, Lemmas P116, P117, Theorem 140 (b), with controls (15 seconds); `run_log_check.txt`.
