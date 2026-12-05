# psi_star/v136

Script of `docs/addendum-v136.md` (Observation M27: for k = 4 the collapse holds term by term; four explicit kernel weights; numerical, with another model).

- `rank4.py` — exact rational arithmetic (fractions) and sympy. T_ℓ[s, κ] is computed from the rule of v101. 1. Against the formula with F, P, H. 2., 3. The ranks at Q = 1/7 and Q = −3/11 for both parities of κ, and the basis rows. 4. The sum over s against the coefficients of `../v125/rank.py`. 5. Symbolic in Q: the polynomials p_i, p′_i, three Casoratians, eight pairs of coefficients.
- `run_log.txt` — complete output (twenty seconds).
- `check_v136.py` — independent check by the second model (Claude Opus), own code from the text: (a), the ranks and the basis rows of (b), (c), the four weights, at Q = 2/9, −5/13, 3/17 with s ≤ 24, κ ≤ 31; the Remark symbolically (12 seconds); `run_log_check.txt` is its output.

Run from inside this folder.
