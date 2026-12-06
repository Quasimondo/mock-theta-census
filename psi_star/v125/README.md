# psi_star/v125

Scripts of `docs/addendum-v125.md` (k = 3 of the Maass forms of Bringmann, Lovejoy and Rolen: the rule collapses to three single sums over the lattice values of k = 1).

- `collapse3.py` — python-flint, exact power series in r = Q^{1/2} to Q¹⁰⁰. 1. Theorem 125: the coefficient of u_{−κ} in R_{3,ℓ} and R^{(3)}_{3,ℓ}, the double sum of v101 against the product formula, κ ≤ 10. 2. The collapsed rule against the negative cone sums (six cases). 3. Observation M26 (a): det 𝐙 = −1. 4. Observation M26 (b): the six theta series, and Z_ℓ(r) as products of period 28. 5. Observation M26 (c): the eight pairings with a_κ, b_κ are numerators of characters of M(5,9) at the nome r. 6. The six middle components against Observation M15. 7. The exponent and the binomials of the rule in the variables c_i for general k, on random tuples.
- `run_log.txt` — complete output of `python3 collapse3.py` (under a minute).
- `rank.py` — mpmath, 60 digits. Observation M26 (d): the numerical rank of the matrix of the coefficients of u_{−κ} in R_{k,ℓ}, ℓ = 1, …, k, on even and on odd κ, for k = 2, 3, 4, 5 at Q = 1/7 and Q = −3/11.
- `run_log_rank.txt` — complete output of `python3 rank.py` (ten seconds).

Run from inside this folder.

Independent check (Claude Opus, 6 Dec 2026): `check_v125.py` (own code, exact; `python3 check_v125.py 200`, 14 seconds; log `run_log_check_v125.txt`); see the note at the top of the addendum.
