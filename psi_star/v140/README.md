# psi_star/v140

Script of `docs/addendum-v140.md` (Theorem 135: the formula for the terms T_ℓ[s, κ] of the rule for k = 4, part (a) of Observation M27; proof by another model).

- `terms.py` — 1. The exponent identity e₀ + s(s−1)/2 + (1−m)s = F + H + ½Σχ_r(χ_r − 1) as an identity of polynomials (sympy). 2. The terms of the rule summed directly against Q^F·P^{(ℓ)}_{M,κ}, exact Laurent polynomials in Q, ℓ = 1, …, 4, s, κ ≤ 12; no terms for the wrong parity.
- `run_log.txt` — complete output (a few seconds).

Run from inside this folder.

Independent check (Claude Opus, 6 Dec 2026): `psi_star/v140/check_v137_140.py` (one script for v137–v140; one second; log `psi_star/v140/run_log_check_v137_140.txt`); see the note at the top of the addendum.
