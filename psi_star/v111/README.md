# psi_star/v111

Scripts of `docs/addendum-v111.md`.

- `special.py` — mpmath, 30 digits; uses the classes of `../v110/family.py`. 1. Lemma P92: the equation of ω, the determinant, the sums of k = 2 recovered from the rule term at two special points, the rules built from them against the cone sums of k = 2, the six sums as values of Λ[E], Λ[O]. 2. The relation (★) as a relation between three values of the integral. 3. Lemma P93: the corrections at the special points as (series in Q)·(tenth order mock theta functions and false theta functions in the dual nome), against the sums over the poles. 4. Theorem 121 of v110 at a special point, k = 1, 2, 3. The last line is `as stated` or `FAILURE`.
- `run_log.txt` — complete output (8 minutes).
- `series.py` — python-flint, exact power series to q³⁰⁰: Observation M19 (four false theta functions), the three relations used in Lemma P93, the first coefficients of φ, ψ, X, χ, and forty coefficients of the two series in Q of the correction for k = 2.
- `run_log_series.txt` — complete output (seconds).
- `average.py` — Observation M20: the regularised sums 𝒰_μ of v89 at the lattice points, alone and averaged over μ and Q/μ; uses the class `Reg` of `../v90/connection.py`.
- `run_log_average.txt` — complete output (3 minutes).

Independent check (Claude Opus, 6 Dec 2026): `psi_star/v111/check_v109_111.py` (one script for v109–v111; 30 seconds; log `psi_star/v111/run_log_check_v109_111.txt`); see the note at the top of the addendum.

- `check_further_v111.py` (Claude Opus, 9 Dec 2026): further independent check; output in `check_further_v111_log.txt`.
