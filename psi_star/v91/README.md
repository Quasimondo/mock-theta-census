# psi_star/v91

Script for `docs/addendum-v91.md` (the direction as a second variable for the whole family).

- `two_variables.py` (mpmath, 25 digits, 1 minute), output `run_log.txt`:
  1. the residue of the sum f_μ at the singular direction μ = 1;
  2. the constant κ_y of the image of the flat solution in closed form, and at y = −q against the constant of Lemma P50 of v83;
  3. Proposition W: a solution of the equation without the 1 with simple poles on one spiral only, for |E| > 1.

Uses `psi_star/v56/y1_below.py` and `psi_star/v55/k1_below.py` for the integrals below the axis.

Run: `python3 two_variables.py > run_log.txt`.

- `check_further_v91.py` (Claude Opus, 9 Dec 2026): further independent check of the results the first check left out that need no integrals; output in `check_further_v91_log.txt`.
