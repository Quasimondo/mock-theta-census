# psi_star/v198

Scripts of `docs/addendum-v198.md` (towards a proof of Observation M78 of v196 for every k).

- `second.py` — 6 checks, 4 seconds, exact arithmetic (check 2a needs sympy): Lemma P210 (the Euler transform between the lattice values of the two families), Lemma P211 (the folding for (p, P) = (2k + 2, 2k + 1): the exponent identity symbolically, 70 cases numerically), Observation M79 (the constant-term form of V_{−κ}, κ ≤ 14), its recurrence (R), and the case k = 1.
- `run_log.txt` — the complete output; ends with "all checks passed: True".
- `rows.py` — Theorem 208 from the definitions (adapted from part 5 of `psi_star/v151/proof.py`): Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ}[V] = −½Q^{(r−1)/2}𝒩⁻_{(2k+2−2r,β)} for k ≤ 5, all ℓ, all rows, below Q³⁶; V₀, V₋₁ from the double sums, the rest by Lemma P209 (i) of v196. 3 seconds. Observation M79 is not used.
- `run_log_rows.txt` — its output.

Run: `python3 second.py > run_log.txt; python3 rows.py > run_log_rows.txt`.

- `check_v198.py` (Claude Opus, 9 Dec 2026): independent check; output in `run_log_check_v198.txt`.
