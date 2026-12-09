# psi_star/v200

Script of `docs/addendum-v200.md` (the constant terms of the second family at large κ; the proof of (H), of Observation M79 of v198 and of Observation M78 of v196).

- `limit.py` — 8 checks, 1 second, exact arithmetic: Lemma P214 (the coefficients of E, the Laurent coefficients of E·L̃ up to O(Q^N), Sylvester's identity), Lemma P215, Theorem 210 (Q^{−κ}ỹ_κ = κ − 2𝔇(Q²) + O(Q^κ), κ ≤ 12), the same size for the lattice values from their definition, Theorem 211 (κ ≤ 12) and Corollary 62.
- `run_log.txt` — the complete output; ends with "all checks passed: True".

Run: `python3 limit.py > run_log.txt`.

- `check_v200.py` (Claude Opus, 9 Dec 2026): independent check; output in `run_log_check_v200.txt`.
