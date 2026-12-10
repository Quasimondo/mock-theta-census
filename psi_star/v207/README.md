# psi_star/v207

Script of `docs/addendum-v207.md` (Observation M83 of v206 proved: the companion of Lovejoy's series of ℚ(√3) is the negative cone sum; the Bailey pair of the seventh order mock theta function ℱ₀).

- `sqrt3.py` — 7 checks, under a second, python-flint, exact: Lemma P231 (the relations (A), (B) and the closed forms of U_n, n ≤ 30); Lemma P232 (the Bailey inversion and the pair itself as polynomial identities, n ≤ 30); Lemma P233 (both Lambert-series identities, below Q²⁰⁰); the transform of N₃; Theorem 217 in both forms (below Q²⁰⁰).
- `run_log.txt` — the complete output; ends with "all checks passed: True".

Run: `python3 sqrt3.py > run_log.txt`.

- `check_v207.py` (Claude Opus, 10 Dec 2026): independent check; output in `run_log_check_v207.txt`.
