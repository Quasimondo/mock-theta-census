# psi_star/v199

Script of `docs/addendum-v199.md` (the recurrence (R) of v198 for the constant terms of the second family).

- `recur.py` — 8 checks, 1 second, exact arithmetic (check 1 needs sympy): the polynomial identities of Lemma P212 and of the proof of Theorem 209 symbolically; Lemma P212 (m ≤ 14), Lemma P213 (i ≤ 14), the link between G̃_i and the constant terms (i ≤ 12), Theorem 209 (κ ≤ 10), the starting values as cone sums of (4, 3), σ\*(−q) on the positive cone and (H2) in explicit form; all below Q⁸⁰.
- `run_log.txt` — the complete output; ends with "all checks passed: True".

Run: `python3 recur.py > run_log.txt`.

- `check_v199.py` (Claude Opus, 9 Dec 2026): independent check; output in `run_log_check_v199.txt`.
