# psi_star/v201

Script of `docs/addendum-v201.md` (Theorem 103 of v96 without the period relations).

- `first.py` — 8 checks, 1 second, exact arithmetic: Lemma P216 (Θ·E² as a Lambert series; Laurent coefficients), Lemma P217 (the two vanishing sums), Lemma P218 and Theorem 212 (the size of the constant terms), the size of the double sums, the determinant, Theorem 213 for κ ≤ 12 from the definitions, and the two identities of Theorem 103 (cone sums of (5, 3) against the double sums).
- `run_log.txt` — the complete output; ends with "all checks passed: True".

Run: `python3 first.py > run_log.txt`.

- `check_v201.py` (Claude Opus, 9 Dec 2026): independent check; output in `run_log_check_v201.txt`.
- `check_v201_note5.py` (Claude Opus, 15 Dec 2026): the steps of note 5 of `docs/lean-proof-notes-v201.md` (formal proof of Lemma P216), exactly in Z[z, 1/z][[s]]; output in `run_log_check_v201_note5.txt`.
- `check_lean_notes_6_7.py` (Claude Opus, 15 Dec 2026): notes 6 and 7 of `docs/lean-proof-notes-v201.md` (Corollary 56 of v195 by congruences; Lemma P214 (ii), (iii) of v200), exact below Q^60; output in `run_log_check_lean_notes_6_7.txt`.
