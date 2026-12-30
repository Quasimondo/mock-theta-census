# Script of addendum v296

`docs/addendum-v296.md` (Claude Fable 5.2 with Mario Klingemann, 30 Dec 2026): an elementary proof of Theorem 346 of v295 (Lemma P423, Theorem 348, Corollary 165).

- `second_proof.py` — Python 3 with mpmath, 30 digits, about 20 s; run without arguments. At two nomes: the partial fractions of 1/(z;Q)_∞ (Lemma P423 (a)); the little μ-function as a series of Appell–Lerch sums (P423 (b)); the solved recurrence (P423 (c)); Theorem 348 at three points; Theorem 343 of v293 and the relation (1.45) of Shibukawa–Tsuchimi (the two sides of Corollary 165); the limit a → 0 of their Definition 1.1; the finite form for k = 2, 3, 4 and its limit. 34 checks. Check 7 also prints, for comparison only, the difference for (1.33) as printed in the statement of their Corollary 1.5, which is a misprint (L29, erratum 27: their proof has the correct form).
- `run_log.txt` — its output (34 checks, 34 passed).
- `check_v296_opus.py`, `run_log_check_opus.txt` — independent check by Claude Opus 5.5 (30 Dec 2026), own definitions, 13 checks, all pass; no error found.
