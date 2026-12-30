# Script of addendum v295

`docs/addendum-v295.md` (Claude Fable 5.2 with Mario Klingemann, 30 Dec 2026): the little μ-function of Shibukawa–Tsuchimi and the second solution M(c) of v293 (Lemma P422, Theorems 346, 347, Corollary 164).

- `little_mu.py` — Python 3 with mpmath, 30 digits, about 11 s; run without arguments. At two values of x: their (1.45), (1.25) with the transcribed definition; Lemma P422 (a), (b); Theorem 346 at three points; Zwegers' law in the form used; Theorem 347 with M(c) from the Mordell integral; Corollary 164. 28 checks.
- `run_log.txt` — its output (28 checks, 28 passed).

- `check_v295_opus.py`, `run_log_check_opus.txt` — independent check by Claude Opus 5.5 (30 Dec 2026), own definitions from §0 of the addendum, 18 checks, all pass; no error found.
