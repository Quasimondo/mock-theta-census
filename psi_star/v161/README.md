# v161: the reduction test on the 24 functions without saddle volume, and the relations inside a class

Scripts of `docs/addendum-v161.md` (Lemma P156, Corollary 32).

- `reduce24.py [M]` (default 4000; 5 minutes; log `run_log_reduce24.txt`, output `reduce24_out.json`): a copy of `census2/reduce_shifted.py` (Claude Opus, 2 Dec 2026) with other targets, the 24 functions without a saddle of non-zero volume (`../v160/classes.jsonl`); basis, multipliers and controls unchanged. Reads `census2/`, writes only here.
- `family.py [M]` (default 160; 3 seconds; log `run_log_family.txt`): exact integer series. The q-difference relations (R1), (R2) of Lemma P156 for members of three classes; the identities of Corollary 32 for the class of d1151; a rank test for the two generators; the first coefficients of two single sums.

Needs python-flint, numpy (for the self-check of `reduce24.py` against `census2/series2.py`).

Independent check (Claude Opus, 7 Dec 2026): `check_v161.py` (own code; log `run_log_check_v161.txt`); see the note at the top of the addendum.
