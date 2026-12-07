# v173: the termwise bound for the exponent, against the census

Script of `docs/addendum-v173.md`.

- `termwise.py` (2 seconds; log `run_log.txt`; numpy, scipy; reads `../../census2/cands2.json`, `results/report2.json`, `results/stage*.jsonl`, writes nothing): for the 916 functions with two factors (−q)^{±1} and no coupling factor, the maximum of the termwise exponent at roots of even and of odd order, against the 6544 measured cells of the census: no cell above the bound; the classes that attain it; the sign pattern at q = 1; the count by class of the census.

Independent check (Claude Opus, 7 Dec 2026): `check_v173.py` (own code; log `run_log_check_v173.txt`); see the note at the top of the addendum.
