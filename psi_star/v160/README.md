# v160: the saddle test on all functions of sign-twist type of the rank-2 census

Scripts of `docs/addendum-v160.md` (Observation M41). They use `../v159/rootval.py` and `../v159/saddles.py`, read `census2/cands2.json` and `census2/results/report2.json`, and change nothing in `census2/`.

- `classes.py [WORKERS]` (8 minutes with 2 workers; log `run_log.txt`, data `classes.jsonl`): for each of the 916 functions with factors 1/(−q), (−q) and no coupling factor, in every class of the census, the saddle-point volumes and the fit of log|f°(e^{2πi/N})| at N = 201, 401, 801; tables by census class.
- `zero.py` (1 minute; log `run_log_zero.txt`): the four classes without a saddle of non-zero volume; the scan for d459; the comparison of the 24 series with single fifth-order mock theta functions.

Needs python-flint, numpy, sympy, mpmath.

Independent check (Claude Opus, 7 Dec 2026): `check_v160.py` (own code; log `run_log_check_v160.txt`); see the note at the top of the addendum.
