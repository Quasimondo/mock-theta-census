# v159: the volume test for the functions of quantum type of the rank-2 census

Scripts of `docs/addendum-v159.md` (Lemma P155, Observations M39, M40). They read `census2/cands2.json` and `census2/results/report2.json` and change nothing in `census2/`.

- `rootval.py`: `value(par, N, h)` is the value f°(ζ) at ζ = e^{2πih/N}, N odd, of a rank-2 census sum with factors 1/(−q), (−q) (ball arithmetic; O(N²)). `python3 rootval.py` compares it with the function on the radius for d1151, d429, d2613, d3711, d900 at the roots of order 3, 5, 7 (1 minute; log `run_log_rootval.txt`).
- `saddles.py`: `candidates(par)` solves the saddle-point equations in two variables and in one, and returns the list of volumes.
- `survey.py`: `python3 survey.py [WORKERS]` (4 to 6 minutes with 2 workers; log `run_log_survey.txt`, data `survey.jsonl`): the fit of log|f°(e^{2πi/N})| for all 254 functions at N = 201, 401, 801 against the largest volume; one member of each of the 24 classes with N up to 1601; the control d1151 and the oscillating class.

Needs python-flint, numpy, sympy, mpmath.

Independent check (Claude Opus, 7 Dec 2026): `check_v159.py` (own code; log `run_log_check_v159.txt`); see the note at the top of the addendum.
