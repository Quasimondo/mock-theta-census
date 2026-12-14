# v221: the terms of the sixth roots of unity in p(n)

Script for `docs/addendum-v221.md`.

    python3 sixth.py        # about 90 seconds; python-flint, numpy, mpmath (imports the engine of ../v214)

Parts:

- A (numerical): Lemma P277 (the partial products of v_1 at every root of unity) at eight roots; Lemma P274 (a) of v220 at roots with k up to 9 and sigma up to 70.
- B (certified, ball arithmetic): Lemma P278. E^+ <= 0.02 for |sigma| <= 70; E^- <= 0.0275 for 20 <= |sigma| <= 70; E^- <= 0.135 for 3.86 <= |sigma| <= 70. 3500 x 455 cells with proved bounds for the variation in a cell.
- C: the coefficients d^+-_j of Theorem 229 of v216 to j = 10 (the recipe of v216, copied); S_6(n) and the series C6_J(n) against the exact p(n) for 14 values of n up to 6402.
- D (numerical, double precision): the integral of -2P over the circle of the radius sqrt(V)/(6 sqrt n) outside the sector |theta - pi| <= Sigma t, against C6_J(n) (Sigma = 20, 40, 60; n = 1600, 6400, 6401); sizes of P and v_1; a scan.
- E: the thresholds of Lemma P279 and the exponents of Theorem 234 (arithmetic).
- F (numerical, not certified): the gain the cut at q = -1 would need at this radius; the smallest |f| on the sides of enlarged rectangles; the condition at each point.

`run_log.txt` is the complete output (11 checks, "all checks passed: True").
- `check_v221.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v221.txt`.
