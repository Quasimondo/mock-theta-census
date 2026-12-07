# psi_star/v174

Script of `docs/addendum-v174.md`: where the termwise bound of v173 is attained.

- `attained.py` (4 minutes; python-flint, numpy, scipy; reads `../../census2/cands2.json`, `results/report2.json`, `results/stage*.jsonl`; writes nothing). Run: `python3 attained.py > run_log.txt`.
  - Part 0: one census record of each of the 29 classes used, as a series, against the canonical coefficients; the identity F(d,e) + F(d+2,e) = 2 Phi(e) + s1 q^{1+d/2} F(d+4, e+2b) as series.
  - Part 1 (Theorem 169): the 19 classes with the factors 1/(-q)_m, (-q)_n (194 functions) at q = e^{-t}: the hypothesis, the exponent against the census, and f/psi against 1/(1 + y^b/2) for every function (float64, logarithms of the terms).
  - Part 2 (Lemma P168): the polynomial inequality and the bound for H on a grid.
  - Part 3 (Theorem 170, Observation M50): the constants Xi of the four classes (2, -+1, 2; +-, +), their closed form at -1, their zeros for N <= 20 and the pattern in (d, e) mod 2N for N <= 14, the relation between neighbouring constants; the double sums in ball arithmetic at zeta = -1, i, e(1/6) against the constants; the order t at the zeros.
  - Part 4 (Theorem 171): the seven classes (a, b, 2; -, +; (-q), 1/(-q)) (66 functions): the constants, their non-vanishing for N <= 20, and the double sums at zeta = -1 (all functions), i and e(1/6) (samples).
- `run_log.txt`: the complete output; ends with `all checks passed: True`.

Independent check (Claude Opus, 7 Dec 2026): `check_v174.py` (own code; log `run_log_check_v174.txt`); see the note at the top of the addendum.
