# psi_star/v184

Scripts of `docs/addendum-v184.md`: the limit values φ(−h/p) of the 126 functions with two factors 1/(−q) and odd quadratic coefficients as p grows, saddle by saddle, and the partner sums at the root of unity e(p/2h).

- `partner.py` (2.5 minutes; python-flint, mpmath; reads `../../census2/cands2.json` and `values_d3711.json`; writes nothing). Run: `python3 partner.py > run_log.txt`. The formulas are in the header of the script.
  - Part 1: the saddles of the two forms for the 12 classes, their correspondence by x → 1/x (Lemma P178), and which term leads. Part 1b: the product (−ζ; ζ)_r against its formula with the factor (η; η²)_J.
  - Part 2: d3711 at high precision: fits for even and odd N with two exponentials, the constants from the saddle and from the edge, the factor C(X) for h = 2, 3, 4 against the partner sums, its closed forms; what a power series alone gives.
  - Part 3: ten functions at X ≈ 150 and h ≤ 5 against the leading terms; further values (d2829 at larger X, d437 at h = 5, small X, p not prime to h).
  - Part 4: all 126 functions at h = 1 (p = 133, 134) and h = 3 (p = 400, 401).
  - Part 5: the constants at even and at odd N. Part 6: the partner series converges at η with η^h = −1; its values in the disc at e(1/3) for t ≥ 0.01 (smaller t and the limit: v185).
- `run_log.txt`: ends with `all checks passed: True` (69 checks).
- `values.py` (4 minutes; python-flint): the exact values φ(−h/p) of d3711 for h = 1, 2, 3, 4 and 12 ≤ p ≤ 600 prime to h, to 40 digits. Run: `python3 values.py > values_log.txt`. Writes `values_d3711.json` (1,569 values), which `partner.py` reads; ten of them are recomputed there.

Independent check (Claude Opus, 8 Dec 2026): `check_v184.py` (own code; log `run_log_check_v184.txt`); see the note at the top of the addendum.
