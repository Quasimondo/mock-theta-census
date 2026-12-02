# Stress test, round 12b (brief `docs/psi-star-stress-test-brief-v12b.md`)

Own code only. Nothing from `psi_star/v38`, `v51`, `v52`, `v72`–`v74`, `v85`, `v86` is imported or read for numbers. Reused, my
own code of earlier rounds: `stress10/v86.py`, `m3.py` (v86's three solutions, the law of M4), `stress10/thm33.py` (route T),
`stress6/core6.py` (theta pairs, period integrals, Π^ρ, E, Y), `stress6b/thm3738.py` (my Theorems 37, 38), and `y35.py` here, a copy
of my round 12a script (graded adaptive quadrature on v35's lines; branch `stress-test-v12a`).

Requirements: Python 3, mpmath, python-flint. No random sampling; all points are fixed. Long runs write one line per finished
point to `logs/` and resume from there.

| script | item | what |
|---|---|---|
| `m6.py run N h [z…]`, `m6.py fit` | 1 | M6 at Q = ζe^{−ε}, ζ = 1, −1, i: the three solutions against the member at 1/ζ; values in `logs/m6_values.txt`; fit: polynomial extrapolation on [ε_max/2, ε_max], 5 vs 9 nodes (4 vs 5 at i) |
| `m4rest.py` | 1 | the rest of M4 (x = −1.1 − 0.4i, four a; x = 0.25 − 0.35i, five a) |
| `thm33b.py` | 2 | Theorem 33 at \|Im τ\| < 0.005, route T against Lemma P3, two precisions, time limit per point |
| `p5b.py a, b` | 3 | Lemma P5 (ii): continuation across the positive axis along two paths (extrapolation, node halving), the negative axis as control; near the cut of −1/x |
| `b74.py a K, b K` | 4 | v74's b_k by my own exact Laplace expansion to K = 60 (200 digits); Borel analysis (ratios, least squares, Padé) |
| `remark1.py` | 5 | v86 §3 Remark 1: single directions and the means over {d, 1/d} with four candidate pairings |
| `run_all.sh`, `merge.sh` | – | run everything; merge into `run_log.txt` |
