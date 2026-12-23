# Stress test round 23a (own code)

Brief: `docs/psi-star-stress-test-brief-v23a.md`. Report: `docs/psi-star-stress-test-v23a.md`.
Nothing from `psi_star/v12` … `v26` or `psi_star/v248` … `v263` (check scripts included) is imported or copied.
No earlier stress-test code is reused either: Φ_b is written new here (`phib.py`), because the earlier own versions
(`stress14a/core14a.py`, `stress16a/t91.py`) work off the real axis by the product formula.

| script | what |
|---|---|
| `vr.py` | the exact sums Y (even X: F, terminating; odd X: S_X), the saddle W, V, Π(a, X), Vol, κ, the three bound terms, the trivial value |
| `phib.py` | Faddeev's Φ_b: integral formula, trapezoid rule on the line Im w = π Re b/2 (double precision); functional equation in steps of ib outside 0.6 of the strip; product formula (mpmath, Im b² > 0) as control |
| `contour.py` | whether a line parallel to the line through 0 gives the same integral (no pole of 1/Φ_b between them) |
| `p1.py a b c c2 scan` | Priority 1: r/B on the grid (a); K(a) by Richardson (b); the layers a = c/X, 1 − c/X (c, and c2 with the trivial value subtracted); the fine sup scan of r/B (scan) |
| `p2.py ctrl t294 t285 t296ctl t296` | Priority 2: the kernel term. J − I as one integral (Lemma P345 form), J alone, I through its saddle; controls of the lines |
| `p3.py t282 t287 t288` | Priority 3: Theorem 282 (exact formula, odd X ≤ 41), Theorem 287 / Corollary 119 (radial limit, both sides of θ_c), Observation M104 / Corollary 121 and Theorem 288 |
| `p4.py t289 t290 t271 t272` | Priority 4: Theorem 289 (closed forms), Theorem 290 (lattice by the recurrences), Theorem 271 (β(t) to t³ at a = ½, c₁ at a = 0.3, 0.8), Theorem 272 (2) (the second term at both parities) |

No random numbers are used. `run_all.sh` runs everything (about 50 minutes on two cores); `run_log.txt` is the
concatenated output of the runs that produced the report (the blocks were run separately, in the order of run_all.sh).
