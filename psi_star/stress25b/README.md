# Stress test round 25b

Brief: `docs/psi-star-stress-test-brief-v25b.md`. Report: `docs/psi-star-stress-test-v25b.md`.

Own code only. Nothing from `psi_star/v94` … `v141`, `v209`, `v249` … `v253`, `v271` was imported, copied or opened. Tools: numpy, mpmath, python-flint (fmpz_poly), and one small C kernel (`radial_kernel.c`, compiled by `run_all.sh`). Fixed seed 25 where random points are used.

| script | block | time |
|---|---|---|
| `blr209.py` | v209: the 6k(k+1) K₀-series built from the definitions (lattice points, weights w decided in integers); Theorem 219 (a), (c), (d) at two τ as a check of the construction; Corollary 72 (b) (no u_{α,β} = 0) and Observation M84 (a) (rank modulo 2³¹ − 1) for k ≤ 8 | ~20 s |
| `blr209_b.py` | v209: Observation M84 (b) to \|n\| ≤ 1920; Theorem 220 at x₀ = 0, ½, ⅓ for k = 1, 2, 3 and two functions each, from above and below | ~1 min |
| `p1_habiro.py` | v249 Theorem 273 (M ≤ 36), v250 Theorem 274 (1) (M ≤ 28, coefficientwise in x), v251 Theorem 277 (1) (κ ≤ 12, M ≤ 18), exactly | seconds |
| `p1_radial.py` + `radial_kernel.c` | radial limits at all 46 roots of unity of order ≤ 12: P₁, P₃ (factor 2), G₁, G₃ at \|x\| < 1, u_{−κ}, V_{−κ} (factor 1); sums with log-scaled products, Richardson in t | ~2 min |
| `p2_M21.py` | v113 Observation M21, the four formulas, exactly to p¹²⁰⁰ | seconds |
| `p2_v253.py` | v253 Theorem 281 and Corollary 114 for m ≤ 20 | ~4 min |

`./run_all.sh` runs everything and writes `run_log.txt`.
