# Brief: stress test, round 27b: U, V of v117–v119 and the observations M17, M23, M24, M27; v102 Theorem 110 (c); M13 to Q¹²⁰⁰; v100

Written 24 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. This is **27b**; round 27 is described in `docs/psi-star-stress-test-brief-v27a.md` §0. Run it in a fresh session.

## 1. Why these items

Rounds 24e and 26b left these (`docs/psi-star-stress-test-v24e.md`, `-v26b.md`, "Not tested"):

- **U, V of v117–v119** (the two functions of T that G′(±1) are values of) have not been rebuilt by any stress test. They are needed for:
  - **Observation M24 (v119):** the slopes of log|U(±1)|, log|V(±1)| at p = −e^{−t} on rays tilted by α. Verified in the text, not proved, not in Lean.
  - **Observation M23 (v116):** in Lean, (a) on the rays 1.107 ≤ α < π/2 and (b), (c) on the ray α = 1.107 with o(1) are now proved (Theorems 122–124 formalised). Open: (a) on rays below 1.107, and the O(|t|) forms.
  - **Observation M17 (v109):** a contour integral formula; in Lean as an identity at 0 < φ < π/2 − arg b. Test it at three new points.
  - **Observation M27 (v136):** proved in v137–v141; a spot check against those addenda.
- **v102 Theorem 110 (c):** the equivalence of M11 at k = 2 with the kernel-integral identity −½(Q)∞³∮θ(t²)/θ(t)²·𝒦_{2,ℓ} = −Q^{Q(a)}N_a^−. 24e tested the identity behind it, not the M11 side. M11 itself was tested to Q¹²⁰⁰ in 26b; test the kernel integral numerically at three Q against the cone sum.
- **Observation M13 (v102, k = 4, 5)** was run only to Q³⁰⁰ in 26b (the text's range). Q¹²⁰⁰ needs a faster implementation (26b estimated hours for k = 5).
- **v100:** the search for a q-hypergeometric form of the negative halves at k = 2 (not found there), in a wider space.

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v100` … `v141`, including the check scripts, and nothing from `psi_star/stress24e`, `stress26b` (read their reports; 26b's pitfall on working precision for Q^{−d} terms applies).

## 3. Pitfalls

- **Q^{−d} terms:** a series known to Q^N times Q^{−d} is known only to Q^{N−d}; carry N + d_max (26b).
- **Rays near the Stokes line:** report log-slopes with the fit window and the residual; a fit through a crossover is not a slope.
- **Radial sums:** carry products in log scale (25b: double precision halves the factor-2 limits).

## 4. What to test, in order of priority

**Priority 1.**
- **Rebuild U, V of v117–v119** from their definitions; check them against G′(±1) at three points.
- **M24 (v119):** slopes at α = 0, 0.6, 0.9, 1.2, 1.4 down to r = 0.002, with fits and residuals.
- **M23 (v116) (a)** on rays α = 0.9, 1.0 (below 1.107); (b), (c) on α = 1.2, 1.4 with the O(|t|) rate.

**Priority 2.**
- **v102 Theorem 110 (c):** the kernel integral against −Q^{Q(a)}N_a^− at three Q, all ℓ.
- **M17 (v109)** at three new points; **M27 (v136)** spot check against v140 Theorem 135.

**Priority 3.** M13 (k = 4, 5) to Q¹²⁰⁰ modulo a 62-bit prime with a faster method (for example, product–sum splitting of the cone side); the v100 search (products of up to three q-Pochhammer symbols, exponents up to 3).

## 5. Deliverables

- `psi_star/stress27b/`: one script per block, fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v27b.md` in the format of round 23, with sections **Readings** and **Not tested**.
- Work on a branch `stress-test-v27b`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

`docs/addendum-v100.md` … `v103`, `v109`, `v115` … `v121`, `v136` … `v141`; `docs/psi-star-stress-test-v24e.md`, `-v26b.md`; `docs/lean-review.md`; `docs/checking-pitfalls.md`.
