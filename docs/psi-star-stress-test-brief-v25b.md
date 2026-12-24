# Brief: stress test, round 25b: the Bringmann–Lovejoy–Rolen block (v100, v101, v103, v109, v113, v116, v119, v128, v136, v209, v249–v251, v253, v271)

Written 24 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. This is **25b**; round 25 is described in `docs/psi-star-stress-test-brief-v25a.md` §0. Run it in a fresh session.

## 1. Why these items

These are on the list "not yet stress-tested" in `docs/stress-tests.md`, or were named in brief 24e and not reached:

- **v209** (the second BLR family as a vector for the full modular group): Theorem 220, Corollary 72 (b) (the non-vanishing of the u_{α,β}, verified for k ≤ 5) and Observation M84. Round 24e did not reach them. Lean has Lemma P237, Theorem 219, Corollary 72 (a) and the formal part of (b); the non-vanishing and Theorem 220 are not in Lean.
- **The observations of v100–v136:** M11–M14 (v101, v103; proved later through v106 and v151), M17 (v109), M21 (v113), M23 (v116, the open part), M24 (v119, not proved), M27 (v136, proved in v137–v141); the closed forms of v128. Lean has the lemmas named in `docs/lean-review.md` for these addenda but not the observations' numerical content.
- **v249–v251, v253 (Gemini Neon), v271:** the two halves of the BLR forms at roots of unity, Habiro-type congruences, the cyclic sum as a Gauss sum, and what the polynomials H_n count at 1/Q. All are in Lean as formal identities; nobody has tested the analytic statements (radial limits, non-tangential limits) or the definitions against the series of BLR.
- **Rounds 13–16 left out** a list of items (`docs/stress-tests.md`, after "Not yet stress-tested").

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v94` … `v141`, `v209`, `v249` … `v253`, `v271`, including the check scripts.

## 3. Pitfalls

- **"Verified to Q^N"** observations: re-verify to at least 2N, exactly, where the coefficients are integers or rationals.
- **Radial limits at roots of unity** converge slowly; use Richardson in the radial variable or exact finite sums where the text gives them, and say which.
- **Lean proves the formal identity.** Where a result is in Lean, the useful test is that the Lean definitions and the text's objects are the series of BLR (compute both from the definitions in the paper of Bringmann, Lovejoy and Rolen as quoted in the addenda), and the analytic consequence (a limit, a growth) that Lean does not state.

## 4. What to test, in order of priority

**Priority 1.**
- **v209 Theorem 220:** complete asymptotic expansions at rational points, the same from above and below; k = 1, 2, 3 at x₀ = 0, ½, ⅓, two functions each.
- **v209 Corollary 72 (b):** the non-vanishing of the u_{α,β}; extend from k ≤ 5 to k ≤ 8 if feasible. **Observation M84 (a), (b):** extend the ranges, exactly.
- **v249 Theorem 273, Corollary 113; v250 Theorems 274, 275; v251 Theorems 276–278:** the radial limits F₁(1/ζ) = −2P₁(ζ), F₃(1/ζ) = 2P₃(ζ) (and the factor-1 statements of the second family) at all roots of unity of order ≤ 12, numerically from the q-series; the congruences exactly for several n.

**Priority 2.**
- **M24** (v119): the slopes at α = 0, 0.6, 0.9, 1.2, 1.4, down to r = 0.002 or less, with fits.
- **M23** (v116): (a) on the rays below α = 1.107; (b), (c) off the ray α = 1.107.
- **M21** (v113): the four formulas as power series to p⁵⁰⁰. **M17** (v109): three new test points in the corrected range.
- **v101, v103 (M11–M14):** re-verify to Q¹²⁰⁰. **v128:** the closed forms of φ_α, ψ_m against Theorem 113 for the first 30 indices. **M27** (v136): spot-check against v137–v141.
- **v253 Theorem 281, Corollary 114** and **v271** (Lemmas P366–P368, Corollary 138, Observations M112, M113): exact checks for the first cases beyond those in the text.

**Priority 3.** What rounds 13–16 left out (`docs/stress-tests.md`); pick what you can and say which.

## 5. Deliverables

- `psi_star/stress25b/`: one script per block, fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v25b.md` in the format of round 23, with sections **Readings** and **Not tested**.
- Work on a branch `stress-test-v25b`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

`docs/addendum-v100.md` … `v103`, `v109`, `v113`, `v116`, `v119`, `v128`, `v136`, `v137` … `v141`, `v209`, `v249` … `v253`, `v271`; `docs/psi-star-stress-test-v24e.md` (what 24e did); `docs/lean-review.md`; `docs/stress-tests.md`; `docs/checking-pitfalls.md`.
