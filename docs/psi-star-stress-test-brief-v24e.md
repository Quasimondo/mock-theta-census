# Brief: stress test, round 24e (low priority): the observations and audits of v100–v136, and the second family of Bringmann, Lovejoy and Rolen (v209)

Written 24 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. This is **24e**; round 24 is described in `docs/psi-star-stress-test-brief-v24a.md` §0. Run it in a fresh session, after the other four if sessions are scarce.

## 1. Why these items

These addenda are on the list "not yet stress-tested" in `docs/stress-tests.md`. Most of their content is either numerical (observations, several later proved elsewhere) or audits by another model of earlier proofs:

- **v209**, the second Bringmann–Lovejoy–Rolen family as a vector for the full modular group. Lean has Lemma P237 and Theorem 219; Theorem 220, Corollary 72 and Observation M84 are not formalised.
- **v123, v124, v126, v127:** four audits by another model of Theorems 122–124 (v118–v121) and the lemmas under them. They corrected two rounded constants, one missing case (Lemma P90 (ii) of v110, now in Lean), and two steps in the proof of Theorem 124. Theorems 122–124 are not in Lean. An independent reading of the corrected proofs has not been done.
- **The observations:**
  - M17 (v109);
  - M21 (v113);
  - M23 (v116), the part that is still open;
  - M24 (v119), not proved;
  - M27 (v136), proved in v137–v141.
- **v100–v103:** the negative halves at k = 2, 3. Observations M11–M14 were later proved through v151 and v106; v102 Theorem 110 is not in Lean.

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v94` … `v141` or `psi_star/v209`, including the check scripts.

## 3. Pitfalls

- **Observations that were "verified to Q^N"** should be re-verified to at least 2N, exactly where the coefficients are integers or rationals.
- **For the open parts of M23 and for M24** (slopes of log|U(±1)|, |V(±1)| against cos α + (6/π²)·2Cl₂·sin α), the claims are asymptotic. Go to smaller r than the text (r = 0.002 or less) and fit, rather than quote one slope.
- **The audits changed constants.** Check the corrected constants by your own computation, and check that the uncorrected ones would really have been wrong. This tests the audit itself.

## 4. What to test, in order of priority

**Priority 1: what carries weight and is not in Lean.**
- **Readings, line by line, of Theorem 124 (v121)** with the repairs of v126 and v127 (Step 5 and its tail), and of Theorems 122, 123 (v118, v120) with the corrections of v123 and v124. Say what each step leans on.
- **v209 Theorem 220:** complete asymptotic expansions at rational points, coinciding from above and below. Test numerically for k = 1, 2, 3 at x₀ = 0, ½, ⅓ and two functions g each.
- **v209 Corollary 72 (b):** the non-vanishing verified for k ≤ 5; extend to k ≤ 8 if feasible. **Observation M84 (a), (b):** extend the ranges (exactly).
- **v102 Theorem 110:** (a), (b) numerically; (c) is an equivalence. Say what it is equivalent to and test both sides.

**Priority 2: the observations.**
- **M23** (v116): (a) on the rays below α = 1.107; (b), (c) off the ray α = 1.107, with the O(t) of the text.
- **M24** (v119): the slopes at α = 0.6, 0.9, 1.2, 1.4 and also at α = 0, where the text has values far from the formula (0.945 … 1.016 against 1.000).
- **M21** (v113): the four formulas, as power series to p⁵⁰⁰.
- **M17** (v109): the contour statement at three new test points in the corrected range.
- **M27** (v136): spot-check (a)–(d) against their proofs in v137–v141.

**Priority 3: what rounds 13–16 left out** (`docs/stress-tests.md`, the list after "Not yet stress-tested"). Pick what you can do in the remaining time, and say which.

## 5. Deliverables

- `psi_star/stress24e/`: one script per block, fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v24e.md` in the format of round 23, with sections **Readings** and **Not tested**.
- Work on a branch `stress-test-v24e`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v100.md` … `v103.md`, `v109`, `v113`, `v116`, `v118` … `v121`, `v123`, `v124`, `v126`, `v127`, `v136`, `v209`;
- `docs/lean-review.md` (what Lean has for v94–v141 and v209);
- `docs/stress-tests.md` (what rounds 13–16 covered);
- `docs/checking-pitfalls.md`.
