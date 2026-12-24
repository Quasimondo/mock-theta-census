# Brief: stress test, round 27a: the off-lattice solutions of v86 and what depends on them (v86, v110, v111, v115, v116, v121)

Written 24 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. This is **27a**. Run it in a fresh session.

## 0. Round 27

Round 27 takes what rounds 23–26 left (their sections "Not tested") and the last addenda that no round has tested as such. Four briefs, independent, one session each:

- **27a:** the off-lattice solutions Hi, Tt, Θ_d of v86 and what needs them: v110 Theorem 121 at small angles, Observations M18 (v110), M20 (v111), M22 (v115), M25 (v121), Lemma P97 (v116). Rounds 16b and 26d stopped here because nobody rebuilt v86's solutions.
- **27b:** the functions U, V of v117–v119 and the observations that need them: M17 (v109), M23 (v116), M24 (v119), M27 (v136); v102 Theorem 110 (c); M13 (v102) to Q¹²⁰⁰; the v100 search.
- **27c:** the odd–even partitions beyond the circle method: Theorems 227–230, 232, 234, 236–240 with their series at q = ±i, the sixth roots and q = −1 (the coefficients d^±_j, C⁽⁴⁾, C⁽⁶⁾), Observations M86–M95, Lemma P298 (the rationality of ϱ_j), and what 26a left (Lemmas P238–P249 at new points, v218 facts (i)–(iv), Lemma P270, Corollary 87 (b), M90 (a), Corollary 85 (b) against exact V₁(n)).
- **27d:** v254–v273 and the z-family, what rounds 23–26 left: the contour certificates of v267–v269 (Lemmas P362–P365, which Lean takes as hypotheses), Theorem 288 at small a beyond X = 81, v257 Theorem 286 alone, Corollary 122 for all k, v266 M110, M111, v260 at odd k, v233 Corollary 98, v237 M99 (b) and its valuations, the growth statements at m = 45, the g₃ radial limits at ‖α‖ < 1/6, v243 Theorem 261 (f) for the other functions, and the paper's Theorem 2.4 near a = 0 at large X.

**Lean status matters for the priorities**, as in round 26 (`lean/lean-status.json`, `docs/lean-review.md`): Lean proves statements from its own definitions; the useful tests compare the text's objects with what the text says, test numerical content Lean does not state, and test what is not or only partly in Lean. Each brief says which is which.

**Literature.** If a test needs a paper, do not read it and do not ask for uploads. Say so in the report under "Not tested"; literature questions go through `docs/literature-requests.md`, filed by the brief writer for the local research session.

## 1. Why these items

- **v86** builds the solutions of the q-difference equation off the lattice (Hi, Tt and the theta quotients Θ_d) and observes the law for them (Observation M4, now proved in Lean below the axis). Everything below is defined through them, and no stress test has rebuilt them.
- **v110 Theorem 121** (the integral over Γ(δ₁, δ₂) as ℛ(u) + 𝒞_k(u)) is proved in Lean; 16b tested it at 1.7° and 1°. The open test is small angles (0.5°, 0.25°) and a second u, where the text's numerics are thin.
- **Observations M18 (v110), M20 (v111):** verified at one or two points in the text; not in Lean.
- **Observation M22 (v115)** (growth at roots of unity) and **M25 (v121)** (the table on the ray, grids of step 0.01): verified, not proved; M22 at further cusps.
- **Lemma P97 (v116)** (the blocks at p = −p₀): proved in the text; not tested numerically, and its parts (i), (ii) are used by Corollaries 12–14, whose Lean forms rest on Theorems 122–124.

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v86` … `v123`, including the check scripts, and nothing from `psi_star/stress16*`, `stress24e`, `stress26d` (read their reports, not their code).

## 3. Pitfalls

- **Small angles:** quadrature on the cone itself (16b); the series converge too slowly. Double the precision once to confirm.
- **Poles:** the off-lattice functions have poles on shifted lattices (v110 Lemma P91 (ii)); keep the contour at a stated distance and report it.
- **"Verified at one point"** observations: test at three new points at least, including one near the edge of the stated range.

## 4. What to test, in order of priority

**Priority 1.**
- **Rebuild Hi, Tt, Θ_d of v86** from their definitions; check them against the q-difference equation and against the lattice values (v110 Lemma P91 (iii): G_k at lattice points equals u_{−m}) at two x.
- **v110 Theorem 121** at arg x = 0.5°, 0.25° and a second u (the three k).
- **v116 Lemma P97 (i), (ii)** numerically at three p₀.

**Priority 2.**
- **Observations M18 (v110), M20 (v111)** at three new (x, u) each.
- **Observation M22 (v115)** at two further cusps; **M25 (v121)** on a finer grid (step 0.002) and on a second ray.

**Priority 3.** v110 Theorem 120 (the input of Theorem 121) at a new point.

## 5. Deliverables

- `psi_star/stress27a/`: one script per block, fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v27a.md` in the format of round 23, with sections **Readings** and **Not tested**.
- Work on a branch `stress-test-v27a`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

`docs/addendum-v86.md`, `v110`, `v111`, `v114` … `v116`, `v121`; `docs/psi-star-stress-test-v16b.md`, `-v24e.md`, `-v26d.md` (reports only); `docs/lean-review.md`; `docs/checking-pitfalls.md`.
