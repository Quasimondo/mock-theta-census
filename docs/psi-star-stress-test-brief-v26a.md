# Brief: stress test, round 26a: the odd–even partitions, the circle method itself (v210–v213) and what 25a left

Written 24 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. This is **26a**. Run it in a fresh session.

## 0. Round 26

Round 26 takes what is still left after round 25: the addenda on the list "not yet stress-tested" in `docs/stress-tests.md`, the sections "Not tested" of the reports of round 25, and the leftovers of rounds 13–16 that no later round reached. Four briefs, independent of each other, one session each:

- **26a:** the odd–even partitions: the circle-method addenda v210–v213 (never stress-tested), and what 25a left (Lemmas P270, P271 of v218, Corollary 87 (b), M90 (a), the fourth-root series C⁽⁴⁾).
- **26b:** the Bringmann–Lovejoy–Rolen block, what 25b left: v251 Theorem 278, v271, the observations M11–M14, M17, M23, M24, M27 and the closed forms of v128 (v100, v101, v103, v109, v116, v119, v128, v136).
- **26c:** the z-family and g₃, what 25c and 25d left: v243 Theorem 262 and Lemma P328 (c), Theorem 261 (a), (b), (d), (f), the g₃ radial limits at ‖α‖ < 1/6 for 7 ≤ k ≤ 12, v233 Corollary 98, v234 M97 (b), v237 M99 (b) and its valuations, the growth statements at m = 45, and the paper's Theorems 2.3 (ii), 2.5 beyond the ranges of 25d.
- **26d:** the old ψ\* chapter, what rounds 13–16 left (v89–v92, v110, v111, v115–v121, v129, the readings of Theorems 64 and 77 (a), Lemma P104 against Schoeneberg and Serre).

**Lean status matters for the priorities.** Much of what these rounds test is now kernel-checked (`lean/lean-status.json`, reviewed in `docs/lean-review.md`): Lean proves the statements as formalised, from the definitions in Lean. The useful tests are then (1) that the objects of the text are the objects Lean defines (compute both from the text's definitions and compare), (2) numerical content Lean does not state (constants, tables, limits, growth), and (3) results that are not or only partly in Lean. Each brief says which is which.

## 1. Why these items

- **v210–v213** are the core of the circle method for OE(n) (Theorems 221–226: the arc integral at q = 1 as the cut Bessel series, Conjecture 1 with both series cut, the explicit cuts and error O(e^{0.994√n}) of Theorem 225, and the identification a_j = α_j, b_j = β_j of Theorem 226). They are formalised in Lean (Theorem 225 with explicit cuts, Theorems 222–223 in soft form, Theorem 226, Corollaries 75–76), but were never stress-tested: no one has compared the explicit constants and cuts of Theorem 225 with exact OE(n), or the lemmas of v210 (P238–P243) and v211 (P244–P247) numerically at new points.
- **25a left:** the elementary facts (i)–(iv) after Lemma P269; Lemmas P270 and P271 of v218 (now in Lean; the numerical sizes of the remainders are not); Corollary 87 (b) beyond two terms of the sixth roots; M90 (a); and the series of the fourth roots C⁽⁴⁾ (Corollary 85 (b) of v220).

Notation as in v210 §0, v218 §0.

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v210` … `v232` or their check scripts, and nothing from `psi_star/stress23c`, `stress24a`, `stress24b`, `stress25a` (you may read their reports, not their code).

## 3. Pitfalls

- **Exact OE(n), p(n):** compute them exactly (the product formula of 𝒪, Euler's recurrence), never in floating point. Round 25a has exact coefficients to n = 160 000; recompute your own.
- **The Bessel and Hankel terms** need high precision at large n (the terms are of size e^{√(Vn)} and cancel); use mpmath at a precision that you double once to confirm.
- **Explicit constants:** where the text gives an explicit constant (Theorem 225: O(e^{0.994√n}) with explicit cuts), report the measured ratio |error|/bound over a range of n, and its maximum.
- **Ball arithmetic and branch cuts** (`docs/checking-pitfalls.md`): build your own cut detector, as 24a and 25a did.

## 4. What to test, in order of priority

**Priority 1.**
- **v212 Theorem 225:** OE(n) − M_J(n) − (−1)ⁿW_{J′}(n) with the text's cuts J, J′, against e^{0.994√n}, for about twenty n from 10³ to 10⁵. Is the error of the stated size, and how far below the bound?
- **v211 Theorems 222, 223 and v210 Theorem 221:** the arc integral M\*(n) against the cut Bessel series with cut ≈ 0.516·√n; the two-sided statement of Theorem 222 at the same n.
- **v213 Theorem 226, Corollaries 74–76:** a_j = α_j, b_j = β_j for j up to 160 from two independent recipes (the recipe (S) and the coefficients of the proved expansions).

**Priority 2.**
- **v210 Lemmas P238–P243, v211 Lemmas P244–P247, v212 Lemmas P248–P250 (numerically):** the bounds at new points, including the edges of their domains; the constants of P243 (b) and P250 (c) against measured remainders.
- **What 25a left:** v218 Lemmas P270, P271 (b) (the remainder after J terms against its bound, 0.4 ≤ σ ≤ 8); the elementary facts (i)–(iv) after Lemma P269 on a fine grid; Corollary 87 (b) with more terms of the sixth-root series; M90 (a); Corollary 85 (b) of v220, the fourth-root series C⁽⁴⁾ against exact (−1)ⁿV₁(n).

**Priority 3.** Corollary 73 of v210 and Observation M85 of v212 (exact, to twice the text's range).

## 5. Deliverables

- `psi_star/stress26a/`: one script per block, fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v26a.md` in the format of round 23, with sections **Readings** (if any proof was read) and **Not tested**.
- Work on a branch `stress-test-v26a`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

`docs/addendum-v210.md` … `v213`, `v218`, `v220`, `v221`, `v224`; `docs/psi-star-stress-test-v25a.md` (report only); `docs/lean-review.md` (what Lean has for v210–v232); `docs/checking-pitfalls.md`.
