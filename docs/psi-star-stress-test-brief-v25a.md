# Brief: stress test, round 25a: the odd–even partitions, what rounds 23c, 24a and 24b left (v214, v218, v220, v221, v224; n to 10⁵)

Written 24 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. This is **25a**. Run it in a fresh session.

## 0. Round 25

Round 25 takes the leftovers: the addenda still on the list "not yet stress-tested" in `docs/stress-tests.md`, and what the briefs of round 24 named but did not reach (their sections "Not tested"). Four briefs, independent of each other, one session each:

- **25a:** the odd–even partitions: the large orders (v214), the three certificates P269, P275, P278 (v218, v220, v221), v221 Corollaries 87, 88 and Observation M88, v224 Observations M90–M92, and n up to 10⁵.
- **25b:** the Bringmann–Lovejoy–Rolen block: v209 (what 24e did not reach), v100, v101, v103, v109, v113, v116, v119, v128, v136, v249–v251, v253, v271, and the leftovers of rounds 13–16.
- **25c:** the third-order and universal mock theta functions by Gemini Neon: v238–v240, v242, v243 (radial limits of g₃, q-Padé approximants and irrationality exponents).
- **25d:** the z-family: v233, the parts of v234 and v237 that 24c did not reach, and the parts of the z-family paper Part I that 24d did not reach.

## 1. Why these items

- **v214** (the large orders of α_j, β_j; Observation M86, Lemma P255) has nothing in Lean and was never tested. Round 24a located the nearest Borel singularities, at V (for 𝔟_i) and at 2π²/5 (for the α_j); v214's large-order relation should be consistent with both.
- **The certificates** of Lemmas P269 (v218), P275 (a), (b) (v220) and P278 (v221) are computer-assisted and not in Lean (Lean has P275 (c) only). Rounds 23 and 24 rebuilt the seven certificates of v222–v230 but not these three.
- **v221** Corollaries 87, 88 and Observation M88: round 24b found the remainder after C⁽⁶⁾₈ at the tenth-root level of M87, but did not test 87, 88, M88 separately.
- **v224** Observations M90–M92 (the other side 𝒪(1/q) = G(−1; q)): not tested. Corollary 90 was tested in 24a.
- **n up to 10⁵** for Theorems 231 (v218), 233 (v220) and 243 (v232), with J = ⌊√n/2⌋. Round 24b stopped at n = 32 999 because the β_j, α_j to j ≈ 160 were not at hand. Round 24b also predicts that the q = ±i term takes over the remainder of Theorem 243 beyond n ≈ 5·10⁴: test that prediction.

Notation as in v218 §0 and v222 §0.

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v210` … `v232` or their check scripts, and nothing from `psi_star/stress23c`, `stress24a`, `stress24b` (you may read their reports, not their code).

## 3. Pitfalls

- **Ball arithmetic and branch cuts** (`docs/checking-pitfalls.md`): python-flint `acb` does not flag a box that crosses the cut of log or of a power. Round 24a built an explicit cut detector; build your own.
- **Exact p(n), OE(n) to 10⁵:** compute them exactly (Euler's recurrence, or the product), not in floating point. For OE(n) use the product formula of 𝒪 or the recurrence of v189.
- **The coefficients to j ≈ 160** need several hundred digits: the recipe (S) of v213, or a fit at about 2000 digits. Check your coefficients against the first 20 of v45 and against the closed forms of 24b before using them.
- **Large-order fits:** fit with at least three terms of the large-order expansion and report the stability of the fitted constant over two windows of j.

## 4. What to test, in order of priority

**Priority 1.**
- **The three certificates.** Rebuild P269, P275 (a), (b) and P278 with your own interval code and your own subdivision. Report the true margins (the smallest value of the certified quantity), and whether the text's margins are the true ones.
- **n up to 10⁵.** Theorems 231, 233 and 243 with J = ⌊√n/2⌋ at about twenty n between 3·10⁴ and 10⁵, in units of the stated error. For Theorem 243: identify the terms of the remainder (period 3 from q = ω, period 4 from q = ±i) and the n where the second overtakes the first.

**Priority 2.**
- **v214:** the large-order relations of α_j and β_j, to j as high as your coefficients go; Observation M86 and Lemma P255 beyond order 60. Check the constants against the singularities found in 24a (S = −2π²/5 at q = 1, S = i·Cl₂(π/3) at q = −1).
- **v221:** Corollaries 87, 88 and Observation M88, each against exact p(n).

**Priority 3.**
- **v224:** Observations M90, M91, M92, exactly where the coefficients are integers (to at least twice the range of the text).

## 5. Deliverables

- `psi_star/stress25a/`: one script per block, fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v25a.md` in the format of round 23, with sections **Readings** (if any proof was read) and **Not tested**.
- Work on a branch `stress-test-v25a`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

`docs/addendum-v214.md`, `v218`, `v220`, `v221`, `v224`, `v232`; `docs/psi-star-stress-test-v23c.md`, `-v24a.md`, `-v24b.md` (reports only); `docs/lean-review.md` (what Lean has for v210–v232); `docs/checking-pitfalls.md`.
