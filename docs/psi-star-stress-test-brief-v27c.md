# Brief: stress test, round 27c: the odd–even partitions beyond the circle method (v214–v232), and what 26a left

Written 24 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. This is **27c**; round 27 is described in `docs/psi-star-stress-test-brief-v27a.md` §0. Run it in a fresh session.

## 1. Why these items

From the sections "Not tested" of rounds 23c, 24a, 24b and 26a:

- **The series at q = ±i and the sixth roots.** Theorem 232 (v219), Corollary 85 (b) (v220, the series C⁽⁴⁾_{J₄} against exact (−1)ⁿV₁(n)), Theorems 234, 236 (v221, v225) with S₆ and C⁽⁶⁾ were never tested with their full series: 23c had no d^±_j, 24b no coefficients beyond j ≈ 7. Lean now proves Theorem 232 and Lemma P273 without hypotheses and Theorem 234 for J = 1 given (L1); the numerical content (how many terms, the size of the remainder) is not in Lean.
- **Theorems 227–230, Corollaries 77–81** (q = i, the orders 3 and 6, the circle): Priority 2 of 23c, never run. In Lean (Theorems 227 and 229 are inputs of Corollary 89, whole; Theorem 230 and Corollary 81 whole).
- **Theorems 237–240 at q = −1** with Padé–Borel sums; Observations M86–M95 (23c Priority 3, 24a, 24b). Theorem 237 and Corollary 92 are now whole in Lean; Theorem 240 is given the saddle lemmas (P298 (a) at the conjugate saddle, P299 (b)).
- **Lemma P298 (a)** (the rationality of ϱ_j), its proof not read (24a); β₁ not recovered from ϱ_j at y = e^{2πi/3}.
- **What 26a left:** Lemmas P238–P242, P244–P249 at new points; the elementary facts (i)–(iv) after Lemma P269 (v218); Lemma P270; Corollary 87 (b) with more terms of the sixth-root series; M90 (a).
- **v225 Lemmas P286, P287** and the table of exponents in the proof of Theorem 236 were not recomputed (24a).

Round 26a reconstructed α_j, β_j exactly for j < 170; its report (`docs/psi-star-stress-test-v26a.md`) describes the method. You may use its printed values as data, not its code.

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v210` … `v232` or their check scripts, and nothing from `psi_star/stress23c`, `stress24a`, `stress24b`, `stress25a`, `stress26a` (read their reports, not their code).

## 3. Pitfalls

- **Exact coefficients** (OE(n), p(n), V₁(n)): compute them exactly, modulo several primes with CRT (26a: 26 primes below 2⁴⁰ to n = 200 000).
- **Gaussian-integer coefficients** must not pass through Python complex numbers (26a's slip: W\* wrong beyond n ≈ 2500).
- **Arc sums:** sum far enough (26a: to k = 13n; 8n was not enough).
- **Branch cuts and ball arithmetic** (`docs/checking-pitfalls.md`).

## 4. What to test, in order of priority

**Priority 1.**
- **The coefficients d^±_j** at q = ±i (Lemma P273) and at the sixth roots (Theorem 229), from the recipe, to j ≈ 40 at least; their factorial growth against Lemma P273 (c).
- **Theorem 232 and Corollary 85 (b):** C⁽⁴⁾_{J₄}(n) against exact (−1)ⁿV₁(n) and against c(n) − C_J(n), n from 10³ to 10⁵; report log|error|/√n against 0.4999.
- **Theorems 234, 236 with S₆ and C⁽⁶⁾** at the same n.

**Priority 2.**
- **Theorems 227–230, Corollaries 77–81** at three t and σ across their ranges.
- **Theorems 237–240 at q = −1** with Padé–Borel sums; **Lemma P298 (a):** compute ϱ_j, test rationality, recover β₁ at y = e^{2πi/3}.
- **What 26a left** (the list in §1).

**Priority 3.** Observations M86–M95; v225 Lemmas P286, P287 and the exponent table.

## 5. Deliverables

- `psi_star/stress27c/`: one script per block, fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v27c.md` in the format of round 23, with sections **Readings** and **Not tested**.
- Work on a branch `stress-test-v27c`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

`docs/addendum-v214.md` … `v232`; `docs/psi-star-stress-test-v23c.md`, `-v24a.md`, `-v24b.md`, `-v25a.md`, `-v26a.md` (reports only); `docs/lean-review.md`; `docs/checking-pitfalls.md`.
