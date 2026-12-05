# Brief: stress test, round 15a: k = 1, the member y = q and what is left of the two halves (v89–v92, v98)

Written 6 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 15 tests everything rounds 13 and 14 left out, and what is new since (v142). It is split into five briefs; run each in a fresh session (round 14d stopped after one item, as the fourth brief of an evening):
- **15a, this one:** k = 1: the member y = q (v89–v92), Theorem 107, Corollary 5, Lewis–Zagier.
- **15b** (`docs/psi-star-stress-test-brief-v15b.md`): k = 2, the analytic side: what is left of v109–v119.
- **15c** (`docs/psi-star-stress-test-brief-v15c.md`): k = 3 and k = 4: Theorems 125, 126 (Step 2), 129, 130 and v142 (Theorems 137–139).
- **15d** (`docs/psi-star-stress-test-brief-v15d.md`): k = 2, the algebraic side: the rule as an integral (v102), Theorem 113, Observation M15, the proofs round 13a tested but did not read.
- **15e** (`docs/psi-star-stress-test-brief-v15e.md`): what round 14d left: v129, v130, the drops of round 12b, the readings of round 12a, Zwegers 2012.

Every round so far has finished Priority 1. Here, Priority 1 is the part that matters most.

The author of this brief wrote none of the addenda. It spot-checked v89–v92 and v98 at a few points, without the integrals.

## 1. Why these items

Round 14b (`docs/psi-star-stress-test-v14b.md`) tested the two halves at roots of unity (Corollary 6 for k = 2, 3; Theorems 104, 106, 109; Lemma P76) and stopped before:
- **Theorem 107** (v98): Ĝ(−Qᵏ) ∼ 𝒢(−q^{−k}; q) at q = 1/Q, to all orders at every root of unity;
- **the member y = q below the axis** (v89–v92): Theorems 90 (regularised sums), 91 (the law in every direction), 92 (Observation M7; listed as not tested since round 12a), 93, 94 (the triple sum of v85 as a double sum: this is where the double sums of M8, M9 come from), 95, 96, Lemmas P61–P69;
- **Corollary 5** (v98): the L-values D⁺(−k) from the formal series;
- **Lemmas P75, P77** against Lewis–Zagier: round 14b could not reach the source, and v97, v98 prove the lemmas themselves from Lemma P71, so what is open is only the constant and sign conventions.

## 2. Rules

As in rounds 1–14 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**, and for readings **holds** / **gap**.

"Own code" means nothing from `psi_star/v85` … `v99`, including the check scripts of the other instance there. Your own code from rounds 9–14 may be reused (the sums with a direction, the law below the axis, the Maass forms, `psi_star/stress14b/`).

**Readings count as tests.** For each proof read, say whether you read it line by line, and what it leans on that you did not re-read.

## 3. Numerical pitfalls

- **Heights at roots of order N** must scale like 1/(N²(2k + 1)) (round 14b §3); with a fixed range the extrapolation fails.
- **Regularised sums (Theorem 90):** test that the value does not depend on the cut-off where the theorem says so.
- **The pairing of directions:** the wrong pairing (round 12a §3) as control, at points where it can fail.

## 4. What to test, in order of priority

**Priority 1: Theorem 94 and Theorem 92.**
- **Theorem 94 (a), (b)** (v92): the triple sum of v85 against the double sum, exactly to Q⁶⁰⁰; the solution on the lattice. Read the proof.
- **Theorem 92** (Observation M7 of v89) at four x below the axis and three directions; Lemmas P65 (the connection formula), P66 (the method). Read.

**Priority 2: Theorems 90, 91, 93, 95, 96, 107.**
- Theorems 90, 91 at three new x and four directions, with the wrong pairing as control.
- Theorems 93, 95, 96 and Lemma P69: one point each, and a reading of Theorem 93's proof.
- Theorem 107: Ĝ(−Qᵏ) against 𝒢(−q^{−k}; q) for k = −2 … 3 at ζ = −1, i, e(1/3), to order 4, as in round 14b.

**Priority 3: L-values and the source (only if time remains).**
- Corollary 5: the first ten D⁺(−k) from the formal series against the L-values L_{k+1}(k + 1) computed from the coefficients.
- Lewis–Zagier, *Period functions for Maass wave forms. I*, Ann. of Math. 153 (2001) 191–258: if you can reach it, compare the constants and signs of the statements quoted in Lemmas P75, P77. If not, say so; do not spend time searching.

## 5. Deliverables

- `psi_star/stress15a/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v15a.md` in the format of round 14b, with a section **Readings** and a section **Not tested**.
- Work on a branch `stress-test-v15a`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v85.md`, `v86.md`, `v88.md` (Theorem 89), `v89.md` … `v92.md`, `v94.md` (Lemma P71), `v97.md`, `v98.md`;
- the reports of rounds 12a, 14b.
