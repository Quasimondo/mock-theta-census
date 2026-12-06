# Brief: stress test, round 16a: what rounds 13–15 skipped for k = 1 (v89–v92, v97, v98, v102)

## 0. Round 16

Written 6 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 16 collects the items that rounds 13–15 listed under "Not tested" or "Dropped" and that no later round covered. It is split into four briefs:
- **16a, this one:** k = 1, the member y = q, the L-values;
- **16b:** k = 2, the analytic side (v110–v121);
- **16c:** the algebraic side for k = 2, 3, 4 (v102–v108, v134, v135, v142, M15);
- **16d:** the old analytic leftovers (Theorem 33, Lemma P5, 𝔱, round 12a's readings, Zwegers 2012).

Run each in a fresh session. The briefs are independent.

Not in round 16: the new addenda v143–v148 (Theorems 140–143, Corollaries 20–24, Observations M29–M35). No stress test has covered them yet; they need a brief of their own.

The author of this brief wrote none of the addenda. He ran rounds 13–15, so own code from `psi_star/stress13*` … `stress15*` exists and may be reused.

## 1. Why these items

- **Round 15a** (`docs/psi-star-stress-test-v15a.md`) finished Priority 1: Theorems 92, 94 and Lemmas P64–P66, P68. It did not reach its Priority 2 or 3:
  - Theorems 90, 91, 93, 95, 96 and Lemma P69 (v89–v92), the remaining links of the member y = q;
  - Theorem 107 (v98), which needs the lattice values of v86;
  - Corollary 5 (the L-values) and the constants of Lewis–Zagier.
- **Round 14b** (`docs/psi-star-stress-test-v14b.md`) also left Theorem 107 and Corollary 5.
- **Round 15d** did not reach Theorem 110 (c) (v102), the kernel form of the rule for k = 2 and 3.

## 2. Rules

As in rounds 1–15 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**, and for readings **holds** / **gap**.

"Own code" means nothing from `psi_star/v85` … `v102`, including the check scripts. Your rounds 13–15 code may be reused:
- `stress13d/lp.py`, Laurent polynomials;
- `stress14b/cor6.py`, the lattice sums with Lemma P79's weights, H_n of BLR, the limits at roots of unity;
- `stress15a/t92.py`, R_μ, K, K₁, the Appell–Lerch m;
- `stress15a/t94.py`, Ĝ from v85, the lattice values u_j.

**Readings count as tests.** For each proof read, say whether you read it line by line, and what it leans on that you did not re-read.

## 3. Pitfalls learned in rounds 14–15

- **Limits at roots of unity:** the heights must shrink like 1/(N²(2k+1)) for a root of order N. With a fixed range, Richardson fails at order ≥ 5 (round 14b).
- **Series with negative shifts** (t_k times Q^{−k(k+2)/4}; Laurent coefficients times 1/(Q)∞): compute every factor to the precision of the final truncation plus the largest negative shift. Rounds 15a and 15c both saw false failures from this.
- **Theorem 91 "with the wrong pairing"** is a control: the law of v89 with the other pairing of the direction must fail. Round 15a's control for Theorem 92 (λ_r(−d) for λ_r(d)) was off by 50 %.

## 4. What to test, in order of priority

**Priority 1: Theorems 90, 91, 93 (v89–v91).**
- Theorem 90: the regularised sums, at four directions μ ∉ B^ℤ and three Q, against a second method of your choice (direct summation with a different regularisation, or an exact series in a variable).
- Theorem 91: the law in every direction, at four x below the axis, two α, and the control with the wrong pairing.
- Theorem 93: read and test at two points. Say what it leans on.

**Priority 2: Theorems 95, 96, Lemma P69 (v92), Theorem 107 (v98), Theorem 110 (c) (v102).**
- Theorems 95, 96 and Lemma P69: read each, and test each as an exact series where it is an identity of series, to Q³⁰⁰.
- Theorem 107: build the lattice values u_k of v86 from the double sums of Theorem 94 (b) (exact in round 15a). Compare the expansion at three roots of unity to five orders, using the residues r_m(s) of round 14b.
- Theorem 110 (c): the kernel form of the rule for k = 2 and 3, as a contour integral at three Q, against the rule built from v101.

**Priority 3: the L-values (only if time remains).**
- Corollary 5 (v97 or v98): the L-values at the first six k, with your own Mellin transform.
- Lemmas P75, P77 against Lewis–Zagier (arXiv math/0101270): the constants and signs of the expansion coefficients, Ch. II (2.33) and Ch. III §3. Say whether you read the source line by line or through a summarising tool.

## 5. Deliverables

- `psi_star/stress16a/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v16a.md` in the format of round 15a, with sections **Readings** and **Not tested**.
- Work on a branch `stress-test-v16a`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- the reports and briefs of rounds 14b, 15a, 15d;
- `docs/addendum-v86.md`, `v89.md`, `v90.md`, `v91.md`, `v92.md`, `v97.md`, `v98.md`, `v101.md`, `v102.md`.
