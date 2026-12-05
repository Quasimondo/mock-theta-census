# Brief: stress test, round 15b: k = 2, the analytic side: what is left of v109–v119

Written 6 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 15 is split into five briefs (15a: k = 1; **15b, this one**; 15c: k = 3, 4 and v142; 15d: k = 2, the algebraic side; 15e: what round 14d left); see `docs/psi-star-stress-test-brief-v15a.md` for the list. Run each in a fresh session.

Every round so far has finished Priority 1. Here, Priority 1 is the part that matters most.

The author of this brief wrote none of the addenda. It spot-checked v113–v120 (exact lemmas, Corollary 13 (iii), Observation M22 at a few points), not v109–v112, and read none of the proofs.

## 1. Why these items

Rounds 13b and 14a tested the chain of Corollary 14 from Theorem 120 up: Theorems 120, 122, 123, 124, Corollaries 12, 13, Lemmas P90, P99, P101–P103 and their constants. Left out (`docs/psi-star-stress-test-v14a.md`, "Not tested"):

- **Theorem 121** (v110: the integral of Theorem 120 with the off-lattice solutions of k = 1 inserted equals the rule term plus an explicit correction) with **Lemma P91**, and the correction of v110 §0 item 5;
- **Lemmas P92, P93** (v111: the special points, the corrections there) and the equivalence of (★) with the integral relation;
- **Corollary 10** (v112: the uniqueness step for k = 2; the relation (†) of v108 is equivalent to the conjecture for the six series), after an audit by ChatGPT and Grok;
- the exact lemmas **P94** (v113), **P95** (v114), **P96** (v115), **P97** (v116), **P98** (v117: the two-variable function F(T, Y), its functional equations, a q-difference equation of order four), **P100** (v119: U, V explicitly);
- the observations **M19, M20** (v111), **M21** (v113), **M22** (v115, at other cusps), **M23** (v116, as corrected in v118), **M24** (v119), **M25** (v121);
- Theorem 120 on the boundary contour Γ(¼, ¼) at arg x = 1°, which round 14a could not integrate.

## 2. Rules

As in rounds 1–14 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**, and for readings **holds** / **gap**.

"Own code" means nothing from `psi_star/v108` … `v127`, including the check scripts of the other instance (`check_v108.py`, `check_v113_114.py`, `check_v115_120.py`). Your own code from rounds 13b, 14a may be reused (Φ_b, the blocks, G, G′, S_±, the contours of Theorem 120).

**Readings count as tests.** For each proof read, say whether you read it line by line, and what it leans on that you did not re-read.

**Constants:** as in 13b, 14a, every constant used as a bound is recomputed with directed rounding.

## 3. Numerical pitfalls

- As in round 14a §3 (the decaying block near the real axis; Φ_b near its poles; c moving with t).
- **The exact lemmas** are statements about Laurent series in p or Q: test them as exact series (python-flint), not numerically.

## 4. What to test, in order of priority

**Priority 1: Theorem 121, Lemmas P91–P93, Corollary 10.**
- Theorem 121 and Lemma P91 at four points (two with arg x below 2°), for each of the three solutions of k = 1 off the lattice; the correction of v110 §0 item 5. Read the proof of Theorem 121.
- Lemmas P92, P93: the special points and the corrections, numerically at two x; read the equivalence of (★) with the integral relation.
- Corollary 10 (v112): read; say whether the hypotheses of the uniqueness argument (Lemma P70 of v93) hold for k = 2 as v112 says.

**Priority 2: the exact lemmas.**
- P94, P95 (i)–(iv), P96, P97, P98 (i)–(iv), P100 (i), (ii), (iv): exactly as series to order 400 (p or Q as in the text), and the functional equations of v117 at five complex arguments.

**Priority 3: the observations (only if time remains).**
- M22 at k = 3, 5 and k = 2, 4, two values of h each; M23 (both blocks, as corrected in v118); M25.
- M19, M20 (v111), M21 (v113), M24 (v119) as stated.
- Theorem 120 on Γ(¼, ¼) at arg x = 1°, if you find a contour with enough decay.

## 5. Deliverables

- `psi_star/stress15b/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`, constants in `constants.md`.
- `docs/psi-star-stress-test-v15b.md` in the format of round 14a, with sections **Readings**, **Constants** and **Not tested**.
- Work on a branch `stress-test-v15b`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v86.md` (Theorem 87), `v93.md` (Lemma P70), `v108.md`, `v109.md` … `v121.md`;
- the reports of rounds 13b, 14a.
