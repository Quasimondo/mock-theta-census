# Brief: stress test, round 14a: the foundations of "not mock modular" (v109–v120)

Written 5 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 14 is split into four briefs, which can run in parallel:
- **14a, this one:** the blocks under Corollary 14: Theorems 120–123, Corollaries 12, 13, Lemmas P90–P99 (v109–v120); what round 13b left out.
- **14b** (`docs/psi-star-stress-test-brief-v14b.md`): the member y = q (v89–v92) and the two halves at roots of unity (v97–v99).
- **14c** (`docs/psi-star-stress-test-brief-v14c.md`): the rule and the rest of k = 2, 3, 4 (v101–v105, v128, v125, v134, v135, v141).
- **14d** (`docs/psi-star-stress-test-brief-v14d.md`): old leftovers (v129, v130, rounds 12a, 12b, Zwegers 2012).

Every round so far has finished Priority 1. Here, Priority 1 is the part that matters most.

The author of this brief wrote none of the addenda. It spot-checked v113–v120 (exact lemmas; Corollary 13 (iii) and Observation M22 at a few points; `psi_star/v114/check_v113_114.py`, `psi_star/v120/check_v115_120.py`), not v109–v112, and read none of the proofs.

## 1. Why these items

Round 13b (`docs/psi-star-stress-test-v13b.md`) tested the end of the chain of Corollary 14: Theorem 124 on its ray, the certificate of Lemma P103, Lemma P101, every constant of Theorem 124 and Lemmas P101–P103. It did not reach what Theorem 124 rests on:

- **Theorem 120** (v110; Observation M17 of v109): the state integral that the blocks of k = 2 satisfy, with **Lemma P90** (its part (ii) as corrected in v124) and **Theorem 121** (the same integral with the off-lattice solutions of k = 1 inserted).
- **Theorem 122** (v118) and **Theorem 123** (v120): Laplace's method at the saddle points 2πi/3 and 4πi/3, uniformly for 0 < arg x ≤ arctan ½; **Corollaries 12, 13**. Their proofs were corrected in v123 (g(1) = 0.674991 as a lower bound, hence 0.3374, 0.2124, 0.0874; 3 ln 2/(16π) = 0.04137 → 0.0413; Step 6 written out).
- The exact identities underneath: **Lemma P95** (v114: the second solution, a theta quotient), **Lemma P96** (v115: three forms of G′(ε)), **Lemma P99** (v118: ω₀(Y)ω₀(−pY) + ω₀(−Y)ω₀(pY) = 2, and two more).

## 2. Rules

As in rounds 1–13 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**, and for readings **holds** / **gap** (what is missing, and whether you could fill it).

"Own code" means nothing from:
- `psi_star/v109` … `v127`, including the check scripts of the other instance (`check_v113_114.py`, `check_v115_120.py`).

Your own code from earlier rounds may be reused, in particular `psi_star/stress13b/` (G, G′, S_±, the ball-arithmetic constants), and Φ_b from rounds 4 and 6.

**Readings count as tests.** For each proof read, say whether you read it line by line, and what it leans on that you did not re-read.

**Constants, as in 13b:** every numerical constant a proof uses as a bound is recomputed with directed rounding; one table (where, printed value, enclosure, right side or not).

## 3. Numerical pitfalls

- **The decaying block near the real axis.** v118 §0 item 4: Observation M23 (a) holds for the decaying block alone only for ε > 5.87°; below that, what has the asymptotics is the combination M_c. Test M_c, not the block, at small ε, and show the block failing as a control.
- **Uniformity.** Theorems 122, 123 claim uniformity in arg x on (0, arctan ½]. Measure the O(|t|) constant at arg x = 0.3°, 1°, 10°, 26.5° and say whether it stays bounded.
- **c = −0.2/|t|.** Lemma P102 (ii) uses c down to −0.2/|t|, which moves with t: test that end separately.
- **Φ_b near its poles.** Theorem 120 at points where the contour passes close to a pole of Φ_b: report the distance.

## 4. What to test, in order of priority

**Priority 1: Theorems 120, 122, 123 and Corollary 13.**

- **Theorem 120** at six new points (x, u), two with arg x below 2°, one with |u| large; control: the integral with the wrong parity of the parameter.
- **Lemma P90**: (i) numerically on a grid; (ii) with the bound as corrected in v124 (round 13b tested the inequality itself; here test the lemma's conclusion, the lower bound for the q-products and the distance from the poles).
- **Theorems 122, 123:** M_c, N_c for c ∈ {−0.2/|t|, −1, 0, 0.7, 2}, arg x ∈ {0.3°, 1°, 10°, 26.5°}, |t| down to 0.05, against κ·e^{∓iπc/3}·exp(±i·Cl₂/t); fit the O(|t|) term.
- **Read the proofs of Theorems 122 and 123** line by line, including Steps 3, 5, 6 as corrected in v123, and the contour on Im w = 2π/3 (4π/3) and its passage behind the first row of poles.
- **Corollary 13** (i)–(iii): ω₀(±p^{n+1}) at p = −e^{−t/2} for n = −1, 0, 3, 10, with the factor ½(1 ∓ si); and Corollary 12.
- **The constants** of the proofs of Theorems 122, 123, Lemma P90 (0.3374, 0.2124, 0.0874, 0.0413, 0.04, 0.0371, the bound 1.05 of Step 6), table as in §2.

**Priority 2: the exact identities and Theorem 121.**

- Lemmas P95 (i)–(iv), P96 (the three forms of G′(ε)), P99 (i)–(iii): exactly as series in p to p⁴⁰⁰, and P99 (i) at five complex Y.
- Theorem 121 and Lemma P91 at four points; the correction of v110 §0 item 5.
- Lemmas P92, P93 (v111) and the equivalence of (★) with the integral relation (read).

**Priority 3: the measured laws (only if time remains).**

- Observation M22 (v115) at the cusps k = 3, 5 and k = 2, 4, two values of h each; Observation M25.
- Observations M19, M20 (v111), M21 (v113): as power series and numerically.

## 5. Deliverables

- `psi_star/stress14a/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`, the table of constants as `constants.md`.
- `docs/psi-star-stress-test-v14a.md` in the format of round 13b, with sections **Readings** and **Constants**.
- Work on a branch `stress-test-v14a`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v109.md` … `v120.md`; the audits `v123.md`, `v124.md`;
- `docs/addendum-v16.md` (Lemmas Φ, S, F), `v19.md` (Lemmas B, L), `v86.md` (Theorem 87);
- `docs/psi-star-stress-test-v13b.md` (what was tested, the constants table).
