# Brief: stress test, round 13d: the proofs for k = 3 and k = 4: Theorems 125–135 (v125, v131–v140)

Written 5 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 13 is split into four briefs (13a: the k = 2 chain; 13b: "not mock modular"; 13c: the vector of all k; **13d, this one**); see `docs/psi-star-stress-test-brief-v13a.md` for the list.

Every round so far has finished Priority 1 and dropped the rest. Here, Priority 1 is the part that matters most.

The author of this brief wrote none of the addenda. It checked v131–v136 exactly (`psi_star/v135/check_v131_135.py`, `psi_star/v136/check_v136.py`): every statement of Theorems 126–130, Lemmas P107, P108 and Observation M27 (a)–(c) agrees, far beyond the ranges of the addenda, and negative controls fail. It did not check v125 or v137–v140, and it read none of the proofs.

## 1. Why these items

For k = 3 and k = 4 the statements are exact identities between q-series and finite sums. Where they were checked, they hold far past where any error could hide. So the risk is not in the statements but in the proofs: a proof that does not prove what it claims leaves a true statement unproved. Most of these proofs were written with another model (ChatGPT) and read by Fable; v137–v140 are from this week and have not been checked at all.

- **k = 3:** Theorem 125 (v125: the collapse to three single sums; proved), Theorem 126 (v131: det 𝐙 = −1, by a Casoratian of three q-difference equations of order three), Lemma P107 and Theorem 127 (v132), Theorem 128 (v133: the Bailey pair I(3), by Lemma P107 and a six-term identity), Theorem 129 (v134: Rogers' three identities of modulus 14), Theorem 130 and Lemma P108 (v135: the eight pairings, from Lemma P82 and the q-Gauss sum).
- **k = 4:** Theorems 131, 132 (v137, v138: rank two of the arrays P_{i+m,2i} and P_{i+m+1,2i+1}, by generating functions, systems of order four in m and telescoping certificates; Lemmas P109, P111), Theorems 133, 134 (v139: ℓ = 2, 3, 4 in the spaces of ℓ = 1; Lemma P112), Theorem 135 (v140: the formula for the terms, part (a) of Observation M27), Corollaries 15–17.
- **Not examined by anyone:** part (d) of Observation M27, the convergence of the sums over s that turn the terms into R_{4,ℓ}; and the analogous step for k = 3 in Theorem 125.

## 2. Rules

As in rounds 1–12 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**, and for readings **holds** / **gap** (what is missing, and whether you could fill it).

"Own code" means nothing from:
- `psi_star/v125`, `v131` … `v140`, including the check scripts of the other instance (`check_v131_135.py`, `check_v136.py`).

**Readings count as tests, and here they are the main test.** For each proof read, say whether you read it line by line, and what it leans on that you did not re-read. A step that is "checked by computation" in the addendum counts as proved only if the computation is a finite verification of an exact identity (a certificate), not a check to some order.

## 3. Pitfalls

- **Certificates.** A telescoping certificate R(m, d) for a sum over d proves a recurrence in m only if (i) the certificate identity holds as an identity of rational functions, (ii) the boundary terms vanish at both ends of the range of d, (iii) no denominator of R vanishes inside the range. Check all three for each certificate of v137, v138, v139 with your own symbolic code (sympy or a CAS of your choice).
- **Order-four systems with two initial relations.** The step "two initial relations cut four dimensions to two" needs the relations to hold for all m, not for the first values; check how each is proved.
- **Termwise identities.** Theorems 133, 134 are termwise: check them as identities in the summation variables, not only after summation.
- **Formal series against functions.** Theorem 125 and M27 (d) pass from finite sums over s to series; say where convergence in |Q| < 1 is used.

## 4. What to test, in order of priority

**Priority 1: the k = 4 proofs (v137–v140).**

- **Theorem 135 (v140)**, the shortest: read; test the formula against the rule of v101 at three values of Q and symbolically in Q for s, κ ≤ 6.
- **Theorem 131 (v137) with Lemma P109:** read the generating function in i (a single sum over d with R_d the integer-power part of (t; Q)_d), the system of order four in m, the two certificates. Verify the certificates symbolically (§3). Test K(i, m) = C_m·K(i, 0) + (D_m − C_m)·(K(i, 1) − K(i, 0)) exactly for i, m ≤ 25, and the symmetry K(i, m)(Q) = K(m, i)(1/Q) for i, m ≤ 10 symbolically.
- **Theorem 132 (v138) with Lemma P111:** the same for the odd array; the certificate with two free parameters, and the claim that relations of that shape form exactly a two-parameter family.
- **Theorems 133, 134 (v139) with Lemmas P110, P112:** the termwise identities symbolically; the conclusion "rank exactly two" (exactly, not at most).
- **Corollary 17:** that (b), (c) of M27 follow for all ℓ, s, κ from Theorems 131–135.

**Priority 2: the k = 3 proofs (v125, v131–v135).**

- **Theorem 126 (v131):** the three q-difference equations, the Casoratian, and the step from "D(x) is constant" to D = −1 (what fixes the constant). Read; test the equations at x = Q^m for m = −5 … 5.
- **Lemma P107 and Theorem 128 (v132, v133):** the elementary lemma that multiplies β_n by Qⁿ, and the six-term identity. Read; test the six-term identity symbolically for n ≤ 15.
- **Theorems 129, 130 (v134, v135):** read the use of the q-Gauss sum and of Lemma P82; check the q-Gauss step at the parameters used.
- **Theorem 125 (v125):** read the collapse to three single sums.

**Priority 3: what nobody has examined (only if time remains).**

- **M27 (d):** for ℓ = 1, …, 4, compute A_{ℓ,s}, B_{ℓ,s}, A°_{ℓ,s}, B°_{ℓ,s} (the coefficients of Corollaries 15–17) for s ≤ 60 at Q = 0.3, 0.7, −0.6, 0.5i, 0.8·e(0.1), and report whether Σ_s converges and how fast. If the sums converge, compare λ_ℓ·Σ w_i u_{−2i} + … with R_{4,ℓ} computed from the rule directly.
- The same question for the sum over s in Theorem 125 (k = 3).

## 5. Deliverables

- `psi_star/stress13d/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v13d.md` in the format of round 12a, with a separate section **Readings** (here the longest).
- Work on a branch `stress-test-v13d`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v101.md` (the rule), `v125.md`, `v131.md` … `v140.md`;
- `docs/addendum-v104.md` (Lemma P82), `v107.md` (Lemma P88, the recurrence of a_κ, b_κ);
- `docs/blr-components-theorems-v1.md` §0.2 (notation, including G of v125).
