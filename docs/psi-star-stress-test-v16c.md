# Stress test, round 16c: the algebraic side for k = 2, 3, 4 (M15, Theorems 129, 130, Lemma P82, v142 §6)

6 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v16c.md`. This session also ran rounds 13–16b and wrote the brief.

Scripts: `psi_star/stress16c/` (README, complete output in `run_log.txt`). Own code: nothing from `psi_star/v101` … `v108`, `v125`, `v128`, `v131` … `v142`. Reused own code from rounds 13d, 14b and 15d, as listed in the README.

**Done:** Priorities 1 and 2 in full. From Priority 3: the five readings, each with a new test.
**Not done:** the source check of Schoeneberg's theorem and of Serre's valence formula. I could not reach a printed source; details below.

## Summary

**Nothing is violated, and the readings found no gap.**

**Observation M15 holds at the orders asked, and beyond them.**

| k | identities | order | time |
|---|---|---|---|
| 3 | 24/24 | Q⁶⁰⁰ | 5.2 min (4 min of it for 2u_j down to index −636; ≤ 20 s per component) |
| 4 | 40/40 | Q²⁰⁰ | 59 s |
| 4 | 40/40 | Q⁴⁰⁰ | 3.5 min |
| 5 | 60/60 | Q¹⁵⁰ | 74 s |

The k = 4 run to Q⁴⁰⁰ and the k = 5 run are beyond the brief. v105 has M15 for all k, and k = 5 had not been tested before.

- **Route.** The rule of v101, term by term, as in round 15d. I did not use Theorem 135 or 141. The speed-up is regrouping only:
  - every term is (−1)ʲ·[bin]·[c; j]·Q^{base}·u_{j−c−a}·Q^{−b} for a monomial c·q^b·x^a of φ_α or ψ_m;
  - the part that does not depend on the monomial is summed over the chains and j into S_κ (κ = c − j) once per (k, ℓ, family), and then shared by all α;
  - [c; j] is built row by row by Pascal's rule, truncated to the order needed.

  This is the same finite sum as in round 15d, in another order.
- **Check against round 15d:** at Q⁶⁰ the new code gives exactly round 15d's rule for every component of k = 2 and k = 3, and for k = 4, ℓ = 1 (10 components). The old code needed 1–2 min per component of k = 4 at Q⁶⁰; the new one needs under a second once S_κ is built.
- **Control:** for k = 3, ℓ = 1, α = 5, B against the cone of β − 2 fails; against the right cone it holds.

**Theorem 129 (v134): holds.**
- (i) The closed forms of η′ and η″, for n < 62.
- (ii) The three Bailey pairs B_n(η), B_n(η′), B_n(η″) = Q^{cn}(−Q; Q)_n, for n ≤ 30.
- (iii) (Q)∞G₀, (Q)∞G₁, (Q)∞G₂ against the theta series Θ₁, Θ₃, Θ₅, to Q⁵⁰⁰.
- (iv) ζ₁, ζ₂, ζ₃ from their definitions against Rogers' three products of modulus 14, to Q⁵⁰⁰.
- Control: ζ₁ against the product of ζ₂ fails.

**Lemma P82 (v104): holds.** a_κ = Q^κe_κ and b_κ = Q^{κ−1}D_κ from Schur's recurrence; (E1), (E2), (O1), (O2) exactly for κ ≤ 100. Control: the exponent 10j² + 3j in (E1) fails.

**Theorem 130 (v135): all eight pairings hold to Q³⁰⁰**, as series in r = Q^{1/2} to r⁶⁰⁰: 𝔘[a], 𝔘[b], 𝔘°[a], 𝔘°[b], 𝔙[a], 𝔙[b], 𝔙°[a], 𝔙°[b] against Π_r or Π_Q times the stated power and N(ρ, σ).
- Controls: N(1, 2) for N(1, 1), and N(2, 3) for N(2, 4); both fail.
- My first run reported 𝔙°[b] as failing. The cause was my comparison: I compared a series truncated at r⁶⁰⁰ with one shifted by r⁻² and truncated at r⁵⁹⁸. Compared at the same order, it holds.

**v142 §6: holds.** The four recurrences of the weighted generating functions for (𝒜, 𝒞), (ℬ, ℰ), (𝒜°, 𝒞°), (ℬ°, ℰ°), and the first-order relation (p(𝖳) − x)𝒞 = −Q(p(𝖳) − x)𝒜 − Q²x𝖳𝒜, all coefficientwise in x for m ≤ 30, to Q²⁰⁰.
- The sequences come from the recurrences of Theorems 131 (b) and 132 (b) (my round 13d code).
- Control: Q³ for Q² in the first recurrence fails.
- v142 notes two factors corrected against the other model's version. The corrected forms are the ones that hold.

**Priority 3, one new test each:**
- **Theorem 112:** the eight evaluations to Q⁴⁰⁰.
- **Theorem 115:** the four sums to Q⁴⁰⁰.
- **Theorem 118:** (Q)∞z = T_a for the four Rogers series to Q¹⁰⁰⁰.
- **Lemma P88:** Schur's identities, from the sums X_s(L), for κ ≤ 120.
- **Theorem 114:** I took the coefficient of u_{−κ} in rule(A₃(2, ℓ)) from my own rule (S_κ with the monomials of φ₃). It equals the formula of Theorem 114, Q^{i²−2i}z₀₁/(Q)_{2i}, −Q^{i²−i−1}z₀₀/(Q)_{2i+1} for ℓ = 1, and the two for ℓ = 2, for κ ≤ 30 to Q¹⁵⁰.

  This tests Theorem 114 itself, the collapse of the rule, and not only its consequence through M15.
- All hold.

## Table

| Item | Test | Label |
|---|---|---|
| Observation M15, k = 3 | 24 identities, exact to Q⁶⁰⁰ | **holds** |
| Observation M15, k = 4 | 40 identities, exact to Q²⁰⁰ (and Q⁴⁰⁰) | **holds** |
| Observation M15, k = 5 | 60 identities, exact to Q¹⁵⁰ | **holds** (beyond the brief) |
| Theorem 129 | (i), (ii) exact; (iii), (iv) to Q⁵⁰⁰ | **holds** |
| Lemma P82 | κ ≤ 100 | **holds** |
| Theorem 130 | 8 pairings to Q³⁰⁰, 2 controls | **holds** |
| v142 §6 | 4 recurrences and the first-order relation, m ≤ 30, Q²⁰⁰ | **holds** |
| Theorems 112, 114, 115, 118, Lemma P88 | one new exact test each | **holds** |
| Schoeneberg, Serre against a printed source | — | **could not test** |

## Readings

**Theorem 129 (v134 §2). Read line by line. Holds.**
- Step 1: the telescoping of T_n is right, and so is (Lη)_n for both parities.
- Step 2: I redid the induction for T′. The term k = 2j + 1 added to T′_{2j} cancels −Q^{1−j(j−1)}. The term k = 2j added to T′_{2j−1} gives T′_{2j}.
- Step 3: the condition (E_n) holds for both parities, as stated.
- Step 4: the c = 1 reflection i = −j − 1 gives 7i² + 5i + 1 = 7j² + 9j + 3 with the opposite sign.
- Step 5: ζ₁ = (1 + Q⁻¹)G₁ − Q⁻¹G₂ by (e3) at x = Q. I did not re-read (e3) of Theorem 126.
- Step 6: Jacobi.
- It leans on Lemma P107 and on (e3) of Theorem 126, which I did not re-read. Both are confirmed by (ii) and (iv) numerically.

**Lemma P82 and Theorem 112 (v104 §3). Read line by line. Holds.**
- Pascal's two forms give [L; m] − [L; m−1] = Q^m[L−1; m] − Q^{L−m+1}[L−1; m−2]. The reflections j ↦ −j and j ↦ −j − 1 in (E1) and (O1) are right.
- In Theorem 112 each line is the summation Σ_i Q^{i²}[2i; i−ρ]/(Q)_{2i} = Q^{ρ²}/(Q)∞ applied term by term. I checked the exponents of lines 1, 2 and 5 by hand.

**Theorem 114 (v105). Read line by line. Holds.**
- The shift from F₃ to A₃ (one more factor Qⁿ, so Q^j u_j for Q^{j−1}u_{j−1}) is right.
- The coefficient (−1)^{κ−χ}Q^{((κ−2)²−(χ−1)²−4)/4}Z_{χ,[κ+1−χ]}/(Q)_κ reduces correctly to the four cases.
- Tested directly above.

**Theorem 115 (v105).** Read the proof and the example line (N(1, 2)); the other three are "the same way". Tested.

**Theorem 118 and Lemma P88 (v107). Read line by line. Holds.**
- In P88, c_s(2m) = 10m² + m − 4sm and c_s(2m+1) = 10m² + 11m + 3 − 4sm − 2s.
- In case A, the lower indices a − 2 = b + 1 and the exponents agree (both 10m² + 6m + 1 − 4sm − s + j), and the signs are opposite, so the terms cancel. I redid this.
- Case B in the same way.
- Theorem 118 is Lemma P87 (b) with Cauchy's sums (C0), (C1). Lemma P87 itself I did not re-read; Theorem 118 is tested to Q¹⁰⁰⁰.

**Schoeneberg's theorem and Serre's valence formula.** Not checked against a printed source.
- Serre's *A Course in Arithmetic* (cited in v106 for the valence formula) is not reachable from this session.
- For Schoeneberg, v106 relies on arXiv:2512.15334, Theorem 7.2. I could reach only its abstract. It confirms the paper gives explicit coefficients of the Weil representation of Mp₂(ℤ), but I did not read Theorem 7.2 itself.
- So the source check of v106 stands as it is. I added nothing to it.

## Not tested

- The source checks above.
- Theorem 141 of v145 for general k: not used (the route does not need it), and not tested.
