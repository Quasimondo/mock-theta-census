# Stress test, round 15c: k = 3 and k = 4 — v142 (Theorems 137–139), Theorem 125, Lemma P108

6 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v15c.md`.

Scripts: `psi_star/stress15c/` (README, complete output in `run_log.txt`). Own code: nothing from `psi_star/v104`, `v125`, `v131` … `v142`.

**Done:**
- Priority 1 in full, as tests and readings.
- Priority 2: Theorem 125 (test and reading), Step 2 of Theorem 126 (reading), Theorem 130 (reading, with Lemma P108 tested exactly).
- Priority 3, by reading.

**Not done:** Theorem 129 (v134), and the eight pairings of Theorem 130 as series (Lemma P82 was not re-implemented).

## Summary

**Nothing is violated, and the readings found no gap.**

- **Lemma P114 holds exactly for L ≤ 30 and r, s ∈ −8 … 12**, far outside 1 ≤ r, s ≤ 4 (6836 values X_L(r, s)), in all its parts:
  - the three relations of Y (a), the symmetries and zeros (b), (R1) (c), the initial values (d), the four relations (e);
  - the system (S) and the relation (D) of (f), which no earlier check covered.
- **Theorem 137 (a), (b), (d) hold exactly for m, n ≤ 20.**
  - The sequences a_m … H°_n were computed from their definitions in v137–v139: the recurrences and initial values of Theorems 131, 132, and the formulas of Theorems 133, 134.
  - All 26 identities hold, including the alternative forms with r = 3, 4 and n = −1.
  - Controls (the sign of b_m, X_{2n+3}(1, 2) for G_n) fail.
- **Durfee rectangle identity and Lemma P115.** The identity Σ_{n₂−n₁=d} Q^{n₁n₂}/((Q)_{n₁}(Q)_{n₂}) = 1/(Q)∞ holds to Q²⁵⁰ for d = −6 … 6. Lemma P115 holds for all 144 pairs (r, s) in −3 … 8 to Q²⁵⁰, confirmed numerically at Q = 0.3 for five pairs outside 1 … 4.
- **The Macdonald identity of type C_n**, in the determinant form v142 uses, holds to 2·10⁻³¹ for n = 1 … 4 at five random (p, x) each.
  - The form matches the source. Proposition 6.1 of Rosengren–Schlosser gives these entries for C_n and the prefactor (p;p)∞ⁿ/(p^{2n+2};p^{2n+2})∞ⁿ times the Macdonald denominator W_{C_n}(x) (retrieved through a summarising fetch tool, not read line by line). The paper normalises θ(x; p) = (x, p/x; p)∞ and writes W_{C_n} = Π x_i⁻¹θ(x_i²) Π_{i<j} x_i⁻¹θ(x_i x_j^±), as v142 does.
  - Its proof was not read (the paper proves the C_n line by specialisation and Weyl denominator formulas).
- **The general statement for M(k+1, 2k+1)**, det(Q^{−ρℓ}N^{(k)}(ρ, 2ℓ)) = Q^{−k(k+1)(2k+1)/6}(Q)∞^k, holds to 10⁻⁴⁰ for k = 1 … 7 at two Q (v142: k ≤ 5; the brief's author: k ≤ 6). Control: the exponent shifted by one fails.
- **Corollary 18 holds exactly** for i, m ≤ 12, from the double sums.
- **Theorem 125 holds exactly to Q³⁰⁰.** For ℓ = 1, 2, 3, every coefficient of u_{−κ} (κ < 60; none beyond contributes) in rule(F₁(3, ℓ)) and rule(F₃(3, ℓ)), built from v101, equals h_κ, respectively h′_κ, of the theorem.
  - As a check of my reading of the constants in Step 4, the three ζ_ℓ times (Q)∞ equal the products of M26 (b) to Q²⁰⁰.
- **Lemma P108 holds exactly** for a = −6 … 6 to Q²⁰⁰, all six sums. A control with one power dropped fails.

## Table

| Item | Test | Label |
|---|---|---|
| Lemma P114 (a)–(f) | L ≤ 30, r, s ∈ −8 … 12 | **holds** (exact) |
| Theorem 137 (a), (b), (d) | m, n ≤ 20 | **holds** (exact) |
| Durfee rectangle identity | d = −6 … 6 to Q²⁵⁰ | **holds** |
| Lemma P115 | 144 pairs to Q²⁵⁰ | **holds** |
| Macdonald C_n (Rosengren–Schlosser Prop. 6.1) | n ≤ 4, 20 random points; the form matches the source | **holds** (2·10⁻³¹) |
| General form of Theorem 139 | k ≤ 7 at two Q | **holds** (10⁻⁴⁰) |
| Corollary 18 | i, m ≤ 12 | **holds** (exact) |
| Theorem 125 | ℓ = 1, 2, 3, F₁ and F₃, to Q³⁰⁰ | **holds** (exact) |
| Lemma P108 | a = −6 … 6 to Q²⁰⁰ | **holds** (exact) |
| Theorem 129; Theorem 130's pairings as series | — | **could not test** (not reached) |

## Readings

**Lemma P114 (v142 §1). Read line by line. Holds.**
- (a): reflection, shift by 5, and Pascal's rule, which holds for every integer x, including the boundary cases.
- (c): I redid the bracket comparison: rs + v₂ − v₁ = (r − 1)s, the three applications of (a), and (4 − r)(5 − s) + 5r + 4s − 20 = rs.
- (d), (e), (f) follow from (c). The exact tests cover r, s far outside 1 … 4.

**Theorem 137 (v142 §2). Read line by line. Holds.**
- Step 1: the exponents of (S) at L = 2m + 2 + σ give δ, ε as stated; I rechecked m + 1 + δ, m + ε, m + 2 + δ and 2m + 2ε.
- Step 2: the elimination giving (E1), (E2), (E3) is right.
- Step 3: the four identifications with the systems of Theorems 131 (b) and 132 (b), together with the initial values (computed in the text from Lemma P114 (d), (e)), determine the sequences. A system of order two in each component is fixed by m = 0, 1. Correct.
- Steps 4–6 are direct. Everything is confirmed exactly for m, n ≤ 20.

**Lemma P115, Theorem 138 (v142 §3). Read line by line. Hold, given the Durfee rectangle identity.**
- The change of variables L = n₁ + n₂, d = n₂ − n₁ and L²/4 = n₁n₂ + d²/4 are right.
- [L; n₁]/(Q)_L = 1/((Q)_{n₁}(Q)_{n₂}) or 0. The two k-sums are those of N(s, 2r).
- The interchange is justified by the order bound.
- Theorem 138: the range of s in each column of the table covers all s ≥ 0 of the parity.
- The Durfee rectangle identity, the only input, was verified as a series.

**Theorem 139 (v142 §4). Read line by line. Holds, given the Macdonald identity.**
- Step 2: the triple-product expansion and the substitution p = Q⁹, x_i = Q^i are right.
- Step 3: the count of theta factors is right: each class a ↔ 9 − a, a = 1 … 4, occurs four times.
- Step 4: the monomials factor into a row part times a column part.
- The general-k derivation explains the theta factors; the exponent and sign are only verified, as v142 says. I verified them for k ≤ 7.
- The input matches Rosengren–Schlosser's Proposition 6.1 (C_n line), including the θ normalisation and W_{C_n}.

**Corollary 18 (v142 §5).** It follows directly from Theorems 131 (b), 132 (b) and 137 (d). It holds.

**Theorem 125 (v125 §1). Read line by line. Holds.**
- Step 1: e₀ = n₁² + m² − n₁ − m + χ₁n₁ + χ₂m. The substitution κ = c − j, s = j, M = n₁ + m, d = m − n₁ is right.
- Step 2: the parity split of the q-binomial theorem.
- Step 3: in both cases the finite products split into a factor in κ and a factor in s. I followed the even case t = (s − δ)/2 and the odd case in which (z; Q)_N = 0.
- Step 4: the constants c = 0, 3/8, ½ and the identification of Z_ℓ, ζ_ℓ. My exact test of the products of ζ_ℓ confirms them.
- Step 5 (F₃) follows the same pattern; tested exactly.
- **Step 6 (the Priority 3 question):** the exponent is at least f(κ) + s²/4 − (s + κ)/2, which grows without bound. So every power of Q receives finitely many terms, and summing over κ first is legitimate in ℚ[[Q]]. This is the same justification as Theorem 136 (a) for k = 4, and it is adequate.

**Theorem 126, Step 2 (v131). Read line by line, with v125's definitions. Holds.**
- With A₊(x) = Σ Q^{n²}(−r; Q)_n x^n/(Q)_{2n}: Z₁ = A₊(1), Z₂ = r[A₊(1/Q) − A₊(Q)] (by 1/(Q)_{2t−1} = (1 − Q^{2t})/(Q)_{2t}) and Z₃ = rA₊(Q) agree with the series Z_ℓ of Theorem 125 term by term.
- Likewise ζ₁ = C(Q), ζ₂ = C(1) − Q·C(Q²) and ζ₃ = Q·C(Q²).
- The even and odd parts in r give the entries of 𝐙 as stated. Adding row 3 to row 2 gives the matrix of D at x = 1, so det 𝐙 = D(1).

**Theorem 130 (v135). Read line by line. Holds, given Lemma P82 and the q-Gauss sum.**
- Lemma P108: (D), (V), (S), (E) are the limiting q-Gauss sum ₁φ₁(b; c; Q, c/b) = (c/b; Q)∞/(c; Q)∞ at the four parameter sets of the table. I checked b, c, c/b and the products. Π_r = (−r; Q)∞/(Q)∞ and Π_Q = (−Q; Q)∞/(Q)∞, as the table implies.
- (H) and (K) follow from the three-term q-difference equations evaluated where a coefficient vanishes (y = Q⁻¹, Q^{−3/2}).
- All six were verified exactly.
- The eight pairings use the formulas (E1), (E2), (O1), (O2) of Lemma P82, which I did not re-read. The exponent comparisons with N(ρ, σ) in the last lines are right.

**Theorem 129 (v134).** Not read.

## Not tested

- Theorem 129 (Rogers' identities of modulus 14).
- The eight pairings of Theorem 130 as exact series (they need a_κ, b_κ of Lemma P82).
- The weighted generating functions of v142 §6 (not used in any proof).
