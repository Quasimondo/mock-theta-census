# Stress test, round 13d: the proofs for k = 4 (v137–v140), and part of k = 3

5 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v13d.md`.

Scripts: `psi_star/stress13d/` (README, complete output in `run_log.txt`). Own code throughout: nothing from `psi_star/v125`, `v131` … `v140`, including `check_v131_135.py` and `check_v136.py`. The terms of the rule are rebuilt from v101 (1.1) at q = 1/Q, not taken from v140's rewritten form. Exact arithmetic is python-flint (Laurent polynomials in Q) and sympy; the numerical checks use mpmath.

**Done:** Priority 1 in full, as tests and as readings.
**Done in part:** Priority 2: Theorem 126 (v131) and Lemma P107 with Theorem 128 (v132, v133).
**Not done:** Priority 2 for Theorems 129, 130 and 125; Priority 3.

## Summary

**Nothing is violated, and the readings found no gap in any proof of Priority 1.** Three small remarks; none affects a theorem.
1. v138 says that the telescoping relations of its shape form "exactly" a two-parameter family. This is a derivation, not a proof. The proof does not use it. My linear algebra supports it.
2. v137 and v138 say the certificates' boundary terms "vanish". At the lower end they do not: G₁ = Q² for (B) of v137, and G₁ = c₄Q³ − (c₃ + c₄)(1 − Q)z in v138. Both texts carry these values correctly into the result. Only the upper end tends to 0, and that is z-adic.
3. v133 says "six monomials on each side". At n = 1 there are five, because two terms combine.

Results:

- **Theorem 135 holds exactly.** The rule terms built from v101 equal (−1)ˢQ^F·P^{(ℓ)}_{M,κ}/((Q)_κ(Q)_s):
  - as Laurent polynomials for ℓ = 1…4 and s, κ ≤ 16 (575 cases), and they vanish for the wrong parity;
  - as rational functions in a symbolic Q for s, κ ≤ 6 (196 cases);
  - at Q = 0.3, −0.6, 0.5i and 0.8·e(0.1), to 4·10⁻⁴¹.
  - The exponent identity expands to 0 in sympy.
  - Controls: F + 1 fails in all 575 cases. Swapping χ₁ and χ₂ in H fails in all 138 cases where it can differ.
- **The certificates of v137 are identities for all d.** I checked both as identities of rational functions in x = Q^d, w, Q, R_d, R_{d−1} and D = (Qw; Q)_{2d−2}, using only (R). This covers every d ≥ 1 at once, and the checks at d = 1…8 with the actual R_d agree. The other two conditions of §3:
  - Boundary terms: the lower end is G₁ = 0 for (A) and G₁ = Q² for (B), as stated. At the upper end, the z-order of G_d is at least 3d/2 − 2, which tends to infinity.
  - Denominators: none vanishes. The only ones are x, D and (1 − x²w/Q)(1 − x²w), which are units in ℚ(Q)((z)).
- **Lemma P109 (a)** holds as an exact identity of z-series, for m ≤ 4 and through z⁸.
- **Theorem 131 (a) holds on the finite sums exactly where the addendum says.** The failures occur only at the excluded indices:
  - (A) fails only at i = −1;
  - (a) fails only at i = −m − 1 and −m − 2;
  - (B) and (b) never fail.
- **Theorem 131 (b)–(e) hold for i, m ≤ 25:**
  - the rank-two formula holds, and a_m = C_m, b_m = C_m − D_m;
  - the reflection K(i, m)(Q) = K(m, i)(1/Q) holds for i, m ≤ 25 (the brief asked for ≤ 10);
  - the minor is 1, and W₂ = Q² + Q⁴ − Q⁸;
  - control: swapping C and D fails in 36 of 36 cases.
- **The certificate of v138 holds with c₃, c₄ symbolic**, generically in d and at d = 1…8.
  - **The "two-parameter family" claim:** for G_d = [αR_d + βR_{d−1}]/(Qw; Q)_{2d−2}, with α, β in a box of monomials x⁰…x⁶ and z⁻³…z³, the solution space has dimension exactly 2. Its projection to (c₁, …, c₄) has rank 2. This holds at Q = 3/7 and Q = −5/11, and in a smaller box too.
  - Theorem 132 (a) holds except at the excluded i. (b)–(d) hold for i, m ≤ 25. The quoted A₃, B₃ and P_{4,1} agree. B_m has no negative coefficient for m ≤ 25.
- **Theorems 133, 134 hold termwise.**
  - (E) and (O) agree summand by summand: 6688 index tuples (i, m, a, d), including negative i. The Pascal step and the a-shift were also checked termwise, and the two exponent identities expand to 0.
  - Lemma P112 holds on the sums (i < 20) and as z-series, including the m = −1 case of P111 (b).
  - Theorem 133 (b) holds for i, m ≤ 20. Theorem 134 (★) holds for M ≤ 12 and κ = −2…10, and (b) for i ≤ 15 and n = −1…12.
  - **Rank exactly two:** the minors are Q², 1 (Theorem 133) and Q⁴ − Q² − Q, −Q (Theorem 134), as stated.
- **Corollaries 15, 16, 17 hold against the rule terms themselves.**
  - Corollaries 15 and 16 hold as exact identities for i, m ≤ 12.
  - For Corollary 17, all 64 rows (ℓ, s ≤ 15, parity) lie in the span of the two weights, for i ≤ 11 (exact 3 × 3 determinants). A perturbed row is detected.
- **Priority 2, Theorem 126:**
  - (e1)–(e3) hold to 10⁻⁵⁰ (relative) at x = Qᵐ, m = −5…5, and at three complex x, for four values of Q.
  - D(x) = −1 holds to 3·10⁻⁴¹ at the same x and Q.
  - Step 1's recurrences hold exactly for m ≤ 12.
- **Priority 2, Lemma P107 and Theorem 128:**
  - Lemma P107 holds for a generic symbolic sequence (n ≤ 8).
  - B_n(α) = (−r; Q)_n holds for n ≤ 15.
  - Lα and L²α agree with v132's closed forms α′, α″.
  - The six-term identity (E_n) holds for n ≤ 15, and so do relation (1) and identity (2) (the latter for a generic sequence).
  - Control: replacing 2α′ by α′ fails in 16 of 16 cases.

## Table

### Priority 1

| Item | Test | Label |
|---|---|---|
| Theorem 135 (v140) | exponent identity (sympy); rule vs formula exact, ℓ = 1…4, s, κ ≤ 16; symbolic Q, s, κ ≤ 6; four Q to 4·10⁻⁴¹ | **holds** (exact) |
| Lemma P109 (b) and (R) (v137) | from the definitions, d ≤ 14; (t; Q)_d = R_d + S_d/t, d ≤ 8 | **holds** |
| Certificates (A), (B) (v137) | rational-function identity for generic d ≥ 1; d = 1…8 with the actual R_d; d = 0 terms; G₁; z-orders | **holds** |
| Lemma P109 (a), (c) | z-series for m ≤ 4, through z⁸; π_d relations for d ≤ 9; inhomogeneous terms | **holds** |
| Theorem 131 (a) | finite sums, −m − 3 ≤ i ≤ 9, m ≤ 7; failures only at the excluded i | **holds** |
| Theorem 131 (b)–(e) | i, m ≤ 25 exact; reflection i, m ≤ 25; symmetric form i, m ≤ 12 | **holds** |
| Lemma P110 (C1)–(C4) | δ = −3…3, M = −2…8, κ = −1…6; C1 fails only outside its condition | **holds** |
| Certificate of P111 (v138) | c₃, c₄ symbolic, generic d and d = 1…8; G₁; final relation | **holds** |
| "Exactly a two-parameter family" | kernel dimension in two ansatz boxes at two Q | **holds** in the box (claim is a derivation) |
| Lemma P111 (a); Theorem 132 (a)–(d) | z-series m ≤ 4; sums incl. negative i; i, m ≤ 25 | **holds** |
| Theorem 133 (E), (O) termwise (v139) | 6688 tuples (i, m, a, d) | **holds** |
| Lemma P112 | sums i < 20; z-series with m = −1 | **holds** |
| Theorems 133 (b), (c), 134 (a)–(c) | i, m ≤ 20; M ≤ 12; i ≤ 15, n ≤ 12; minors | **holds** |
| Corollaries 15, 16 | exact against rule terms, i, m ≤ 12 | **holds** |
| Corollary 17 | 64 rows ℓ = 1…4, s ≤ 15, i ≤ 11; F = f_ℓ(κ) + g_ℓ(s) | **holds** |

### Priority 2 (part)

| Item | Test | Label |
|---|---|---|
| Theorem 126 (v131) (e1)–(e3) | x = Qᵐ, m = −5…5, plus three complex x; Q = 0.3, −0.6, 0.5i, 0.8·e(0.1) | **holds** (10⁻⁵⁰) |
| Theorem 126 D(x) = −1 | same points; D(0) | **holds** (3·10⁻⁴¹) |
| Lemma P107 (v132) | generic sequence, n ≤ 8 | **holds** |
| Theorem 128, (E_n), (1), (2) (v133) | n ≤ 15; (2) generic | **holds** |
| Theorems 129, 130, 125 | — | **could not test** (not reached) |

## Readings

Each entry says whether I read the proof line by line, and what it leans on that I did not re-read.

**v140, Theorem 135. Read line by line. Holds.**
- The change of variables: m = M − n₁ − n₂, with the condition n₂ ≤ m turning into n₁ + 2n₂ ≤ M.
- The two binomial symmetries, and the expansion of the exponent: I checked all four bullet lines by hand and by sympy.
- It leans on the rule of v101 (1.1) at 1/Q. I re-derived e₀ from v101's product, not from v140's summary.
- No summation and no convergence is used. The theorem is about the terms, as v140 says.

**v137, Lemma P109 and Theorem 131. Read line by line. Holds.**
- (a) The step Σ_{n≥0} yⁿ[n+a; 2d] = y^{2d−a}/(y; Q)_{2d+1} needs a ≤ 2d. The text justifies this, the same holds for L, and the factorisation of (y; Q)_{2d+1} is correct (the sign (−1)^{2d} = 1). The interchange of sums is legitimate because the term of index d has z-order at least 3d/2 − m − 1.
- (b) Pascal's rule in both forms.
- (c) I redid the summation by hand. The d = 0 term π₀ is included, and both shifts F_{m+1}, F_{m+2} come out as stated.
- (d) The two certificates are correct identities. The §3 pitfalls:
  - (i) they hold as rational identities for generic d;
  - (ii) the lower boundary terms are nonzero for (B) but are used with their value (G₁ = Q²); the upper ones tend to 0 z-adically;
  - (iii) no denominator vanishes.
- **The pitfall "two initial relations must hold for all m" does not apply as feared.** (A) and (B) are relations at m = 0 and m = 1 only, and each is proved for all i, by a certificate. The order-four system (a), (b) is proved for all m. So the four-dimensional state (K(i, m), K(i, m+1), J(i, m), J(i, m+1)) is fixed by its value at m = 0, which (A), (B) express in terms of K(i, 0), J(i, 0). Induction on m does the rest. This is correct.
- §3 (a): the coefficient extraction and the excluded indices agree with my negative-i test.
- (c), (d): correct.
- Everything is formal (ℚ(Q)((z))), and the conclusions are identities of finite sums, so no analytic convergence is needed.

**v137 §4, Lemma P110. Read line by line. Holds.**
- (C1)'s condition M ≥ −ε − δ is necessary: my test shows failures just outside it.
- The exponent bookkeeping of (C2), (C3) is confirmed by the exact checks over 616 parameter sets.

**v138, Lemma P111 and Theorem 132. Read line by line. Holds.**
- (a) and (b) are as in v137 with the half step; I rechecked the exponent 2a² + (2m+2)d.
- (c): I followed the coefficient comparison for R_{d−1} and R_d by hand, and it matches sympy.
- (d): the final relation and its specialisations (A°), (B°) are correct.
- Theorem 132 (b): the base case uses c₀, e₀ and c₁, e₁ read off from (A°), (B°). Correct.
- **Gap (minor, not used):** "relations of this shape form exactly a two-parameter family" is labelled *derivation* in §2 but stated as fact in §0 item 3. Only the existence of the two members (1, 0) and (0, 1) is used. My kernel computation supports "exactly" inside a reasonable box. It cannot prove it for all shapes.

**v139, Lemma P112, Theorems 133, 134, Corollary 17. Read line by line. Holds.**
- Lemma P112 extends Lemma P111 (b) to m = −1 term by term in d. This is legitimate, because the derivation uses no property of m ≥ 0. I redid the elimination with (A°), (B°) by hand.
- The termwise proofs of (E), (O) are correct as termwise identities. The d = 0 terms vanish because [n; −1] = 0.
- Theorem 134 (a): the conditions of (C1) and (C2) are met (M − 1 ≥ −1).
- Theorem 134 (c): the minors come "by the script". They are exact finite computations of two Laurent polynomials, so they count as certificates, and I reproduced them.
- Corollary 17: the splitting F = f_ℓ(κ) + g_ℓ(s) holds. The exponents i² − i and i² + const are right. I checked the index ranges (m ≥ 0 for ℓ = 2, n ≥ −1 for ℓ = 3, 4) case by case.
- "Rank exactly two" is shown properly: an upper bound from the explicit representation, and a lower bound from a nonzero 2 × 2 minor.

**v131, Theorem 126 (Priority 2). Steps 1, 3, 4 read line by line; Step 2 not re-read.**
- Step 1: correct.
- Step 3: I checked each of the three row relations ((e1), (e2) at x/Q and (e3) at x), the column scaling, the column exchange and the cyclic permutation.
- **What fixes the constant:**
  - D is entire in x, because the coefficients carry Q^{n²}. So D(x) = D(Qⁿx) → D(0) = (Q − 1)·C(0) = −1.
  - As a formal series, the coefficient of xⁿ in D equals Qⁿ times itself, so it is 0 for n ≥ 1.
  - Both arguments are sound.
- Step 2 (det 𝐙 = D(1)) leans on v125's definitions of Z_ℓ, ζ_ℓ, which I did not re-read.

**v133, Theorem 128, with Lemma P107 of v132 (Priority 2). v133 read line by line; Lemma P107's proof and v132 §3 Steps 1, 2 not re-read (both tested).**
- Steps 1–5 are correct. Induction from (1) is valid because the factor (1 − rQ^{n−1})(1 − Q^{2n}) is not a zero divisor in ℤ[r, r⁻¹].
- "Six monomials on each side" is true for n ≥ 2; at n = 1 two terms combine.

## Findings, by how much depends on them

1. None of the k = 4 proofs (v137–v140) has a gap. Theorem 135 and Theorems 131–134 with Corollaries 15–17 stand as proved, given v101's definition of the rule.
2. The only unproved statement met is the "exactly a two-parameter family" of v138. Nothing depends on it.
3. The wording "the boundary terms vanish" is accurate only at the upper end; the lower-end values are carried correctly. Cosmetic.
4. "Six monomials" at n = 1 in v133. Cosmetic.

## Not tested

- Priority 2: Theorems 129, 130 (v134, v135: q-Gauss and Lemma P82), Theorem 125 (v125), and Step 2 of Theorem 126.
- Priority 3: the convergence in M27 (d) and the analogous step for k = 3.
