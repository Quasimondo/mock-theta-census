# Stress test, round 13a: the k = 2 chain, Observation M14 and the valence step (v104–v108)

5 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v13a.md`.

Scripts: `psi_star/stress13a/` (README, complete output in `run_log.txt`). All code is new and my own. Nothing from `psi_star/v101`–`v108` was used, including the other instance's check scripts.

**Done:** Priorities 1, 2 and 3, numerically. Readings of Lemma P86, Theorem 116's reduction, Corollary 8, Theorem 111, Lemmas P83 and P87, and Theorem 119.

**Not read:** the proofs of Theorem 118 and Lemma P88 (both tested exactly), and the proofs of Theorems 112, 114, 115 (tested exactly).

## Summary

**Nothing is violated, and the readings found no gap.** The valence step stands as written.

- **Lemma P86 is right as stated, and so is its value.** I computed μ = [PSL₂(ℤ) : Γ(N)] by counting SL₂(ℤ/N) for N ≤ 8 and by the formula. For N = 840, μ = 185 794 560, and the bound kμ/(12N) = **18 432** for k = 1, as v106 says.
  - The proof holds line by line. The 2N cosets of ±Tʲ are distinct because −1 ∉ Γ(N) for N ≥ 3, each contributes the least exponent e₀, and the other factors contribute ≥ 0. Serre's v_∞(F) ≤ κ/6 at weight 2κ = km = 2kμ gives 2N·e₀ ≤ kμ/6.
- **The hypotheses hold for all twelve differences.**
  - The exponents c are the same within each identity. My exact fractions agree with v106's twelve values.
  - The left sides are theta series of cosets of L = ℤ² with Q_L = 15m² + 35s². Its dual is (1/30)ℤ × (1/70)ℤ, with discriminant 2100 and level **420**.
  - The right sides use Q_L = 6m² + 70s², with dual (1/12)ℤ × (1/140)ℤ, discriminant 1680 and level **840**.
  - Γ(840) is the right group: the right sides need 840, and the left sides, of level 420, are forms on Γ(840) ⊂ Γ(420). The quadratic characters (21/|a|), (105/|a|) of the source check equal 1 for every |a| ≡ ±1 (840) below 336 000.
- **(S) holds numerically, and the controls show the levels.**
  - Ten random A ∈ Γ(840) with lower-left entries up to 23 520, at τ with |cτ + d| = 1 (so τ and Aτ both lie at height about 1/c, down to 3·10⁻⁵). Six random cosets of each lattice. Error 5·10⁻²⁶ at 40 digits; at 60 digits it drops to 7·10⁻⁴⁶, so it is rounding.
  - A ∈ Γ(420) ∖ Γ(840): the first lattice still holds (to 5·10⁻²⁷); the second fails by 0.46 to 23.
  - A ∈ Γ₀(840) ∖ Γ(840): both fail, by 1.3 to 72.
- **The twelve identities hold exactly past the bound: to Q¹⁸⁵⁹⁹, and also to Q³⁹⁹⁹⁹.** I used my own theta series and FLINT integer polynomials, truncated at every product.
  - Controls: replacing f(a) by f(a + 2) breaks every identity, at Q³ to Q¹⁴ (f(29) → f(31) at Q⁵).
  - The largest coefficient of a side is 12, so there is no overflow question.
- **Corollary 8 and the reduction to the eight identities.**
  - Theorem 112's eight sums with a_κ, b_κ (v103's recursion) equal the characters Q^e·N(r, s) exactly to Q²⁰⁰⁰.
  - The coefficients 𝒜\*, ℬ\* built from Theorem 111's right sides with a_κ, b_κ equal v106's theta series exactly to Q²⁰⁰⁰, for all four components of Theorem 116.
- **Theorems 111 and 114 hold term by term.** I kept the u_{−κ} of v101's rule as formal symbols. The coefficient of each u_{−κ}, κ = 0…40, equals the theorem's coefficient exactly to Q⁴⁰⁰. That covers all six components: F₁(2, ℓ), F₃(2, ℓ) and A₃(2, ℓ).
  - So "the sum over s does not depend on κ" holds for each κ separately.
  - Control: against the right side of the other ℓ, 40 or 41 of the 41 coefficients differ.
- **The identities underneath hold exactly:**
  - Lemma P83 (z₀₀z₁₀ − Qz₀₁z₁₁ = 1) to Q³⁰⁰⁰;
  - Lemma P87 (a) for N ≤ 200, and (R00)–(R11) for j < 100;
  - Lemma P88 (Schur's D_κ, e_κ against the recursion) for κ ≤ 200;
  - Theorem 118 ((Q)∞z = T_a for all four) to Q³⁰⁰⁰;
  - Theorem 115 to Q¹⁹⁹⁹.
- **Theorem 119 (M16) holds to the working precision.** I built m from its definition: the fractional powers, ε_a, and 𝒜\*, ℬ\* as theta series over (Q)∞ as a product. The proof's simplification m = Cϑ/η was not used.
  - Six new points: Im z = 0.05 and 0.08; Re z = 3.4 (Im(−1/z) = 0.05); and three others.
  - m(z)W₁ = W₂m(−1/z) holds to 2·10⁻⁵⁰ relative at 50 digits (3·10⁻⁴⁰ at 40); m(z + 1) = D₂m(z)D₁⁻¹ likewise.
  - Controls: W₂ with the rows (3,3), (3,1) exchanged fails by 0.77 to 1.8; without ε_a it fails by 1.1 to 1.7.
  - The proof's two classical formulas hold to 10⁻⁴⁰ at two points: η(−1/z) = √(z/i)η(z), and ϑ_a(−1/z) = √(z/i)·Σ S_{ak}ϑ_k with S_{ak} = (2/√35)cos(πak/70). Also S² = 1 to 10⁻⁴⁰. So the normalisations of the ϑ_a of v108 are right.

## Table

### Priority 1

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 1.1 | [v106 Lemma P86] μ and the bound | μ by counting (N = 3…8) and formula; N = 840, 420 | 8 | μ(840) = 185 794 560, bound 18 432 (N = 420: 4608) | holds |
| 1.2 | [v106 §2] the exponents c | 12 identities, exact fractions | 12 | one value per identity, equal to v106's | holds |
| 1.3 | [v106 §2] lattices, duals, levels | both lattices, all of L′/L | 2 | levels 420, 840; \|L′/L\| = 2100, 1680 | holds |
| 1.4 | [v106 §2 source check] (D/a) = 1 for \|a\| ≡ ±1 (840) | \|a\| < 336 000 | 800 | no exception | holds |
| 1.5 | [(S)] θ_{L+γ}(Aτ) = (cτ+d)θ_{L+γ}(τ), A ∈ Γ(840) | 10 A, c up to 23 520, Im τ down to 3·10⁻⁵, 6 cosets per lattice | 120 | 4.9·10⁻²⁶ abs. (values up to 189) at 40 digits; 7·10⁻⁴⁶ at 60 | holds |
| 1.6 | controls | A ∈ Γ(420) ∖ Γ(840); A ∈ Γ₀(840) ∖ Γ(840) | 3 + 4 | lattice 1 holds, lattice 2 fails 0.46–23; both fail 1.3–72 | as expected |
| 1.7 | [v106 Thms 116, 117] the twelve identities | exact, to Q¹⁸⁵⁹⁹ and Q³⁹⁹⁹⁹ | 12 | zero | holds |
| 1.8 | controls f(a) → f(a+2) | each identity | 12 | first nonzero at Q³ … Q¹⁴ | fail, as they must |
| 1.9 | [v104 Thm 112, Cor 8] with a_κ, b_κ; M14 from them | exact to Q²⁰⁰⁰ | 8 + 8 | zero | holds |

### Priority 2

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 2.1 | [v104 Thm 111] coefficient of u_{−κ} in the rule | F₁(2, ℓ), F₃(2, ℓ); κ ≤ 40; exact to Q⁴⁰⁰ | 4 × 41 | zero; control (other ℓ) differs in 40–41 of 41 | holds |
| 2.2 | [v105 Thm 114] the same for A₃(2, ℓ) | κ ≤ 40, to Q⁴⁰⁰ | 2 × 41 | zero; control 41 of 41 | holds |
| 2.3 | [v104 Lemma P83] | exact to Q³⁰⁰⁰ | 1 | zero | holds |
| 2.4 | [v107 Lemma P87] (a), (b) | N ≤ 200; j < 100 | 201 + 400 | no exception | holds |
| 2.5 | [v107 Lemma P88] Schur's sums = recursion | κ ≤ 200 | 400 | no exception | holds |
| 2.6 | [v107 Thm 118] (Q)∞z = T_a | exact to Q³⁰⁰⁰ | 4 | zero | holds |
| 2.7 | [v105 Thm 115] with a_κ, b_κ | exact to Q¹⁹⁹⁹ | 4 | zero | holds |

### Priority 3

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 3.1 | [v108 Thm 119] m(z)W₁ = W₂m(−1/z) | z = 0.37+0.05i, −0.81+0.08i, 3.4+0.6i, −0.12+1.3i, 0.55+0.3i, −0.4+0.45i; 50/40 digits | 6 | 2.4·10⁻⁵⁰ (50 digits), 3.0·10⁻⁴⁰ (40 digits), relative to \|m\| ≈ 1 | holds |
| 3.2 | m(z+1) = D₂m(z)D₁⁻¹ | the same | 6 | 3.6·10⁻⁴⁰ | holds |
| 3.3 | controls | W₂ rows exchanged; ε_a omitted | 12 | 0.77–1.8; 1.1–1.7 | fail, as they must |
| 3.4 | the formulas for η and ϑ_a under z ↦ −1/z; S² = 1 | 2 z, all 17 ϑ_a | 2 × 18 | 5·10⁻⁴¹ | holds |

## Readings

| item | read | verdict |
|---|---|---|
| v106 Lemma P86 | line by line | **holds**, given Serre's theorem (read by v106 in the source; I did not re-read Serre) |
| v106 proof of Theorem 116 (reduction to (S), (V)) | line by line | **holds**, given (S) (the source check of v106, which I did not re-read; tested numerically, 1.5, 1.6) |
| v104 Corollary 8 and the reduction of M14 to the eight identities | line by line | **holds** |
| v104 Theorem 111 | line by line | **holds** |
| v104 Lemma P83 | line by line | **holds** |
| v107 Lemma P87 | line by line | **holds** |
| v108 Theorem 119 | line by line except the exact ℚ(ζ₁₄₀) computation (`exact.py`, not read) | **holds**; replaced numerically by 3.1, 3.4 |
| v107 Theorem 118, Lemma P88; v104 Theorem 112; v105 Theorems 114, 115 | not read | tested exactly (2.2, 2.5–2.7, 1.9) |

**Lemma P86.**
- F = Π_δ f|_kδ over the m = 2μ cosets of Γ(N) in SL₂(ℤ). Each factor depends only on the coset, because f|_kγ = f. Right multiplication permutes the cosets, so F|_{km}g = F for all g ∈ SL₂(ℤ).
- F is a power series in Q: it is a series in e^{2πiτ/N} invariant under τ ↦ τ + 1. Its weight 2kμ is even, so Serre gives v_∞(F) ≤ kμ/6.
- The cosets of ±Tʲ (0 ≤ j < N) are 2N distinct ones, since −1 ∉ Γ(N) for N ≥ 3. f|_k(±Tʲ) = (±1)^k f(τ + j) has the least exponent e₀ of f. The other factors have least exponent ≥ 0 by hypothesis.
- So 2N·e₀ ≤ kμ/6, which is the stated bound.
- The hypothesis "f|_kδ is a series in non-negative powers of e^{2πiτ/N}" holds for Θ. Each SL₂(ℤ)-translate of a coset theta series is a combination of coset theta series of the same lattice, and their exponents lie in (1/N)ℤ≥0 by the definition of the level.
- One point v106 leaves implicit: Θ = Q^{−c}·(difference) is itself a sum of θ_{L+γ}, because c is common to all terms (1.2). The difference vanishes to Q¹⁸⁵⁹⁹, so e₀(Θ) ≥ 18 600 − 13/84 > 18 432.

**Theorem 111.**
- With κ = c − j, s = j and m = (s + κ − χ)/2: m² − ms = ((κ − χ)² − s²)/4, and the exponent becomes (κ − χ)(κ + χ − 2)/4 + s²/4 + χs/2. Expanded by hand, it agrees.
- [c; s]/(Q)_c = 1/((Q)_s(Q)_κ). The admissible s are those ≡ κ − χ mod 2, so the sum over s depends on κ only through parity.
- The F₃ case with the shifted exponent (2 − m)j − c − 1 agrees with v101's (1 − m)j + j − c − 1.

**Lemma P83.** ω(x) − ω(Qx) = xQ^{1/4}ω(rx). Splitting into even and odd parts gives C(x) = C(rx) for C = E(x)E(rx) − O(x)O(rx), hence C ≡ C(0) = 1. Correct.

**Lemma P87.** I checked both parities of N in (a). The lower indices for λ = 2m and λ = 2m + 1 are right; (P1) and (P2) give the two contributions Q^{6m²+4m+1+j}[2j; j−3m−1] with opposite signs for N = 2j; for N = 2j + 1 the shift m → m − 1 is right. (b) follows by reindexing.

**Theorem 119.** ϑ_{−a} = ϑ_a and ϑ_{a+70} = −ϑ_a, so the 17 ϑ_a with odd a ≤ 33 span all of them. They are linearly independent because the exponent classes M²/280 differ. Poisson summation gives the formula with S_{ak}: only odd k survive, and k pairs with 70 − k. I checked this numerically rather than by re-deriving the constant: 3.4. The reduction to constant arrays is correct. The exact computation itself I replaced by 3.1.

## Findings, by how much depends on them

1. **The valence step of v106 is sound.** The bound 18 432, the group Γ(840) with trivial multiplier, holomorphy at the cusps and the equality of the exponents all check out, and the identities hold exactly past the bound (to Q³⁹⁹⁹⁹). Theorems 116 and 117 rest on (S) and Serre's formula only.
2. **The whole chain under M14 holds exactly,** each link separately: Theorem 111 per coefficient of u_{−κ}, Corollary 8, Theorem 112, Rogers' and Schur's identities.
3. **Theorem 119 holds, with the normalisations of the ϑ_a re-derived numerically.** This settles the audit's concern for v108.

## Not tested

- The exact ℚ(ζ₁₄₀) computation of `exact.py` (replaced by 3.1).
- Serre's theorem and Schoeneberg's paper (v106's source checks were not repeated).
- The proofs of Theorem 118, Lemma P88, Theorems 112, 114, 115 (not read; all tested exactly).
