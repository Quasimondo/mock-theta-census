# Mock theta search: addendum v156 (Observation M36 (a) of v151 proved for every k: the first row of the kernel, the generating function of the finitized characters of M(k, k+1) at 1/Q against the q-Hermite polynomials, consists of theta functions of degree 2(k − 1); the proof is formal: the numerator vanishes at the zeros of the denominator, so the quotient has coefficients of order ≥ |d|, and the two quasi-periodicities can be divided)

Session of 6 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v155.md`. Task: a proof of Observation M36 (a) of v151, for which v151 gives a derivation with a gap (the identification of the formal series with the Laurent expansion of a holomorphic function).

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v156/check_v156.py`, own code from the text; nothing from `theta.py`; the helpers for Y_κ and the Gaussian binomials are those of my check of v151; 99 seconds). The proof was read line by line: (L1) to (L3) (local finiteness of the product, no zero divisors via the parts of lowest order, σ_± through α(e) = ord A_e − |e|/2); Lemma P149 (i) in both cases d ≤ 0, d > 0 (the vanishing at ±s^{−m} as the vanishing of both parity classes), (ii) (the pairing of j with j − m after completing the square), (iii) (the three divisions, with 1 − Q^{∓1} ≠ 0); Lemma P150 (the triple product for Θ″, the order 2|m| of the coefficients of Λ₂, the bound |d| − C₂ − 1/(4a)); (RΘ), (RN) and the chain of equalities in the proof of Theorem 150; Corollary 30 (a) to (d), (d) through 𝒳_{r,ρ} = U_{r−1}𝒳_{1,ρ}. No gap. Numerically, by a route the addendum does not use: the Laurent coefficients of N/Θ″ as a function, by the trapezoid rule on |z| = 1 (160 nodes off z = ±1, 40 digits), agree with the formal series of the definition Σ_κ Y_κ(1, ρ)H_κ/(Q)_κ (κ < 70) for k ≤ 5, every ρ, |d| ≤ 6, at Q = 0.3 and 0.15 (difference below 10⁻³⁹); this is the identification that v151 had left open, now confirmed in these cases. On these coefficients **Theorem 150** (relation, symmetry, parity) holds to 10⁻³⁰ in 750 cases (k ≤ 5, |d| ≤ 3(k − 1) + 4), and 𝒳_{1,1} = 1 for k = 1; with Q^{d+k} in place of Q^{d+k−1} it fails. Exactly: **Lemma P149 (ii)**, N(±s^m) = 0 below Q²⁰⁰ for k ≤ 12, every ρ, |m| ≤ 4; (RN) for k ≤ 12, |d| ≤ 40, and (RΘ); Theorem 150 from the definition below Q¹⁴ for k = 2, 3, 4, every ρ, |d| ≤ 2 (45 cases); **Corollary 30 (d)** for the polynomials Y_κ(r, ρ) from their definition, with C from the exact ξ_{d₀}: 2 ≤ k ≤ 5, r ≤ k + 1, κ ≤ 40, 1319 polynomials, equality in 704 (the same counts as §4 part 7). Not checked by a script: the divisions of Lemma P149 (i), (iii) and Lemma P150 themselves; their content enters through the comparison of the two constructions. Slips of my own: the first exact comparison wrote Q^{d+k−1} as a polynomial also for d + k − 1 < 0 (k = 2, d = −2), and the first numerical run asked for coefficients outside the computed range for k = 1.

**Stress test (round 20)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v20_neon.md`, script `psi_star/v158/stress_v20_neon.py`): **nothing violated; no gap in the proofs read** (all 4 results read line by line and tested independently, closing the explicit division gap of `Lemma P149 (i), (iii)` & `Lemma P150`). **`Lemma P149`** ((ii) `N(±s^m) = 0` for `k ≤ 12, |m| ≤ 4`, `Q¹⁶⁰`; **(i), (iii) explicit three formal divisions executed directly & multiplied back to `N` for `k = 1..8` below `Q⁹⁰`**); **`Lemma P150`** (`Λ₂ · N₂` verified directly against formal `Σ_κ Y_κ H_κ/(Q)_κ`); `Theorem 150` (`987` exact relations `k = 1..8` below `Q⁹⁰`, plus 50-dps contour quadrature on `|z| = 1` at `Q = 0.15` for `k = 2..6` to max err **`2.03 × 10⁻⁶⁰`**); **`Corollary 30` (d) extended to `2 ≤ k ≤ 6, κ ≤ 44`** (`2,329` polynomials, `1,070` tight).

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified**, **from memory**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v151: k ≥ 1, 1 ≤ ρ ≤ k; s = Q^{1/2}; H_κ, Θ(z) = (Q)∞(z²; Q)∞(z⁻²; Q)∞; Y_κ(r, ρ), 𝒳_{r,ρ}(z) = Σ_κ Y_κ(r, ρ)H_κ(z)/(Q)_κ, ϑ_ρ(z) = Σ_j Q^{(k+1)j²−ρj}z^{ρ−2(k+1)j}, G_{r,ρ} = (z^{−r} − z^r)(ϑ_ρ − ϑ_{−ρ}), Θ·𝒳_{r,ρ} = G_{r,ρ} (Lemma P135 of v151). ord is the order in Q (a half-integer for a series in s). New here:

- 𝒳 = 𝒳_{1,ρ} = Σ_d ξ_d z^d (k and ρ are fixed), Θ″(z) = Σ_c (−1)^c Q^{c(c+1)/2}z^{2c}, so Θ = (1 − z²)·Θ″, and N(z) = z⁻¹(ϑ_ρ(z) − ϑ_{−ρ}(z)) = Σ_j Q^{(k+1)j²−ρj}·(z^{ρ−1−2(k+1)j} − z^{−ρ−1+2(k+1)j}).
- 𝓛: the Laurent series A = Σ_{d∈ℤ} A_d z^d with A_d ∈ ℤ((s)) that are *locally finite*: for every n only finitely many d have ord A_d ≤ n.
- 𝓛⁺ ⊂ 𝓛: the series with ord A_d − |d|/2 → ∞ for |d| → ∞. 𝒢 ⊂ 𝓛⁺: the *Gaussian* series, ord A_d ≥ a·d² − C for some a > 0 and C.
- For A ∈ 𝓛⁺: σ₊A(y) = A(sy) = Σ_d s^d A_d y^d and σ₋A(y) = A(y/s) = Σ_d s^{−d}A_d y^d. For A ∈ 𝒢 and x = ±s^m, m ∈ ℤ: A(x) = Σ_d A_d x^d ∈ ℤ((s)).

---

## 0. Summary

1. **Theorem 150 (proved, given Lemma P135 of v151; §3).** For every k ≥ 1, 1 ≤ ρ ≤ k and every integer d:

       ξ_{d+2(k−1)} = Q^{d+k−1}·ξ_d,        ξ_{−d} = ξ_d,        ξ_d = 0 unless d ≡ ρ − 1 mod 2.

   The first relation is Observation M36 (a) of v151 for every k. Equivalently 𝒳_{1,ρ}(Qz) = Q^{1−k}z^{−2(k−1)}·𝒳_{1,ρ}(z).
2. **Corollary 30 (proved, given Theorem 150; §3).** For k ≥ 2, ξ_{d₀+2(k−1)n} = Q^{(k−1)n²+d₀n}·ξ_{d₀} and

       𝒳_{1,ρ}(z) = Σ_{d₀=0}^{2k−3} ξ_{d₀}·Σ_{n∈ℤ} Q^{(k−1)n²+d₀n}·z^{d₀+2(k−1)n},

   so the first row of the kernel is a combination of 2(k − 1) theta series, and by the symmetry and the parity it is determined by the ξ_{d₀} with 0 ≤ d₀ ≤ k − 1, d₀ ≡ ρ − 1 mod 2. The order of ξ_d is ord ξ_{d₀} + (d² − d₀²)/(4(k − 1)), and the polynomials Y_κ(r, ρ) (the finitized characters at 1/Q with their factor) have the order ≥ (κ − r + 1)²/(4(k − 1)) − C for κ ≥ r − 1 ≥ 0, in place of the linear bound of Lemma P135 (iv). For k = 1, 𝒳_{1,1} = 1.
3. **Lemma P149 (proved; §1).** Division in the Gaussian series: if A ∈ 𝒢 vanishes at x = ±s^{−m}, then A = (1 − Q^m z²)·B with B ∈ 𝒢. The numerator N vanishes at ±s^m for every integer m. Hence N = (1 − z⁻²)(1 − Qz²)(1 − Qz⁻²)·N₂ with N₂ ∈ 𝒢.
4. **Lemma P150 (proved, given Lemma P135 of v151; §2).** ord ξ_d ≥ |d| − C for a constant C; so 𝒳_{1,ρ} ∈ 𝓛⁺. (Lemma P135 (iv) gives (|d| − 5k − 3)/2, which is the borderline: with it alone the proof of §3 does not go through, see §5 Remark 1.)
5. **How.** v151 gave the argument for functions: N vanishes at the zeros of Θ″, the quotient is holomorphic for z ≠ 0, and the quasi-periodicities of N and Θ″ give that of the quotient. Here the same three steps are carried out for formal series, so no identification of a formal series with a function is needed: the vanishing gives the division (Lemma P149), the division gives the growth of the coefficients (Lemma P150), and with this growth the substitutions z → s^{±1}y are ring homomorphisms into a ring without zero divisors, in which the quasi-periodicities can be divided (§3).
6. **Not proved here:** Observation M36 (b) (k = 3: the coefficients are Ising characters over (Q)∞; it is Theorem 152 of v158), and the identification of the ξ_{d₀} with string functions for general k (from memory; §5 Remark 3).

---

## 1. The rings, and division by a factor

*Facts about 𝓛, 𝓛⁺, 𝒢 (proved).*

- (L1) 𝓛 is a commutative ring under the Cauchy product (AB)_d = Σ_e A_e B_{d−e}, and it has no zero divisors. *Proof.* For A ∈ 𝓛, A ≠ 0, the minimum n_A of the ord A_d exists and is attained for finitely many d. For fixed d and n, ord A_e + ord B_{d−e} ≤ n forces ord A_e ≤ n − n_B, so only finitely many e contribute below any order: the product is defined. It is locally finite: if ord (AB)_d ≤ n then some e has ord A_e ≤ n − n_B and ord B_{d−e} ≤ n − n_A, which leaves finitely many d. The part of AB of order n_A + n_B is the product of the parts of A and B of lowest order, two nonzero Laurent polynomials in z with integer coefficients (times powers of s); it is not zero. ∎
- (L2) 𝓛⁺ is a subring, and σ₊, σ₋: 𝓛⁺ → 𝓛 are injective ring homomorphisms. *Proof.* With α(e) = ord A_e − |e|/2 and β the same for B: ord (AB)_d − |d|/2 ≥ min_e (α(e) + β(d − e)) because |d| ≤ |e| + |d − e|; α and β are bounded below and tend to ∞, and one of |e|, |d − e| is ≥ |d|/2. The coefficient of y^d in σ_±A has the order ord A_d ± d/2 ≥ α(d), so σ_±A ∈ 𝓛, and σ_±(AB) = σ_±A·σ_±B coefficient by coefficient. ∎
- (L3) 𝒢 is a subring of 𝓛⁺, and for x = ±s^m the evaluation A ↦ A(x) is a ring homomorphism 𝒢 → ℤ((s)) (all sums converge absolutely in the s-adic sense: ord (A_e B_{d−e} x^d) ≥ a·e² + a′(d − e)² − |m||d|/2 − C).

Θ″, ϑ_{±ρ} and N are in 𝒢; 𝒳_{1,ρ} is in 𝓛 by Lemma P135 (iv).

**Lemma P149 (proved).** (i) Let A ∈ 𝒢 and m ∈ ℤ with A(s^{−m}) = A(−s^{−m}) = 0. Then B_d = Σ_{n≥0} Q^{mn}·A_{d−2n} defines a series B ∈ 𝒢 with (1 − Q^m z²)·B = A. Mirrored: if A(s^m) = A(−s^m) = 0, then B_d = Σ_{n≥0} Q^{mn}·A_{d+2n} defines B ∈ 𝒢 with (1 − Q^m z⁻²)·B = A.

(ii) N(s^m) = N(−s^m) = 0 for every integer m.

(iii) There is N₂ ∈ 𝒢 with N = (1 − z⁻²)(1 − Qz²)(1 − Qz⁻²)·N₂.

*Proof.* (i) Let ord A_d ≥ a·d² − C. The sum for B_d converges, since ord (Q^{mn}A_{d−2n}) ≥ mn + a(d − 2n)² − C, and B_d − Q^m B_{d−2} = A_d. For d ≤ 0: (d − 2n)² ≥ d² + 4n², so ord B_d ≥ a·d² − C + min_n (4a·n² − |m|n) ≥ a·d² − C − m²/(16a). For d > 0 the hypothesis is used. A(s^{−m}) ± A(−s^{−m}) = 0 says Σ_{e≡d mod 2} A_e s^{−me} = 0 for both parities of d, and B_d = s^{md}·Σ_{e≤d, e≡d} A_e s^{−me}; hence

    B_d = −s^{md}·Σ_{e>d, e≡d mod 2} A_e·s^{−me} = −Σ_{n≥1} Q^{−mn}·A_{d+2n},

and ord B_d ≥ a·d² − C − m²/(16a) as before, since (d + 2n)² ≥ d² + 4n². So B ∈ 𝒢. The mirrored statement is (i) for A(1/z).

(ii) In N(x) at x = s^m the two terms with the index j have the exponents of Q

    (k+1)j² − ρj + (m/2)(ρ − 1 − 2(k+1)j) = (k+1)(j − m/2)² − ρ(j − m/2) − (k+1)m²/4 − m/2,
    (k+1)j² − ρj + (m/2)(−ρ − 1 + 2(k+1)j) = (k+1)(j + m/2)² − ρ(j + m/2) − (k+1)m²/4 − m/2.

So the first term with the index j and the second term with the index j − m have the same power of Q and opposite signs, and the sum is 0. All exponents of z in N are ≡ ρ − 1 mod 2, so N(−x) = (−1)^{ρ−1}N(x).

(iii) By (ii) with m = 0 and (i), mirrored, with m = 0: N = (1 − z⁻²)·N′ with N′ ∈ 𝒢. By (L3), N′(x)·(1 − x⁻²) = N(x) = 0 at x = ±s^{±1}, and 1 − Q^{∓1} ≠ 0, so N′(±s^{±1}) = 0. By (i) with m = 1: N′ = (1 − Qz²)·A, A ∈ 𝒢; again A(±s)·(1 − Q²) = N′(±s) = 0. By (i), mirrored, with m = 1: A = (1 − Qz⁻²)·N₂. ∎

---

## 2. The growth of the coefficients

**Lemma P150 (proved, given Lemma P135 of v151).** Θ″·𝒳_{1,ρ} = N in 𝓛, 𝒳_{1,ρ} = Λ₂·N₂ with

    Λ₂ = 1/((Q)∞(Q²z²; Q)∞(Q²z⁻²; Q)∞) = (1/(Q)∞)·Σ_{a,b≥0} Q^{2(a+b)}·z^{2(a−b)}/((Q)_a(Q)_b),

and there is a constant C with ord ξ_d ≥ |d| − C for every d. In particular 𝒳_{1,ρ} ∈ 𝓛⁺.

*Proof.* Θ·𝒳 = G_{1,ρ} in 𝓛 (Lemma P135 (iv)), Θ = (1 − z²)Θ″ and G_{1,ρ} = (z⁻¹ − z)(ϑ_ρ − ϑ_{−ρ}) = (1 − z²)·N; by (L1) the factor 1 − z² can be removed. By the Jacobi triple product (classical), Θ″ = (Q)∞(Qz²; Q)∞(z⁻²; Q)∞ = (1 − z⁻²)(1 − Qz²)(1 − Qz⁻²)·(Q)∞(Q²z²; Q)∞(Q²z⁻²; Q)∞, an identity in 𝓛, and Λ₂ ∈ 𝓛 is the inverse of the last factor (the q-binomial series, classical); the coefficient of z^{2m} in Λ₂ has the order ≥ 2|m|. So Θ″·Λ₂N₂ = (1 − z⁻²)(1 − Qz²)(1 − Qz⁻²)·N₂ = N = Θ″·𝒳, and 𝒳 = Λ₂N₂ by (L1). With ord (N₂)_e ≥ a·e² − C₂: ord ξ_d ≥ min_e (|d − e| + a·e² − C₂) ≥ |d| − C₂ − max_e (|e| − a·e²) = |d| − C₂ − 1/(4a). ∎

---

## 3. The theorem

*The two relations (proved; termwise).* In 𝓛:

    (RΘ)   σ₊Θ″ = Q⁻¹y⁻⁴·σ₋Θ″,        (RN)   σ₊N = Q⁻¹y^{−2(k+1)}·σ₋N.

(RΘ): the coefficient of y^{2c} is (−1)^c Q^{c(c+1)/2+c} on the left and (−1)^{c+2}Q^{(c+2)(c+3)/2−(c+2)−1} on the right, and c(c + 3)/2 = (c + 2)(c + 1)/2 − 1. (RN): replacing j by j − 1 in the first family of terms of N, and j by j + 1 in the second, shows N_{d+2(k+1)} = Q^{d+k+2}·N_d for every d (the exponent (k+1)(j ∓ 1)² − ρ(j ∓ 1) is (k+1)j² − ρj + d + k + 2 with d = ρ − 1 − 2(k+1)j, resp. d = −ρ − 1 + 2(k+1)j); then the coefficient of y^d on the right is Q^{−1−(d+2k+2)/2}·N_{d+2k+2} = Q^{d/2}N_d.

**Theorem 150 (proved, given Lemma P135 of v151).** For every k ≥ 1, 1 ≤ ρ ≤ k and every integer d: ξ_{d+2(k−1)} = Q^{d+k−1}·ξ_d; ξ_{−d} = ξ_d; and ξ_d = 0 unless d ≡ ρ − 1 mod 2.

*Proof.* Θ″, N ∈ 𝒢 ⊂ 𝓛⁺ and 𝒳 ∈ 𝓛⁺ (Lemma P150). Apply σ₊ and σ₋ to Θ″·𝒳 = N (L2), and use (RN), (RΘ):

    σ₊Θ″·σ₊𝒳 = σ₊N = Q⁻¹y^{−2(k+1)}·σ₋N = Q⁻¹y^{−2(k+1)}·σ₋Θ″·σ₋𝒳 = y^{−2(k−1)}·σ₊Θ″·σ₋𝒳.

σ₊Θ″ ≠ 0, so by (L1) σ₊𝒳 = y^{−2(k−1)}·σ₋𝒳. The coefficient of y^d: s^d·ξ_d = s^{−d−2(k−1)}·ξ_{d+2(k−1)}. For the symmetry: Θ and G_{1,ρ} are invariant under z → 1/z (Lemma P135 (iii)), so Θ·(𝒳(z) − 𝒳(1/z)) = 0 in 𝓛 and (L1) applies. For the parity: Θ″(−z) = Θ″(z) and N(−z) = (−1)^{ρ−1}N(z), so Θ″·(𝒳(−z) − (−1)^{ρ−1}𝒳(z)) = 0. ∎

**Corollary 30 (proved, given Theorem 150).** Let k ≥ 2. (a) ξ_{d₀+2(k−1)n} = Q^{(k−1)n²+d₀n}·ξ_{d₀} for all integers d₀, n, and 𝒳_{1,ρ}(z) = Σ_{d₀=0}^{2k−3} ξ_{d₀}·Σ_{n∈ℤ} Q^{(k−1)n²+d₀n}z^{d₀+2(k−1)n}.

(b) ξ_{2(k−1)−d₀} = Q^{k−1−d₀}·ξ_{d₀}. So 𝒳_{1,ρ} is determined by the ξ_{d₀} with 0 ≤ d₀ ≤ k − 1 and d₀ ≡ ρ − 1 mod 2.

(c) If ξ_{d₀} ≠ 0, then ord ξ_{d₀+2(k−1)n} = ord ξ_{d₀} + ((d₀ + 2(k−1)n)² − d₀²)/(4(k − 1)).

(d) Let C = max (d₀²/(4(k−1)) − ord ξ_{d₀}) over the d₀ with 0 ≤ d₀ ≤ 2k − 3 and ξ_{d₀} ≠ 0. Then ord ξ_d ≥ d²/(4(k−1)) − C for every d, and for r ≥ 1 and κ ≥ r − 1: ord Y_κ(r, ρ) ≥ (κ − r + 1)²/(4(k − 1)) − C.

For k = 1: ξ_d = Q^d·ξ_d, so 𝒳_{1,1} = ξ₀, and ξ₀ = 1 (N = Θ″ for k = 1, ρ = 1).

*Proof.* (a) by induction on n in both directions: the step from n to n + 1 multiplies by Q^{d₀+2(k−1)n+k−1}, and (k−1)(n+1)² + d₀(n+1) − (k−1)n² − d₀n = 2(k−1)n + k − 1 + d₀. (b) The theorem at d = −d₀ and the symmetry. (c) from (a): (k−1)n² + d₀n = ((d₀ + 2(k−1)n)² − d₀²)/(4(k−1)). (d) The first claim is (c). By the orthogonality, Y_κ(r, ρ) = CT[½Θ·𝒳_{r,ρ}·H_κ] = ½·Σ_N ξ^{(r)}_N·CT[Θ·z^N·H_κ], where ξ^{(r)}_N = Σ_{i=0}^{r−1} ξ_{N−(r−1)+2i} are the coefficients of 𝒳_{r,ρ} = U_{r−1}𝒳_{1,ρ}; the constant terms are polynomials in Q and vanish for |N| < κ (Lemma P135 (ii)). So ord Y_κ(r, ρ) ≥ min over |d| ≥ κ − r + 1 of ord ξ_d. ∎

By Lemma P135 (iv), 𝒳_{r,ρ} = U_{r−1}·𝒳_{1,ρ}: the other rows are the first row times the Laurent polynomial U_{r−1}; they are not quasi-periodic themselves.

---

## 4. Numerics

`psi_star/v156/theta.py` (python-flint, exact; 6 seconds; `python3 theta.py 12 200 3`, about 65 seconds, `run_log_12_200.txt`).

| Part | What | Range (second run) |
| --- | --- | --- |
| 1 | Lemma P149 (ii): N(s^m) = 0 | \|m\| ≤ 3, k ≤ 8, every ρ: 252 cases below Q¹⁰⁰ (k ≤ 12: 546 cases below Q²⁰⁰) |
| 2 | Lemma P149 (i), (iii): the three divisions by the formulas of the lemma, the products back; ord (N₂)_d ≥ d²/(4(k+1)) − \|d\| − k − 2 | k ≤ 8 below Q¹⁰⁰ (k ≤ 12 below Q²⁰⁰) |
| 3 | Lemma P150: Λ₂·N₂ against Λ·N′ (one division less); against the definition with the polynomials Y_κ(1, ρ) | \|d\| ≤ 3(k−1)+3 (4(k−1)+3); the definition: k ≤ 4, \|d\| ≤ 6, below Q¹² (the order that the bound of Lemma P135 (iv) covers with κ ≤ 2·12 + 5k + 3) |
| 4 | Lemma P150: ord ξ_d ≥ \|d\| − 2k − 2; observed: \|ord ξ_d − d²/(4(k−1))\| ≤ k | the same range |
| 5 | (RΘ), (RN), coefficient by coefficient | k ≤ 8 (12) |
| 6 | Theorem 150 | k ≤ 8: 458 cases with a nonzero side, each on ≥ 78 orders of Q (k ≤ 12: 1984 cases, each on ≥ 149 orders) |
| 7 | Corollary 30 (d): the orders of the polynomials Y_κ(r, ρ) from their definition, with C from the ξ_{d₀} | 2 ≤ k ≤ 5, 1 ≤ r ≤ k + 1, κ ≤ 40: 1319 polynomials; equality in 704 |

In v151 the relation had been verified for k ≤ 8 and |d| ≤ 5.

---

## 5. Remarks

1. **Why the bound of Lemma P135 (iv) is not enough.** That bound is ord ξ_d ≥ (|d| − 5k − 3)/2, and then σ_±𝒳 need not be locally finite. This is not a technicality: the series X = Σ_{d≥0} s^d z^d = 1/(1 − sz) lies in 𝓛, its coefficients have the order d/2, and Θ″·X = (1 + sz)(1 − z⁻²)(1 − Qz⁻²)·(Q)∞(Q²z²; Q)∞(Q²z⁻²; Q)∞ is Gaussian, but X is not quasi-periodic. So a series whose product with Θ″ is Gaussian and whose coefficients have the order |d|/2 need not satisfy the relation of the theorem (in the language of functions: X has a pole at z = 1/s). Lemma P149 is what excludes such a part of 𝒳.

2. **What did not work.**

   | # | What was tried | Test and outcome | What it means |
   | --- | --- | --- | --- |
   | (i) | The formal argument with the substitution z → Qz directly: Θ″(z)·(1 − Q²z²)·W = 0 for W = Q⁻³z⁻⁴𝒳(Qz) − Q^{−k−2}z^{−2(k+1)}𝒳(z), then W = 0. | The coefficients Q^d ξ_d of 𝒳(Qz) have, by the bound of Lemma P135 (iv), orders that are not bounded below for d → −∞; W is then not in 𝓛, and among all Laurent series there are zero divisors of exactly this growth: Σ_{d∈ℤ} s^d z^d is annihilated by 1 − Qz², a factor of Θ″. | A bound with slope > 1/2 is needed first; with it the substitutions z → s^{±1}y, which move the coefficients by ±d/2 only, are enough. |
   | (ii) | The proof for functions (v151), completed by identifying the formal series with the Laurent expansion of G/Θ. | Not carried out: it needs absolute convergence of Σ_κ Y_κH_κ/(Q)_κ on the unit circle, that is bounds for the coefficients of the polynomials Y_κ, or the factorisation of §2 anyway. | The formal route is shorter once Lemma P149 is there. |

3. **Interpretation (from memory; as in v151 §5).** 𝒳_{1,ρ} = N/Θ″ is the Weyl–Kac character of level k − 1 and highest weight ρ − 1 of the affine Lie algebra of sl₂, and Corollary 30 (a) is its decomposition into theta functions of level k − 1; the coefficients ξ_{d₀} are then the string functions, up to powers of Q. In that theory the decomposition is proved for functions; here it is proved for the formal series that Lemma P135 produces from the finitized characters, which is what the project uses. Observation M36 (b) (k = 3: Ising characters over (Q)∞) is the case of level 2; it is Theorem 152 of v158.

4. **A consequence for the row sums (derivation).** For any sequence of moments x_κ = Q^{κ/2}·CT[½Θ·Φ·H_κ] of a symmetric series Φ: Σ_κ Q^{−κ/2}Y_κ(1, ρ)x_κ/(Q)_κ = ½·Σ_d ξ_d·CT[Θ·Φ·z^d], and by Corollary 30 this is ½·Σ_{d₀} ξ_{d₀}·Σ_n Q^{(k−1)n²+d₀n}·CT[Θ·Φ·z^{d₀+2(k−1)n}]: at most k − 1 string functions times theta-weighted sums of the dual sequence of x (v147 §2). For the lattice values the dual sequence is that of Observation M32 (b) of v147.

---

## 6. Open

1. A check of this addendum by the second instance.
2. Observation M36 (b): done in v158 (Theorem 152, with the kernel of k = 2 and k = 3 in closed form). For general k the ξ_{d₀} in closed form: they are double sums of Hecke type over (Q)∞³ (Lemma P152 of v157; from memory the formula of Kac and Peterson for the string functions).
3. No search of the literature was made for this addendum. Corollary 30 is, from memory, the classical theta decomposition of the characters of level k − 1; it is not marked as new. What is specific to the project is Lemma P135 of v151 (the finitized characters give this character), for which v153 §7 item 2 records the literature status.

## Scripts

`psi_star/v156/theta.py` with `run_log.txt` and `run_log_12_200.txt`; `psi_star/v156/README.md`.
