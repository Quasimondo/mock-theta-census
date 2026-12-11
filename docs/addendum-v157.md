# Mock theta search: addendum v157 (the homogeneous parts of the row sums for every k: they are the constant terms of the kernel against two fixed theta functions of level 5, so for k ≥ 2 they are combinations of the 2(k − 1) kernel coefficients ξ_{d₀} with single theta series; the ξ_{d₀} are double sums of Hecke type over (Q)∞³; Observation M31 of v145 proved in part and extended to k = 6, 7)

Session of 6 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v156.md`. Task: Observation M31 of v145, the homogeneous parts of the row sums for k ≥ 3 (open since v145).

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v157/check_v157_158.py`, one script for v157 and v158, own code from the texts; nothing from `homog.py`; the helpers for Y_κ and the Gaussian binomials are those of my check of v151; 101 seconds for both). **Lemma P151**: a_κ, b_κ from the recurrence equal s^κ·CT[𝒜H_κ], s^κ·CT[ℬH_κ] as polynomials, κ ≤ 60. **Lemma P152**: (Q)∞³·ξ_d from the Hecke-type formula equals (Q)∞³ times the kernel from its definition Σ_κ Y_κ(1, ρ)H_κ/(Q)_κ (exactly, k ≤ 4, |d| ≤ 2k + 2, 86 cases, below Q¹⁶), and equals (Q)∞³ times the Laurent coefficients of N/Θ″ computed by quadrature on |z| = 1 (Q = 0.3, 2 ≤ k ≤ 7, 0 ≤ d < k, 139 cases, to 10⁻²⁵). **Theorem 151 (i)** from the definition of the row sums (Y_κ(r, ρ) with a_κ, b_κ) against Σ_d ξ^{(r)}_dα(d), β(d) with ξ from the definition: k ≤ 3, every r ≤ k + 1, ρ, a and b, 40 cases below Q¹²; **(ii)** against (i) with ξ from Lemma P152: 2 ≤ k ≤ 7, 332 cases below Q⁵⁰. **Observation M38**: (a) (Q)∞³·ξ_{d₀} has coefficients of absolute value ≤ 4 for 2 ≤ k ≤ 7 below Q⁸⁰, (Q)∞²·ξ_{d₀} only 0, ±1 for k ≤ 5, and for k = 6, 7 it grows (largest below Q⁸⁰: 148 and 2107); (b) (Q)∞²·𝔑_{r,ρ}[a], [b] have coefficients of absolute value ≤ 3 in all 332 cases below Q⁵⁰. The proofs were read: the matching of the four rows of Lemma P82 with 𝒜, ℬ; the interchange in Theorem 151 (i) and the reduction (ii) by Corollary 30; Lemma P152, where R itself is not in 𝓛 but N·R is (N·Σ_{m≥0}z^{−2m} is the Gaussian series N′ of Lemma P149), and the triple product Θ″·N·R converges absolutely, so it may be rearranged. No gap. Slips of my own: 𝔑_{r,ρ}[b] starts at s⁻¹ (ℬ has terms in s⁻¹), which my first comparison wrongly treated as an error; and a term Q^{−κ/2}Y_κx_κ/(Q)_κ can have negative order on its own, so the sum has to be carried as a Laurent series.

**Stress test (round 20)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v20_neon.md`, script `psi_star/v158/stress_v20_neon.py`): **nothing violated; no gap in the proofs read** (all 4 results read line by line and tested independently from definitions). `Lemma P151` extended as exact polynomials to **`κ ≤ 80`**; **`Lemma P152` verified exactly against `Λ₂·N₂` across `500` series for `k = 1..8, |d| ≤ 2k + 2` below `Q⁸⁰`**; `Theorem 151` (i)–(iii) (`k ≤ 4` directly from `Y_κ` definition below `Q³⁰` + all `332` cases `2 ≤ k ≤ 7` below `Q⁶⁰`); `Observation M38` ((a) confirmed below `Q⁸⁰`, `grow = {6: 148, 7: 2107}`; (b) confirmed `|coeff| ≤ 3` below `Q⁵⁰` across all `332` cases; extending all `332` cases to `Q⁶⁰` reaches `−4` at `Q⁵⁴` for `k = 6, ρ = 4, r = 4, x = a`, still bounded/small).

Labels: **proved, given …**, **classical**, **verified**, **from memory**, **interpretation**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v151, v156: k ≥ 1, 1 ≤ ρ ≤ k; s = Q^{1/2}; H_κ; Y_κ(r, ρ), 𝒳_{r,ρ} = Σ_κ Y_κ(r, ρ)H_κ/(Q)_κ = U_{r−1}·𝒳_{1,ρ}; ξ_d the coefficients of 𝒳_{1,ρ}; Θ″, N(z) = Σ_d N_d z^d with N_d = Σ_j Q^{(k+1)j²−ρj}·([d = ρ − 1 − 2(k+1)j] − [d = −ρ − 1 + 2(k+1)j]); the rings 𝓛, 𝒢 of v156; C_{ℓ,ρ}. From v104, v145: a_κ, b_κ are the solutions of x_{κ+2} = Q^{κ+2}x_κ + Q·x_{κ+1} with (a₀, a₁) = (1, 0), (b₀, b₁) = (0, 1), so that u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ; and for a sequence x, 𝔑_{r,ρ}[x] = Σ_κ Q^{−κ/2}·Y_κ(r, ρ)·x_κ/(Q)_κ. New here:

- 𝒜(z) = Σ_j Q^{10j²+2j}(z^{−10j} − z^{−10j−2}) + s³·Σ_j Q^{10j²+8j}(z^{−10j−3} − z^{−10j−5}) = Σ_d α(d)z^{−d},
- ℬ(z) = Σ_j Q^{10j²+6j}(z^{−10j−2} − z^{−10j−4}) + s⁻¹·Σ_j Q^{10j²+4j}(z^{−10j−1} − z^{−10j−3}) = Σ_d β(d)z^{−d}.
  So α(10j) = Q^{10j²+2j} = −α(10j + 2), α(10j + 3) = Q^{10j²+8j+3/2} = −α(10j + 5), β(10j + 2) = Q^{10j²+6j} = −β(10j + 4), β(10j + 1) = Q^{10j²+4j−1/2} = −β(10j + 3), and α, β vanish at the other residues modulo 10.
- ξ^{(r)}_d = Σ_{i=0}^{r−1} ξ_{d−(r−1)+2i}, the coefficients of 𝒳_{r,ρ}.
- h(m) = Σ_{n≥0} (−1)ⁿQ^{n(n+1)/2+nm} for m ≥ 0, and h(m) = −Σ_{n≥1} (−1)ⁿQ^{n(n−1)/2+n|m|} for m < 0.

---

## 0. Summary

1. **Lemma P151 (proved, given Lemma P82 of v104; §1).** a_κ = Q^{κ/2}·CT[𝒜·H_κ] and b_κ = Q^{κ/2}·CT[ℬ·H_κ] for every κ ≥ 0. So the two homogeneous solutions of the three-term relation are the q-Hermite moments of two theta functions (their generating functions against the H_κ are 2𝒜^{sym}/Θ and 2ℬ^{sym}/Θ).
2. **Theorem 151 (proved, given Lemma P151, Lemma P135 of v151 and Theorem 150 of v156; §2).** For every k ≥ 1, r ≥ 1 and 1 ≤ ρ ≤ k:

       𝔑_{r,ρ}[a] = CT[𝒜·𝒳_{r,ρ}] = Σ_d ξ^{(r)}_d·α(d),        𝔑_{r,ρ}[b] = CT[ℬ·𝒳_{r,ρ}] = Σ_d ξ^{(r)}_d·β(d),

   and for k ≥ 2

       𝔑_{r,ρ}[a] = Σ_{d₀=0}^{2k−3} ξ_{d₀}·𝔞_{r,d₀},     𝔞_{r,d₀} = Σ_{n∈ℤ} Q^{(k−1)n²+d₀n}·Σ_{i=0}^{r−1} α(d₀ + 2(k−1)n + r − 1 − 2i),

   the same for b with β. Each 𝔞_{r,d₀} is a sum of r single theta series (the quadratic part of the exponent is (k − 1)(2k + 3)n²/5 on each residue class of n modulo 5). So the homogeneous parts are the kernel coefficients ξ_{d₀} times theta series; nothing else enters.
3. **Lemma P152 (proved, given Lemma P153 of v158; §3).** (Q)∞³·ξ_d = Σ_j Q^{(k+1)j²−ρj}·( h((ρ − 1 − 2(k+1)j − d)/2) − h((−ρ − 1 + 2(k+1)j − d)/2) ): the kernel coefficients are double sums of Hecke type, with the indefinite form (k+1)j² − (k+1)jn + n²/2, over (Q)∞³. This is the closed form of the ξ_{d₀} asked for in v156 §6.
4. **Observation M38 (verified; §4).** (a) (Q)∞³·ξ_{d₀} has coefficients of absolute value ≤ 4 for k ≤ 7 (below Q⁸⁰; ≤ 6 below Q²²⁰ in the cases tested, k ≤ 8). (Q)∞²·ξ_{d₀} has only the coefficients 0, ±1 for k ≤ 5 (below Q²²⁰), and for k = 6, 7, 8 its coefficients grow (k = 6: larger than 4 from about Q²⁵ on, up to 21529 below Q²²⁰). (b) All the same, (Q)∞²·𝔑_{r,ρ}[a] and (Q)∞²·𝔑_{r,ρ}[b] have coefficients of absolute value ≤ 3 also for k = 6, 7 (below Q⁵⁰ for all r, ρ; below Q¹³⁰ for the cases tested), more than half of them zero.
5. **What this says about Observation M31.** Its part (b) said: for k = 3, 4, 5 the homogeneous parts have small coefficients after multiplication by (Q)∞², and are not identified. Theorem 151 identifies them up to the kernel coefficients, and Lemma P152 gives those. But the size is not explained term by term: for k ≥ 6 the single ξ_{d₀} need (Q)∞³ and the sums over d₀ still need only (Q)∞². So the smallness after (Q)∞² is a cancellation between the residues d₀, for which no proof was found (§5 Remark 2).

---

## 1. The homogeneous solutions as moments

**Lemma P151 (proved, given Lemma P82 of v104).** For every κ ≥ 0: a_κ = s^κ·CT[𝒜(z)·H_κ(z)] and b_κ = s^κ·CT[ℬ(z)·H_κ(z)].

*Proof.* CT[z^{−d}·H_κ] = [κ; (κ − d)/2] (zero if d ≢ κ mod 2). Lemma P82 (E1): a_{2i} = Qⁱ·Σ_j Q^{10j²+2j}([2i; i − 5j] − [2i; i − 5j − 1]), and with κ = 2i the two binomials are CT[z^{−10j}H_κ] and CT[z^{−10j−2}H_κ]. (O1): a_{2i+1} = Q^{i+2}·Σ_j Q^{10j²+8j}([2i+1; i − 5j − 1] − [2i+1; i − 5j − 2]); with κ = 2i + 1 the binomials are CT[z^{−10j−3}H_κ] and CT[z^{−10j−5}H_κ], and Q^{i+2} = s^κ·s³. (E2): b_{2i} = Qⁱ·Σ_j Q^{10j²+6j}([2i; i − 5j − 1] − [2i; i − 5j − 2]), the exponents of z are −10j − 2 and −10j − 4. (O2): b_{2i+1} = Qⁱ·Σ_j Q^{10j²+4j}([2i+1; i − 5j] − [2i+1; i − 5j − 1]), the exponents are −10j − 1 and −10j − 3, and Qⁱ = s^κ·s⁻¹. The terms of 𝒜 and ℬ of the other parity do not contribute. ∎

Since CT[𝒜·H_κ] = CT[𝒜^{sym}·H_κ] with 𝒜^{sym}(z) = ½(𝒜(z) + 𝒜(1/z)), the symmetric series with the moments Q^{−κ/2}a_κ against ½Θ is Φ_a = 2𝒜^{sym}/Θ in the sense ½Θ·Φ_a = 𝒜^{sym} (v147 §2: the dual sequence of a consists of monomials).

---

## 2. The theorem

**Theorem 151 (proved, given Lemma P151, Lemma P135 of v151 and Theorem 150 of v156).** Let k ≥ 1, r ≥ 1, 1 ≤ ρ ≤ k.

(i) 𝔑_{r,ρ}[a] = CT[𝒜·𝒳_{r,ρ}] = Σ_d ξ^{(r)}_d·α(d) and 𝔑_{r,ρ}[b] = CT[ℬ·𝒳_{r,ρ}] = Σ_d ξ^{(r)}_d·β(d).

(ii) For k ≥ 2: 𝔑_{r,ρ}[a] = Σ_{d₀=0}^{2k−3} ξ_{d₀}·𝔞_{r,d₀} with 𝔞_{r,d₀} = Σ_n Q^{(k−1)n²+d₀n}·Σ_{i=0}^{r−1} α(d₀ + 2(k−1)n + r − 1 − 2i), and the same for b with β in place of α.

(iii) For the totals: Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ}[a] = CT[𝒜·U_{r−1}·𝒟_ℓ] with 𝒟_ℓ = Σ_ρ C_{ℓ,ρ}·𝒳_{1,ρ}, and 𝒟_ℓ(Qz) = Q^{1−k}z^{−2(k−1)}·𝒟_ℓ(z); the same for b.

*Proof.* (i) 𝔑_{r,ρ}[a] = Σ_κ s^{−κ}Y_κ(r, ρ)a_κ/(Q)_κ = Σ_κ Y_κ(r, ρ)·CT[𝒜·H_κ]/(Q)_κ = CT[𝒜·𝒳_{r,ρ}]: 𝒜 is Gaussian and 𝒳_{r,ρ} ∈ 𝓛 (Lemma P135 (iv)), so the sums may be interchanged. The coefficient of z^d in 𝒳_{r,ρ} = U_{r−1}𝒳_{1,ρ} is ξ^{(r)}_d, and 𝒜 = Σ_d α(d)z^{−d}. (ii) Write d = d′ + r − 1 − 2i with d′ = d₀ + 2(k−1)n, 0 ≤ d₀ ≤ 2k − 3, and use ξ_{d′} = Q^{(k−1)n²+d₀n}ξ_{d₀} (Corollary 30 (a) of v156); the sums converge absolutely, since α(d) has the order ≥ d²/10 − |d|. (iii) By linearity and (i); the quasi-periodicity of 𝒟_ℓ is that of the 𝒳_{1,ρ} (Theorem 150). ∎

*The exponents.* For n = 5m + n₀ and fixed i the exponent of Q in a term of 𝔞_{r,d₀} is (k−1)n² + d₀n + d²/10 + (a linear function of d) with d = d₀ + 2(k−1)n + r − 1 − 2i on a residue class modulo 10, so its quadratic part is (k − 1)n² + 4(k−1)²n²/10 = (k − 1)(2k + 3)n²/5 = 5(k − 1)(2k + 3)m². For k = 2 this is 35m², the theta series of the characters of M(5, 7).

*k = 2 and k = 3.* For k = 2 there is one residue d₀ = ρ − 1, and ξ_{ρ−1} = 1/(Q)∞ (Theorem 152 of v158; verified below Q¹⁵⁰). Then 𝔑_{r,ρ}[a] = 𝔞_{r,ρ−1}/(Q)∞, a theta series over (Q)∞: Observation M31 (a), which is Theorems 112 and 115. For k = 3, by Theorem 152 of v158 (which is Observation M36 (b) of v151) the ξ_{d₀} are powers of Q times Ising characters over (Q)∞; with it the theorem gives all four rows of k = 3, also the rows 2 and 3 that Theorem 130 of v135 does not cover, as Ising characters times theta series with the quadratic part 90m² over (Q)∞.

---

## 3. The kernel coefficients in closed form

*The expansion used (classical; as an identity of formal series it is Lemma P153 of v158).* For |Q| < |x| < 1,

    (C)   (Q)∞²/((x; Q)∞(Q/x; Q)∞) = Σ_{n∈ℤ} (−1)ⁿQ^{n(n+1)/2}/(1 − xQⁿ).

With x = z⁻² and each term expanded in the annulus 1 < |z| < |Q|^{−1/2}: (Q)∞³/Θ″(z) = R(z) with

    R(z) = Σ_{m≥0} h(m)·z^{−2m} + Σ_{m≥1} h(−m)·z^{2m}

(for n ≥ 0 the term is Σ_{m≥0} Q^{nm}z^{−2m}, for n ≤ −1 it is −Σ_{m≥1} Q^{|n|m}z^{2m}). As an identity between formal series this is Θ″·R = (Q)∞³, where R = Σ_{m≥0} z^{−2m} + R₁ with R₁ ∈ 𝓛 (the coefficient of z^{∓2m} in R₁ has the order ≥ m).

**Lemma P152 (proved, given Lemma P153 of v158, which is (C) in the form Θ″·R = (Q)∞³).** For every k ≥ 1, 1 ≤ ρ ≤ k and every d ≡ ρ − 1 mod 2:

    (Q)∞³·ξ_d = Σ_e N_e·h((e − d)/2) = Σ_j Q^{(k+1)j²−ρj}·( h((ρ − 1 − 2(k+1)j − d)/2) − h((−ρ − 1 + 2(k+1)j − d)/2) ).

*Proof.* Let X′ = N·R/(Q)∞³, that is X′_d = (Q)∞⁻³·Σ_e N_e·R_{d−e} with R_{−2m} = h(m). The sum converges because N is Gaussian and the coefficients of R have orders ≥ 0. X′ ∈ 𝓛: N·Σ_{m≥0} z^{−2m} is the series N′ of Lemma P149 of v156 (N′_d = Σ_{m≥0} N_{d+2m}), which is Gaussian, and N·R₁ ∈ 𝓛. The products of Θ″, N (Gaussian) and R may be rearranged, so Θ″·X′ = N·(Θ″R)/(Q)∞³ = N = Θ″·𝒳_{1,ρ}, and X′ = 𝒳_{1,ρ} because 𝓛 has no zero divisors ((L1) of v156). ∎

With e = ρ − 1 − 2(k+1)j and m = (e − d)/2 the exponent of a term is (k+1)j² − ρj + n(n+1)/2 + nm: the quadratic form (k+1)j² − (k+1)jn + n²/2 in (j, n), of discriminant (k+1)(k−1) > 0 for k ≥ 2, summed over the two quadrants in which n and m have the same sign (n ≥ 0, m ≥ 0 or n < 0, m < 0, after n → −n in the second sum of h). From memory this is the formula of Kac and Peterson for the string functions of level k − 1.

---

## 4. Observation M38

**Observation M38 (verified).**

(a) *The kernel coefficients.* For 2 ≤ k ≤ 7, every ρ and 0 ≤ d₀ ≤ k − 1, below Q⁸⁰: the coefficients of (Q)∞³·ξ_{d₀} have absolute value ≤ 4 (for 4 ≤ k ≤ 8, ρ = 1, 2, below Q²²⁰: ≤ 6). For k = 2, (Q)∞·ξ_{ρ−1} = 1 (below Q¹⁵⁰). For k ≤ 5, (Q)∞²·ξ_{d₀} has only the coefficients 0, ±1 (every ρ; below Q⁸⁰, and below Q²²⁰ for k = 4, 5). For k = 6, 7, 8 the coefficients of (Q)∞²·ξ_{d₀} grow: for k = 6 the first of absolute value > 1 is between Q⁹ and Q¹⁷, the first > 4 between Q²⁴ and Q³³, and the largest below Q²²⁰ is 21529 (ρ ≤ 2); for k = 7 it is 1709272, for k = 8 it is 25555299.

(b) *The homogeneous parts.* For 2 ≤ k ≤ 7, 1 ≤ r ≤ k + 1, every ρ and x = a, b: the coefficients of (Q)∞²·𝔑_{r,ρ}[x] below Q⁵⁰ have absolute value ≤ 3 (those of (Q)∞³·𝔑_{r,ρ}[x] reach 10). For k = 5, 6, 7, ρ = 1, 2 and r = 1, 2, k + 1, below Q¹³⁰: absolute value ≤ 3, and between 65 and 87 of the 130 coefficients are zero.

The ranges Q²²⁰ and Q¹⁵⁰ in (a) and Q¹³⁰ in (b) are from scratch runs with the functions of `homog.py` (not kept as logs); the script itself covers k ≤ 7 below Q⁸⁰ for (a) and below Q⁵⁰ for (b).

So Observation M31 (b) of v145 (k = 3, 4, 5) continues to hold for k = 6, 7, but not for the reason that the terms of Theorem 151 (ii) are small one by one.

---

## 5. Remarks

1. **What did not work.**

   | # | What was tried | Test and outcome | What it means |
   | --- | --- | --- | --- |
   | (i) | To explain Observation M31 (b) from Theorem 151 (ii): if (Q)∞²·ξ_{d₀} has small coefficients for every k, then so has (Q)∞² times the homogeneous parts, up to the theta series. | Part 4 of `homog.py` and a scratch run to Q²²⁰: true for k ≤ 5 (coefficients 0, ±1), false for k = 6, 7, 8 (growth from about Q²⁵ on for k = 6). Part 5: (Q)∞²·𝔑_{r,ρ}[x] stays ≤ 3 for k = 6, 7. | The smallness of the homogeneous parts after (Q)∞² is not inherited from the kernel coefficients. It needs a cancellation between the residues d₀; equivalently one factor (Q)∞ of Lemma P152 cancels in the sum over d. Not proved. |

2. **Where the cancellation might come from (interpretation; from memory).** 𝔑_{r,ρ}[a] = CT[½Θ·Φ_a·𝒳_{r,ρ}] pairs two quotients of theta functions: 𝒳_{1,ρ}, the character of level k − 1, and Φ_a = 2𝒜^{sym}/Θ, a numerator of level 5 over the same denominator, which has the shape of a character of fractional (admissible) level; the pairing is then a branching coefficient, and such coefficients are characters of a coset, typically with fewer factors of (Q)∞ than the string functions. For k = 2 the result is a character of M(5, 7) over (Q)∞ and for k = 3 a product times a character of M(5, 9). This was not worked out and nothing was looked up.

3. **The constant parts.** With c_κ in place of a_κ the same argument gives 𝔑_{r,ρ}[c] = ½·Σ_d ξ^{(r)}_d·ĉ-type coefficients, where the dual sequence of c is the cut-off series of Observation M32 of v147, not a theta function; nothing closed follows.

---

## 6. Numerics

`psi_star/v157/homog.py` (python-flint, exact; 5 seconds; `python3 homog.py 7 50`, about 20 seconds, `run_log_7_50.txt`).

| Part | What | Range (second run) |
| --- | --- | --- |
| 1 | Lemma P151, a_κ and b_κ from the recurrence against the constant terms, as polynomials | κ ≤ 60 |
| 2 | Theorem 151 (i); the left side from the definition with the polynomials Y_κ(r, ρ), the cut in κ chosen by Corollary 30 (d) of v156; the ξ_d by the division of v156 | k ≤ 5, 1 ≤ r ≤ k + 1, every ρ: 140 series below Q⁴⁰ (k ≤ 7: 336 series below Q⁵⁰) |
| 3 | Theorem 151 (ii) | 2 ≤ k ≤ 5 (7), the same series |
| 4 | Observation M38 (a) | k ≤ 5 below Q⁷⁰ (k ≤ 7 below Q⁸⁰) |
| 5 | Observation M38 (b) | k ≤ 5 below Q⁴⁰ (k ≤ 7 below Q⁵⁰) |
| 6 | Lemma P152 | k ≤ 5, \|d\| ≤ 2k + 2: 149 cases below Q⁷⁰ (k ≤ 7: 352 cases below Q⁸⁰) |

---

## 7. Open

1. A check of this addendum by the second instance.
2. Why (Q)∞² suffices for the homogeneous parts (Observation M38 (b)); a closed form of them as sums of Hecke type over (Q)∞² for k ≥ 4. Observation M31 (c), the totals over ρ with one factor (Q)∞ less, is the same question for 𝒟_ℓ.
3. Observation M36 (b) (k = 3) is Theorem 152 of v158, by the Jacobi triple product and the uniqueness of the kernel. With Lemma P152 it gives identities between double sums of Hecke type over (Q)∞³ and Ising characters over (Q)∞.
4. (C) as an identity of formal series is Lemma P153 of v158 (given Jacobi's identity for (Q)∞³).
5. No search of the literature was made. Lemma P152 is, from memory, classical (Kac–Peterson); Lemma P151 is Lemma P82 of v104 in another form. What is specific to the project is Theorem 151.

## Scripts

`psi_star/v157/homog.py` with `run_log.txt` and `run_log_7_50.txt`; `psi_star/v157/README.md`.
