# Mock theta search: addendum v145 (five open questions answered: the terms of the rules are summable for every k; for k = 3 the proved collapse of v125 is the collapse with the characters of M(4,7), and its theta formulas get a second proof; for k = 2 Rogers' series are the characters of M(3,5) and the formula for all components is Observation M15; the homogeneous parts for k ≥ 3 are not characters over (Q)∞)

Session of 6 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v144.md`. The questions were taken from the open lists of v141 to v144; none of them is the main one.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v145/check_v144_145.py`, one script for v144 and v145, own code; nothing from `answers.py`; exact). Lemma P119: (a) through the order of u_{−κ} (see the check of v151: κ ≤ 83); (b) the integrality and the degree bound on 1980 polynomials X_L(r, s), k ≤ 6, L ≤ 21, −2 ≤ r ≤ k + 3. Theorem 141 (a): e₀ and e₀′ from the definitions of v101 against the closed form, and E as stated and ≥ 0, on 2803 tuples (k ≤ 5, m ≤ 6; without the term m·c it fails); (b), (c) read (the argument is the summability of a product of two families with orders ≥ s²/4 − const and ≥ κ/2), and (c) is tested through its consequence, Corollary 21 (b) of v144, with the rules summed from the tuples for k ≤ 5 (see the note on v144). Theorem 142 (a), the five product formulas for i < 12; (b), the six series Z_ℓ, ζ_ℓ with the definitions of v125 against the numerators of M(4,7), below Q⁶⁰; (c) through Corollary 21 (b) at k = 3. Corollary 22 (a) below Q⁶⁰; (b), (c) read. Not checked: Observation M31 (§4).

**Stress test (round 20)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v20_neon.md`, script `psi_star/v158/stress_v20_neon.py`): **nothing violated; no gap in the proofs read** (all 5 results read line by line and tested independently, closing the `Observation M31` gap). `Lemma P119` ((a) `κ ≤ 100`, `j ≤ 35`; (b) `2,521` polynomials `k = 2..7`); `Theorem 141` (`4,575` tuples `k = 2..5`); `Theorem 142` (`k = 3`, `i ≤ 18`, `Z_ℓ, ζ_ℓ` below `Q¹⁵⁰`, `𝔘, 𝔘°` below `Q⁷⁰`); `Corollary 22` (`k = 2` Rogers series below `Q²⁰⁰`); **`Observation M31` tested in full** ((a) `k = 2` all 12 characters of `M(5, 7)`; (b) `k = 3..5` growth with `(Q)∞` `min_grow = {3: 1670, 4: 223311, 5: 2359220}` and `max |(Q)∞²| ≤ {3: 3, 4: 3, 5: 4}`; (c) totals for `k = 2..4`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified** (exact power series to the stated order; no proof), **interpretation**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v101, v104, v125, v143, v144: k ≥ 2, 1 ≤ ℓ ≤ k, χ_i = [ℓ > i]; the rules R_{k,ℓ}, R^{(3)}_{k,ℓ} of v101 with indices 0 ≤ n₁ ≤ … ≤ n_{k−1} = m and j, c_i, c, e₀, e₀′ as there; rule(A_α), rule(B_α) of v105; u_j the lattice values of k = 1, with u_j = 1 − Q^{j−1}u_{j−1} + Q^{j−2}u_{j−2}, u₀ = −P₁, u₋₁ = −Q·P₃; a_κ, b_κ the solutions of x_{κ+2} = Q^{κ+2}x_κ + Q·x_{κ+1} with (a₀, a₁) = (1, 0), (b₀, b₁) = (0, 1) (v103); X_L(r, s) = X^{(k)}_L(r, s), X̃ the same at 1/Q, N^{(k)}(ρ, σ), C_{ℓ,ρ}, 𝔐_ρ, 𝔐³_ρ, 𝔑_{r,ρ}, 𝔐_ρ[w], 𝔐³_ρ[w] of v143, v144; for k = 3: r = Q^{1/2} (only in §2; elsewhere r is the row), ⟨·⟩, Z_ℓ(r), ζ_ℓ, 𝔘, 𝔘°, 𝔙, 𝔙° of v125; for k = 2: Rogers' series z₀₀, z₀₁, z₁₀, z₁₁ of v104. ord is the order in Q.

---

## 0. Summary

1. **Theorem 141 (proved; §1).** For every k ≥ 2 the terms of the rules for F₁(k, ℓ), F₃(k, ℓ) and for all series A_α, B_α are summable families, and the single sums 𝔑_{r,ρ}, 𝔐_ρ[w], 𝔐³_ρ[w] converge. So Corollary 20 of v143 and Corollary 21 of v144 need Observation M29 only, and M29 is proved in v146 (Theorem 143); their labels are changed in place.
2. **Theorem 142 (k = 3; proved, given Theorem 125 of v125 and the Durfee rectangle identity, classical; §2).** (a) The finitized characters of M(3,4) are finite products: X_{2i}(1, 1) + Q^{1/2}X_{2i}(1, 3) = (−Q^{1/2}; Q)_i and X_{2i+1}(1, 2) = (−Q; Q)_i. (b) The coefficient series of v125 are the characters of M(4,7): (Q)∞Z₁ = N(1, 2) + Q^{3/2}N(3, 2), (Q)∞Z₂ = Q^{1/2}N(3, 4) + Q·N(1, 4), (Q)∞Z₃ = Q^{1/2}N(3, 6) + Q³N(1, 6), (Q)∞ζ_ℓ = N(2, 2), N(2, 4), Q·N(2, 6), with N = N^{(3)}. This is a second proof of the theta formulas of Theorems 127 and 129. (c) The collapse of Theorem 125 is R_{3,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ and R^{(3)}_{3,ℓ} = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ: Corollaries 20 and 21 hold for k = 3 by Theorem 125 alone (for every k they hold by Theorem 143 of v146).
3. **Corollary 22 (k = 2; proved, given the Durfee rectangle identity, classical; §3).** (Q)∞·(z₀₀, z₀₁, z₁₀, z₁₁) = N(1, 2), N(2, 2), N(2, 4), N(1, 4) with N = N^{(2)}, the numerators of M(3,5); Theorem 111 of v104 is Corollary 20 for k = 2; and for k = 2 Observation M30 (a) is equivalent to Observation M15 for the series B₅, A₃, A₁. The relation (†) of v108 is not one of these identities: it is a transformation law for the remainders.
4. **Observation M31 (verified; proved in part: the structure is Theorem 151 of v157; §4).** With a_κ or b_κ in place of u_{−κ} (the coefficients of u₀ and u₋₁) the sums 𝔑_{r,ρ} are, for k = 2, characters of M(5,7) (all twelve; known from Theorems 112, 115). For k = 3, 4, 5 none of them is a theta series over (Q)∞; all have coefficients of absolute value at most 4 after multiplication by (Q)∞². For k = 3 the rows 1 and 4 are known: an infinite product times a character of M(5,9) (Theorem 130 with Theorem 142). For k = 4, 5 they are not identified; the guess "characters of M(5, 2k+3) over (Q)∞" holds for k = 2 only. The occurrence of M(5,9) both for k = 3 (v135) and for k = 4 (v142) is a meeting of two different families.
5. **Still open.** The proof of Observation M30 for general k (done: M29 in v146, M30 (a) in v151, M30 (b) in v152–v153); the homogeneous parts for k ≥ 4 (and the rows 2, 3 of k = 3) in closed form (v157, Theorem 151 and Lemma P152: kernel coefficients, which are double sums of Hecke type over (Q)∞³, times theta series; why (Q)∞² suffices is open); the lattice sums.

---

## 1. Summability for every k

**Lemma P119 (proved).**

- (a) ord u_{−κ} ≥ κ for every κ ≥ 0, and u_j ∈ ℚ[[Q]] for every j.
- (b) For 1 ≤ r ≤ k and 1 ≤ s ≤ k: X_L(r, s) ∈ ℤ[Q]. For every integer r and 1 ≤ s ≤ k: deg X_L(r, s) ≤ (L² − (r − s)²)/4.

**Proof.** (a) P₁ and P₃ are power series (the negative cone sums of k = 1 with integer exponents, v96, v105), so ord u₀ ≥ 0 and ord u₋₁ ≥ 1. The relation with j = 2 − κ reads u_{−κ} = Q^κ(u_{2−κ} − 1) + Q·u_{1−κ}; by induction ord u_{1−κ} ≥ κ − 1 and u_{2−κ} is a power series, so ord u_{−κ} ≥ κ. For j ≥ 1 the relation gives u_j from u_{j−1}, u_{j−2} with non-negative powers of Q (u₁ = 1 − u₀ + Q⁻¹u₋₁ = 1 − u₀ − P₃).

(b) The exponents of the monomials in the definition are j(k(k+1)j + (k+1)r − ks) and (kj + r)((k+1)j + s). For 1 ≤ r, s ≤ k the first is positive for j ≥ 1 and at least k|j| for j ≤ −1; in the second both factors are positive for j ≥ 0 and both are non-positive for j ≤ −1. The degree: [L; a] has degree a(L − a) = L²/4 − x² with x = L/2 − a. For the first terms x = (r − s)/2 + (k+1)j and the total degree is (L² − (r − s)²)/4 − (k+1)j² + sj; for the second terms x = (r + s)/2 + (k+1)j and the total is (L² − (r − s)²)/4 − (k+1)j² − sj. For 1 ≤ s ≤ k, −(k+1)j² ± sj ≤ 0. ∎

**Theorem 141 (proved).** Let k ≥ 2 and 1 ≤ ℓ ≤ k.

- (a) e₀ = e₀′ = Σ_{i≤k−2} (n_i² − n_i + χ_in_i) + m² + m(χ_{k−1} − 1). The term of R_{k,ℓ} with indices n₁, …, n_{k−1} = m and j is Q^E times an element of ℚ[[Q]], and the term of R^{(3)}_{k,ℓ} likewise, with

      E = Σ_{i≤k−2} (n_i² − n_i) + (m²/2 − m) + (j − m)²/2 + j/2 + Σ_{i≤k−1} χ_in_i ≥ 0.

  Only finitely many terms have E below a given bound. So both rules are summable families in ℚ[[Q]], and so are rule(A_α) and rule(B_α) in ℚ((Q)), for every component.
- (b) The κ-th term of 𝔑_{r,ρ} has order at least κ/2, for 1 ≤ r ≤ k + 1 and 1 ≤ ρ ≤ k. So 𝔑_{r,ρ}, 𝔐_ρ, 𝔐³_ρ and the sums 𝔐_ρ[w], 𝔐³_ρ[w] with a Laurent polynomial w converge in ℚ((Q^{1/2})).
- (c) If Observation M29 (a) holds for a given k and all ℓ, s, κ, then R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ and rule(B_α) = Σ_ρ C_{ℓ,ρ}𝔐_ρ[ψ_r]; if M29 (b) holds, then R^{(3)}_{k,ℓ} = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ and rule(A_α) = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ[φ_α].

**Proof.** (a) With c_i − c_{i−1} = 2n_i + χ_i − b (b = 0 for F₁, b = 1 for F₃; c₀ = 0), summation by parts gives Σ_{i≤k−2} (n_{i+1} − n_i)c_i = m·c_{k−2} − Σ_{i≤k−2} n_i(2n_i + χ_i − b). So e₀ = −Σ_{i≤k−1} (n_i² + n_i) − m·c_{k−2} + Σ_{i≤k−2} n_i(2n_i + χ_i) + m·c, and m(c − c_{k−2}) = m(2m + χ_{k−1}); e₀′ = −Σ n_i² − m·c_{k−2} + Σ_{i≤k−2} n_i(2n_i + χ_i − 1) + m·c with m(c − c_{k−2}) = m(2m + χ_{k−1} − 1). Both give the stated value. The exponent of a term of R_{k,ℓ} is e₀ + j(j−1)/2 + (1 − m)j, and m² − m + j(j−1)/2 + (1 − m)j = m²/2 − m + (j − m)²/2 + j/2; this is E. Each n_i² − n_i is ≥ 0, m²/2 − m ≥ −½, the rest is ≥ 0, and E is an integer, so E ≥ 0; E tends to infinity with max(m, j), and n_i ≤ m. The other factors are Gaussian binomials, [c; j]/(Q)_c = 1/((Q)_j(Q)_{c−j}), and u_{j−c} with j − c ≤ 0, all in ℚ[[Q]]. For F₃ the term is Q^E times the same kind of factors times Q^{j−c−1}u_{j−c−1}, and with κ = c − j + 1 ≥ 1 this is Q^{−κ}u_{−κ} ∈ ℚ[[Q]] by Lemma P119 (a). For A_α and B_α the lattice value is replaced by a finite combination, with fixed Laurent polynomials as coefficients, of u_n (family of F₁) or Qⁿu_n (family of F₃) with n = j − c − i for the finitely many exponents i of the weight (the definition of the rules in v105, as in the derivation of Corollary 21 of v144); these are power series, by Lemma P119 (a) for n ≤ 0 and trivially for n > 0.

(b) By Lemma P119 (b), ord X̃_κ(r, ρ) ≥ −(κ² − (r − ρ)²)/4, and by (a) of the lemma ord u_{−κ} ≥ κ. So the κ-th term has order at least (κ² − 2κ − (ρ − r)²)/4 − (κ² − (r − ρ)²)/4 + κ = κ/2. 𝔐_ρ = 𝔑_{1,ρ} and 𝔐³_ρ = Q^{−(k+1)/2}𝔑_{k+1,ρ} (Lemma P118 of v144). In 𝔐_ρ[w] and 𝔐³_ρ[w] the index of u is shifted by a bounded amount, which changes the order of the κ-th term by a bounded amount.

(c) By (a) the rule is the sum of the summable family T_ℓ[s, κ]·u_{−κ}. Given M29 (a), each member is Σ_ρ α_ρ(s)·β_ρ(κ) with α_ρ(s) = (−1)ˢQ^{(s²+(ℓ−1)(ℓ+3−2ρ)+(ρ−1)²)/4}X_s(ℓ, ρ)/(Q)_s and β_ρ(κ) the κ-th term of 𝔐_ρ. ord α_ρ(s) ≥ s²/4 − const because X_s(ℓ, ρ) ∈ ℤ[Q] (Lemma P119 (b)), and ord β_ρ(κ) ≥ κ/2. So for each ρ the products form a summable family whose sum is (Σ_s α_ρ(s))·(Σ_κ β_ρ(κ)), and Σ_s α_ρ(s) = C_{ℓ,ρ} by Lemma P117 of v143. The same for F₃ with the terms of 𝔐³_ρ, and for the series A_α, B_α with the shifted lattice values. ∎

## 2. k = 3

In this section r = Q^{1/2}, k = 3, X = X^{(3)} and N = N^{(3)}, N(ρ, σ) = Σ_n [Q^{n(28n+7ρ−4σ)} − Q^{(4n+ρ)(7n+σ)}].

**Theorem 142 (proved, given Theorem 125 of v125 and the Durfee rectangle identity, classical).**

- (a) For all i ≥ 0:

      X_{2i}(1, 1) + r·X_{2i}(1, 3) = (−r; Q)_i,   X_{2i+1}(1, 2) = X_{2i}(2, 2) = (−Q; Q)_i,
      X_{2i+1}(2, 3) + r·X_{2i+1}(2, 1) = (−r; Q)_{i+1},   Q^{−i}X_{2i}(3, 3) + r·Q^{1−i}X_{2i}(3, 1) = (−r; Q)_i,   X_{2i+1}(3, 2) = Qⁱ(−Q; Q)_i.

- (b) (Q)∞·Z₁(r) = N(1, 2) + r·Q·N(3, 2), (Q)∞·Z₂(r) = r·N(3, 4) + Q·N(1, 4), (Q)∞·Z₃(r) = r·N(3, 6) + Q³·N(1, 6); (Q)∞·ζ₁ = N(2, 2), (Q)∞·ζ₂ = N(2, 4), (Q)∞·ζ₃ = Q·N(2, 6).
- (c) 𝔘 = 𝔐₁ + r·𝔐₃, 𝔘° = r·𝔐₂, 𝔙 = r⁴·𝔐³₁ + r⁵·𝔐³₃, 𝔙° = Q·𝔐³₂, and for ℓ = 1, 2, 3:

      R_{3,ℓ} = Σ_{ρ=1}^{3} C_{ℓ,ρ}·𝔐_ρ,   R^{(3)}_{3,ℓ} = −Q^{1/2}·Σ_{ρ=1}^{3} C_{ℓ,ρ}·𝔐³_ρ.

  For every component of k = 3 the formulas of Corollary 21 (a) of v144 hold.

**Proof.** (a) By Lemma P116 (b), (d) of v143 with k = 3: X_L(1, s) = X_{L−1}(2, 4 − s) and X_{L−1}(2, 4 − s) = X_{L−2}(1, s) + Q^{(L+1−s)/2}X_{L−2}(1, 4 − s). So X_{2i+2}(1, 1) = X_{2i}(1, 1) + Q^{i+1}X_{2i}(1, 3) and X_{2i+2}(1, 3) = X_{2i}(1, 3) + QⁱX_{2i}(1, 1), which is (−r; Q)_{i+1} = (1 + rQⁱ)(−r; Q)_i split into integer and half-integer powers; X₀(1, 1) = 1, X₀(1, 3) = 0. X_{2i+1}(1, 2) = (1 + Qⁱ)X_{2i−1}(1, 2) and X₁(1, 2) = X₀(2, 2) = 1. X_{2i}(2, 2) = X_{2i−1}(1, 2) + QⁱX_{2i−1}(1, 2). The second line: X_{2i+1}(2, 4 − s) = X_{2i+2}(1, s) and X_L(3, s) = Q^{(L−3+s)/2}X_L(1, 4 − s) (Lemma P116 (d)).

(b) Z₁ = Σ_t Q^{t²}(−r; Q)_t/(Q)_{2t} = Σ_{L even} Q^{L²/4}[X_L(1, 1) + r·X_L(1, 3)]/(Q)_L, and Lemma P117 gives N(1, 2)/(Q)∞ + r·Q·N(3, 2)/(Q)∞ (the factor Q^{(r−s)²/4} is Q for the pair (1, 3)). Z₂ = r·Σ_{t≥1} Q^{t²−t}(−r; Q)_t/(Q)_{2t−1} = r·Q^{−1/4}Σ_{L odd} Q^{L²/4}[X_L(2, 3) + r·X_L(2, 1)]/(Q)_L = r·N(3, 4)/(Q)∞ + Q·N(1, 4)/(Q)∞. Z₃ = r·Σ_t Q^{t²+t}(−r; Q)_t/(Q)_{2t} = r·Σ_L Q^{L²/4}X_L(3, 3)/(Q)_L + Q²·Σ_L Q^{L²/4}X_L(3, 1)/(Q)_L = r·N(3, 6)/(Q)∞ + Q³·N(1, 6)/(Q)∞. ζ₁ = Q^{−1/4}Σ_{L odd} Q^{L²/4}X_L(1, 2)/(Q)_L = N(2, 2)/(Q)∞; ζ₂ = Σ_{L even} Q^{L²/4}X_L(2, 2)/(Q)_L = N(2, 4)/(Q)∞; ζ₃ = Q·Q^{−1/4}Σ_{L odd} Q^{L²/4}X_L(3, 2)/(Q)_L = Q·N(2, 6)/(Q)∞.

(c) Replacing Q by 1/Q in (a): (−r; Q)_i = r^{i²}·[X̃_{2i}(1, 1) + r⁻¹X̃_{2i}(1, 3)] and (−Q; Q)_i = Q^{i(i+1)/2}·X̃_{2i+1}(1, 2). So the weight r^{i²−2i}(−r; Q)_i of 𝔘 is Q^{i²−i}X̃_{2i}(1, 1) + r·Q^{i²−i−1}X̃_{2i}(1, 3), the weights of 𝔐₁ and r·𝔐₃ at κ = 2i; the weight of 𝔘° is Q^{i²}X̃_{2i+1}(1, 2), that of r·𝔐₂ at κ = 2i + 1. The weight r^{i²−4i}(−r; Q)_i of 𝔙 is Q^{i²−2i}[X̃_{2i}(1, 1) + r⁻¹X̃_{2i}(1, 3)]; the weights of 𝔐³₃ and 𝔐³₁ at κ = 2i + 1 are Q^{i²−2i−5/2}X̃_{2i}(1, 1) and Q^{i²−2i−5/2}X̃_{2i}(1, 3). The weight of 𝔙° is Q^{i²−3i}X̃_{2i−1}(1, 2), and that of 𝔐³₂ at κ = 2i is Q^{i²−3i−1}X̃_{2i−1}(1, 2).

Now Theorem 125: R_{3,ℓ} = (−1)^χ(⟨Z_ℓ·𝔘⟩ − ζ_ℓ·𝔘°), where ⟨·⟩ keeps the integer powers of Q; 𝔐₁, 𝔐₃ have integer exponents and 𝔐₂ half-integer ones. With (b):

    ℓ = 1:  R = [N(1, 2)𝔐₁ + Q²N(3, 2)𝔐₃ − Q^{1/2}N(2, 2)𝔐₂]/(Q)∞,
    ℓ = 2:  R = −[Q·N(1, 4)𝔐₁ + Q·N(3, 4)𝔐₃ − Q^{1/2}N(2, 4)𝔐₂]/(Q)∞,
    ℓ = 3:  R = [Q³N(1, 6)𝔐₁ + Q·N(3, 6)𝔐₃ − Q^{3/2}N(2, 6)𝔐₂]/(Q)∞,

and the coefficients are C_{ℓ,ρ} = (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}N(ρ, 2ℓ)/(Q)∞ in each case. For F₃, R^{(3)}_{3,ℓ} = (−1)^{χ+1}(⟨r⁻³Z_ℓ·𝔙⟩ − ζ_ℓ·𝔙°); here 𝔐³₁, 𝔐³₃ have half-integer exponents and 𝔐³₂ integer ones, and

    ℓ = 1:  R^{(3)} = −[Q^{1/2}N(1, 2)𝔐³₁ + Q^{5/2}N(3, 2)𝔐³₃ − Q·N(2, 2)𝔐³₂]/(Q)∞,
    ℓ = 2:  R^{(3)} = [Q^{3/2}N(1, 4)𝔐³₁ + Q^{3/2}N(3, 4)𝔐³₃ − Q·N(2, 4)𝔐³₂]/(Q)∞,
    ℓ = 3:  R^{(3)} = −[Q^{7/2}N(1, 6)𝔐³₁ + Q^{3/2}N(3, 6)𝔐³₃ − Q²N(2, 6)𝔐³₂]/(Q)∞,

which is −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ. Theorem 125 gives the coefficient of every u_{−κ} separately (its h_κ, h′_κ), so the same computation applies with the lattice values shifted, which is Corollary 21 (a) for k = 3. ∎

*Remarks.* 1. Part (b) uses Lemma P117 only (the recurrence of the finitized characters and the Durfee rectangle identity). The formulas are those of Observation M26 (b) term by term: in (Q)∞Z₁ = Σ_n (−1)^{⌊n/2⌋}r^{n(7n−1)/2} the terms with n = 4m and n = 4m − 1 are Q^{m(28m−1)} and −Q^{(4m−1)(7m−2)}, the two sums of N(1, 2), and the terms with n ≡ 1, 2 mod 4 give r·Q·N(3, 2); likewise for Z₂, Z₃; and N(2, 2) = Σ_n (−1)ⁿQ^{7n²+3n} = (Q⁴, Q¹⁰, Q¹⁴; Q¹⁴)∞ by the triple product, likewise N(2, 4), N(2, 6). Theorems 127 and 129 proved them through the Bailey pair I(3) of Theorem 128 and a second pair for ζ_ℓ; here they come from the recurrence of M(3,4) alone. 2. The matrix 𝐙 of v125 is the matrix C of k = 3 in another basis: (Z_{ℓ,e}, Z_{ℓ,o}, ζ_ℓ) = (N(1, 2ℓ), N(3, 2ℓ), N(2, 2ℓ))/(Q)∞ times powers of Q. So "the entries for k = 3 are the characters of M(4,7)" (the pattern of v141) is proved. 3. Observation M29 for k = 3, term by term, is contained in the proof of Theorem 125 (its Steps 1 to 3 give T_ℓ[s, κ] as a product of two of the finite products of (a)); it is also the case k = 3 of Theorem 143 of v146.

## 3. k = 2

**Corollary 22 (proved, given the Durfee rectangle identity, classical).** Let k = 2, N = N^{(2)}, N(ρ, σ) = Σ_n [Q^{n(15n+5ρ−3σ)} − Q^{(3n+ρ)(5n+σ)}].

- (a) (Q)∞·z₀₀ = N(1, 2), (Q)∞·z₀₁ = N(2, 2), (Q)∞·z₁₀ = N(2, 4), (Q)∞·z₁₁ = N(1, 4).
- (b) 𝔐₁ = 𝔲₊ and 𝔐₂ = Q^{−1/2}𝔲₋ (the sums of v104), and Theorem 111 of v104 for F₁ is R_{2,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ.
- (c) For k = 2, Observation M30 (a) of v144 for the rows r = 1, 2, 3 is equivalent to Observation M15 of v105 for the series B₅ (that is F₁), A₃ and A₁ (that is F₃). (Both hold: Theorem 145 of v150.)

**Proof.** (a) By Lemma P116 (e), X^{(2)}_L(1, s) = 1 and X^{(2)}_L(2, s) = Q^{(L−2+s)/2}. Lemma P117 for (r, s) = (1, 1), (1, 2), (2, 2), (2, 1): Σ_{L even} Q^{L²/4}/(Q)_L = z₀₀; Σ_{L odd} Q^{L²/4}/(Q)_L = Q^{1/4}z₀₁; Σ_{L even} Q^{L²/4+L/2}/(Q)_L = z₁₀; Σ_{L odd} Q^{L²/4+(L−1)/2}/(Q)_L = Q^{1/4}z₁₁. (b) X̃^{(2)}_κ(1, ρ) = 1; the exponents of 𝔐₁, 𝔐₂ are i² − i at κ = 2i and i² − ½ at κ = 2i + 1. C_{1,1} = z₀₀, C_{1,2}𝔐₂ = −z₀₁𝔲₋, C_{2,1}𝔐₁ = −Q·z₁₁𝔲₊, C_{2,2}𝔐₂ = z₁₀𝔲₋. (c) Observation M29 holds for k = 2 (Theorem 140 (a) of v143), so by Theorem 141 (c) and Lemma P118 of v144 the three rules are −Q^{(1−k)/2}, −Q^{−k/2} or 1 times the three row sums (the statement of Corollary 21 (b) of v144, now without a condition); for k = 2 the rows 1, k, k + 1 are all rows. ∎

*Remark.* The relation (†) of v108, v112 is a statement of another kind: it says how the remainders (the parts with c_κ) transform under z ↦ −1/z, and by Corollary 10 of v112 it is equivalent to Observation M15 for the six series F₁(2, ℓ), A₃(2, ℓ), F₃(2, ℓ), the same six that (c) is about. So for k = 2, (†), Observation M15 for these six series and Observation M30 (a) are three forms of one open statement; M30 does not make (†) easier.

## 4. The homogeneous parts

For a sequence x_κ write 𝔑_{r,ρ}[x] for 𝔑_{r,ρ} with x_κ in place of u_{−κ}. Since u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ (v103), 𝔑_{r,ρ}[a] and 𝔑_{r,ρ}[b] are the coefficients of u₀ and u₋₁ in 𝔑_{r,ρ}.

**Observation M31 (verified below Q¹¹⁰ to Q¹⁵⁰; proved in part: by Theorem 151 of v157 the sums 𝔑_{r,ρ}[a], 𝔑_{r,ρ}[b] are the kernel coefficients ξ_{d₀} of v156 times single theta series, for every k; the size of the coefficients in (b), (c) has no proof).**

- (a) k = 2: for r = 1, 2, 3 and ρ = 1, 2 the twelve series (Q)∞·𝔑_{r,ρ}[a], (Q)∞·𝔑_{r,ρ}[b] are ±Q^e times numerators of characters of M(5,7). (Known: up to powers of Q these are the sums of Theorem 112 of v104 and Theorem 115 of v105, proved there, given Lemma P88 of v107.)
- (b) k = 3, 4, 5: for all r, ρ, the series (Q)∞·𝔑_{r,ρ}[a] and (Q)∞·𝔑_{r,ρ}[b] have coefficients that grow (below Q¹¹⁰ the largest is at least 1670 for k = 3, 2·10⁵ for k = 4, 2·10⁶ for k = 5 in every one of them), while (Q)∞²·𝔑_{r,ρ}[a] and (Q)∞²·𝔑_{r,ρ}[b] have coefficients of absolute value at most 4, about half of them zero.
- (c) The totals Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ}[a] and Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ}[b], which are the coefficients of u₀ and u₋₁ in the collapsed rules: for k = 2 all twelve have coefficients 0, ±1 after multiplication by (Q)∞ (proved: Theorems 116, 117 of v106, single theta series of modulus 35). For k = 3, 4 all of them have growing coefficients after one factor (Q)∞ (at least 728 and 11674 below Q¹¹⁰) and coefficients of absolute value at most 3 after (Q)∞². (For k = 3 and the rows 1, 4, that is F₁ and F₃, this was seen in v103 §0 item 5, and Theorems 127 to 130 give these totals in closed form. The rows 2, 3 of k = 3 and all of k = 4 are new.) So one factor (Q)∞ cancels in the sum over ρ for every k tested: term by term the denominators are (Q)∞² for k = 2 and (Q)∞³ for k = 3, 4.

So for k ≥ 3 the homogeneous parts look like theta series in two variables over (Q)∞². A character of M(5, 2k+3) over (Q)∞, the form of k = 2, is excluded for k = 3, 4, 5 in the basis ρ.

k = 3, rows 1 and 4 (proved, given Theorem 130 of v135): by Theorem 142 (c), 𝔐₁[x] + r·𝔐₃[x] = 𝔘[x], r·𝔐₂[x] = 𝔘°[x], r⁴·𝔐³₁[x] + r⁵·𝔐³₃[x] = 𝔙[x], Q·𝔐³₂[x] = 𝔙°[x] for every sequence x, and by Theorem 130 these are, for x = a, b, the product (−r; Q)∞/(Q)∞ or (−Q; Q)∞/(Q)∞ times a power of r times a numerator of M(5,9) at the nome r = Q^{1/2}; 𝔐₁, 𝔐₃ are the parts with integer and half-integer exponents. The products are the reason for the growth over (Q)∞. The rows 2 and 3 of k = 3 are not covered by Theorem 130.

k = 4, 5: not identified. The route of k = 2, 3 inserts the finite identities for a_κ, b_κ (Lemma P82 of v104) and the definition of X̃ and sums over κ first; for k = 2 the inner sum is the Durfee rectangle identity and for k = 3 the q-Gauss sum (Lemma P108 of v135), because the finitized characters are monomials or finite products. For k ≥ 4 the inner sum has four factorials in the denominator and (Q)_κ in the numerator, and no closed form was found: a first attempt, the sums Ψ(α) = Σ_κ Q^{−κ/2}a_κ/((Q)_{κ/2−α}(Q)_{κ/2+α}), gave series for which (Q)∞²Ψ(α) is not sparse (scratch computation, not in the script). Whether a product times a character, the form of k = 3, occurs for k = 4, 5 in some basis was not tested.

*Remark (interpretation).* v141 noted that M(5,9) occurs for k = 3 in the homogeneous parts and for k = 4 in the coefficient series, and asked whether this is a coincidence. The coefficient series belong to the family M(k+1, 2k+1) for every k (v142 to v144; proved for k = 2, 3, 4), which gives M(5,9) at k = 4. The homogeneous parts are characters of M(5, 2k+3) for k = 2 and, at the nome Q^{1/2} and with a product in front, for k = 3 (rows 1 and 4), where the finitized characters are monomials or finite products; for k = 4, 5 they are not characters over (Q)∞ and are not identified. The two families meet at (5, 9); nothing found here connects them.

## 5. Numerics

`psi_star/v145/answers.py`; group 1 exact, the others power series over ℚ with python-flint, exact below Q¹⁵⁰ unless stated.

| Group | What | Range |
| --- | --- | --- |
| 1 | Theorem 141 (a): e₀, e₀′ and E on random terms; Lemma P119 (a), (b) | 4768 terms, k = 2, …, 7; κ < 80; 2075 values X_L(r, s), L < 25 |
| 2 | Theorem 142 (a), (b); (c) for F₁ and F₃: the sums of Theorem 125 against Σ_ρ C_{ℓ,ρ}𝔐_ρ and −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ | i < 16; below Q¹⁵⁰; below Q¹⁴⁸ and Q¹⁴² |
| 3 | Corollary 22 (a) | below Q¹⁵⁰ |
| 4 | Observation M31 (a): twelve characters; (b): sizes of the coefficients for k = 3, 4, 5, all r, ρ, a and b; (c): the totals for k = 2, 3, 4, all ℓ, r, a and b | below Q¹¹⁰ |

## 6. What this closes, and what it leaves

Closed: the summability for general k (v143 open item 2); k = 3 against the matrix 𝐙 and k = 2 against v104 (v143 open item 4, v144 open item 4); the question of v141 §4 Remark 3 about M(5,9); "that the entries for k = 2, 3 are the characters of M(3,5), M(4,7)" (v141 §0 item 4, v142 §8 Remark 3). Answered in part: the homogeneous parts for k ≥ 4 (v141, v142, v143): their type, not their closed form.

Open:

1. Observation M30 for the middle rows and for all k ≥ 2 as a statement about the lattice sums. (Observation M29 is proved for every k in v146.)
2. The homogeneous parts for k ≥ 4, and for the rows 2, 3 of k = 3, as explicit theta series in two variables; the totals of Observation M31 (c) for k ≥ 3 in closed form, and why one factor (Q)∞ cancels.
3. Observation M29 for k = 3 written out from the proof of Theorem 125: not needed after Theorem 143 of v146.

## Scripts

`psi_star/v145/answers.py` (the four groups of §5), `run_log.txt`, `README.md`.
