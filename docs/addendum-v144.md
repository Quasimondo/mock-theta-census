# Mock theta search: addendum v144 (the middle components: one formula for the negative coefficients of every component of the vector, for 2 ≤ k ≤ 8, a pairing of the lattice values with finitized characters of M(k, k+1) in the row r of the component, with the matrix of characters of M(k+1, 2k+1) in front and no correction polynomial; the collapsed rules of all series A_α, B_α agree with it)

Session of 6 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v143.md`, which found the terms of the rules for F₁ and F₃ for every k (Observation M29, proved in v146) and left the middle components open.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v145/check_v144_145.py`, one script for v144 and v145, own code from the texts and from v101 §1, v105, v143; nothing from `middle.py` or `answers.py`; exact). Lemma P118 as polynomial identities (k ≤ 6, L ≤ 24). Corollary 21 (b), the part that Corollary 27 of v151 uses, in the strongest form available: the rules of F₁(k, ℓ), A₃(k, ℓ), F₃(k, ℓ) summed directly from the tuples of v101 (for A₃ with the lattice value Q^{j−c}u_{j−c} in place of Q^{j−c−1}u_{j−c−1}, which I derived from the definition of A_α in v105 and which agrees with the proof of (a)) equal the row sums Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ} (r = 1, k, k + 1) and the cone sums −𝒩⁻_{(2k+1,β)}, +𝒩⁻_{(3,β)}, +𝒩⁻_{(1,β)}: k = 2, 3, 4, all ℓ, below Q⁵⁷, and k = 5, all ℓ, below Q²⁶ (against −𝒩⁻ for F₃ it fails). This also checks Corollary 27 of v151 end to end, from the rule to the cone. The proof of Corollary 21 (a) was read (linearity of the rule in the weight) and that of Lemma P118. Not checked: Observation M30 (b) for the middle series and (c), Corollary 21 (a) for weights other than 1, x.

**Stress test (round 20)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v20_neon.md`, script `psi_star/v158/stress_v20_neon.py`): **nothing violated; no gap in the proofs read** (all 3 results read line by line and tested independently, closing the middle-series gaps of the earlier check). `Lemma P118` verified across `504` polynomial identities (`k = 1..8, L ≤ 28`, plus `k = 1` base and `𝔑_{k+1}, 𝔑_k` for `k = 2..5`); **`Corollary 21` (a), (b) verified directly from `v101` tuples for ALL 76 middle series `A_α, B_α` (`k = 2..4`)** with weights `φ_α, ψ_r`; `Observation M30` **(a) extended to `k = 9` (`328` identities)**, **(b) verified across ALL `220` middle series (`k = 2..6`)**, and **(c) verified directly from `k = 5` tuples**.

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (exact power series to the stated order; no proof), **derivation**, **interpretation**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v105, v128, v143: k ≥ 1; the components (α, β) of the vector, α odd with 1 ≤ α ≤ 2k + 1, β = 2k + 1 − 2ℓ with 1 ≤ ℓ ≤ k; 𝒩⁻ = 𝒩⁻_{(α,β)}(Q) the series of negative coefficients of the component (v105, with integer exponents); the series A_α, B_α of v105 with the weights φ_α, ψ_m (closed forms: Lemma P104 of v128), and rule(A_α), rule(B_α) as in v105; u_j the lattice values of k = 1; X_L(r, s) = X^{(k)}_L(r, s), X̃ the same at 1/Q, N^{(k)}(ρ, σ), the matrix C_{ℓ,ρ} = (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}·N^{(k)}(ρ, 2ℓ)/(Q)∞ and the sums 𝔐_ρ, 𝔐³_ρ of v143. New here:

- r = (2k + 3 − α)/2, so 1 ≤ r ≤ k + 1 and α = 2k + 3 − 2r (this is the m of v105; F₁ has r = 1, F₃ has r = k + 1).
- For 1 ≤ r ≤ k + 1 and 1 ≤ ρ ≤ k, in ℚ((Q^{1/2})):

      𝔑_{r,ρ} = Σ_{κ≥0, κ≡ρ+r mod 2} Q^{(κ²−2κ−(ρ−r)²)/4}·X̃_κ(r, ρ)·u_{−κ}/(Q)_κ.

  𝔑_{1,ρ} is the 𝔐_ρ of v143.
- For a Laurent polynomial w(x) = Σ_i w_i(q)xⁱ the sums 𝔐_ρ[w] and 𝔐³_ρ[w]: 𝔐_ρ with u_{−κ} replaced by Σ_i w_i(1/Q)·u_{−κ−i}, and 𝔐³_ρ with u_{−κ} replaced by Σ_i w_i(1/Q)·Q^{1−i}·u_{1−κ−i}. So 𝔐_ρ[1] = 𝔐_ρ and 𝔐³_ρ[x] = 𝔐³_ρ.

---

## 0. Summary

1. **Observation M30 (verified here for 2 ≤ k ≤ 8; proved, given Theorem 146 of v151 for (a) and Theorems 147 of v152, 148 of v153 for (b); §1).** (a) For every component, with r and ℓ as above:

       Σ_{ρ=1}^{k} C_{ℓ,ρ}·𝔑_{r,ρ} = −Q^{(r−1)/2}·𝒩⁻_{(2k+3−2r, 2k+1−2ℓ)}.

   238 identities, exact below Q¹⁵⁰ (below Q³⁰⁰ for k ≤ 4). There is no Laurent polynomial. (b) The collapsed forms of rule(A_α) and rule(B_α) (Corollary 21) equal the right sides of Observation M15, +𝒩⁻ − Σ_{i=1}^{d−1} Q^{i(d−i)} and −𝒩⁻ + Σ_{i=0}^{e} Q^{i(e−i)}, for all components and both families: 476 identities below Q¹⁵⁰. (c) For k = 5 the rule itself, summed from its tuples with the cut s ≤ 26, κ ≤ 30, agrees with −𝒩⁻ below Q⁷⁶ (F₁) and with +𝒩⁻ below Q⁵⁶ (F₃), for all five ℓ.
2. **Corollary 21 (proved, given Theorem 143 of v146 and Theorem 141 of v145: the terms are the bilinear forms of M29 and are summable; §2).** For every component and both families the rule collapses with the same matrix: rule(B_α) = Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r] and rule(A_α) = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α]. For three components the sums are rows: rule(B_{2k+1}) = Σ_ρ C_{ℓ,ρ}𝔑_{1,ρ}, rule(A₃) = −Q^{(1−k)/2}·Σ_ρ C_{ℓ,ρ}𝔑_{k,ρ}, rule(A₁) = −Q^{−k/2}·Σ_ρ C_{ℓ,ρ}𝔑_{k+1,ρ}. So for r = 1, k, k + 1 part (a) of M30 is Observation M15 for F₁, A₃ and F₃.
3. **Lemma P118 (proved; §2).** X_L(k + 1, s) = −Q^{s−k−1}(1 − Q^L)·X_{L−1}(1, k + 1 − s) for L ≥ 1. Hence 𝔑_{k+1,ρ} = Q^{(k+1)/2}·𝔐³_ρ and 𝔑_{k,ρ} = Q^{k/2}·𝔐³_ρ[1]. For k = 1, M30 (a) holds: it is the definition of u₀ and u₋₁.
4. **What it says.** Given M30 (a), the negative coefficients of all k(k+1) components are one bilinear expression: the characters of M(k+1, 2k+1) with second label 2ℓ, times single sums over the lattice values of k = 1 weighted by finitized characters of M(k, k+1) at 1/Q in the row r. Since det C ≠ 0, each sum 𝔑_{r,ρ} is then a combination of the 𝒩⁻ of the k components with the same α.
5. **Not done.** A proof of any of this for k ≥ 2 beyond what v143 has (part (a) is proved in v151, Theorem 146). The passage from the tilted sums 𝔐_ρ[ψ_r] to the row sums 𝔑_{r,ρ} for 2 ≤ r ≤ k − 1, which should follow from the three-term relation of the u_j, was not derived here; it is Lemma P139 and Theorem 147 of v152.

---

## 1. The observation

**Observation M30 (verified here for 2 ≤ k ≤ 8; proved, given Theorem 146 of v151, which is (a) for every k and every row, and Theorems 147 of v152 and 148 of v153, which are (b) for every k and every component; (c) is a numerical statement).**

- (a) *One formula.* For 1 ≤ ℓ ≤ k and 1 ≤ r ≤ k + 1:

      Σ_{ρ=1}^{k} C_{ℓ,ρ}·𝔑_{r,ρ} = −Q^{(r−1)/2}·𝒩⁻_{(α,β)},   α = 2k + 3 − 2r,  β = 2k + 1 − 2ℓ.

  Written out: 𝒩⁻_{(α,β)} = −(Q^{−(r−1)/2}/(Q)∞)·Σ_ρ (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}·N^{(k)}(ρ, 2ℓ)·Σ_κ Q^{(κ²−2κ−(ρ−r)²)/4}·X̃_κ(r, ρ)·u_{−κ}/(Q)_κ. The half-integer powers cancel: the exponents are integers for odd r and integers plus ½ for even r.
- (b) *The collapsed rules.* With d = (α − β)/2 and e = (β − α)/2:

      −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α] = +𝒩⁻ − Σ_{i=1}^{d−1} Q^{i(d−i)},   Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r] = −𝒩⁻ + Σ_{i=0}^{e} Q^{i(e−i)}.

- (c) *k = 5, the rule itself.* Σ_{s≤26, κ≤30} T_ℓ[s, κ]·u_{−κ} = −𝒩⁻_{(11,β)} + O(Q⁷⁶) and Σ_{s≤26, 1≤κ≤30} T³_ℓ[s, κ]·u_{−κ} = +𝒩⁻_{(1,β)} + O(Q⁵⁶), with the terms summed from the tuples of v101. With the cut s ≤ 18, κ ≤ 16 the agreement ends at Q²⁷ (ℓ = 1, 2), Q²⁸ (ℓ = 3, 4), Q²⁹ (ℓ = 5) and at Q¹⁶, so the first differences come from the cut. *(Corrected 23 Dec 2026 by Claude Opus 5.5 from the Lean statement `MockTheta.N5.n5_m30c_first`; the text had Q²⁷ for all ℓ.)*

| k | components | (a): identities | (b): identities | order |
| --- | --- | --- | --- | --- |
| 2 | 6 | 6 | 12 | Q³⁰⁰ |
| 3 | 12 | 12 | 24 | Q³⁰⁰ |
| 4 | 20 | 20 | 40 | Q³⁰⁰ |
| 5 | 30 | 30 | 60 | Q¹⁵⁰ |
| 6 | 42 | 42 | 84 | Q¹⁵⁰ |
| 7 | 56 | 56 | 112 | Q¹⁵⁰ |
| 8 | 72 | 72 | 144 | Q¹⁵⁰ |

What each part tests. (b) for k ≤ 4 compares two things that were both known: Observation M15 was verified from the rule itself in v105 (k = 2, 3 to Q³⁰⁰, k = 4 to Q¹⁰⁰), so here (b) is a test of the collapse, that is of Observation M29 and Corollary 21 together, through the sums over all s. For 5 ≤ k ≤ 8, (b) is Observation M15 in its collapsed form; the rule itself was summed only for k = 5, F₁ and F₃, in (c). (a) is new for 2 ≤ r ≤ k − 1; for r = 1, k, k + 1 it is (b) for B_{2k+1}, A₃, A₁ by Corollary 21.

## 2. What is derived

**Lemma P118 (proved).** For every k ≥ 1, integers L ≥ 1 and 1 ≤ s ≤ k with L ≡ k + 1 − s mod 2:

    X_L(k + 1, s) = −Q^{s−k−1}·(1 − Q^L)·X_{L−1}(1, k + 1 − s),   so   X̃_κ(k + 1, ρ)/(Q)_κ = Q^{k+1−ρ−κ}·X̃_{κ−1}(1, k + 1 − ρ)/(Q)_{κ−1}.

Consequently, for 1 ≤ ρ ≤ k:

    𝔑_{k+1,ρ} = Q^{(k+1)/2}·𝔐³_ρ,   𝔑_{k,ρ} = Q^{k/2}·𝔐³_ρ[1],

and for k = 1: X^{(1)}_L(1, 1) = δ_{L,0}, 𝔑_{1,1} = u₀ and 𝔑_{2,1} = Q^{−1/2}u₋₁, so that M30 (a) for k = 1 reads u₀ = −𝒩⁻_{(3,1)} and u₋₁ = −Q·𝒩⁻_{(1,1)}, the two values that define the lattice values (v96, v101).

**Proof.** By Lemma P116 (b) of v143 with r = k + 1: X_L(k + 1, s) = X_{L−1}(−1, k + 1 − s) + Q^{(L−k−1+s)/2}·X_{L−1}(k, s). By Lemma P116 (a), X_{L−1}(−1, t) = X_{L−1}(1, −t) = −Q^{−t}·X_{L−1}(1, t) with t = k + 1 − s. By Lemma P116 (d), X_{L−1}(k, s) = Q^{(L−1−k+s)/2}·X_{L−1}(1, k + 1 − s) (for L − 1 = 0 both sides are δ_{s,k}). The two exponents add up to L − k − 1 + s, so X_L(k + 1, s) = (Q^{L−k−1+s} − Q^{s−k−1})·X_{L−1}(1, k + 1 − s). Replacing Q by 1/Q: X̃_κ(k + 1, ρ) = −Q^{k+1−ρ}(1 − Q^{−κ})·X̃_{κ−1}(1, k + 1 − ρ) = Q^{k+1−ρ−κ}(1 − Q^κ)·X̃_{κ−1}(1, k + 1 − ρ).

𝔑_{k+1,ρ}: the term κ = 0 vanishes (X₀(k + 1, ρ) = 0), and for κ ≥ 1 the exponent is (κ² − 2κ − (ρ − k − 1)²)/4 + k + 1 − ρ − κ = (κ² − 6κ − (ρ − k + 1)² + 4)/4, which is the exponent (κ² − 6κ − (ρ − k + 1)² − 2k + 2)/4 of 𝔐³_ρ plus (k + 1)/2; the parities κ ≡ ρ + k + 1 and κ ≡ ρ + k − 1 agree.

𝔑_{k,ρ}: φ₃ = 1 gives 𝔐³_ρ[1] = Σ_{κ≥1} Q^{(κ²−6κ−(ρ−k+1)²−2k+2)/4+1}·X̃_{κ−1}(1, k + 1 − ρ)·u_{1−κ}/(Q)_{κ−1}. With κ′ = κ − 1 and X̃_{κ′}(1, k + 1 − ρ) = Q^{(κ′−k+ρ)/2}·X̃_{κ′}(k, ρ) (Lemma P116 (d) at 1/Q) the exponent becomes (κ′² − 2κ′ − (ρ − k)² − 2k)/4, the exponent of 𝔑_{k,ρ} minus k/2.

k = 1: by Lemma P116 (d), X_L(1, 1) = X_{L−1}(0, 1) = 0 for L ≥ 1, and X₀(1, 1) = 1; C_{1,1} = N^{(1)}(1, 2)/(Q)∞ = 1 (Euler's pentagonal number theorem; M(2,3)). 𝔑_{1,1} = u₀. By the first statement X₁(2, 1) = −Q⁻¹(1 − Q), so X̃₁(2, 1) = 1 − Q and 𝔑_{2,1} = Q^{−1/2}u₋₁. u₀ = −P₁ and u₋₁ = −Q·P₃ with P₁ = 𝒩⁻_{(3,1)}, P₃ = 𝒩⁻_{(1,1)}. ∎

**Corollary 21 (proved, given Theorem 143 of v146 and Theorem 141 of v145: the terms are the bilinear forms of M29 and are summable).**

- (a) For every component (α, β) and r = (2k + 3 − α)/2:

      rule(B_α) = Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r],   rule(A_α) = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α].

- (b) rule(B_{2k+1}) = Σ_ρ C_{ℓ,ρ}·𝔑_{1,ρ}, rule(A₃) = −Q^{(1−k)/2}·Σ_ρ C_{ℓ,ρ}·𝔑_{k,ρ}, rule(A₁) = −Q^{−k/2}·Σ_ρ C_{ℓ,ρ}·𝔑_{k+1,ρ}.

**Proof.** (a) By its definition in v105 the rule is linear in the weight: for the term w_i(q)xⁱ of the weight the coefficient is taken at 1/Q, and in the rule for F₁ the value u_{j−c} is replaced by u_{j−c−i}, in the rule for F₃ the product Q^{j−c−1}u_{j−c−1} by Q^{j−c−i}u_{j−c−i}. So a term T_ℓ[s, κ]·u_{−κ} becomes Σ_i w_i(1/Q)·T_ℓ[s, κ]·u_{−κ−i}, and a term T³_ℓ[s, κ]·u_{−κ} becomes Σ_i w_i(1/Q)·Q^{1−i}·T³_ℓ[s, κ]·u_{1−κ−i}. The index s and the factor in s are not touched, so Corollary 20 of v143 applies with the lattice values replaced as stated. (b) ψ₁ = 1 and 𝔑_{1,ρ} = 𝔐_ρ; φ₃ = 1 and φ₁ = x with Lemma P118. ∎

With M15 for these three series (rule(B_{2k+1}) = −𝒩⁻, rule(A₃) = +𝒩⁻ because d = ℓ − k + 1 ≤ 1, rule(A₁) = +𝒩⁻) part (b) gives M30 (a) for r = 1, k, k + 1. For the other r, M30 (a) and (b) together say that

    Σ_ρ C_{ℓ,ρ}·(𝔐_ρ[ψ_r] − Q^{−(r−1)/2}·𝔑_{r,ρ}) = Σ_{i=0}^{r−ℓ−1} Q^{i(r−ℓ−1−i)},

a statement about sums over the lattice values alone. It should come from the relation u_j = 1 − Q^{j−1}u_{j−1} + Q^{j−2}u_{j−2}, whose constant term would produce the polynomial; this was not derived here. It is proved in v152 (Theorem 147), in exactly this way.

## 3. Numerics

`psi_star/v144/middle.py`; power series over ℚ with python-flint, exact to the stated orders; group 1 exact. The lattice values are computed from the cone sums P₁, P₃ and the three-term relation, as in v105. The sums over κ are cut where seven consecutive terms lie above the precision (κ < 4√N + 60); a smaller range, κ < 2√N + 30, was not enough for k = 7, 8 in family 1 and produced differences at Q¹³⁵ and Q¹¹⁷, which disappeared with the larger range.

| Group | What | Range |
| --- | --- | --- |
| 1 | ψ₁, …, ψ₄ and φ₁, …, φ₉ from the closed forms of Lemma P104 against the list of v105 | exact |
| 2 | M30 (b): the collapsed rules of all components, both families | k = 2, …, 8 below Q¹⁵⁰; k = 2, 3, 4 below Q³⁰⁰ (`run_log_300.txt`) |
| 3 | M30 (c): k = 5 from the tuples | cut s ≤ 26, κ ≤ 30 |
| 4 | M30 (a): the row sums | k = 2, …, 8 below Q¹⁵⁰; k = 2, 3, 4 below Q³⁰⁰ |

Times: 82 seconds for the first run, 4 seconds for the second.

How it was found. In the collapsed form the tilt by the weight acts on the lattice values only, so the matrix C is the same for all components; that was Corollary 21. Among the collapsed sums three have weights that are finitized characters without a tilt: F₁ (row 1), A₃ (row k, after Lemma P116 (d)) and F₃ (row k + 1, after Lemma P118), and in all three the exponent is (κ² − 2κ − (ρ − r)²)/4 up to a constant. The same expression with the other rows r was then compared with 𝒩⁻ of the other components, allowing a sign and a power of Q: it agreed exactly, without a polynomial.

## 4. Remarks

1. **The shape (interpretation).** Put together with Lemma P117 of v143, M30 (a) reads: 𝒩⁻_{(α,β)} is, up to sign and a power of Q, Σ_{s,κ} (−1)ˢ·Σ_ρ Q^{e}·X_s(ℓ, ρ)(Q)·X_κ(r, ρ)(1/Q)·u_{−κ}/((Q)_s(Q)_κ) with a quadratic exponent e: a pairing of two finitized characters of M(k, k+1), one for each label of the component, summed over their common second index, against the lattice values of k = 1. For r = 1 the inner sum is the term of the rule (Observation M29).
2. **No polynomial.** The Laurent polynomials of Corollary 9 and Observation M15 belong to the series A_α, B_α, not to the components: in the row form they are absent.
3. **The lattice sums.** Given M30 (a) and det C = Q^{k(k−1)/4}, 𝔑_{r,ρ} = −Q^{(r−1)/2}·Σ_ℓ (C⁻¹)_{ρ,ℓ}·𝒩⁻_{(2k+3−2r, 2k+1−2ℓ)}: the single sums over the lattice values are combinations of the negative halves of the components with coefficients built from characters of M(k+1, 2k+1). A proof of M30 would have to produce these k(k+1) identities; for k = 1 they are definitions; for k = 2 the six identities are Observation M15 for F₁, A₃, F₃, and so, by Corollary 10 of v112, together equivalent to the relation (†) of v108 for the remainders (Corollary 22 of v145).
4. **What is still not understood** is the same as before: why the lattice values of k = 1, paired in this way, give the negative coefficients.

## 5. Open

1. A proof of Observation M30 (a), or of its equivalence with Observation M15 for 2 ≤ r ≤ k − 1 (the displayed statement at the end of §2).
2. A proof of Observation M29 (v143) for general k, on which Corollary 21 rests: done in v146 (Theorem 143).
3. The positive side in the same language: the series 𝒩⁺ of the components as a pairing of the same kind (for F₁, F₃ this is the Bailey chain of the paper).
4. k = 2: the six identities of M30 (a) against (†) of v108, v112. Done in v145 (Corollary 22): both are equivalent to Observation M15 for the same six series.

## Scripts

`psi_star/v144/middle.py` (the four groups of §3), `run_log.txt` (order 150, k = 2, …, 8), `run_log_300.txt` (order 300, k = 2, 3, 4, without group 3), `README.md`.
