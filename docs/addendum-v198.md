# Mock theta search: addendum v198 (towards a proof of Observation M78 for every k: the lattice values of the second family are an Euler transform of those of the first; they have the constant-term form of Theorem 144 with one series changed (verified); the folding lemma for the cone sums of (2k + 2, 2k + 1); given the constant-term form, the rule for F₂(k, ℓ), F₄(k, ℓ) gives the negative cone sums for every k)

Session of 9 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v197.md`. Task: a proof of Observation M78 of v196 (the rule of v101 for the second family of Bringmann, Lovejoy and Rolen).

**Independent check** (Claude Opus, 9 Dec 2026, `psi_star/v198/check_v198.py`, own code from the text; X_L, N^{(k)} and the series helpers of my check of v144, v145; the lattice sums A′_j, 𝒜_j from their definitions; nothing from `second.py` or `rows.py`; exact; one minute). The proofs of Lemma P210 (Euler's expansion of 1/(t²; Q²)∞ and the exchange of the sums), Lemma P211 (the table, the exponent identity, the cone without edge, the bijection, the signs), Corollary 59 and Theorem 208 (the transfer of Corollary 21 of v144 and of Lemma P137 of v151 to V) were read; no gap. Numerically: Lemma P210 for −12 ≤ j ≤ 2 below Q¹⁰⁰; Lemma P211 for k ≤ 4, all ℓ and 0 ≤ j ≤ k (40 cases) below Q³⁰; Observation M79 for 0 ≤ κ ≤ 12 below Q²⁸, with Θ from the triple product, E as a double series and the constant term taken directly; Corollary 59 (R) for κ ≤ 10 and (H) below Q¹⁰⁰; Theorem 208 for k ≤ 4, all ℓ and all rows r (40 identities) below about Q²⁶, with V_{−κ} from the definition, so without Observation M79. All agree. Observation M79 remains verified, not proved, as the text says; so Observation M78 for k ≥ 5 rests on it.

**Stress test (round 18)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v18_neon.md`, script `psi_star/v204/stress_v18_neon.py`): nothing violated, no logical gap in line-by-line readings of Lemmas P210–P211, Observation M79, Corollary 59, and Theorem 208. **Extensions:** Lemma P210 for `−16 ≤ j ≤ 6` (`Q^{120}`); **Lemma P211** exponent identity checked symbolically plus **112 exact cases for `k = 1..6`** (`Q^{90}`); Observation M79 directly from constant terms for `0 ≤ κ ≤ 16` (`Q^{36}`); and **Theorem 208 extended to `k = 5`** (all 70 row-sum identities from `V_j` definitions below `Q^{36}`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified**.

Notation of v149 to v151, v195, v196. s = Q^{1/2}; Θ(z) = (Q)∞(z²; Q)∞(z⁻²; Q)∞, E(z) = 1/((sz)∞(s/z)∞), H_κ(z) = Σ_m [κ; m]z^{κ−2m}; CT the constant term in z. u_j = Ĝ(−Q^j) = ½Q^{−j}A′_j, the lattice values of the first family (double sums; v195 Lemma P207), and V_j = ½Q^{−j}𝒜_j those of the second (v196). γ_n = Σ_{b=0}^{n−1} Q^{b(n−1−b)} and L(x) = Σ_{n≥1} γ_n xⁿ (v148). b_β(m), for an odd P ≥ 3 and an odd 1 ≤ β ≤ P − 2, as in v150: (−1)^{⌊m/P⌋}Q^{m(m+2)/(2P)+((P−2)²−β²)/(8P)} if m + 1 ≡ ±(P − β)/2 mod P, and 0 otherwise. C_{ℓ,ρ}, X̃_κ(r, ρ), G_{r,ρ} as in v143, v144, v151. 𝒩⁻_{(α,β)} for (p, P) as in v196. New here:

    γ̃_n = Σ_{b=0}^{n−1} Q^{b(2n−1−b)/2},        L̃(x) = Σ_{n≥1} γ̃_n·xⁿ = Σ_{a,b≥0} Q^{ab+b(b+1)/2}·x^{a+b+1},        ỹ_κ = Q^{κ/2}·CT[Θ·E·H_κ·L̃(sz)],

and, for a sequence w = (w_{−κ})_{κ≥0} of power series with ord w_{−κ} ≥ κ, 𝔑_{r,ρ}[w] = Σ_{κ≥0} Q^{(κ²−2κ−(ρ−r)²)/4}·X̃_κ(r, ρ)·w_{−κ}/(Q)_κ (the row sums of v144 with w in place of u).

---

## 0. Summary

1. **Lemma P210 (proved; §1).** For every integer j: V_j = (−Q)∞·Σ_{i≥0} (−Q)ⁱ·u_{j+i}/(Q)_i. The lattice values of the second family are an Euler transform, along the lattice, of those of the first.
2. **Observation M79 (verified here for κ ≤ 14 below Q⁷⁵, and by a numerical inversion for κ < 94 below Q⁴⁵; proved in v200, Theorem 211 there; §2).** For every κ ≥ 0:

       V_{−κ} = −½·Q^{κ/2}·CT[Θ(z)·E(z)·H_κ(z)·L̃(sz)].

   This is Theorem 144 of v149 with L̃ in place of L: the same theta function, the same q-Hermite polynomials, and γ̃_n = Σ_b Q^{b(2n−1−b)/2} in place of γ_n = Σ_b Q^{b(n−1−b)}.
3. **Lemma P211 (the folding; proved; §3).** Let P ≥ 3 be odd, p = P + 1, 0 ≤ j ≤ (P − 1)/2, α = P − 1 − 2j and β odd with 1 ≤ β ≤ P − 2. Then, with n = a + b + 1,

       Q^{j/2}·𝒩⁻_{(α,β)} = Σ_{a,b≥0} Q^{ab+b(b+1)/2+n/2}·(b_β(n + j) − b_β(n − j − 2)),

   the cone sum of (p, P). The quadrant a, b ≥ 0 is the whole cone, each point once; the cone has no points on its edge.
4. **Theorem 208 (proved, given Observation M79, Corollary 21 of v144 and Lemmas P135, P136 of v151; §4).** For every k ≥ 1, 1 ≤ ℓ ≤ k, 1 ≤ r ≤ k + 1 and β = 2k + 1 − 2ℓ, with (p, P) = (2k + 2, 2k + 1):

       Σ_{ρ=1}^{k} C_{ℓ,ρ}·𝔑_{r,ρ}[V] = −½·Q^{(r−1)/2}·𝒩⁻_{(2k+2−2r, β)}.

   For r = 1 and r = k + 1 this is rule(F₂(k, ℓ)) = −½𝒩⁻_{(2k,β)} and rule(F₄(k, ℓ)) = 𝒩⁻_{(0,β)}: **Observation M78 of v196 for every k.**
5. **Corollary 59 (proved; §2).** Observation M79 holds if and only if (R) ỹ_{κ+2} = (Q² + Q^{κ+2})·ỹ_κ + 2Q^{κ+2} for every κ ≥ 0, and (H) 𝒩⁻_{(2,1)} = σ\*(Q²) and 𝒩⁻_{(0,1)} = σ(−Q) for (p, P) = (4, 3). (H) is Observation M78 at k = 1. Both are verified (κ ≤ 12; Q²⁰⁰). (R) is proved in v199 (Theorem 209 there), (H) in v200 (Corollary 62 there).
6. **Where this stands.** Observation M78 for every k is reduced to (R), an identity of the kind of Theorem 144 of v149 about one explicit sequence of constant terms, and to its own case k = 1. Neither is proved here; v199 proves (R) and v200 proves (H), so M79 and M78 for every k are theorems (Theorem 211 and Corollary 63 of v200).

---

## 1. An Euler transform between the two families

**Lemma P210 (proved).** For every integer j,

    𝒜_j = (−Q)∞·Σ_{i≥0} (−1)ⁱ·A′_{j+i}/(Q)_i,      that is      V_j = (−Q)∞·Σ_{i≥0} (−Q)ⁱ·u_{j+i}/(Q)_i.

*Proof.* (Q^{2N+2}; Q²)∞ = (Q²; Q²)∞/(Q²; Q²)_N, and 1/(Q²; Q²)_N is the coefficient of t^{2N} in 1/(t²; Q²)∞. So 𝒜_j = (Q²; Q²)∞·Σ_K Ω′(K)·[t^{K−j}] 1/(t²; Q²)∞, the sum over the integers K ≥ j. In the same way A′_{j+i} = (Q)∞·Σ_K Ω′(K)·[t^{K−j−i}] 1/(t; Q)∞. Now 1/(t²; Q²)∞ = 1/((t)∞(−t)∞) = Σ_{i≥0} ((−t)ⁱ/(Q)_i)·1/(t)∞ (Euler), and (Q²; Q²)∞/(Q)∞ = (−Q)∞. The exchange of the sums over K and i is allowed: Ω′(K) has order K for K ≥ 1 and only finitely many K ≤ 0 occur. The second form: A′_{j+i} = 2Q^{j+i}u_{j+i}, 𝒜_j = 2Q^jV_j. ∎

*Remark.* In the language of v102 (Lemma P80 there): u_j = ½Q^{−j}(Q)∞·𝖫[t^j/(t; Q)∞] and V_j = ½Q^{−j}(Q²; Q²)∞·𝖫[t^j/(t²; Q²)∞] with one functional 𝖫. The two families differ by the factor (−Q)∞/(−t; Q)∞ under 𝖫.

## 2. The constant-term form

**Observation M79 (verified here; proved in v200, Theorem 211 there).** V_{−κ} = −½·ỹ_κ for every κ ≥ 0.

*How it was found.* By the orthogonality of the H_κ against Θ (Lemma P126 of v149) a sequence w_{−κ} determines the symmetric part of the series M with w_{−κ} = Q^{κ/2}CT[Θ·E·H_κ·M]. Solving for M with the values V_{−κ} from their definition (κ < 94, below Q⁴⁵) gave −¼·Σ_n γ̃_n sⁿ(zⁿ + z⁻ⁿ) with γ̃₂ = 1 + Q, γ̃₃ = 1 + Q² + Q³, γ̃₄ = 1 + Q³ + Q⁵ + Q⁶, …; the same computation with u_{−κ} returns −¼·Σ γ_n sⁿ(zⁿ + z⁻ⁿ), which is Theorem 144. The statement was then checked directly (`second.py`, check 3).

γ̃_n is the half window of the family of σ\* (v195: Ω(M)/2 with the exponent m(2M + 1 − m)/2), where γ_n is the window Ω′ of k = 1. It satisfies γ̃₁ = 1 and γ̃_{n+1} = 1 + Qⁿγ̃_n, so L̃(x) = x/(1 − x) + x·L̃(Qx) and L̃(x) = Σ_{b≥0} Q^{b(b+1)/2}x^{b+1}/(1 − xQ^b).

**Corollary 59 (proved).** Observation M79 is equivalent to (R) and (H) of §0 together.

*Proof.* By Lemma P209 (i) of v196, V_{−κ−2} = (Q² + Q^{κ+2})V_{−κ} − Q^{κ+2}; so v_κ = −2V_{−κ} satisfies (R), and (R) determines a sequence from its terms κ = 0, 1. By Theorem 205 of v195 and Theorem 206 (c) of v196, v₀ = σ\*(Q²) and v₁ = Q·σ(−Q). CT[Θ·E·zⁿ] = b₁(n) − b₁(n − 2) for P = 3 (Lemma P123 of v148; b₁ = τ) and H₁ = z + z⁻¹, so ỹ₀ = Σ_n γ̃_n sⁿ(b₁(n) − b₁(n − 2)) and ỹ₁ = s·Σ_n γ̃_n sⁿ(b₁(n + 1) − b₁(n − 3)). By Lemma P211 with P = 3 and j = 0, 1 these are 𝒩⁻_{(2,1)} and s·Q^{1/2}·𝒩⁻_{(0,1)} = Q·𝒩⁻_{(0,1)}. ∎

## 3. The folding

**Lemma P211 (proved).** The statement of §0 item 3.

*Proof.* For a, b ≥ 0 put

| term | m | X | \|Y\| |
| --- | --- | --- | --- |
| b_β(n + j) | n + j | −(2pb + p + 2j + 2) | 2a + 2pb + p + 2j + 3 |
| −b_β(n − j − 2) | n − j − 2 | 2pb + α | 2a + 2pb + α + 1 |

and Y = ±|Y| with the sign for which Y ≡ β mod 2P.

*Exponents.* In both rows 8pP·(ab + b(b + 1)/2 + (n − j)/2 + m(m + 2)/(2P) + ((P − 2)² − β²)/(8P)) = pY² − PX² + Pα² − pβ². The quadratic part of 8pP·ab + 4pP·b² + 4p·n² is 4pa² + 8p(P + 1)ab + 4p(P + 1)b² = 4pa² + 8p²ab + 4p²b² = p(2a + 2pb)² − P(2pb)², because P + 1 = p. With m = n + c (c = j or −j − 2) the linear part is 4p(p + 2c + 3)·a + 8p(p + c + 1)·b, which is the linear part of p|Y|² − P|X|² for |Y| = 2a + 2pb + y₀, |X| = 2pb + x₀ exactly when y₀ = p + 2c + 3 and x₀ = p + 2c + 2. The identity with its constant terms is a polynomial identity in a, b, P, j, β; `second.py` (check 2a) verifies it symbolically for both rows.

*The cone.* In both rows |Y| − |X| = 2a + 1. So every point has |X| < |Y|; and since X is even and Y is odd the cone has no point with |X| = |Y|. All weights are 1.

*One to one.* In both rows X ≡ α mod 2p (−(p + 2j + 2) ≡ p − 2j − 2 = α). |Y| = 2(m + 1) + P + 2Pb, so |Y| ≡ ±β mod 2P if and only if m + 1 ≡ ±(P − β)/2 mod P, that is, if and only if b_β(m) ≠ 0. Conversely a point of the cone with X ≥ 0 is the second row with b = (X − α)/(2p) (0 ≤ α < 2p), a point with X < 0 is the first row with b = (−X − 2p + α)/(2p) ≥ 0, and a = (|Y| − |X| − 1)/2 ≥ 0 is an integer.

*Signs.* As in Lemma P134 of v150: with m + 1 = Pt + r₀, 0 < r₀ < P, the sign of b_β(m) is (−1)ᵗ, and ν = ∓(t + b + 1); in the second row n′ = b and (−1)^{ν+n′} = (−1)^{t+1}, in the first row n′ = −b − 1 and (−1)^{ν+n′} = (−1)ᵗ. ∎

The terms with n − j − 2 < 0 are included, as in Lemma P134. Against Lemma P134 (p = P + 2): there the kernel is Q^{ab}, the sum is symmetric in a and b, and the diagonal a = b is the edge with weight ½; here the kernel is Q^{ab+b(b+1)/2} and the edge is empty.

## 4. The rule for every k, given Observation M79

**Theorem 208 (proved, given Observation M79, Corollary 21 of v144 and Lemmas P135, P136 of v151).** The statement of §0 item 4.

*Proof.* *The collapse.* Corollary 21 of v144 reads rule(B_{2k+1}) = Σ_ρ C_{ℓ,ρ}𝔑_{1,ρ} and rule(A₁) = −Q^{−k/2}Σ_ρ C_{ℓ,ρ}𝔑_{k+1,ρ} for k ≥ 2. Its proof (Corollary 20 of v143, Theorem 143 of v146, Theorem 141 of v145, Lemma P118 of v144) is an identity between the coefficients of the lattice values, and uses of the lattice values themselves only that u_{−κ} is a power series of order at least κ (Lemma P119 (a) of v145). The V_{−κ} = ½Q^κ𝒜_{−κ} have the same property (Corollary 57 (a) of v196). So the same holds with V: the rule sums of v196 §4 are rule(F₂(k, ℓ)) = Σ_ρ C_{ℓ,ρ}𝔑_{1,ρ}[V] and rule(F₄(k, ℓ)) = 2·(−Q^{−k/2})·Σ_ρ C_{ℓ,ρ}𝔑_{k+1,ρ}[V] (the factor 2 of v196 §4). For k = 1: C₁₁ = 1, 𝔑_{1,1}[V] = V₀ and 𝔑_{2,1}[V] = Q^{−1/2}V₋₁ (Lemma P118), and the rules are V₀ and −2Q⁻¹V₋₁.

*The row sums.* The proof of Lemma P137 (i) of v151 uses Theorem 144 only as the formula Q^{−κ/2}u_{−κ} = −½CT[Θ·E·H_κ·L(sz)], the orders of u_{−κ}, and Lemma P135. With Observation M79 in its place: 𝔑_{r,ρ}[V] = −½·Σ_{n≥1} γ̃_n sⁿ·CT[zⁿ·E·G_{r,ρ}] (the family is summable as there: γ̃_n is a polynomial with constant term 1, like γ_n). Lemma P137 (ii) does not contain the lattice values: Σ_ρ C_{ℓ,ρ}CT[zⁿ·E·G_{r,ρ}] = b_β(n + r − 1) − b_β(n − r − 1) with P = 2k + 1. Hence

    Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ}[V] = −½·Σ_{a,b≥0} Q^{ab+b(b+1)/2+n/2}·(b_β(n + r − 1) − b_β(n − r − 1)).

*The folding.* Lemma P211 with j = r − 1, 0 ≤ j ≤ k and α = 2k − 2j = 2k + 2 − 2r. For r = 1: −½𝒩⁻_{(2k,β)}. For r = k + 1: −½Q^{k/2}𝒩⁻_{(0,β)}, and 2·(−Q^{−k/2})·(−½Q^{k/2}) = 1. ∎

*Check from the definitions.* `rows.py` computes the left side with V₀, V₋₁ from their definition, the other V_{−κ} by Lemma P209 (i) of v196, and the cone sums from their definition: equal for k ≤ 5, all ℓ and all rows (70 identities below Q³⁶). Observation M79 is not used there. Together with the numerics of v196 (rule = cone sums, k ≤ 4) this also confirms the collapse with V for k ≤ 4.

*Remark.* The rows 2 ≤ r ≤ k give −½Q^{(r−1)/2}𝒩⁻_{(2k+2−2r,β)}: the cone sums with the other even α. For the first family these rows are the series A_α, B_α of v105; the corresponding series of the second family were not looked at.

## 5. Numerics

`psi_star/v198/second.py` (checks 1 to 5; 4 seconds; check 2a needs sympy) and `psi_star/v198/rows.py` (check 6; 3 seconds); exact.

| | statement | result |
|---|---|---|
| 1 | Lemma P210, −14 ≤ j ≤ 2 | exact below Q²⁰⁰ |
| 2a | Lemma P211, the exponents of both rows | symbolic identity |
| 2b | Lemma P211, k ≤ 5, all ℓ, 0 ≤ j ≤ k (70 cases) | exact below Q¹⁴⁰ |
| 3 | Observation M79, 0 ≤ κ ≤ 14 | exact below Q⁷⁵ |
| 4 | (R) for the constant terms ỹ_κ, κ ≤ 12 | exact below Q⁷⁵ |
| 5 | (H) | exact below Q²⁰⁰ |
| 6 | Theorem 208, k ≤ 5, all ℓ, all rows 1 ≤ r ≤ k + 1 (70 identities), from the definitions | exact below Q³⁶ |

Observation M78 itself: v196 (k ≤ 4).

## 6. Remarks

1. **What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| Observation M79 with L(x) in base Q² (kernel Q^{2ab}) and the same Θ, E | κ = 0: −Q − 2Q² − 3Q⁴ + …, not σ\*(Q²) = −2Q² − 2Q⁴ − … | the kernel is Q^{ab+b(b+1)/2}; the remark of v197 §2 about Q^{2ab} concerns another folding |
| the same with L(sz)·(−Q)∞/(−s/z)∞ in place of L(sz), a termwise reading of Lemma P210 | κ = 0: −3Q − Q² − 4Q³ + … | the Euler transform acts along the lattice, not on the series L |
| a folding with the symmetric kernel Q^{ab} (Lemma P134 of v150) or Q^{2ab} (v197 §2) | Q^{ab} with these coefficients is the first family (Lemma P137 of v151); Q^{2ab} is the first line of this table | the kernel is Q^{ab+b(b+1)/2}, not symmetric in a and b; found by the inversion of §2 |

   Not tried: a derivation of Observation M79 from Theorem 144 of v149 and Lemma P210. V_{−κ} contains the u_j with j > 0, and Theorem 144 is a statement about j ≤ 0 only.

2. **The case k = 1.** (H) says that the negative cone sums of the lattices of F₂(1, 1) and F₄(1, 1) are σ\*(Q²) and σ(−Q). The form 4Y² − 3X² belongs to Q(√3), the usual description of σ, σ\* to Q(√6). A route: Proposition 3.2 of Bringmann, Lovejoy and Rolen at k = 1 gives σ\*(−q) and σ(q²) as sums over the positive cones of the same two lattices, and multiplication by 1 + √3 (norm −2) should carry one cone sum to the other. Not done.

## 7. Open

1. The check by the second instance.
2. (R): the recurrence of ỹ_κ; proved in v199 (Theorem 209), through a three-term relation of the G_i (Lemma P213 there). The equivalent statement for G_i = Σ_l x̃_{i+l}/(Q)_l, x̃_m = Q^m·Σ_j (−1)ʲQ^{j(j+1)/2}e_{m,j}γ̃_{m+2j} (notation of v149), is G_{i+2} + (1 + Q)Q^{i+1}G_{i+1} + (Q^{2i+2} − Q² − Q^{i+2})G_i + Q^{i+2}(1 − Qⁱ)G_{i−1} = 2Q²·δ_{i,0} (derivation, by the generating function of Lemma P129 of v149).
3. (H), the case k = 1: proved in v200 (Corollary 62 there); in explicit form in v199 §3.
4. The series of the second family that belong to the rows 2 ≤ r ≤ k: v202 (Theorem 214 there; tilted series, which diverge at q).

## Scripts

`psi_star/v198/second.py` with `run_log.txt` (6 checks, 4 seconds); `psi_star/v198/rows.py` with `run_log_rows.txt` (Theorem 208 from the definitions, 3 seconds); `psi_star/v198/README.md`.
