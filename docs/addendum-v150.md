# Mock theta search: addendum v150 (the conjecture proved for k = 2: the rules of the six series F₁(2, ℓ), A₃(2, ℓ), F₃(2, ℓ) are the negative cone sums; with Theorem 144 the six single sums over the lattice values are double sums over a, b ≥ 0 with theta coefficients, in the collapse the coefficients become signed powers of Q by z₀₀z₁₀ − Q·z₀₁z₁₁ = 1, and folding the quadrant along a = b gives the cones; the folding lemma holds for every k)

Session of 6 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v149.md`. Task: try the folding of Lemma P130 on the sums over the lattice values for k = 2 (v149 §7 item 3).

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v150/check_v150.py`, own code from the text and from the definitions of `docs/blr-components-theorems-v1.md` §0.2; nothing from `k2.py`; exact; 7 seconds to Q³⁰⁰). The proof was read step by step; the induction of Lemma P131 (i) (the powers Q^{−(j+1)²/4} in both terms), the exponent bookkeeping of (iii), the table of Lemma P132 and the reduction in Lemma P133 were redone by hand. Numerically: Lemma P131 (i) for j ≤ 5, |d| ≤ 9 below Q⁴⁰; (ii) from θ_N of Lemma P123, |N| ≤ 12, j ≤ 3; Lemma P132 from the definition of T_ε(m), −15 ≤ m ≤ 25; T₁T₂ − Q·T₃T₄ = (Q)∞² (with + it fails) and Lemma P133, same m; Theorem 118 as used below Q³⁰⁰; Lemma P134 as an identity of series (the cone sums from their definition against the double sum, every exponent of the double sum in ℤ + j/2) for P = 3, 5, 7, 9, 11, all 70 components, below Q⁶⁰ (with weight 1 on the edge it fails for every component); Lemma P131 (iii), the six single sums from the lattice values (u₀, u₋₁ from the cone sums of k = 1, which agree with (F2)) against −½Q^c·Γ_{j,ε} from the definition, below Q⁴⁵; Theorem 145, the six rules by the formulas of Theorems 111, 114 against the cone sums of k = 2 below Q²⁹⁷ (with the two components of α = 5 exchanged it fails); (★) of Corollary 26 (b), same range. Not checked: Corollary 26 (c), (d) (the equivalences of v112, v145, taken as given), §7 Remarks 3 and 4. A slip of my own: the first run to Q³⁰⁰ failed because my Rogers series stopped at j < 12, enough below Q¹²⁰ only; widened, all pass. Read with the proof: the result rests, besides Theorem 144, only on the collapse, Rogers' identities and the determinant, as §5 says.

**Stress test (round 20)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v20_neon.md`, script `psi_star/v158/stress_v20_neon.py`): **nothing violated; no gap in the proofs read** (all 6 results read line by line and tested independently from definitions). `Lemma P131` (i)–(iii), `Lemma P132`, and `Lemma P133` (`−20 ≤ m ≤ 30`, `T₁ T₂ − Q T₃ T₄ = (Q)∞²` to `Q³⁰⁰`); `Theorem 145` & `Corollary 26` (all 6 `k = 2` rules and `(★)` below `Q²⁹⁴`); **`Lemma P134` general-`k` folding extended to `P = 3, 5, 7, 9, 11, 13` (ALL `112` components below `Q⁷⁰`, plus edge-weight control)**.

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified**, **interpretation**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v148, v149: u_j the lattice values of k = 1; s = Q^{1/2}; H_κ(z) = Σ_m [κ; m]z^{κ−2m}; Θ(z), E(z), L(x) = Σ_n γ_n xⁿ, τ(N), θ_N = τ(N) − τ(N − 2) as in v148; 𝒩⁻_{(α,β)} the negative cone sums (§0.2, with p = 2k + 3, p′ = 2k + 1); 𝔲_±, 𝔴_±, 𝔳_± the six single sums of k = 2 and z₀₀, z₀₁, z₁₀, z₁₁ Rogers' series (§0.2 C); T₁, …, T₄ the theta series of Theorem 118, (Q)∞·(z₁₀, z₀₀, z₀₁, z₁₁) = (T₁, T₂, T₃, T₄):

    T₁ = Σ_i (Q^{15i²+2i} − Q^{15i²+8i+1}),  T₂ = Σ_i (Q^{15i²−i} − Q^{15i²+11i+2}),  T₃ = Σ_i (Q^{15i²−4i} − Q^{15i²+14i+3}),  T₄ = Σ_i (Q^{15i²−7i} − Q^{15i²+17i+4}).

CT is the constant term in z; n = a + b + 1 in every double sum. New here, for ε ∈ {0, 1}, integers m, j ≥ 0, an odd P ≥ 3 and an odd β with 1 ≤ β ≤ P − 2:

    Ξ_ε(z) = Σ_{d ≡ ε mod 2} Q^{d²/4}·z^d,      Ξ = Ξ₀ + Ξ₁,      U_j(z) = z^j + z^{j−2} + … + z^{−j},
    T_ε(m) = Σ_{N ≡ m+ε mod 2} Q^{(N−m)²/4}·τ(N),      Γ_{j,ε} = Σ_{n≥1} γ_n·sⁿ·(T_ε(n + j) − T_ε(n − j − 2)),
    b_β(m) = (−1)^{⌊m/P⌋}·Q^{m(m+2)/(2P) + ((P−2)² − β²)/(8P)}  if m + 1 ≡ ±(P − β)/2 mod P,   b_β(m) = 0 otherwise.

For P = 3: b₁(m) = τ(m). For P = 5: b₃(m) = ±Q^{m(m+2)/10} for m ≡ 0, 3 mod 5 and b₁(m) = ±Q^{(m²+2m+2)/10} for m ≡ 1, 2 mod 5.

---

## 0. Summary

1. **Theorem 145 (proved, given Theorems 111, 114, 118, 144 and Lemma P83; §5).** For ℓ = 1, 2 and β = 5 − 2ℓ:

       rule(F₁(2, ℓ)) = −𝒩⁻_{(5,β)},     rule(A₃(2, ℓ)) = +𝒩⁻_{(3,β)},     rule(F₃(2, ℓ)) = +𝒩⁻_{(1,β)}.

   This is Observation M15 for the six series of k = 2 that the project has treated since v104, and it contains Observation M11 for k = 2: for the two forms of Bringmann, Lovejoy and Rolen with k = 2, the rule of v101 applied to their q-hypergeometric series gives the negative coefficients.
2. **How (§2 to §4).** (i) With Theorem 144 and the Durfee rectangle identity each of the six single sums is, times (Q)∞, a double sum over a, b ≥ 0 whose coefficients are differences of two of the theta series T_ε(m) (Lemma P131). (ii) T₀(m) and T₁(m) are, up to a signed power of Q, the theta series T₁, …, T₄ of Rogers' identities, in the pairs (T₁, T₄) and (T₃, T₂) (Lemma P132). In the combinations of the collapse (Theorems 111, 114) only T₁T₂ − Q·T₃T₄ = (Q)∞² occurs, which is Lemma P83 at x = 1; so the six rules are double sums over a, b ≥ 0 of signed powers of Q (Lemma P133). (iii) Folding along a = b turns these double sums into the cone sums, point by point (Lemma P134).
3. **The folding holds for every k (Lemma P134, proved; §4).** For every odd P ≥ 3, with p = P + 2, α = P − 2j ≥ 1 and odd β ≤ P − 2:

       𝒩⁻_{(α,β)} = ½·Q^{−j/2}·Σ_{a,b≥0} Q^{ab+n/2}·(b_β(n + j) − b_β(n − j − 2)).

   So every negative cone sum of the vectors of Bringmann, Lovejoy and Rolen is such a double sum; Lemma P130 of v149 is the case P = 3.
4. **Corollary 26 (proved, given Theorem 145 and the equivalences of v104, v112, v145; §5).** (★) and (★₃) of k = 2 hold; Observation M30 (a) holds for k = 2; the relation (†) of v108 holds.
5. **Not done here.** k ≥ 3: by Lemma P134 what was missing is the analogue of step (ii), the theta coefficients of the collapse (§7 Remark 1); this is done in v151 (Theorem 146, Corollary 27: every k). The six further series A₅, B₃, B₁ of Observation M15 at k = 2 were not looked at.

---

## 1. The statement and the plan

**Theorem 145 (proved, given Theorem 111 of v104, Theorem 114 of v105, Theorem 118 of v107, Lemma P83 of v104 and Theorem 144 of v149).** For ℓ = 1, 2 and β = 5 − 2ℓ,

    rule(F₁(2, ℓ)) = −𝒩⁻_{(5,β)},     rule(A₃(2, ℓ)) = +𝒩⁻_{(3,β)},     rule(F₃(2, ℓ)) = +𝒩⁻_{(1,β)}

as power series in Q.

The proof is in §5. The inputs from earlier addenda are: the collapse (Theorems 111, 114: the six rules are combinations of 𝔲_±, 𝔴_±, 𝔳_± with Rogers' series as coefficients), Rogers' identities in the form (Q)∞z = T (Theorem 118), the determinant z₀₀z₁₀ − Q·z₀₁z₁₁ = 1 (Lemma P83), and the formula for the lattice values (Theorem 144).

---

## 2. The six single sums as double sums

**Lemma P131 ((i) proved, given the Durfee rectangle identity; (ii) proved; (iii) proved, given Theorem 144).**

(i) For every j ≥ 0: Σ_{κ≥0} Q^{κ²/4 − jκ/2}·H_κ(z)/(Q)_κ = Q^{−j²/4}·H_j(z)·Ξ(z)/(Q)∞.

(ii) For every integer N: CT[Θ·E·z^N·Ξ_ε] = T_ε(N) − T_ε(N − 2), and CT[Θ·E·z^N·U_j·Ξ_ε] = T_ε(N + j) − T_ε(N − j − 2).

(iii) (Q)∞·(𝔲₊, 𝔲₋, 𝔴₊, 𝔴₋, 𝔳₊, 𝔳₋) = −½·(Γ_{0,0}, Q^{1/4}Γ_{0,1}, Q^{−1/4}Γ_{1,1}, Q^{1/2}Γ_{1,0}, Q·Γ_{2,0}, Q^{5/4}Γ_{2,1}).

*Proof.* (i) Let W_t(z) = Σ_κ Q^{κ²/4}t^κH_κ(z)/(Q)_κ. For t = 1 the coefficient of z^d is Σ_{a−b=d} Q^{(a+b)²/4}/((Q)_a(Q)_b) = Q^{d²/4}·Σ_{b≥0} Q^{b(b+|d|)}/((Q)_b(Q)_{b+|d|}) = Q^{d²/4}/(Q)∞ (the Durfee rectangle identity, classical), so W₁ = Ξ/(Q)∞. From (z + z⁻¹)H_κ = H_{κ+1} + (1 − Q^κ)H_{κ−1}, shifting the index in both sums,

    (z + z⁻¹)·W_t = Q^{1/4}t⁻¹·(W_{t/s} − W_{ts}) + Q^{1/4}t·W_{ts},    that is    W_{t/s} = Q^{−1/4}t·(z + z⁻¹)·W_t + (1 − t²)·W_{ts}.

At t = s^{−j}, with the claim for j and j − 1 (for j = 0 the last term has the factor 1 − Q⁰): W_{s^{−j−1}} = Q^{−(j+1)²/4}·((z + z⁻¹)H_j − (1 − Q^j)H_{j−1})·Ξ/(Q)∞ = Q^{−(j+1)²/4}H_{j+1}Ξ/(Q)∞.

(ii) By Lemma P123, CT[ΘE·z^N·Ξ_ε] = Σ_{d≡ε} Q^{d²/4}θ_{N+d} = Σ_{d≡ε} Q^{d²/4}τ(N + d) − Σ_{d≡ε} Q^{d²/4}τ(N − 2 + d). With M = N + d the first sum is T_ε(N), and in the same way the second is T_ε(N − 2). For U_j the sum over the powers z^{j−2i} telescopes.

(iii) Let A_{j,ε} = Σ_{κ≡ε mod 2} Q^{κ²/4 − (j+1)κ/2}·u_{−κ}/(Q)_κ. By Theorem 144 and (i), A_{j,ε} = −½·CT[ΘE·L(sz)·(the part of W_{s^{−j}} of parity ε in z)] = −(Q^{−j²/4}/(2(Q)∞))·CT[ΘE·L(sz)·H_j·Ξ_{ε+j}] (the index of Ξ mod 2), and CT[ΘE·L(sz)·F] = Σ_n γ_n sⁿ CT[ΘE·zⁿF]. Comparing exponents (κ = 2i or 2i + 1):

    𝔲₊ = A_{0,0},  𝔲₋ = Q^{1/4}A_{0,1},  𝔴₊ = A_{1,0},  𝔴₋ = Q^{3/4}A_{1,1},  𝔳₊ = Q²(A_{2,0} − A_{0,0}),  𝔳₋ = Q^{9/4}(A_{2,1} − A_{0,1}),

the last two because 1/(Q)_{κ−1} = (1 − Q^κ)/(Q)_κ. Now H₀ = U₀, H₁ = U₁ and Q⁻¹H₂ − 1 = Q⁻¹U₂, so by (ii): A_{0,ε} = −Γ_{0,ε}/(2(Q)∞), A_{1,ε} = −Q^{−1/4}Γ_{1,ε+1}/(2(Q)∞), A_{2,ε} − A_{0,ε} = −Q⁻¹Γ_{2,ε}/(2(Q)∞). ∎

*Remark.* The three pairs of sums carry U₀, U₁, U₂: the weights of v104 ("one kernel", §0.2 C) are exactly those for which the q-Hermite polynomial H_j is replaced by the polynomial U_j without Q, and (1 − z⁻²)·U_j(z) = z^j − z^{−j−2} is what makes the sums telescope.

---

## 3. The theta coefficients

**Lemma P132 (proved).** For every integer m,

    (T₀(m), Q^{1/4}·T₁(m)) = (−1)^{⌊m/5⌋}·Q^{m(m+2)/10} × { (T₁, Q·T₄) if m ≡ 0, 3 mod 5;   Q^{1/5}·(T₃, T₂) if m ≡ 1, 2 mod 5;   (0, 0) if m ≡ 4 mod 5 }.

*Proof.* In T_ε(m) write N = 6i + r with r ∈ {0, 1, 3, 4} (τ(N) = 0 for N ≡ 2 mod 3); the sign of τ(N) is + for r = 0, 1 and − for r = 3, 4, and r ≡ m + ε mod 2. The exponent is

    (N − m)²/4 + N(N + 2)/6 = (5N − 3m + 2)²/60 + m(m + 2)/10 − 1/15 = (30i + c)²/60 + m(m + 2)/10 − 1/15,   c = 5r − 3m + 2.

With ϑ_c = Σ_i Q^{(30i+c)²/60} = ϑ_{−c} = ϑ_{c+30}:

    T_ε(m) = Q^{m(m+2)/10 − 1/15}·(ϑ_{2−3m} − ϑ_{22−3m}) for m + ε even,     T_ε(m) = Q^{m(m+2)/10 − 1/15}·(ϑ_{7−3m} − ϑ_{17−3m}) for m + ε odd.

Completing the squares in the definitions, T₁ = Q^{−1/15}(ϑ₂ − ϑ₈), T₂ = Q^{−1/60}(ϑ₁ − ϑ₁₁), T₃ = Q^{−4/15}(ϑ₄ − ϑ₁₄), T₄ = Q^{−49/60}(ϑ₇ − ϑ₁₇). Both pairs of indices depend on m mod 10 only:

| m mod 10 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| T₀(m): indices | 2, 22 | 4, 14 | 26, 16 | 28, 8 | 20, 10 | 22, 2 | 14, 4 | 16, 26 | 8, 28 | 10, 20 |
| T₀(m): value | ϑ₂ − ϑ₈ | ϑ₄ − ϑ₁₄ | ϑ₄ − ϑ₁₄ | ϑ₂ − ϑ₈ | 0 | −(ϑ₂ − ϑ₈) | −(ϑ₄ − ϑ₁₄) | −(ϑ₄ − ϑ₁₄) | −(ϑ₂ − ϑ₈) | 0 |
| T₁(m): indices | 7, 17 | 29, 19 | 1, 11 | 23, 13 | 25, 5 | 17, 7 | 19, 29 | 11, 1 | 13, 23 | 5, 25 |
| T₁(m): value | ϑ₇ − ϑ₁₇ | ϑ₁ − ϑ₁₁ | ϑ₁ − ϑ₁₁ | ϑ₇ − ϑ₁₇ | 0 | −(ϑ₇ − ϑ₁₇) | −(ϑ₁ − ϑ₁₁) | −(ϑ₁ − ϑ₁₁) | −(ϑ₇ − ϑ₁₇) | 0 |

(the indices are reduced mod 30, and ϑ_c = ϑ_{30−c}). The sign is (−1)^{⌊m/5⌋}, and the powers of Q are Q^{−1/15}·Q^{1/15} = 1 for T₁, Q^{−1/15+4/15} = Q^{1/5} for T₃, Q^{1/4−1/15+49/60} = Q for Q^{1/4}T₄ and Q^{1/4−1/15+1/60} = Q^{1/5} for Q^{1/4}T₂. ∎

**Lemma P133 (proved, given Theorem 118 of v107 and Lemma P83 of v104).** With P = 5, for every integer m,

    T₂·T₀(m) − Q^{1/4}·T₃·T₁(m) = (Q)∞²·b₃(m),        Q^{1/4}·T₁·T₁(m) − Q·T₄·T₀(m) = (Q)∞²·b₁(m).

*Proof.* By Theorem 118 and Lemma P83 at x = 1, T₁T₂ − Q·T₃T₄ = (Q)∞²·(z₀₀z₁₀ − Q·z₀₁z₁₁) = (Q)∞². By Lemma P132, for m ≡ 0, 3 mod 5 the two left sides are (−1)^{⌊m/5⌋}Q^{m(m+2)/10} times T₂T₁ − Q·T₃T₄ and Q·T₁T₄ − Q·T₄T₁ = 0; for m ≡ 1, 2 mod 5 they are (−1)^{⌊m/5⌋}Q^{m(m+2)/10+1/5} times T₂T₃ − T₃T₂ = 0 and T₁T₂ − Q·T₄T₃; for m ≡ 4 mod 5 both are 0. These are (Q)∞² times b₃(m) and b₁(m): m ≡ 0, 3 mod 5 is m + 1 ≡ ±1, m ≡ 1, 2 is m + 1 ≡ ±2, and ((P − 2)² − β²)/(8P) is 0 for β = 3 and 1/5 for β = 1. ∎

So the only relation between theta series that enters is the determinant of the collapse.

---

## 4. The folding, for every k

**Lemma P134 (proved).** Let P ≥ 3 be odd, p = P + 2, 0 ≤ j ≤ (P − 1)/2, α = P − 2j, and β odd with 1 ≤ β ≤ P − 2. Let

    𝒩⁻_{(α,β)} = Σ w·(−1)^{ν+n′}·Q^{(pY² − PX² + Pα² − pβ²)/(8pP)},   X = 2pn′ + α, Y = 2Pν + β, (ν, n′) ∈ ℤ², |X| ≤ |Y|,

with w = 1 for |X| < |Y| and w = ½ for |X| = |Y| (the negative cone sum of §0.2 for p′ = P). Then

    2·Q^{j/2}·𝒩⁻_{(α,β)} = Σ_{a,b≥0} Q^{ab+n/2}·(b_β(n + j) − b_β(n − j − 2)).

*Proof.* The summand depends on a, b through ab and a + b, so the sum is Σ_{a≥b≥0} with the weight 2 for a > b and 1 for a = b. For a ≥ b ≥ 0 put

| term | m | X | \|Y\| |
| --- | --- | --- | --- |
| b_β(n + j) | n + j | −(2pb + p + 2j + 2) | 2a + 2(P + 1)b + p + 2j + 2 |
| −b_β(n − j − 2) | n − j − 2 | 2pb + α | 2a + 2(P + 1)b + α |

and Y = ±|Y| with the sign for which Y ≡ β mod 2P (see below).

*Exponents.* For both rows 8pP·(ab + (n − j)/2 + m(m + 2)/(2P) + ((P − 2)² − β²)/(8P)) = pY² − PX² + Pα² − pβ². Indeed 8pP·ab + 4p·n² = 4pa² + 4pb² + 8p(P + 1)ab + 8p(a + b) + 4p, and p·(2a + 2(P + 1)b)² − P·(2pb)² has the same quadratic part, since 4p(P + 1)² − 4p²P = 4p. The linear parts are 4p(P ± (2j + 2))·n and fix the constants y₀ = x₀ = p + 2j + 2 in the first row and y₀ = x₀ = α in the second. The constant terms agree: for the second row, at a = b = 0, 4p((1 − j)P + j² − 1) + p((P − 2)² − β²) − 2α² = Pα² − pβ², and for the first row 4p((1 − j)P + (j + 1)(j + 3)) + p((P − 2)² − β²) − 2(p + 2j + 2)² = Pα² − pβ²; both are polynomial identities in P and j with p = P + 2, α = P − 2j.

*The cone.* In both rows |Y| − |X| = 2(a − b): a ≥ b is |X| ≤ |Y|, and a = b is the edge, with the weights 2 and 1.

*One to one.* In both rows X ≡ α mod 2p (−(p + 2j + 2) ≡ p − 2j − 2 = α), and |Y| = 2(m + 1) + P + 2Pb. So |Y| ≡ ±β mod 2P if and only if m + 1 ≡ ±(P − β)/2 mod P, that is, if and only if b_β(m) ≠ 0. Conversely a point (X, Y) of the cone with X > 0 is the second row with b = (X − α)/(2p), a point with X < 0 the first row with b = (−X − p − 2j − 2)/(2p) ≥ 0 (X ≤ α − 2p), and a = (|Y| − |X|)/2 + b ≥ b is an integer.

*Signs.* Write m + 1 = Pt + r with 0 < r < P, so ⌊m/P⌋ = t (also for negative m). If r = (P − β)/2 then |Y| = 2P(t + 1 + b) − β, Y = −|Y| and ν = −(t + b + 1); if r = (P + β)/2 then |Y| = 2P(t + 1 + b) + β, Y = |Y| and ν = t + b + 1. In the second row n′ = b and (−1)^{ν+n′} = (−1)^{t+1}, the sign of −b_β(m); in the first row n′ = −b − 1 and (−1)^{ν+n′} = (−1)^t, the sign of b_β(m). ∎

*Remarks.* 1. The terms with n − j − 2 < 0 are included: for negative m the definition of b_β(m) is used as it stands. 2. For P = 3 (j = 0, 1; β = 1) this is Lemma P130. 3. The quadratic form is ab + (a + b)²/(2P) = (a² + (2P + 2)ab + b²)/(2P), of discriminant 4pP.

---

## 5. The proof of Theorem 145, and what follows

**Proof of Theorem 145.** For j = 0, 1, 2 let

    Γ^{(3)}_j = (T₂·Γ_{j,0} − Q^{1/4}·T₃·Γ_{j,1})/(Q)∞²,       Γ^{(1)}_j = (Q^{1/4}·T₁·Γ_{j,1} − Q·T₄·Γ_{j,0})/(Q)∞².

By Lemma P133, Γ^{(β)}_j = Σ_n γ_n sⁿ·(b_β(n + j) − b_β(n − j − 2)) = Σ_{a,b≥0} Q^{ab+n/2}(b_β(n + j) − b_β(n − j − 2)), and by Lemma P134 with P = 5 this is 2Q^{j/2}·𝒩⁻_{(5−2j,β)}. By Theorems 111, 114, 118 and Lemma P131 (iii):

    rule(F₁(2, 1)) = z₀₀𝔲₊ − z₀₁𝔲₋ = (T₂·(Q)∞𝔲₊ − T₃·(Q)∞𝔲₋)/(Q)∞² = −½·Γ^{(3)}₀ = −𝒩⁻_{(5,3)},
    rule(F₁(2, 2)) = z₁₀𝔲₋ − Q·z₁₁𝔲₊ = −½·Γ^{(1)}₀ = −𝒩⁻_{(5,1)},
    rule(A₃(2, 1)) = z₀₁𝔴₊ − Q⁻¹z₀₀𝔴₋ = ½·Q^{−1/2}·Γ^{(3)}₁ = 𝒩⁻_{(3,3)},
    rule(A₃(2, 2)) = −z₁₀𝔴₊ + z₁₁𝔴₋ = ½·Q^{−1/2}·Γ^{(1)}₁ = 𝒩⁻_{(3,1)},
    rule(F₃(2, 1)) = −Q⁻²(z₀₀𝔳₊ − z₀₁𝔳₋) = ½·Q⁻¹·Γ^{(3)}₂ = 𝒩⁻_{(1,3)},
    rule(F₃(2, 2)) = Q⁻²(Q·z₁₁𝔳₊ − z₁₀𝔳₋) = ½·Q⁻¹·Γ^{(1)}₂ = 𝒩⁻_{(1,1)}.

(For example the third line: T₃·(−½Q^{−1/4}Γ_{1,1}) − Q⁻¹T₂·(−½Q^{1/2}Γ_{1,0}) = ½Q^{−1/2}(T₂Γ_{1,0} − Q^{1/4}T₃Γ_{1,1}).) ∎

**Corollary 26 (proved, given Theorem 145).** (a) Observation M11 of v101 holds for k = 2: rule(F₁(2, ℓ)) = T_{2,ℓ} and rule(F₃(2, ℓ)) = T^{(3)}_{2,ℓ}. (b) (★) of v104 holds, 𝔲₊ = −z₁₀𝒩⁻_{(5,3)} − z₀₁𝒩⁻_{(5,1)} and 𝔲₋ = −Q·z₁₁𝒩⁻_{(5,3)} − z₀₀𝒩⁻_{(5,1)}, and so do its analogues for 𝔴_± ((★₃) of v105) and for 𝔳_±. (c) Observation M30 (a) of v144 holds for k = 2 (given Corollary 22 of v145). (d) The relation (†) of v108 holds for all z in the upper half plane (given Corollary 10 of v112, that is, given Theorem 119 of v108, Theorem 108 (c) of v99 and Theorem 103 of v96).

*Proof.* (a) is the first and third pair of Theorem 145 with T_{2,ℓ} = −𝒩⁻_{(5,β)}, T^{(3)}_{2,ℓ} = +𝒩⁻_{(1,β)} (§0.8). (b) The three 2 × 2 matrices of Theorems 111 and 114 are invertible: their determinants are 1, −Q⁻¹ and Q⁻⁴ by Lemma P83. (c), (d) are the equivalences proved in the corollaries named. ∎

*What the proof of Theorem 145 uses.* From before v148: the collapse for k = 2 (Theorems 111, 114), Rogers' identities (Theorem 118), the determinant (Lemma P83). It does not use Observation M14 or Theorems 112, 115 to 117, 119 (the homogeneous parts and their transformation), the valence formula, or the period functions. Corollary 26 (d) turns the direction of v108 to v112 around: there (†) was the missing relation that would have given the six identities.

---

## 6. Numerics

`psi_star/v150/k2.py` (python-flint, exact; 10 seconds). Every step is checked separately.

| Part | What | Range |
| --- | --- | --- |
| 1 | Lemma P131 (i), coefficient by coefficient | j ≤ 4, \|d\| ≤ 8, below Q⁴⁰ |
| 2 | Lemma P132, from the definition of T_ε(m) | −12 ≤ m ≤ 22, below Q³² |
| 3 | T₁T₂ − Q·T₃T₄ = (Q)∞²; Lemma P133 | below Q³⁶; −12 ≤ m ≤ 22 |
| 4 | Theorem 118 as used | below Q³⁰⁰ |
| 5 | Lemma P131 (iii): the six single sums from the lattice values against the Γ_{j,ε} from the definition | below Q⁹⁰ |
| 6 | Theorem 145: the six rules, by the formulas of Theorems 111, 114 from the lattice values, against the cone sums | below Q²⁹⁶ |
| 7 | Lemma P134: points, signs and weights one by one | P = 3, 5, 7, 9, 11, all 70 components, exponents < 120: 5380 points |

Part 6 is the statement that v105 had verified (Observation M15, k = 2, to Q³⁰⁰).

---

## 7. Remarks

1. **What was missing for k ≥ 3 (interpretation; done in v151).** Lemma P134 and Theorem 144 hold for every k. By the collapse (Corollary 23 of v146) rule(F₁(k, ℓ)) = Σ_ρ C_{ℓ,ρ}𝔐_ρ, where 𝔐_ρ is a single sum over the lattice values with the finitized characters X̃_κ(1, ρ) of M(k, k+1) as weights. Since Q^{κ²/4}X̃_κ(1, ρ) is a combination of the Q^{d²/4}[κ; (κ − d)/2] (v147 §3), the argument of Lemma P131 gives (Q)∞𝔐_ρ as a double sum over a, b ≥ 0 with coefficients that are theta series in the index d. What has to be shown is the analogue of Lemma P133: for every n, the sum over ρ of the numerator of M(k+1, 2k+1) in C_{ℓ,ρ} times that theta series is (Q)∞² times b_β(n) − b_β(n − 2) with P = 2k + 1. For k = 2 this is the 2 × 2 determinant. For k ≥ 3 it is a relation between k products of two theta series. v151 tests it (it holds for k ≤ 8) and proves it for every k in another order: the finitized characters are paired with Θ alone, the sum over ρ is then the product of two theta series (Lemmas P135, P136 there), and neither the Durfee rectangle identity nor a determinant is needed.
2. **Why the earlier attempts could not see it.** v103 §2 and v105 §4 compared (Q)∞ times the rule with products f·u₀, f·u₋₁ as sums over lattices of rank 3 and found the two forms inequivalent over ℚ. Here the lattice values are not kept as u₀, u₋₁: they are replaced by the double sum of Theorem 144, the theta coefficients are multiplied with a second theta series, and the identity T₁T₂ − Q·T₃T₄ = (Q)∞² removes both. What remains has rank 2 on both sides.
3. **In one formula (proved; Lemmas P131 (ii), P133).** The proof shows more than the six identities: for every integer n the coefficient of z^{−n} in Θ(z)E(z)·U_j(z)·(T₂Ξ₀(z) − Q^{1/4}T₃Ξ₁(z))/(Q)∞² is b₃(n + j) − b₃(n − j − 2), and with Q^{1/4}T₁Ξ₁ − Q·T₄Ξ₀ it is b₁(n + j) − b₁(n − j − 2). In the notation of Lemma P123: the product of three theta functions [Σ_m (−1)^m Q^{m²−m}z^{2m}]·[Σ_l s^{l²}z^l]·(T₂Ξ₀(z) − Q^{1/4}T₃Ξ₁(z)) is (Q²; Q²)∞(Q)∞²·Σ_m b₃(m)z^{−m}.
4. **Nothing failed in this step.** The route was tried once and went through. What was checked on the way and is not needed in the proof: the rank 3 form of the triple sum (d, a, b), d²/4 + ab + (a + b + d)²/6, has the discriminant class of ⟨3, −5, 35⟩ of v103, as it must.

---

## 8. Open

1. k ≥ 3: Remark 1. Done in v151 for every k (Theorem 146, Corollary 27).
2. The series A₅(2, ℓ), B₃(2, ℓ), B₁(2, ℓ) of Observation M15, which have Laurent polynomials as corrections. (B₃, B₁: done in v152, Theorem 147, with every B_α of every k. A₅: done in v153, Theorem 148, with every A_α of every k.)
3. Observation M33 (M34 (b)): done in v154 (Theorem 149, Corollary 29).
4. Whether Theorem 145, or the double sums of Lemma P134, are in the literature. No search was made by Fable. *Partial search, 6 Dec 2026:* a literature check by Grok (relayed by Mario; not exhaustive, not verified line by line) found no source for Theorem 144 of v149, for the double sums of Lemmas P131–P133 or for the identification of the six rules with 𝒩⁻_{(α,β)}. Closest: Bringmann–Lovejoy–Rolen (arXiv:1603.01783), whose §4 asks for q-hypergeometric representations of the negative coefficients of their Maass forms and their relation to the F_j (confirmed in the arXiv text by Claude Opus); the Hecke–Rogers double sums of the fifth-order functions (bilateral, of a different shape); the signed Nahm sums of Chen–Yin (arXiv:2610.00967, read: mock-type kernel, not our Maass-type cones). Two slips in that relay: it puts the determinant z₀₀z₁₀ − Q·z₀₁z₁₁ = 1 into Theorem 144 (it is Lemma P83, used in Lemma P133), and it calls Theorem 144 a statement about the six sums (it is the lattice-value formula u_{−κ} = −½Q^{κ/2}CT[ΘEH_κL(sz)]). Not covered by that search: Y. Li, H. T. Ngo, R. C. Rhoades, *Renormalization and quantum modular forms*, Parts I, II (arXiv:1311.3043, 1311.3044; read in full by Claude Opus, 6 Dec 2026; first wrongly attributed here to Costin–Garoufalidis, corrected in place), which obtain the other half of the Fourier coefficients of a Maass form (or the shadow of a mock theta function) from a q-series holding one half. They do not contain Theorem 145 or its double sums: their examples are σ, σ\*, the series W of Q(√2) and mock theta functions of weight 3/2, none of the families of Bringmann–Lovejoy–Rolen. Their construction is the sum of tails Σ_n (H_n(1/q) − H_∞(1/q)) minus a ghost vanishing to infinite order at the roots of unity, and needs the terms at 1/q to converge; the terms of F₁, …, F₄(k, ℓ) are of size Q^{−n²} at q = 1/Q (v101 §1), so it does not apply to them as defined. The rule of v101 (sum the divergent variable first, the bilateral series is 0) is a different regularisation of the same passage; at k = 1 both reach σ\* (theirs by Ramanujan's identity, Part I (1.4); v101 by Observation M12). Status: open, with a negative partial result.

## Scripts

`psi_star/v150/k2.py` (the seven parts of §6), `run_log.txt`, `README.md`.
