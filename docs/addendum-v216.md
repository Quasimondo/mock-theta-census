# Mock theta search: addendum v216 (the odd-even partitions at the roots of unity of the orders 3 and 6: the product in a base ξQ for every root of unity ξ; the expansions of 𝒪(e^{2πi/3}·e^{−τ}) and 𝒪(e^{πi/3}·e^{−τ}) to every order in sectors, with error bounds; at the order 6 the leading constant of one exponential vanishes; the bounds e^{π²/(180t)} and e^{Cl₂/(36t)} near these roots)

Session of 11 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v215.md`. Task: the same as v215 at the roots of the orders 3 and 6, where the majorant of v189 is too weak for a bound of 𝒪 on the circle below e^{Cl₂/(16t)} (v215 §7, item 2).

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v216/check_v216.py`, own code: the recipe (R_{N′}) implemented from §4 in ball arithmetic (python-flint acb_poly, with X = √τ·x), mpmath for the functions; nothing from `orders36.py`; 108 seconds). The proofs of **Lemmas P260 to P264**, **Theorems 228, 229** and **Corollaries 78 to 80** were read; no gap. Tested: **Lemma P261** (a), (b) for m < 300, the two decompositions and the conjugations at three τ (relative 10⁻⁴⁰), (c) the integral at two (ξ, c, τ); **Lemma P260** (a) at the orders 3 and 5, (b), (c): the remainder after K − 1 Bernoulli terms is the term K times 1 + r, |r| ≤ 0.35|τ| (K ≤ 3, ξ = ω, ω², a point on and one inside the circle), (d) the shift term; **Lemma P262** (a), (b), (c) on grids (the largest (Re − s·Im)/(1 + s²) for 1 ≤ |s| ≤ λ, |u| ≤ 2π/3 is 0.05075 against 0.483/9 = 0.0537); **the recipe (R_{N′})**: for N′ = 1 it gives my recipe (R) of v190 (j ≤ 4), E = π²/20, iV/2 and the constants; for N′ = 2, ξ = −1 the constants 𝔠_± and b^±_1, b^±_2 of v215; the saddle equation (the term X/τ vanishes) in every case; **Corollary 78**: d₀², d₁/d₀, d₂/d₀ equal the closed forms to 10⁻⁸⁰; **Corollary 79**: d⁺₀ = 0 (|d⁺₀| = 9·10⁻⁹¹), d⁺₁ = e^{iπ/4}3^{1/12}, d⁻₀ = e^{iπ/4}3^{−1/12}, and the identities abc = 1, ab = b − 1 of the proof; **Lemma P264** (a): the quotient is 1 + r, |r| ≤ 8.4|τ| (three c, |σ| ≤ 1, t = 0.02, 0.01, J ≤ 4), (b): t·log|G| ≤ 0.0388 for 1 ≤ |σ| ≤ λ; **Theorem 228** on the radius at t = 0.01: quotients 0.980, 0.952, 0.936, 0.916; **Lemma P263** (a): |r| ≤ 54|τ|, (b): t·log|G| ≤ −0.004 at σ < 0; **Theorem 229** (c) at t = 0.01: 0.99, 0.86, 0.95, 0.87 times the next terms; **Corollary 80**: the constants. My slip: the constants φ, L, ω were first computed at 50 digits and used at 120, so the comparisons at 10⁻⁸⁰ failed at 10⁻⁵¹.

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified**.

Notation. 𝒪(q) = Σ_{m≥0} q^{m(m+1)/2}/(q²; q²)_m. Q = e^{−2τ}, τ = t(1 + iσ), t > 0; 𝒮 = {τ: |σ| ≤ λ}, λ = √15; V = Cl₂(π/3); φ = (1 + √5)/2, L = log φ; ω = e^{2πi/3}. For a root of unity ξ and |c| = 1

    G^ξ_c(τ) = Σ_{m≥0} c^m·e^{−τm(m+1)/2}/(ξQ; ξQ)_m

(ξ = 1: g_c of v189; ξ = −1: G_c of v215). Φ₁(u) = −u²/2 + Li₂(e^{iu})/2 and Φ_i(u) = −u²/2 + Li₂(i·e^{iu})/2 are the potentials of v189. R(z, τ), R_K(z, τ) are the remainders of Lemma P185 (b) of v189 and Lemma P191 of v190. C denotes constants that may change from line to line.

---

## 0. Summary

1. **Lemma P260 (the product in the base ξQ; proved, given Lemma P185 of v189 and Lemma P191 of v190; §1).** For ξ of the order N′: (w; ξQ)_∞ = Π_{r<N′} (wξ^rQ^r; Q^{N′})_∞, so log(1/(w; ξQ)_∞) = Σ_r [Li₂(z_r)/(2N′τ) − ½log(1 − z_r) + …] with z_r = wξ^rQ^r, with the earlier bounds; the main term is Li₂(w^{N′})/(2N′²τ), and the shifts Q^r give the factor Π_r (1 − wξ^r)^{r/N′}.
2. **Lemma P261 (the characters; proved; §2).** ω^{m(m+1)/2} and (e^{iπ/3})^{m(m+1)/2} as sums of three, resp. six, characters c^m; at the order 3 all have c³ = 1, at the order 6 all have c³ = ±i. So 𝒪(ω·e^{−τ}) is a combination of three functions G^{ω²}_c, and 𝒪(e^{iπ/3}·e^{−τ}) of six functions G^{ω}_c, each an exact integral.
3. **The exponents (Lemma P262; §3)** are (1/9)·Φ₁(3u) and (1/9)·Φ_i(3u): saddle values π²/180 and iV/18.
4. **Theorem 228 (the order 3; proved; §5, with Lemma P264).** For |σ| ≤ 1: 𝒪(ω·e^{−τ}) = e^{π²/(180τ)}·(Σ_{j<J} d_jτ^j + O(|τ|^J)) for every J; for 1 ≤ |σ| ≤ λ: |𝒪(ω·e^{−τ})| ≤ C·t^{−C}·e^{0.0537/t}. The coefficients agree with the closed forms of v48: d₀² = 3/2 − √5/10 + i(√3/2 + √15/10), d₁/d₀ = −11√5/40 − i√3/20, d₂/d₀ = 4089/3200 + 17i√15/160 (verified to 10⁻⁴⁰).
5. **Theorem 229 (the order 6; proved; §6, with Lemma P263).** For 0 ≤ σ ≤ λ: 𝒪(e^{iπ/3}·e^{−τ}) = e^{iV/(18τ)}·(Σ_{j<J} d⁺_jτ^j + O(|τ|^J)) + O(t^{−C}e^{V/(72t)}), and for −λ ≤ σ ≤ 0 the same with e^{−iV/(18τ)} and d⁻_j. **d⁺₀ = 0 (proved):** the three constants cancel, by 1 + 4·sin 10°·sin 50° = 2·sin 50°. So this exponential starts with τ·d⁺₁. Verified: d⁺₁ = e^{iπ/4}·3^{1/12}, d⁻₀ = e^{iπ/4}·3^{−1/12}, the closed forms of v48 §4.
6. **Corollary 80 (the bounds near these roots; proved).** In the sector |σ| ≤ λ: |𝒪(ζ·e^{−τ})| ≤ C·t^{−C}·e^{π²/(180t)} for ζ of the order 3 (0.0548/t) and ≤ C·t^{−C}·e^{V/(36t)} for ζ of the order 6 (0.0282/t). Both are below V/(16t) = 0.0634/t, the size of the terms at q = ±i.
7. **One recipe for all (verified).** The coefficients come from a recipe (R_{N′}) that is the recipe (R) of v190 for N′ = 1 and gives the coefficients of v215 for N′ = 2 (checked: α₁, α₂, β₁ and the b^±₁, b^±₂ of v215).
8. **Checks (`psi_star/v216/orders36.py`, 28 seconds, 16 checks).**
9. **What is not done.** The circle outside the sectors (the majorant of v189 with its case k = 1 extended to k = 2, 3, and a wider sector at q = ±1: §8; done in v217); nothing about OE(n).

---

## 1. The product in the base ξQ

**Lemma P260 (proved, given Lemma P185 of v189 and Lemma P191 of v190).** Let ξ be a primitive N′-th root of unity, τ ∈ 𝒮, Q = e^{−2τ}, and z_r = w·ξ^r·Q^r for 0 ≤ r < N′.

(a) (w; ξQ)_∞ = Π_{r=0}^{N′−1} (z_r; Q^{N′})_∞.

(b) For |w| ≤ 1 with z_r ≠ 1 for all r: log(1/(w; ξQ)_∞) = Σ_r [Li₂(z_r)/(2N′τ) − ½·log(1 − z_r) + R(z_r, N′τ)], and |R(z_r, N′τ)| ≤ C for |w| ≤ e^{−t/2}.

(c) Let K ≥ 1, 0 < δ₀ ≤ 1, |τ| ≤ 1/(4KN′), |w| ≤ 1 and |1 − z_r| ≥ δ₀ for all r. Then R(z_r, N′τ) = Σ_{k=1}^{K−1} B_{2k}·(2N′τ)^{2k−1}·Li_{2−2k}(z_r)/(2k)! + R_K(z_r, N′τ) with |R_K(z_r, N′τ)| ≤ C·|τ|^{2K−1}/δ₀^{2K−1}.

(d) Let |w| ≤ 1, |1 − wξ^r| ≥ 2δ₀ for all r, and |τ| ≤ δ₀/(8N′). Then |1 − z_r| ≥ δ₀, and for every n ≤ 2 and J ≥ 0: Li_n(z_r) = Σ_{j<J} Li_{n−j}(wξ^r)·(−2rτ)^j/j! + O(|τ|^J), with a constant that depends on n, J, δ₀, N′ only. In particular

    Σ_r Li₂(z_r)/(2N′τ) = Li₂(w^{N′})/(2N′²τ) + Σ_r (r/N′)·log(1 − wξ^r) + O(|τ|).

*Proof.* (a) For n = N′j + r: (ξQ)^n = ξ^rQ^r·(Q^{N′})^j. (b) N′τ ∈ 𝒮, |z_r| ≤ 1, and Q^{N′} = e^{−2N′τ}: Lemma P185 (b) of v189 for each pair (z_r, N′τ). The bound: its proof uses |r(y)| ≤ C·min(|y|, 1) and |z| ≤ e^{−t/2} only, as in Lemma P257 (b) of v215. (c) Lemma P191 of v190 for (z_r, N′τ). (d) Let x = wξ^r, |x| ≤ 1, |1 − x| ≥ 2δ₀, and f(ε) = Li_n(x·e^{−ε}). For |ε| ≤ δ₀/2: |x·e^{−ε} − x| ≤ 0.83·δ₀, and the distance of x from the cut [1, ∞) of Li_n is |1 − x| (as Re x ≤ 1); so f is analytic in |ε| ≤ δ₀/2 and bounded there by a constant depending on n and δ₀, and |1 − x·e^{−ε}| ≥ δ₀. Its Taylor series is Σ_j Li_{n−j}(x)(−ε)^j/j!, and Cauchy's bound gives the remainder for |ε| = |2rτ| ≤ δ₀/4. For n = 2: Li₁(x) = −log(1 − x), and Σ_r Li₂(wξ^r) = Li₂(w^{N′})/N′ (**classical**). ∎

For N′ = 2 this is another form of Lemma P257 of v215 (there the product with the shift was removed by an identity; here it is expanded).

*Check* (script, part B). For ξ = ω, ω², with the exact z_r: the remainder after K − 1 Bernoulli terms divided by the K-th term is 1 + r, |r| ≤ 5.3·|τ|, for K = 1, 2, 3 at a point of the unit circle (σ = 0, 1, −2) and a point inside (also σ = 3.8), t = 0.002, 0.001. On the unit circle at σ = 3.8 these t are not small enough for the base Q³ (a term beyond all orders, as in v190 and v215), and that case is left out.

---

## 2. The characters, and the integrals

**Lemma P261 (proved).** (a) *Order 3.* ω^{m(m+1)/2} = Σ_{k=0}^{2} a_k·ω^{km} with a₀ = a₁ = (2 + ω)/3, a₂ = (1 + 2ω²)/3. Hence 𝒪(ω·e^{−τ}) = Σ_k a_k·G^{ω²}_{ω^k}(τ).

(b) *Order 6.* Let ζ = e^{iπ/3} = −ω². Then ζ^{m(m+1)/2} = Σ_{s=±i} ½(1 + s)·Σ_{k=0}^{2} a′_k·(s·ω^k)^m with a′₀ = a′₂ = (2 + ω²)/3, a′₁ = (1 + 2ω)/3. Hence 𝒪(ζ·e^{−τ}) = ½(1 − i)·Σ_k a′_k·G^{ω}_{−iω^k}(τ) + ½(1 + i)·Σ_k a′_k·G^{ω}_{iω^k}(τ).

(c) For Re τ > 0, a root of unity ξ and |c| = 1: G^ξ_c(τ) = (2πτ)^{−1/2}·∫_ℝ e^{−u²/(2τ)}/(c·e^{−τ/2+iu}; ξQ)_∞ du = (2πτ)^{−1/2}·e^{τ/8}·∫_{ℝ+iτ/2} e^{iũ/2}·e^{−ũ²/(2τ)}/(c·e^{iũ}; ξQ)_∞ dũ.

(d) G^{ξ̄}_{c̄}(τ̄) = conj G^ξ_c(τ), and 𝒪(ζ̄·e^{−τ}) = conj 𝒪(ζ·e^{−τ̄}).

*Proof.* (a) m(m + 1)/2 ≡ 0, 1, 0 modulo 3 for m ≡ 0, 1, 2, so the sequence is (1, ω, 1) with the period 3, and a_k = (1 + ω·ω^{−k} + ω^{−2k})/3. With q = ω·e^{−τ}: q² = ω²Q. (b) ζ^{m(m+1)/2} = (−1)^{m(m+1)/2}·ω^{m(m+1)}. The first factor is (1, −1, −1, 1) with the period 4, which is ½(1 + i)·i^m + ½(1 − i)·(−i)^m; the second is (1, ω², 1) with the period 3, and a′_k = (1 + ω²·ω^{−k} + ω^{−2k})/3. With q = ζ·e^{−τ}: q² = ωQ. (c) The proof of Lemma P184 of v189 with the base ξQ (as in Lemma P256 (c) of v215). (d) The coefficients are conjugated. ∎

At the order 3 every character has c³ = 1; at the order 6, c³ = (±i)³ = ∓i. At the order 6 the characters with c³ = ±1 are absent, as were c = ±1 at the order 4.

---

## 3. The exponents

For κ ∈ {1, i} put Φ⁽³⁾_κ(u) = −u²/2 + Li₂(κ·e^{3iu})/18 = (1/9)·Φ_κ(3u).

**Lemma P262 (proved, given Lemma P187 of v189).** (a) For real u: Re Φ⁽³⁾_i(u) ≤ −(3/8)(u + π/18)², with equality for −π/6 ≤ u ≤ π/2; Im Φ⁽³⁾_i(u) = Cl₂(3u + π/2)/18 ≤ V/18; Φ⁽³⁾_i(−π/18) = iV/18, (Φ⁽³⁾_i)′(−π/18) = 0, (Φ⁽³⁾_i)″(−π/18) = −(√3/2)e^{iπ/6}. For 0 ≤ s ≤ λ: Re Φ⁽³⁾_i(u) − s·Im Φ⁽³⁾_i(u) ≤ (1 + s²)·V/72.

(b) For real v and |s| ≤ 1, with F = Re Φ⁽³⁾₁(v + iL/3) − s·Im Φ⁽³⁾₁(v + iL/3): F ≤ π²/180 − 0.14v² for |v| ≤ 1/3, F ≤ π²/180 − 0.026 for 1/3 ≤ |v| ≤ 1, F ≤ π²/180 − v²/4 for |v| ≥ 1. Φ⁽³⁾₁(iL/3) = π²/180, (Φ⁽³⁾₁)′(iL/3) = 0, (Φ⁽³⁾₁)″(iL/3) = −(1 + φ/2).

(c) For real u and 1 ≤ |s| ≤ λ: Re Φ⁽³⁾₁(u) − s·Im Φ⁽³⁾₁(u) ≤ 0.483·(1 + s²)/9; for |u| ≥ 2π/3 and |s| ≤ λ the left side is at most −u²/4.

*Proof.* Lemma P187 (a), (b), (c), (d) of v189 at the argument 3u, resp. 3v, divided by 9; the second derivative of (1/9)Φ(3u) is Φ″(3u). ∎

---

## 4. The recipe

**The recipe (R_{N′}).** Let ξ be a primitive N′-th root of unity, and let w₀, ũ₀ satisfy i·ũ₀ = (1/(2N′))·Σ_r log(1 − w₀ξ^r) (the saddle equation; w₀ξ^r ∉ [1, ∞)). Put z_r = w₀·ξ^r·e^{X−2rτ} and expand, by Li_n(x·e^Y) = Σ_m Li_{n−m}(x)·Y^m/m!, the series

    𝒯(X, τ) = τ/8 + X/2 + X²/(2τ) + i·ũ₀·X/τ + Σ_{r=0}^{N′−1} [Li₂(z_r)/(2N′τ) + ½·Li₁(z_r) + Σ_{k≥1} B_{2k}·(2N′τ)^{2k−1}·Li_{2−2k}(z_r)/(2k)!].

Its terms X⁰τ^{−1} and X⁰τ⁰ are constants; the term with X/τ vanishes by the saddle equation; the term with X²/τ is −Φ″X²/(2τ) with Φ″ = −1 − (1/(2N′))·Σ_r Li₀(w₀ξ^r). Let S be the sum of all other terms (each of a positive weight, X of the weight ½ and τ of the weight 1), and c^{(N′)}_j the coefficient of τ^j in ⟨e^{S}⟩ with ⟨X^{2m}⟩ = (2m − 1)!!·(τ/Φ″)^m, ⟨X^{2m+1}⟩ = 0. Put

    E = −ũ₀²/2 + Li₂(w₀^{N′})/(2N′²),        𝔠 = (−Φ″)^{−1/2}·e^{iũ₀/2}·Π_{r=0}^{N′−1} (1 − w₀ξ^r)^{r/N′−1/2}

(principal powers of the factors). For N′ = 1 this is the recipe (R) of v190 with its constant.

*Check* (script, part C). N′ = 1 at w₀ = 1/φ and e^{iπ/3}: E = π²/20 and iV/2, 𝔠 = (2/√5)^{1/2} and (2/√3)^{1/2}, c₁ = −√5/40 = α₁, c₂ = 0.0215625 = α₂, and c₁ = −17√3·i/216 = β₁, to 10⁻⁴⁰. N′ = 2, ξ = −1, w₀ = ±e^{iπ/6}, ũ₀ = −π/12: E = iV/8, 𝔠 = 𝔠_± and c₁, c₂ = b^±₁, b^±₂ of v215 (to the 13 digits printed there).

---

## 5. The order 3

**Lemma P264 (proved, given Lemmas P260, P261, P262 and Lemma P190 of v190).** Let ξ ∈ {ω, ω²} and c³ = 1; let w₀ = c·φ^{−1/3}, ũ₀ = iL/3, and E = π²/180, 𝔠 = 𝔠(ξ, c), b_j = c⁽³⁾_j(ξ, c) the numbers of the recipe (R₃). For every J ≥ 1 there are t₀, C such that for 0 < t ≤ t₀:

(a) for |σ| ≤ 1: G^ξ_c(τ) = e^{π²/(180τ)}·𝔠·(Σ_{j<J} b_jτ^j + ε), |ε| ≤ C|τ|^J;

(b) for 1 ≤ |σ| ≤ λ: |G^ξ_c(τ)| ≤ C·t^{−C}·e^{0.0537/t}.

*Proof.* It is the proof of Lemma P189 (c), (d) of v189 and Lemma P192 (b) of v190.

*A general bound.* In the first integral of Lemma P261 (c) put ζ₀ = c·e^{−τ/2+iu} = e^{−t/2}·c·e^{iu′}, u′ = u − tσ/2, and z_r = ζ₀ξ^rQ^r. By Lemma P260 (b) the integrand is exp((−u²/2 + Σ_r Li₂(z_r)/(2N′))/τ)·Π_r (1 − z_r)^{−1/2}·e^{ΣR}, with |1 − z_r|^{−1/2} ≤ 2t^{−1/2} and |e^{ΣR}| ≤ C. The points z_r and c·e^{iu′}ξ^r differ by a factor e^{−t/2−2rt} in the modulus and by the angle 2rtσ, so |Li₂(z_r) − Li₂(c·e^{iu′}ξ^r)| ≤ C·t(1 + log(1/t)) (the coefficients 1/k² and |1 − e^{−kx}| ≤ min(k|x|, 2)). With Σ_r Li₂(c·e^{iu′}ξ^r) = Li₂(c^{N′}e^{iN′u′})/N′ and the terms of −u²/2 as in v189:

    |G^ξ_c(τ)| ≤ C·t^{−C}·∫_ℝ exp(Re(Φ⁽ᴺ′⁾_κ(u′)/τ) + λ|u′|) du′,        κ = c^{N′},    Φ⁽ᴺ′⁾_κ(u) = −u²/2 + Li₂(κe^{iN′u})/(2N′²).        (★_{N′})

(b) From (★₃) with κ = 1 and Lemma P262 (c), s = −σ: the exponent is at most 0.483/(9t) for |u′| ≤ 2π/3 and at most −u′²/(64t) beyond; 0.483/9 < 0.0537.

(a) In the second form of Lemma P261 (c), with w = c·e^{iũ}, move the line to ℝ + iL/3: for t/2 ≤ Im ũ ≤ L/3 one has |w| ≤ e^{−t/2} < 1, the integrand is analytic and tends to 0 at both ends uniformly. On the new line |w| = φ^{−1/3}, so |1 − wξ^r| ≥ 1 − φ^{−1/3} > 0.14 for all r. By Lemma P260 (b), (c), (d) with δ₀ = 0.07 the integrand is A(ũ, τ)·e^{Φ⁽³⁾₁(ũ)/τ} with

    A(ũ, τ) = e^{τ/8}·e^{iũ/2}·exp(Σ_r [(Li₂(z_r) − Li₂(wξ^r))/(6τ) − ½·log(1 − z_r) + R(z_r, 3τ)]),

bounded on the line and with A = Σ_{k<J} 𝔞_k(ũ)τ^k + O(|τ|^J) uniformly, the 𝔞_k analytic near ũ₀. By Lemma P262 (b) with s = −σ, |σ| ≤ 1: Re((Φ⁽³⁾₁(v + iL/3) − π²/180)/τ) ≤ −0.14v²/(2t) for |v| ≤ 1/3, ≤ −0.013/t for 1/3 ≤ |v| ≤ 1, ≤ −v²/(8t) beyond. Lemma P190 of v190 on |v| ≤ 0.05 (Φ⁽³⁾₁(iL/3 + v) is analytic for |v| < L/3), with β = 1 + φ/2 and κ = 0.07, gives ∫ = e^{π²/(180τ)}·(2πτ/β)^{1/2}·(Σ_{j<J} c̃_jτ^j + O(|τ|^J)); the rest of the line is smaller by e^{−c/t}.

*The constant and the recipe.* With ũ = ũ₀ + v, X = iv: w = w₀e^X, z_r = w₀ξ^r·e^{X−2rτ}, and −ũ²/(2τ) = −ũ₀²/(2τ) + iũ₀X/τ + X²/(2τ). So log(A·e^{Φ⁽³⁾₁/τ}) is, as a formal series, 𝒯(X, τ) + iũ₀/2 − ũ₀²/(2τ), with the terms of Lemma P260 (c) and the expansions of Lemma P260 (d) (the Taylor series of Li_n(x·e^Y)). Its constant terms are E/τ and log of e^{iũ₀/2}·Π_r (1 − w₀ξ^r)^{r/N′−1/2}, the term X²/(2τ)·(−Φ″) gives the Gaussian with β = −Φ″, and the rest is S. So c̃_j/c̃₀ = c⁽³⁾_j and (2πτ)^{−1/2}(2πτ/β)^{1/2}·c̃₀ = 𝔠. ∎

Let d_j = Σ_{k=0}^{2} a_k·𝔠(ω², ω^k)·c⁽³⁾_j(ω², ω^k).

**Theorem 228 (the order 3; proved, given Lemmas P261 and P264).** For every J ≥ 1 there are t₀, C such that for 0 < t ≤ t₀:

(a) for |σ| ≤ 1: 𝒪(ω·e^{−τ}) = e^{π²/(180τ)}·(Σ_{j<J} d_j·τ^j + ε), |ε| ≤ C|τ|^J;

(b) for 1 ≤ |σ| ≤ λ: |𝒪(ω·e^{−τ})| ≤ C·t^{−C}·e^{0.0537/t};

(c) 𝒪(ω²·e^{−τ}) = conj 𝒪(ω·e^{−τ̄}).

*Proof.* Lemma P261 (a), (d) and Lemma P264 for ξ = ω². ∎

**Corollary 78 (the constants at the order 3; verified).** d₀² = 3/2 − √5/10 + i·(√3/2 + √15/10), d₁/d₀ = −11√5/40 − i√3/20, d₂/d₀ = 4089/3200 + 17i√15/160: the closed forms that v48 §3 found for the formal expansion by PSLQ; here to 10⁻⁴⁰ from the recipe. d₀ = 1.2379918 + 0.5061922i.

*Check* (script, part E). Lemma P264 (a): the quotient (G·e^{−π²/(180τ)}/𝔠 − Σ_{j<J} b_jτ^j)/(b_Jτ^J) is 1 + r with |r| ≤ 8.4·|τ| for J ≤ 4, all six (ξ, c), σ = 0, ±0.5, ±1, t = 0.02, 0.01. (b): the largest t·log|G| at |σ| = 1, 1.5, 2, 3, 3.8 is 0.0388 (bound 0.0537 plus logarithmic terms). Theorem 228 on the radius: (𝒪(ω·e^{−t})·e^{−π²/(180t)} − Σ_{j<J} d_jt^j)/(d_Jt^J) = 0.980, 0.952, 0.936, 0.916 for J = 1, …, 4 at t = 0.01.

---

## 6. The order 6

**Lemma P263 (proved, given Lemmas P260, P261, P262 and Lemma P190 of v190).** Let ξ ∈ {ω, ω²} and c³ = i (c = −i·ω^k); let ũ₀ = −π/18, w₀ = c·e^{−iπ/18}, and E = iV/18, 𝔠 = 𝔠(ξ, c), b_j = c⁽³⁾_j(ξ, c) the numbers of the recipe (R₃). For every J ≥ 1 there are t₀, C such that for 0 < t ≤ t₀:

(a) for 0 ≤ σ ≤ λ: G^ξ_c(τ) = e^{iV/(18τ)}·𝔠·(Σ_{j<J} b_jτ^j + ε), |ε| ≤ C|τ|^J;

(b) for −λ ≤ σ ≤ 0: |G^ξ_c(τ)| ≤ C·t^{−C}·e^{V/(72t)}.

*Proof.* The proof of Lemma P259 of v215 with these replacements. (b) From (★₃) with κ = i and Lemma P262 (a) (for |u′| ≥ 8: −(3/8)(u′ + π/18)² + λV/18 ≤ −u′²/8). (a) The second form of Lemma P261 (c); the part of ℝ + iτ/2 over |Re ũ − ũ₀| ≤ δ = 0.15 is replaced by two vertical segments and the real interval I. There w³ has the argument 3·Re ũ + π/2 ∈ [π/3 − 0.45, π/3 + 0.45], so the argument of every wξ^r is at least 0.199 away from 0 modulo 2π and |1 − wξ^r| ≥ sin(0.199) > 0.19; Lemma P260 (b), (c), (d) with δ₀ = 0.09 gives the expansion of the amplitude A (the same expression as in the proof of Lemma P264). On I, for σ ≥ 0, by Lemma P262 (a): Re((Φ⁽³⁾_i(v) − iV/18)/τ) ≤ −(3/8)(v − ũ₀)²/(16t), and Lemma P190 applies with β = (√3/2)e^{iπ/6}, κ = 3/128. The segments and the rest of the line as in v215. The constant and the recipe as in the proof of Lemma P264. ∎

Let, with the a′_k of Lemma P261 (b),

    d⁺_j = ½(1 − i)·Σ_k a′_k·𝔠(ω, −iω^k)·c⁽³⁾_j(ω, −iω^k),        d⁻_j = ½(1 + i)·Σ_k a′_k·conj(𝔠(ω², −iω^{−k})·c⁽³⁾_j(ω², −iω^{−k})).

**Theorem 229 (the order 6; proved, given Lemmas P261 and P263).** Let ζ = e^{iπ/3}. For every J ≥ 1 there are t₀, C such that for 0 < t ≤ t₀:

(a) for 0 ≤ σ ≤ λ: 𝒪(ζ·e^{−τ}) = e^{iV/(18τ)}·(Σ_{j<J} d⁺_j·τ^j + ε) + 𝔈, |ε| ≤ C|τ|^J, |𝔈| ≤ C·t^{−C}·e^{V/(72t)} (v217, Lemma P266: e^{0.035/(9t)});

(b) for −λ ≤ σ ≤ 0: 𝒪(ζ·e^{−τ}) = e^{−iV/(18τ)}·(Σ_{j<J} d⁻_j·τ^j + ε) + 𝔈, with the same bounds;

(c) on the radius: 𝒪(ζ·e^{−t}) = e^{iV/(18t)}·Σ_{j<J} d⁺_jt^j + e^{−iV/(18t)}·Σ_{j<J} d⁻_jt^j + O(t^J);

(d) 𝒪(ζ̄·e^{−τ}) = conj 𝒪(ζ·e^{−τ̄}).

*Proof.* By Lemma P261 (b), (d): G^{ω}_{iω^k}(τ) = conj G^{ω²}_{−iω^{−k}}(τ̄). (a) Lemma P263 (a) for the functions G^{ω}_{−iω^k}(τ), and Lemma P263 (b) for G^{ω²}_{−iω^{−k}} at τ̄. (b) The other way round. (c) σ = 0 is in the range of (a) of the lemma for both. (d) Lemma P261 (d). ∎

**Corollary 79 (the vanishing constant; proved).** d⁺₀ = 0. So for 0 ≤ σ ≤ λ: 𝒪(ζ·e^{−τ}) = τ·e^{iV/(18τ)}·(d⁺₁ + O(|τ|)) + O(t^{−C}e^{V/(72t)}).

*Proof.* Write w_j = e^{−5πi/9}·ω^j (j modulo 3): w_0 = e^{−5πi/9}, w_1 = e^{iπ/9}, w_2 = e^{7πi/9}. The saddle point of the recipe for c = −iω^k is c·e^{−iπ/18} = w_k, and w_k·ω^r = w_{k+r}. So the product Π_r (1 − w_kω^r)^{−1/2} is the same number for the three k, and so are Φ″ and e^{iũ₀/2}; the three constants 𝔠(ω, −iω^k) differ by the factors T_k = u_{k+1}·u_{k+2}² only, u_j = (1 − w_j)^{1/3} (indices modulo 3). With a = 2 sin(π/18), b = 2 sin(5π/18), c = 2 sin(7π/18): 1 − w₀ = b·e^{2πi/9}, 1 − w₁ = a·e^{−4πi/9}, 1 − w₂ = c·e^{−iπ/9}, hence

    T₀ = a^{1/3}c^{2/3}·e^{−2πi/9},        T₁ = c^{1/3}b^{2/3}·e^{iπ/9},        T₂ = b^{1/3}a^{2/3}·e^{−2πi/9}.

a′₀ = a′₂ = (2 + ω²)/3 = e^{−iπ/6}/√3 and a′₁ = (1 + 2ω)/3 = i/√3, so √3·Σ_k a′_kT_k = e^{−7πi/18}·(a^{1/3}c^{2/3} + b^{1/3}a^{2/3}) + e^{11πi/18}·c^{1/3}b^{2/3} = e^{−7πi/18}·(a^{1/3}c^{2/3} + a^{2/3}b^{1/3} − b^{2/3}c^{1/3}). Now abc = 8·sin 10°·sin 50°·sin 70° = 1. Multiplying the bracket by a^{1/3}b^{2/3} and using c = 1/(ab): 1 + ab − b. And ab = 4·sin 10°·sin 50° = 2(cos 40° − cos 60°) = 2 sin 50° − 1 = b − 1. ∎

**The other constants (verified to 10⁻⁴⁰).** d⁺₁ = e^{iπ/4}·3^{1/12} = 0.7748990·(1 + i) and d⁻₀ = e^{iπ/4}·3^{−1/12} = 0.6452454·(1 + i), the values of v48 §4 (there c₁⁺ and c₀⁻).

*Check* (script, part D). Lemma P263 (a): the quotient is 1 + r, |r| ≤ 55·|τ|, for J ≤ 4, six (ξ, c), σ = 0, 0.5, 1, 2, 3.8, t = 0.02, 0.01; (b): the largest t·log|G| at σ = −0.3, −1, −2, −3.8 is −0.002 (bound V/72 = 0.014). Theorem 229 (c): |𝒪(ζ·e^{−t}) − (the two sums with J terms)| is 0.99, 0.86, 0.95, 0.87 times (|d⁺_J| + |d⁻_J|)·t^J for J = 1, …, 4 at t = 0.01.

---

## 7. The bounds near these roots

**Corollary 80 (proved, given Theorems 228 and 229).** There are t₀, C such that for 0 < t ≤ t₀ and |σ| ≤ λ:

    |𝒪(ζ·e^{−τ})| ≤ C·t^{−C}·e^{π²/(180t)}  for ζ = ω, ω²;        |𝒪(ζ·e^{−τ})| ≤ C·t^{−C}·e^{V/(36t)}  for ζ = e^{±iπ/3}.

*Proof.* Order 3: |e^{π²/(180τ)}| ≤ e^{π²/(180t)}, and 0.0537 < π²/180 = 0.0548. Order 6: |e^{±iV/(18τ)}| = exp(±σV/(18t(1 + σ²))) ≤ e^{V/(36t)}, and V/72 < V/36. ∎

For comparison: V/16 = 0.0634 (the terms at q = ±i, v215), π²/180 = 0.0548, V/36 = 0.0282; the majorant of v189 gives π²/108 = 0.0914 at these roots.

---

## 8. Numerics, remarks, open items

| quantity | value | where |
|---|---|---|
| the two decompositions, three τ | relative 2·10⁻⁴⁷ | part A |
| Lemma P260, K ≤ 3 | deviation ≤ 5.3·\|τ\| | part B |
| (R₁) and (R₂) against v190 and v215 | 10⁻⁴⁰, resp. 13 digits | part C |
| order 6: d⁺₀, d⁺₁, d⁻₀ | 0 (10⁻⁵¹), 0.774899011218882·(1 + i), 0.645245371023925·(1 + i) | part D |
| order 6: d⁻₁ | 0.0776109559695881·(1 − i) | part D |
| order 3: d₀, d₀² | 1.23799183847266 + 0.506192245964817i, 1.27639320225002 + 1.25332373840518i | part E |
| largest t·log\|G\| in (b): order 6, order 3 | −0.0023 (bound 0.0141), 0.0388 (bound 0.0537) | parts D, E |

1. **What is proved now on the circle.** Expansions with bounds in the sectors |σ| ≤ √15 at q = ±1 (v189, v190), ±i (v215), and at the roots of the orders 3 and 6 (here). In these sectors, away from ±1, the largest exponent is V/16 at ±i.

2. **What is still needed for a bound of 𝒪 on the rest of the circle below e^{V/(16t)}** (not done here; done in v217: Lemma P265 for (i), Lemma P267 for (ii), Theorem 230). (i) Outside the sectors the majorant S(t, β) of Lemma P186 of v189: its case (b) (the decay π²/(6|2t − iβ₀|) away from the root) is written there for k = 1 only; it is needed for k = 2 and 3, where it gives π²/(48t·(1 + σ²)^{1/2}) and π²/(108t·(1 + σ²)^{1/2}) at the distance σt from the root: below V/(16t) for σ > 3.1, resp. σ > 1.04, so the sectors with λ = √15 suffice there. (ii) At q = ±1 the same majorant is π²/(12t·(1 + σ²)^{1/2}), below V/(16t) only for σ > 12.9: the lemmas of v189 at q = ±1 are needed in a sector with a larger λ (their proofs use λ = √15 in a few constants). (iii) For k ≥ 4 the majorant at the root is at most π²/(192t) = 0.0514/t, which is enough.

3. **Other orders.** Lemma P260 and the recipe hold for every N′. The decomposition into characters and the exponent inequalities were done here case by case.

4. **What needed care.**

| what | test and outcome | what it means |
|---|---|---|
| the product check on the unit circle at σ = 3.8 with the base Q³ | deviation 2.6·10⁴·\|τ\| at t = 0.002 | a term beyond all orders, larger than for the bases Q, Q²; inside the disc the check passes; the lemma is not affected |
| the three constants at the order 6 | the powers (1 − w₀ξ^r)^{r/3−1/2} are principal powers of the factors, not of the product | with the product of principal powers the sum vanishes exactly |
| the bounds (b) | computed values are far below them (order 6: exponentially small) | not sharp, as in v215 |

5. **For the second instance.** Lemma P260 (d) and the general bound (★_{N′}); the two tables of characters; the proof of d⁺₀ = 0 (the arguments of 1 − w_j); that the script's `recipe` is the recipe (R_{N′}).

---

## Scripts

`psi_star/v216/orders36.py` with `run_log.txt` (16 checks, 28 seconds; mpmath); `psi_star/v216/README.md`.
