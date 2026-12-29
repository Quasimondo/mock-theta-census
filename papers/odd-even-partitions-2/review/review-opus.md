# Proofreading of "The number of odd-even partitions, II: the two series cut at √n/2 terms, and the fourth roots of unity" (Claude Opus 5.5)

29 Dec 2026, main.tex at `a6153f9a` (1120 lines, 17 sections). I read every proof line by line. I recomputed the constants and the inequalities, and I tested the statements numerically with my own throwaway code (not committed). None of that code imports the paper's programs or `oe_recipe.py`. I also checked the Lean declarations named in Section 17 against `lean/lean-status.json`.

## Verdict

**I found no mathematical error.** Every proof goes through as written. The certified steps are consistent with my own spot checks of the same functions. I found one factual inconsistency in the front matter, item 1 below, and a few small points.

## What I checked

### Sections 3 to 9 (q = 1)

- **Lemma 3.1:**
  - The partial fractions, the Laplace form of τ/(m²τ² + π²n²) and the exchange of sums all hold.
  - (c): Σ(πn)^{−2k−2} = (−1)^k 2^{2k+1}B_{2k+2}/(2k+2)!. The Borel coefficient B_{2k}2^{2k−1}Li_{2−2k}/(2k)!·s^{2k−2}/(2k−2)! agrees.
- **Lemma 3.2:**
  - The simplex bound holds, and Σ_k x^k/(k!(k−1)!) ≤ c·I₀(2√(c|s|)) ≤ c·e^{2√(c|s|)}.
  - The bound in (b) is exp(c/ϰ).
- **Lemma 4.1:**
  - ∂ Im Φ/∂y = Re Φ′ = −x + ½arg(1 − z) ≤ −x.
  - y(x) ≤ Cl₂(x)/(2x) ≤ (π − x)log 2/(2x).
  - k(y) = 0 ⟺ e^{−y} = 1/φ.
  - Φ_c′ = |Φ′|²/Re Φ′.
  - Φ(π) = −13π²/24, and A₀ + 13π²/24 = 71π²/120.
  - (e):
    - y₃ < 0.04228.
    - h(2.8) = 0.39211/12.3865 = 0.03166.
    - The monotonicity argument holds, and so does the −x²/4 bound for x ≥ 4Λ + 4.
  - (f) holds.
- **Proposition 5.1:**
  - The deformation onto Γ holds.
  - Γ₀ via s = ±√(2r) combines into ∫e^{−r/τ}r^{−1/2}ã.
  - The tail r + s > γ, via 2√(cs) ≤ tsϰ + c/(tϰ) and e^{γtϰ} ≤ e, gives Ct·e^{−γϰ}.
  - On Γ_R, the bound is e^{0.032/t}.
- **Lemma 6.1 (universal):**
  - Φ^{(k)} = −i^{k−2}p_{k−2}(y)/2, and i^{k−2}x^k = −X^k.
  - c_k = p_k/(β(k+2)!).
  - S = iβ^{−1/2}s = X + ⋯.
  - y = y*e^X/(1 − y*(e^X − 1)).
  - A/A* = e^{X/2}(1 − y*(e^X − 1))^{−1/2}, from A′/A = (i/2)(1 + y).
  - u′ = β^{−1/2}dX/dS.
  - (6.1), with 2^mΓ(m + ½) = √π(2m − 1)!!.
  - T_j = Σ(2m − 1)!!(−β)^{−m}g_{i,2m}.
  - The independence of the setting is right: odd powers drop out of ã and ẽ.
- **Corollary 6.2:** y(1/φ) = φ.
- **Lemma 7.2 (the sum side):**
  - Ψ, Ψ′, Ψ″ are right. The zero is μ* = 2 log φ.
  - Ψ(μ*) = π²/10 = 2A₀, by Li₂(φ^{−2}) = π²/15 − log²φ.
  - D = ½ + 1/φ.
  - The bound on the terms (−log(Q;Q)_m ≤ h^{−1}∫ψ).
  - f(m) vanishes at negative integers, so the cutoff argument holds.
  - The modular transformation of (Q;Q)_∞.
  - The amplitude 𝒢.
  - The integration by parts for k ≠ 0.
  - (vi): d^mΨ/dT^m = −Li_{2−m}. The expansion of (1 − x)^{−1/2} gives the ¼ + y/2 term. The constant is (2/√5)^{1/2}.
  - a_j = 2^j s_j(1/φ).
- **Lemma 7.3 (duality):**
  - p_n∘ι = (−1)^{n+1}p_n for n ≥ 1, and p₀∘ι = −1 − p₀.
  - All six sign checks of S°(−T, −h; ι(y)) = S°(T, h; y) hold, including −h/24 − hy/12.
  - D → −D.
- **Proposition 7.1 and Corollary 7.4:** the two factors e^{−τ/8} give e^{−τ/4}.
- **Section 8:**
  - The inversion formulas for Li₂ and log(1 − z) on 𝕊 hold. Φ^σ = Φ + πû − π²/2.
  - z = −φ and y = −1/φ at û^σ.
  - Φ^σ(û^σ) = −π²/20, by Li₂(−1/φ) = −π²/15 + ½log²φ.
  - f̃′(û^σ) = 0, and f̃″ = 1 − 1/(2φ).
  - The bound |f̃′| ≤ 7.2:
    - |û − π| ≤ 4.0302;
    - min[(1 − w)² + 4sin²(0.3458)w] = 0.4068;
    - |log| < 2.264;
    - so |f̃′| ≤ 4.031 + 3.148.
  - The perimeter of G̃ is 20.6, which fits 103 004 points at spacing 2·10⁻⁴.
  - Rouché in (b) holds.
  - (c): π·0.6916 = 2.1727 > 1.95.
- **Theorem 8.2:**
  - The comparison of coefficients holds, and Γ(i + ½) ≤ 2Γ(j + ½).
  - 1/(1 − γ₀/ρ₁) = 1.339.
  - (b) holds.
- **Lemma 9.1:**
  - (a): the concavity bound gives the factor 10. Terms outside fall in the range of 𝔐_J. The count gives 2J.
  - (b): Σ_{m≥M}x^m/m! ≤ x^Me^x/M!, and i!ρ^{−i}8^{−m}/m! ≤ ρ^{−J}J!(ρ/8)^m/m!.
- **Proposition 9.2:** checked.
- **Numerical tests:**
  - a₁ … a₄ and b₁ … b₄ (yesterday, and again below).
  - I rebuilt the recipe of [I, (7.1)] in my own code, with numerical series in ε and τ eliminated by homogeneity. It gives a₁ = −√5/40 and b₁ = −17√3/216·i.

### Sections 10 to 13 (q = −1)

- **Lemma 10.1 (wider sector):** the replacement of 16 by 1 + Λ² holds.
- **Lemma 10.2:**
  - j = 0:
    - Re Φ_i = −3y²/8 − 3πy/4 − π²/24.
    - The maximiser satisfies 2sin(y°/2) = e^{−3π/(2s)}, and the bound is (π/6)s·e^{−3π/(2s)}.
    - The AM-GM step: 0.24994 > ℓ(6.3) = 0.2478.
    - The four intervals: ℓ at the right ends is 0.2793, 0.3188, 0.3591 and 0.3825; r at the left ends is 0.2913, 0.3220, 0.3795 and 0.4732.
  - j = 1:
    - Cl₂(y) ≤ (π − y)log 2 by concavity.
    - (β) gives −π²/6 + (2/3)(s log 2/2 − π/2)₊², which is 0.7489 at s = 10.
    - The roots of (α) are 5.117 and 9.382.
  - j ∉ {0, 1}: Re Φ_i < −20.15, and the discriminant is negative.
- **Corollary 10.3:** checked.
- **Lemma 11.1:**
  - Re û ∈ [0.1508, 2.1208].
  - 0.0914 ≤ |1 − e^{iû}| ≤ 3.62.
  - The imaginary part of the logarithm lies in (−π, 1.07).
  - |log| ≤ 3.953 and |f′| ≤ 3.8.
  - 40 700 points at spacing 2·10⁻⁴.
  - π·0.1508 > 0.4.
  - 𝔟_i(0)Γ(½)(2π)^{−1/2} = (2/√3)^{1/2}.
- **Lemma 11.2:**
  - κ₀ = (3/8)δ² = 0.2·cos(0.66737) = 0.15709.
  - δ = 0.64723 < x⁺ − x₀ = 0.6966.
  - (c): both cases of the quotient cos(2α − ω)/cos ω hold. 2α⁻ < π/2, and α⁺ < α⁻.
  - (d) holds.
- **Proposition 11.3:**
  - |η₂| ≤ 8e^{−s₁ϰ}, using 1 − e^{−t/2} ≥ t/3 and tϰ ≥ 1/16.
  - E° = E_i on [0, s₁].
  - The model 𝔪 is analytic on a neighbourhood of G̅_i, and the Cauchy deformation inside the rectangle holds.
  - The arcs and vertical pieces give e^{−κ₀ϰ}, and the part r + s > γ₁ lies in s ≤ s₁.
- **Corollary 11.5:** (1 − γ₁/R)^{−1} = 2.081.
- **Lemma 12.1:**
  - (a): the poles are s_{n,k} = πn(û − 2πk), with residue −iπn of y. The sector orientation gives +π²n·Σ z̃_k^n, and Σ_n z̃^n/n = −log(1 − z̃).
  - (b): 𝒦 = {k ≤ 0} for û ∈ D_ω with Im û > 0. D_ω is convex.
  - (c): the lower bound for |1 − e^{iζ}| holds, and so does the bound for 𝔅_ω.
- **Lemma 13.1:** I recomputed it with my own mpmath code.
  - (a): |f(x_♭)| = 0.375198. |f(p)| = 0.37500000000, arg 60.000000000°. arg p̂ = 8.913°, and Re p̂ − π/3 = 0.893.
  - max γ = 0.33304.
  - (d1)–(d5): the smallest differences LHS − γ are 0.01707, 0.04182, 0.03362, 0.38806 and 0.19876. These are the paper's values.
  - (b): on Γ_R for r ≤ 14, |f| ≥ 0.375 and arg f ∈ [60.0°, 66.4°].
  - (c): on a 0.01-grid of Z (11 716 points) and 3 800 values of ω, no point has f(u) ∈ Y⁽¹⁾. The crude margin is ≥ 0.0525, against the paper's 0.0502.
  - The Lipschitz allowances hold: 6·0.004/√2 = 0.0170, and |dγ/dω| ≈ 4.03 ≤ 4.3 at arctan 8.
- **Lemma 13.2:**
  - (i): tan arg f = (4/3)(V − Cl₂)/δ². The integral formula holds. Cl₂(0.1507) > 0.4359, so the tangent stays below 0.973.
  - (ii) holds.
  - (iii): Re(e^{−iπ/3}f″) = ½ + a(1 − a/2)/(2(1 − a + a²)) ≥ ½.
  - (iv): 0.6527·cos(31.9°) = 0.554, and 6.58·cos 82.9° = 0.81.
- **Proposition 13.3:**
  - Step 1: Λ_R leaves at 15°, and (iii) separates.
  - Step 3: the far parts hold.
  - Step 4: |z̃₀| holds, and so do (d4) and (d5).
  - Step 5: ℓ ≥ 0.15·sin 1.8° = 0.0047 when f(u) ∈ Y. In the case arg w < ω, the conformal side argument is right: the segment leaves in direction ω + 90°, the curve direction is in (0°, 90°), the preimage is the lower half-plane, and u₋ takes no real values to the right of x₀.
  - Step 6: the tail via 2√(cr′) ≤ r′ + c.
- **Corollary 13.4:** 7.55 ≤ 7.6, and 0.02^{−1/2} = 7.07.

### Sections 14 to 16

- **Lemma 14.1:** checked.
- **Lemma 14.2:**
  - (a): the character decomposition. I checked it numerically to 10⁻³⁰ at τ = 0.05 + 0.03i, with my own series for G^ξ_c.
  - (b): the three pairs, and Li₂(w) + Li₂(−w) = ½Li₂(w²).
  - (c):
    - Φ^{(2)}_i = ¼Φ_i(2u), with saddle −π/12, value iV/8 and second derivative −β.
    - 0.035/4.
    - |1 ± w| ≥ 0.273 on I.
    - 𝔠_± = (2/√3)^{1/2}e^{−iπ/8}(1 − w_±)^{−1/2}, from π/12 + π/24.
- **Theorem 14.3:**
  - 𝔠₊ = (2/√3)^{1/2}(2s)^{−1/2}e^{iπ/12} and 𝔠₋ = ⋯(2s)^{1/2}e^{−iπ/6}.
  - d⁺₀ is purely imaginary with |d⁺₀|⁴ = (2 − √3)/3.
  - d⁻₀ = 3^{−1/4}(2 − √3)^{−1/4}, by c + √3s = √2.
  - Numerically, |𝒪(ie^{−t}) − d⁺₀e^{iV/(8t)} − d⁻₀e^{−iV/(8t)}|/t stays between 0.22 and 0.81 for t from 0.01 to 0.0005 (150 digits). So the remainder is O(t).
- **Proposition 14.4:**
  - Order 6:
    - (−1)^{m(m+1)/2}ζ₃^{m(m+1)} = ζ₆^{m(m+1)/2}, because e^{iπm(m+1)} = 1.
    - The period-4 and period-3 decompositions hold.
    - c³ = ∓i.
    - V/36.
  - Order 3:
    - The period is 3.
    - 0.483/9 = 0.05367.
    - |w| = φ^{−1/3} = 0.8517.
    - Σ_r Li₂(wξ^r) = ⅓Li₂(w³).
    - [I, Lemma 5.1 (c)] at 3v gives A₀/9 − v²/4 for |v| ≥ 1.
  - Numerically, t·log|𝒪(ζ₃e^{−t})| is 0.0577 at t = 0.01 and 0.0563 at t = 0.005, decreasing towards π²/180 = 0.0548.
- **Lemma 15.1 and Proposition 15.2:**
  - The divisible terms give π²/(6k²|y|).
  - The k = 1, 2, 3 and k ≥ 4 cases give 30t, 8t, π²/432 and π²/192.
- **Theorem 16.1:** I recomputed every exponent of the proof with my own code.
  - The rest: 0.11826.
  - q = 1:
    - (1): 0.11278.
    - (2): 0.0954; the factor 2.231; b ≤ 0.2376; the j = J exponent has maximum 0.08595 at σ = 0 (convex in 1 + σ²).
    - (3): the arcs decrease; 0.0751; n − J/r₁ ≥ 0.02361/t².
  - q = −1:
    - (1): 0.09843.
    - (2): 0.12589.
    - (3): the γ-term has maximum 0.124348, at σ ≈ 7.87 where the max(0, …) switches off; the factor 1.1253 ≥ 1.12; b ≤ 0.97014; the j = J exponent has maximum 0.122074 at σ = 8.
    - (4): maximum 0.10300 (the paper's "≤ 0.10308" is true); the j = J exponent is negative.
    - (5): the lower ray (j!²/n^j ≤ Cj(j²/(e²Rn))^j, with 1/(4e²R) = 0.0879); the upper arc, with derivative (V/130 − V/2)/t; the upper ray, with 0.0629/t and n − J/r₂ ≥ 0.04782/t².
  - q = i:
    - (1+σ)²/(1+σ²) = 2 − (1−σ)²/(1+σ²), so the ε term is t^{5/2}.
    - V/16 + V/(8λ) = 0.096191.
  - Final: 0.12589 < V/8 = 0.12687, which is 0.49985 < 0.50372 in √n.
- **Corollary 16.3:**
  - (a): 2√(±iVn/8) = (1 ± i)w, and K₄ = 0.33672.
  - (b): the bracket for n mod 4 holds. a₊² + a₋² = √2, and V^{1/4}/√(2π) = 0.40042.
  - (c): the termwise bound for I_ν holds, and 2A₀ − ½log(ρ₁/A₀) = 0.29991.
- **Table 1:** I recomputed all eight rows independently: the exact OE(n), my own a_j and b_j to J = 20 from the recipe of [I], and F₄. All 24 entries agree. The only difference is in the last digit (−0.44181 against −0.44182 at n = 1601).

### Section 17

- All 29 Lean declarations named there exist with status "proved". Each is attached to the addendum result that the concordance names.
- The scope of `N77.n77_ag1_T243` is the statement of Theorem 16.1.
- **ZIP:** main.tex, the five programs and the four logs are byte-identical to the repository's.

## To fix

1. **"Three lemmas are computer-assisted"** (abstract) and **"Three lemmas are proved with the help of a computer"** (introduction, "Computer-assisted steps"). The list that follows names four lemmas: 8.1 (a), 11.1 (a), 11.2 (b) and 13.1. All four carry the heading "computer-assisted". Either write "Four lemmas", or count the two lemmas at q = −1 as one step and say so.

## Minor

2. **Introduction, "How the proof goes":** "the circle method on |q| = e^{−t} with t = √V/(4√n), as in [I]". The radius is not that of [I]: there t_n = √V/(2√n), chosen for the saddle at q = −1. Here t is half of it, so that nt = V/(16t) fits the saddles at ±i. Suggest "as in [I], but with t = √V/(4√n), half the value there", or drop "as in [I]".
3. **Remark 12.2:** "The poles of 1/(z;Q)_∞ in 𝕊 are the points û = −2ijτ, j ≥ 0". For j = 0 the point is û = 0, which is not in 𝕊. It should be j ≥ 1, with 2jtσ < 2π.
4. **Theorem 14.3, "In particular":** in (a) and (b) the other oscillating term is put into 𝔈, whose bound C·t^{−C}e^{0.00875/t} grows as t → 0. The formula on the radius needs both brackets expanded at σ = 0, which is what "At σ = 0 both hold" in the proof means. One more clause would make it explicit, for example: "at σ = 0 Lemma 14.2 (c) applies to both brackets, and the two terms appear with the error O(t)".
5. **Proof of Proposition 5.1, the decay on the strip:** "Re(Φ/τ) ≤ (−(Re u)²/2 + C(1 + |Re u|))/((1 + Λ²)t)". The division by 1 + Λ² is right for the negative part only. The positive part should be divided by t. This is harmless; optional.
6. **Draft markers:** the date line "DRAFT … (complete, not proofread)". Open point (3) of the README (the Lean wording of the certificates) and S12 are for the Lean session and the research session.

## Second reading: the updated parts (29 Dec 2026, against `74960248`)

I read the diff from `effaad19` to `74960248`.

**The six items of the first reading are all done correctly:**

- "Four lemmas" (abstract, introduction).
- The radius √V/(4√n) is described as half that of [I], with the reason.
- Remark 12.2 now has j ≥ 1, with 2jtσ < 2π. These points lie in D_ω.
- Proof of Theorem 14.3: the statement on the radius is now derived from Lemma 14.2 (c) for both brackets at σ = 0.
- Proof of Proposition 5.1: the decay is now t·Re(Φ/τ) ≤ −(Re u)²/(2(1+Λ²)) + C(1+|Re u|). This is right.
- The draft note is removed.

**Lemma 9.1 (c), new: correct.**

- log Γ is convex, so the maximum is at an end.
- Γ(j + ½) ≤ C₀j^je^{−j} for all j > 0. Stirling gives it at infinity, and the left side is bounded near 0.
- At j₁ = 0.9γϰ′: (j₁/(eρϰ′))^{j₁} = exp(−j₁(1 + log(ρ/(0.9γ)))) = e^{−c_*γϰ′}, and c_* > 0.9 since ρ > γ.
- For J ≤ ρϰ′: (J/(eρϰ′))^J ≤ e^{−J}.
- "In particular" follows.
- The three places in the proof of Theorem 16.1 that now cite (c) keep their numbers: c_* = 2.23 at q = 1, and c_* ≥ 1.1253 at q = −1 for γ ≤ 0.334. (Dropping the factor J^{1/2} is fine, since C₀ is a constant.)

**Remark 3.2 and the related-work paragraphs.**

These are statements about the literature, taken from the answer to S12. I did not reread the sources; by the project's rule the local research session's readings stand. The mathematical content is consistent with the paper:

- "Gevrey order 1" holds, since |a_j| ≤ K·j!·1.95^{−j} and |b_j| ≤ K·j!·0.385^{−j}.
- Theorem 8.2 is indeed a proved bound coming from the Galois-conjugate saddle.

**Reference [Joh]: confirmed.** The README's open point (1) says this citation was written from memory. Its details are right: F. Johansson, "Arb: efficient arbitrary-precision midpoint-radius interval arithmetic", IEEE Trans. Comput. 66 (2017), no. 8, 1281–1292, DOI 10.1109/TC.2017.2690633, arXiv:1611.02831. (Checked against the HAL record of the University of Bordeaux and arXiv.)

**One wording point: "the cut is an optimal truncation".**

The introduction says: "… and the cut is an optimal truncation, in Boyd's terminology a superasymptotic approximation". The text after Lemma 9.1 says: "a cut there, or at a fixed fraction of it, is what is called an optimal truncation".

In the usual sense, optimal truncation means cutting at the smallest term (j ≈ ρϰ′ for the bounds of Lemma 9.1). The cut J = ⌊√n/2⌋ = κ_J/t is a single number of terms for every direction of τ, and it is not at that point:

- At q = 1, σ = 0, the smallest term of the bound is near j ≈ 1.95/t, and that of the actual coefficients near j ≈ 3.95/t (Remark 8.3). J = 0.126/t is about one fifteenth of the former.
- At q = −1, σ = 8, the smallest term of the bound is near j ≈ R/|τ|. J is about 2.6 R/|τ|, beyond it. The proof needs only J|τ|/(eR) ≤ 0.9701 there.

What the proof uses, and what Lemma 9.1 (c) proves, is that a cut proportional to 1/t gives exponentially small errors. That is the superasymptotic regime, not the optimal truncation itself.

Suggested wording:

- **Introduction:** "… the cut, at a number of terms proportional to 1/t, is of the kind that Boyd calls optimal truncation, though not at the smallest term itself [Boyd, Definitions 2, 3]".
- **After Lemma 9.1:** "a cut there is what is called an optimal truncation, and the result a superasymptotic approximation [Boyd]; a cut at a fixed fraction of it, as below, still gives an exponentially small error, by part (c)". (If Boyd's Definition 2, as the research session read it on p. 10, explicitly allows a cut near the smallest term up to a factor, the present text is fine. I have not seen the page.)

**ZIP and README.** The README states that `anc/` is unchanged and that the ZIP was rebuilt. I did not repeat the byte comparison for this commit.

**Verdict of the second reading:** no mathematical error in the new parts. There is one wording point (optimal truncation), and the citation [Joh] is confirmed.

## Third reading (29 Dec 2026, against `c3ac8a11`)

I read the diff from `0e031888` to `c3ac8a11`: four passages of main.tex, one new reference, the metadata and the README.

- **Introduction, "optimal truncation": now accurate.** A cut at a multiple of 1/t leaves an exponentially small error; Boyd's terms are cited for the regime; the text says the cut is not at the smallest term.
- **Related work: consistent.** Bringmann–Mahlburg is now cited directly for the partitions without sequences (a mock theta function times a modular product), with the fractions h/k, k ≤ √n, and the error O(log n). Bridges–Bringmann is cited for the exact formula. These are the research session's readings, and I did not reread the sources. The bibliographic entry, Amer. J. Math. 133 (2011), 1151–1178, matches what I know of the paper.
- **Computer-assisted steps and the formalisation paragraph.** The Lean nuance is now stated: the formal statements carry the uniqueness of the zero instead of the winding number. This is the Lean session's statement. It is consistent with how the winding number is used in Lemma 8.1 (b) and Lemma 11.1 (b).
- **Text after Lemma 9.1: one sentence is slightly off.** The sentence is "at q = −1 and σ near 8 it is even beyond ρϰ′, and there only the first entry of (c) is used, with a base J/(eρϰ′) below 1". At σ = 8 the second entry occurs too: γ(8) = 0.02, so 0.9γϰ′ = 0.0022/t < J = 0.126/t. The proof of Theorem 16.1 (3) does use it, through c_* ≥ 1.12. What is not used there is the "in particular" of (c), which needs J ≤ ρϰ′. Suggested: "… and there (c) is used directly, not its 'in particular': the first entry with the base J/(eρϰ′) ≤ 0.9701, the second with c_* ≥ 1.12." This is a minor point. The proof itself is right as written.
- **Package.** main.tex and all nine `anc/` files in `hexagon-submission.zip` are byte-identical to the repository's. The metadata says 31 pages and four computer-assisted lemmas, and the README says 20 references. These agree with main.tex.

**Verdict:** ready, apart from the one sentence after Lemma 9.1, which Fable can change or leave.
