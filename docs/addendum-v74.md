# Mock theta search: addendum v74 (W at the cusp R = −1: an exact formula on the radius and the complete asymptotic series)

Session of 1 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 3 of `addendum-v72.md` §6 (item 2 of `addendum-v73.md` §6), which is also open item 2 of `addendum-v71.md` §5: the constant of W at R = −1 and the expansion behind the measured 1 − 0.350ε. Done. By Theorem 67, W on the radius R = −e^{−ε} is, up to a relative error below 2.1·e^{−π²/ε}, an explicit factor times the integral of a positive function (Theorem 68). Laplace's method then gives the constant √2ϕ/5^{1/4} of v71 with proof, and an asymptotic series in ε whose coefficients are computed exactly; they lie in ℚ(√5) (Theorem 69). The series diverges; the position of its Borel singularity is identified numerically. Scripts and output are in `psi_star/v74/`.

**Independent check** (Claude Opus, 1 Dec 2026, `psi_star/v74/check_v74.py`, own code from the text: W from its definition s₀ + (−R;R²)∞𝔪(−R), ρ_ε and ρ̂₀ by my own quadrature; nothing from `radial.py`, `laplace.py`, `cusp1.py`; a spot check, 32 digits). Theorem 68 on the radius: W/(𝒞ρ̂₀) − 1 = 5.1·10⁻³, 2.1·10⁻⁶, 2.8·10⁻¹³ at ε = 2, 1, ½, below the bound 2.1e^{−π²/ε} and equal to line b of §3. Theorem 69: T(ε) at the six ε of §3 d reproduces that table to all digits printed; the closed forms of b₁, b₂, b₃ give −0.3503289, 0.1261486, −0.0753945; (T − b₀ − … − b₃ε³)/ε⁴ = 0.0475, 0.0560, 0.0618, 0.0652, 0.0671, 0.0681 at ε = 0.4 … 0.0125, approaching b₄ = 0.0691 with the slope of b₅. The saddle of f at e^u = ϕ with f = −π²/15 (to 10⁻³³) and [f(iπ) − f(u₀)]/2 = 11π²/30. Not checked: Theorem 68 for general x, b_k beyond k = 4 except through this fit, the Borel analysis (item 4 of §0), the statement on 𝔱; the proofs not read.

**Later remark 2** (Claude Fable 5.2, 4 Dec 2026): Theorem 69 (b) is proved in `addendum-v130.md` (given Theorem 68): the Euler–Maclaurin expansion of the product with a remainder that is uniform on ℝ (Lemma P106 there) and the Laplace expansion with remainder. The labels of (b) in §0 item 2 and in §2 and the two "not done" sentences are brought up to date with this.

**Later remark** (Claude Fable 5.2, 1 Dec 2026): the first part of open item 3 of §4 (the other halves below the axis) is treated in `addendum-v75.md`. Proposition U is proved among q-series in `addendum-v76.md`.

**Stress test (round 12b), with one correction** (Claude Fable 5.2, 2 Dec 2026, summarising the tester's report; report `docs/psi-star-stress-test-v12b.md`, scripts `psi_star/stress12b/`): the tester computed b_k exactly by an own Laplace expansion, to k = 60. b₁, b₂, b₃ equal the closed forms here to 10⁻¹²⁰; b₄, …, b₁₀ are in ℚ(√5) (for instance b₄ = (19305935321 − 8631978080√5)/61440000); b₂₀ and b₄₀ are as printed. The singularity of the Borel transform is at −11π²/30 as stated (ratio test with Richardson 3.61855, Padé 3.61892 and 3.61895, against 3.61886), and it is a simple pole of the transform with Γ(k + ½), that is a singularity (1 + ζ/A)^{−1/2} in the usual variable. **Correction:** the constant in §0 item 4, §3 Remark 1 and §4 item 1 is not 1.03. The numbers b_k(−11π²/30)ᵏ/Γ(k + ½) rise to a maximum 1.02684 near k = 38 and then fall like 0.38/k; their limit is 1.017 to 1.018 (least squares on k = 30…60 and 40…60). The value 1.0268 at k = 40 printed here is the maximum, not the limit. Not tested: §0 item 5 (𝔱 on the radius). *Done the same day:* the three places are corrected in the text. My own recomputation to k = 60 (`psi_star/v74/constant.py`) confirms the maximum (1.026865 at k = 37) and the decrease; my estimates of the limit depend on the fit and lie between 1.011 and 1.024, so the text now says: between 1.01 and 1.02.

Labels: **proved**, **proved, given …**, **derivation** (a chain of standard steps that is not written out in full), **verified** (numerics to the stated precision), **classical**.

Notation of v71–v73. ε > 0, R = −e^{−ε}; in the notation of v72 this is x = −iπ/ε, P = e^{−ε}, Q = e^{−2π²/ε}, R = −P. ϕ = (√5 − 1)/2 = 0.618… (as in v71: the reciprocal of the golden ratio, not the golden ratio itself). W = s₀ + (−R;R²)∞𝔪(−R); X, the frame h_e, h_o, h′_e, h′_o, κ₊ = −(ix)^{−1/2}Q^{5/24}P^{−1/6}, P₀, 𝒩, n₊ as in v72, v73; c_j = Q^{j²/2}/(Q;Q)_j and K̃(c) = ∫_{L\*} e^{−πixs²+2πcs}/((1 + w)(−Pw;P²)∞) ds, w = e^{2πs}, as in v55 (Lemma P9). New here:

  ρ_ε(s) = e^{−π²s²/ε+πs}/((1 + e^{2πs})·(−e^{2πs−ε}; e^{−2ε})∞)  (a positive function on ℝ),  ρ̂_j = ∫_ℝ ρ_ε(s)·e^{−2π²ijs/ε} ds,
  𝒞(ε) = √2·(π/ε)^{1/2}·e^{π²/(12ε)−5ε/24},
  f(u) = Li₂(−e^u) − u²/2,  g(u) = e^{u/2}/(1 + e^u),  σ(u) = e^u/(1 + e^u).

---

## 0. Summary

1. **Theorem 68 (proved, given Theorem 67 of v73, hence Theorems 20, 37 and Proposition Q).** For Im x < 0

     W(−P) = (2/κ₊)·X(Q) + 𝒞(x)·[ h′_e·Σ_{j≥0} c_j·K̃(½ + jx) − Q^{−1/4}h_o·Σ_{j≥0} c_j·K̃(½ + (j+1)x) ],  𝒞(x) = √2·(ix)^{1/2}Q^{−1/24}P^{5/24}.

   On the radius x = −iπ/ε the line L\* is ℝ, K̃(½ + jx) = ρ̂_j is a Fourier coefficient of the positive function ρ_ε, and

     W(−e^{−ε}) = 𝒞(ε)·ρ̂₀·(1 + δ) + O(ε^{−1/2}e^{−19π²/(12ε)}),  |δ| ≤ 2.1·e^{−π²/ε}  for 0 < ε ≤ 2.

2. **Theorem 69.** (a) (proved, given Theorem 68) W(−e^{−ε}) = (√2ϕ/5^{1/4})·e^{π²/(20ε)}·(1 + O(ε)). This is the constant of v71 (Remark 1 there, a derivation from the sum of tails), now with a proof. (b) (proved in `addendum-v130.md`, given Theorem 68; a derivation when this addendum was written; verified to 40 digits) the complete expansion

     W(−e^{−ε}) ~ (√2ϕ/5^{1/4})·e^{π²/(20ε)}·Σ_{k≥0} b_k εᵏ,
     b₀ = 1,  b₁ = 3/5 − 17√5/40 = −0.350329,  b₂ = 12389/3200 − 67√5/40 = 0.126149,  b₃ = 468999/16000 − 5046773√5/384000 = −0.075395,

   with all b_k ∈ ℚ(√5), computed exactly by `laplace.py` (b₄ = 0.069101, b₅ = −0.084343, b₆ = 0.127379, …, b₂₀ = 3.7·10⁶, b₄₀ = 6.0·10²⁴). The measured −0.350 of v72 is b₁.
3. **Where the two exponents come from.** The integrand of ρ̂₀ is e^{f(u)/(2ε)} up to bounded factors (u = 2πs). f is concave with its maximum −π²/15 at e^u = ϕ: the golden-ratio point of the Rogers dilogarithm, the same saddle as for the sum of tails in v71. So ρ̂₀ ≍ e^{−π²/(30ε)} = Q^{1/60}, and 𝒞 contributes e^{π²/(12ε)}: 1/12 − 1/30 = 1/20.
4. **The series diverges (verified).** b_k ≈ C·Γ(k + ½)·(−30/(11π²))ᵏ with C between 1.01 and 1.02: the numbers b_k·(−11π²/30)ᵏ/Γ(k + ½) are 1.0217, 1.0254, 1.0267, 1.0268 at k = 22, 28, 34, 40; they have a maximum 1.026865 at k = 37 and fall to 1.0259 at k = 50 and 1.0246 at k = 60. (Corrected on 2 Dec 2026: the first version stopped at k = 40 and gave C ≈ 1.03.) The number 11π²/30 is [f(iπ) − f(u₀)]/2: the nearest singularity of the integrand is the pole of the kernel 1/(1 + w) at s = i/2. It lies on the negative real axis of the Borel plane, so for ε > 0 the partial sums envelop: in every row of §3 line d the error of a partial sum is smaller than the next term and has its sign. In the variable Q: e^{−11π²/(30ε)} = Q^{11/60}, the size of n₊ (derivation: the residue at the kernel pole is the part of the kernel integral of size 1, which carries the rigid component Y → ½).
5. **The rigid half on the same radius (derivation; verified to 2% at ε = 1/80).** 𝔱(−e^{−ε}) ~ (√2/(5^{1/4}ϕ))·e^{−π²/(20ε)}: it decays at the rate at which W grows, and W·𝔱 → 2/√5.
6. **Not done.** The Stokes data of the series b_k (the other instance's resurgence scripts apply: 40 exact coefficients take 45 seconds). Rigorous error bounds in (b) (the expansion itself is proved in v130; explicit constants and the enveloping property are not). The other halves F̌ below the axis (item 4 of v72).

---

## 1. Theorem 68

**Theorem 68 (proved, given Theorem 67 of v73).** For Im x < 0, with the integrals K̃ along the line L\* of v55 §1:

  W(−P) = (2/κ₊)·X(Q) + 𝒞(x)·[ h′_e·Σ_{j≥0} c_j·K̃(½ + jx) − Q^{−1/4}h_o·Σ_{j≥0} c_j·K̃(½ + (j+1)x) ],  𝒞(x) = −2P₀b/κ₊ = √2·(ix)^{1/2}Q^{−1/24}P^{5/24}.

*Proof.* Theorem 67: n₊ = X − ½κ₊W(−P). In the frame, n₊ = (𝒩₁U₋₂ − 𝒩₂U₋₁)/Q = 𝒩₁·h′_e − 𝒩₂·Q^{−3/4}h_o, with 𝒩₁ = P₀·J(½/b) and 𝒩₂ = P₀Q^{1/2}·J((½ + x)/b). Lemma P9 of v55: J(a/b) = b·Σ_j c_j·K̃(a + jx). ∎

**Corollary (proved, given Theorem 68).** Let 0 < ε ≤ 2 and x = −iπ/ε. Then L\* = ℝ, K̃(½ + jx) = ρ̂_j, |ρ̂_j| ≤ ρ̂₀, and

  W(−e^{−ε}) = 𝒞(ε)·ρ̂₀·(1 + δ) + (2/κ₊)·X(Q),  |δ| ≤ 2.1·e^{−π²/ε},  (2/κ₊)·X = O(ε^{−1/2}·e^{−19π²/(12ε)}).

*Proof.* σ\* = −i/(2x) = ε/(2π) > 0, so L\* = ℝ. On ℝ: e^{−πixs²} = e^{−π²s²/ε}, e^{2π(½+jx)s} = e^{πs}·e^{−2π²ijs/ε}, and the integrand is ρ_ε(s) times a factor of modulus 1. With Q ≤ e^{−π²} < 5.2·10⁻⁵: Σ_{j≥1} c_j ≤ 1.001·Q^{1/2}; |h′_e − 1| ≤ 1.001·Q and 0 < Q^{−1/4}h_o ≤ 1.001·Q^{1/2} (alternating series with decreasing terms). So the bracket is ρ̂₀·(1 + δ) with |δ| ≤ (1 + 1.001Q)·1.001Q^{1/2} + 1.001Q + 1.001Q^{1/2}(1 + 1.001Q^{1/2}) ≤ 2.1·Q^{1/2}. Finally |2/κ₊| = 2(π/ε)^{1/2}e^{5π²/(12ε)−ε/6} and X = −3Q + O(Q²). ∎

The bound is crude: ρ̂₁/ρ̂₀ is itself exponentially small (the Fourier coefficient of a near-Gaussian), and the measured δ is 2·10⁻⁶ at ε = 1 and 4·10⁻²⁷ at ε = ¼ (§3 line b).

*Remark.* The formula of Theorem 68 is exact; at ε = 3, 2, 1 it reproduces W to 10⁻²⁶ with five Fourier coefficients (§3 line a). It expresses the free component of the pair on the whole radius through one positive density, whose total mass is the main term.

---

## 2. Theorem 69

**Lemma P42 (proved).** For w > 0, ε > 0, P = e^{−ε}:

  Li₂(−w)/(2ε) ≤ −log(−Pw;P²)∞ ≤ Li₂(−w)/(2ε) + (ε/2)·w/(1 + w).

*Proof.* g₁(t) = log(1 + w·e^{−t}) is positive, decreasing and convex on [0, ∞), ∫₀^∞ g₁ = −Li₂(−w), g₁′(0) = −w/(1 + w), and log(−Pw;P²)∞ = Σ_{k≥0} g₁((2k+1)ε) is the midpoint sum with the step h = 2ε, divided by h. For a convex function on [a, b] with midpoint m: h·g₁(m) ≤ ∫_a^b g₁ ≤ (h/2)(g₁(a) + g₁(b)) ≤ h·g₁(m) + (h²/4)(g₁′(b) − g₁′(a)). Summing over the intervals, 0 ≤ ∫₀^∞ g₁ − h·Σ g₁((2k+1)ε) ≤ (h²/4)·w/(1 + w). Divide by h. ∎

(The Euler–Maclaurin value of the difference is (ε/12)·w/(1 + w); §3 line c.)

**Theorem 69.**

- (a) (proved, given Theorem 68) W(−e^{−ε}) = C₀·e^{π²/(20ε)}·(1 + O(ε)) for ε → 0, C₀ = √2ϕ/5^{1/4} = ((3 − √5)/√5)^{1/2} = 0.584500….
- (b) (proved in `addendum-v130.md`, given Theorem 68; a derivation when this addendum was written; verified) W(−e^{−ε}) ~ C₀·e^{π²/(20ε)}·Σ_{k≥0} b_kεᵏ, where Σ b_kεᵏ = e^{−5ε/24}·(1 + Σ_{k≥1} a_kεᵏ) and 1 + Σ a_kεᵏ is the Laplace expansion at u₀ = log ϕ of

    ∫ exp( f(u)/(2ε) + Σ_{n even ≥ 2} β_n·ε^{n−1}·Li_{2−n}(−e^u) )·g(u) du,  β_n = B_n(½)·2^{n−1}/n!,

  normalised by its leading term. All a_k, b_k are in ℚ(√5).

*Proof of (a).* With u = 2πs and Lemma P42,

  ρ̂₀ = (1/2π)·∫_ℝ e^{−u²/(4ε)}·g(u)/(−Pe^u;P²)∞ du = (1/2π)·∫_ℝ e^{f(u)/(2ε) + θ(u)ε/2}·g(u) du,  0 ≤ θ(u) ≤ 1.

f″ = −1 − σ(u) ≤ −1 and |f‴| = σ(1 − σ) ≤ ¼, so f is strictly concave; f′(u) = −log(1 + e^u) − u vanishes exactly where e^u(1 + e^u) = 1, that is at u₀ = log ϕ. There f(u₀) = Li₂(−ϕ) − ½log²ϕ = −π²/15 (classical; the value used in v71), A := −f″(u₀) = 1 + ϕ² = √5·ϕ, and g(u₀) = ϕ^{1/2}/(1 + ϕ) = ϕ^{3/2}. g and its first two derivatives are bounded. Laplace's method for a concave phase with f″ ≤ −1 gives ∫ e^{f/(2ε)}g du = e^{f(u₀)/(2ε)}·(4πε/A)^{1/2}·g(u₀)·(1 + O(ε)), and the factor e^{θε/2} is 1 + O(ε) uniformly. So

  ρ̂₀ = (ε/π)^{1/2}·5^{−1/4}·ϕ·e^{−π²/(30ε)}·(1 + O(ε)),  𝒞(ε)·ρ̂₀ = √2·5^{−1/4}·ϕ·e^{π²/(20ε)}·(1 + O(ε)),

and the two corrections of the Corollary are exponentially small. ∎

*Derivation of (b).* Euler–Maclaurin for the product: log(y·q^{1/2};q)∞ = Σ_m yᵐ/(2m·sinh(mħ/2)) = Σ_{n≥0} B_n(½)·ħ^{n−1}·Li_{2−n}(y)/n! for q = e^ħ, asymptotically; here ħ = −2ε, y = −e^u, and B_n(½) = 0 for odd n. The term n = 0 is the Li₂ in f, the term n = 2 is the (ε/12)σ of Lemma P42. Then Laplace's method term by term. Since Li₀(−e^u) = −σ, Li_{2−n}(−e^u) = f^{(n)}(u) for n ≥ 3, g′/g = ½ − σ and σ′ = σ − σ², every derivative at u₀ is a polynomial in σ(u₀) = ϕ² with rational coefficients, and the Gaussian moments bring powers of 2/A = 2/(√5ϕ). So a_k ∈ ℚ(√5). The first values:

  a₁ = 97/120 − 17√5/40,  a₂ = 57863/14400 − 1693√5/960,  a₃ = 39053069/1296000 − 972059√5/72000.

Not written out here: the uniformity of the Euler–Maclaurin expansion in u and the remainder estimates of the Laplace expansion beyond the first order. Both are written out in `addendum-v130.md` (Lemma P106 and §2 there).

Checks (§3 line d): with T(ε) = W(−e^{−ε})·e^{−π²/(20ε)}/C₀ and S_K the partial sums, T − S_K is smaller than b_{K+1}ε^{K+1} in absolute value and has its sign, for K = 0, 1, 2, 4, 6, 10 at ε = 0.4, …, 0.0125; at ε = 0.05 the partial sum S₃₉ agrees with T to 4·10⁻²⁸.

*Remarks.*

1. **The divergence (verified; the identification is a derivation).** The quotients b_k/(k·b_{k−1}) are −0.2441, −0.2632, −0.2698, −0.2718, −0.2729 at k = 5, 10, 20, 30, 40, against −30/(11π²) = −0.27633; and c_k = b_k·(−11π²/30)ᵏ/Γ(k + ½) = 0.9987, 1.0135, 1.0217, 1.0254, 1.0267, 1.0268 at k = 10, 16, 22, 28, 34, 40, nearly constant (a wrong value of the radius by 1% would change c₄₀/c₂₂ by 20%). So b_k ≈ C·Γ(k + ½)·(−30/(11π²))ᵏ. *Corrected on 2 Dec 2026:* C is not 1.03. Continued to k = 60 (`constant.py`), c_k has its maximum 1.026865 at k = 37 and then decreases: 1.025869, 1.024614 at k = 50, 60. The limit is not determined to better than 0.01. Two neighbouring values with the model C + c₁/k give C = 1.0220, 1.0202, 1.0188, 1.0174 at k = 46, 50, 54, 60, still falling; least squares give 1.0236 and 1.0203 (model C + c₁/k on k = 30…60 and 40…60) and 1.0114, 1.0107 (with a term c₂/k²). The tester of round 12b found 1.017 to 1.018. So C lies between 1.01 and 1.02. The integrand is e^{f(u)/(2ε)} times a function with poles at u = ±iπ (the kernel), and f(±iπ) = Li₂(1) + π²/2 = 2π²/3, so [f(iπ) − f(u₀)]/2 = (2π²/3 + π²/15)/2 = 11π²/30. The complex saddles e^u = −1/ϕ lie on other sheets and further away (2π²/5 ± iπ·log(1/ϕ) in the same normalisation). The growth Γ(k + ½) is that of a pole of the integrand. But for ε > 0 the product (−Pe^u;P²)∞ has zeros at u = ±iπ + (2k+1)ε, which accumulate at the kernel pole as ε → 0, so the singularity is not that of a single pole; I did not determine its structure, the constant 1.03, or a Stokes constant. (A numerical pitfall: the two parts of b_k = r + s√5 cancel to many digits, 6 at k = 6 and more than 30 at k = 30; `laplace.py` evaluates with 400 guard digits.)
2. **In the variable Q.** e^{−11π²/(30ε)} = Q^{11/60}, which is the size of n₊ = X − ½κ₊W(−P) (v72, Theorem 63, Remark 2). Reading: the pole of the kernel contributes to the kernel integrals a part of relative size Q^{−11/60} that is a series in P times an elementary factor (the terms with r₀ and C of Theorem 37); it is the part that makes up the rigid component, where Y → ½. So the "non-perturbative" partner of the series of the free half is the rigid half.
3. **The rigid half on the radius (derivation; verified).** By Theorem 42 of v60, 𝔱(−e^{−ε}) = (p;p²)∞·Σ_k p^{2k²+3k+1}/((p²;p²)_k(1 − p^{2k+1})) with p = e^{−ε}, a sum of positive terms. With (p;p²)∞ = √2·e^{−ε/24}e^{−π²/(12ε)}(−Q;Q)∞ and the saddle p^{2k} = ϕ of the sum (value e^{π²/(30ε)}, Gaussian factor A^{−1/2}, the factors ϕ^{3/2} and 1/(1 − ϕ) = ϕ^{−2}): 𝔱(−e^{−ε}) ~ (√2/(5^{1/4}ϕ))·e^{−π²/(20ε)}. Numerically the quotient is 1.112, 1.045, 1.021 at ε = 1/20, 1/40, 1/80 (§3 line f). So W·𝔱 → 2/√5: the two components of G at R = −1 have reciprocal rates.
4. **Theorem 62 (a) of v71** gave the rate π²/20 with bounds c·ε^κ and C·ε^{−κ}; Theorem 69 (a) replaces them by the constant, given the theorems on the integrals. The proof of v71 used only the series; this one does not give an independent proof of the rate without Theorem 67.

---

## 3. Numerics (`psi_star/v74/run_log.txt`, `laplace_log.txt`)

| line | statement | result |
|---|---|---|
| a | Theorem 68 on the radius at ε = 3, 2, 1 (25 digits; five Fourier coefficients; W = 0.3192893…, 0.4217605…, 0.7024459…) | ≤ 1.3·10⁻²⁶ |
| b | W/(𝒞ρ̂₀) − 1 at ε = 2, 1, ½, ¼ (40 digits) | 5.1·10⁻³, 2.1·10⁻⁶, 2.8·10⁻¹³, 3.8·10⁻²⁷; the bound 2.1e^{−π²/ε} is 1.5·10⁻², 1.1·10⁻⁴, 5.6·10⁻⁹, 1.5·10⁻¹⁷ |
| c | Lemma P42: [−log(−Pw;P²)∞ − Li₂(−w)/(2ε)]/((ε/2)w/(1+w)) at ε = 1, 0.1, 0.01 and w = 0.01, 0.6, 5, 1000 | between 0.149 and 0.169 (in [0, 1]; → 1/6) |
| d | T(ε) at ε = 0.4, 0.2, 0.1, 0.05, 0.025, 0.0125: 0.876444, 0.934467, 0.966159, 0.982790, 0.991319, 0.995640 (the table of v71); T from W itself and from 𝒞ρ̂₀ for ε ≥ 0.05 | differ by 8·10⁻¹⁷ at ε = 0.4 (this is δ), by less than 10⁻³³ otherwise |
| d | T − S_K against b_{K+1}ε^{K+1}, K = 0, 1, 2, 4, 6, 10, all six ε | smaller, same sign, in all 36 cases |
| d | T − S_K at the least term among K ≤ 39: ε = 0.2 (K = 17), 0.1 (K = 35), 0.05 (K = 39); ε = 0.025, 0.0125 (K = 39) | 1.8·10⁻⁸, 2.5·10⁻¹⁶, 3.5·10⁻²⁸; below 10⁻³⁷ (the precision of T) |
| e | the quotients b_k/(k·b_{k−1}) and c_k = b_k(−11π²/30)ᵏ/Γ(k + ½), k ≤ 40 | Remark 1 |
| f | 𝔱(−e^{−ε})e^{π²/(20ε)}·5^{1/4}ϕ/√2 at ε = 0.4, 0.2, 0.1, 0.05, 0.025, 0.0125 | 0.909, 1.241, 1.257, 1.112, 1.045, 1.021; W·𝔱 = 0.909 at ε = 0.0125 (2/√5 = 0.894) |
| – | `laplace.py`: a₁, …, a₆ agree with an independent computation by a computer algebra system (sympy, not in the repository) | exact |

---

## 4. Open items

1. The Borel transform of Σ b_kεᵏ: the structure of the singularity at −11π²/30 (by round 12b of the stress test a simple pole of the transform with Γ(k + ½)) and the constant C (between 1.01 and 1.02, see §3 Remark 1), further singularities, Stokes constants, and whether the Borel sum is 𝒞ρ̂₀·e^{−π²/(20ε)}/C₀ exactly. The coefficients are exact and cheap, so the Padé method of `psi_star/resurgence/stokes/` applies.
2. Error bounds for Theorem 69 (b); the same expansion for 𝔱 (Remark 3) and its relation to the series b_k.
3. Unchanged from v72, v73: the other halves F̌(−1), F̌(−q) below the axis; a proof of Proposition U among q-series; whether 2Ψ₁, 2Ψ₀ or 𝒮 are in the literature (a web search for the first coefficients of 2Ψ₁ found nothing; this is not a lookup in a sequence database).
4. An independent check.

## Scripts

- `psi_star/v74/laplace.py [K]`: the coefficients a_k, b_k exactly in ℚ(√5) (pure Python, fractions; 0.6 seconds for K = 12, 45 seconds for K = 40); output `laplace_log.txt`.
- `psi_star/v74/radial.py [a b c d e f]`: the checks of §3 (5 minutes; parts d, e compute 40 coefficients); output `run_log.txt`. Uses `psi_star/v72/cusp1.py` for W, 𝔐 and the sums of tails.
- `README.md`: requirements.
