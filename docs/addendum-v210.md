# Mock theta search: addendum v210 (the odd-even partitions: the arc integral M\*(n) at q = 1 is the Bessel series cut after about 0.516·√n terms, up to O(e^{0.994√n}); the coefficients of the series are bounded by K·j!·0.26^{−j}; the remainder of the infinite product as a Laplace integral)

Session of 11 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v209.md`. Task: the step that v189 and v190 left open in Conjecture 1 of the note on the odd-even partitions: the integral over the arc at q = 1 replaced by the series M(n).

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v210/check_v210.py`, own code (mpmath; python-flint ball arithmetic for Lemma P240); nothing from `borel.py`; the recipe for the a_j, the arc integral M\*(n) and the Bessel terms are my own code of `psi_star/v190/check_v190.py`; 4 minutes). The proofs of **Lemmas P238 to P243** (that is **Lemma P238**, **Lemma P239**, **Lemma P240**, **Lemma P241**, **Lemma P242**, **Lemma P243**), **Theorem 221** and **Corollary 73** were read; no gap. Lemma P239 (the convolution exponential) is tested through Lemma P242, whose Laplace form uses it. The points named in §8 item 1: the exchange of sums and integral in P238 (absolute convergence as stated), the argument principle for 𝗌 in P240 (b) and the Lipschitz constants, the two cases j ≶ 0.9σ₁ϰ in P243, the closed path 𝔖 + 𝔄 of Theorem 221. Tested: **Lemma P238** (a) at four (z, τ) (one with z = e^{i(1+0.3i)}, |z| = e^{−0.3}, and one with complex τ of negative imaginary part) against log 1/(z; Q)_∞ (relative 4·10⁻¹⁸; the sum over n with its tail in closed form), the bound |ρ̂| ≤ |z|/(6(1 − |z|)), and Remark 1 (ρ̂ is the Borel transform of the series of Lemma P191: exact for k ≤ 8, and from the Taylor coefficients of ρ̂ for k ≤ 3); **Lemma P240** in ball arithmetic on my own grids: min |f| = 0.2892 on the boundary of G (14 476 points, spacing 4·10⁻⁴), winding number [2.0000000 ± 3·10⁻¹²], |f′| ≤ 4.97 by the bound of the proof (sampled 2.65), f(u₀) = f′(u₀) = 0, f″(u₀) = 1 + φ/2, and |f| + π|u| ≥ 0.3290 − 0.0065 on the box near 0; **Lemma P241**: u₁ = 0.53995962 + 0.43208402i on the path of steepest descent (found by continuation of f = 𝗌²/2 from u₀, Φ real on it, u(−𝗌₁) = −ū₁, Im u in [0.43208, 0.48121]), max H = 0.24348 at u₁ on the line to Re u = 3.5, the bound 0.163 beyond, and (a), (b) for X ≥ 8 on a grid; **Lemma P242**: 𝔟(0)Γ(½)/(2π)^{1/2} = (2/√5)^{1/2}; the integral over the path Γ = Γ_L + Γ₀ + Γ_R of the proof equals g₁ (relative 6·10⁻¹⁷ at three τ) and the tails are below t^{−1/2}e^{0.2445/t}; and the formula of (b): the Laplace integral over [0, σ₁] of the Borel sum 𝔟 (from 27 coefficients a_j) equals g₁(2πτ)^{1/2}e^{−τ/8−A₀/τ} up to 0.05 to 0.08 times e^{−σ₁ϰ} at five τ; **Lemma P243**: the Borel coefficients from the a_j decay with root ratio 0.25 (so 𝔟 is analytic far beyond ρ), |a_j|ρ^j/j! ≤ 1 for j ≤ 26, and the constants of the proof (26, 1.03, 0.2435, 0.2335, 0.167, 0.2467, 0.131, all below V/4; c₁ = 0.99355; 0.5162); **Theorem 221** at n = 400, 900, 1600: |M\* − M_{J(n)}| = e^{0.14√n}, e^{0.29√n}, e^{0.34√n}; **Corollary 73 (b)** with J′ = 2 against exact OE(n) at n = 1600, 2500 (quotient to the size of the next term 0.60, 0.94). My slips: python-flint's `acb.polylog(s, z)` is z.polylog(s), so my first certified values were Li_z(2) (the boundary minimum came out 0.88 and the winding number 0); the left tail of Γ was first integrated with the wrong orientation; the first continuation of the path for 𝗌 < 0 jumped to the other branch; and a first test of Corollary 73 (b) with J′ = 8 failed because at n ≤ 2500 those terms lie below the contribution of the fourth roots of unity (as the check of v190 had noted for J = 3), not because of the corollary.

Labels: **proved** (a complete argument is written here), **proved (computer-assisted)** (the argument uses finitely many inequalities that are verified by ball arithmetic at grid points, with Lipschitz constants proved here; the script is `psi_star/v210/borel.py`, part C), **proved, given …**, **classical**, **verified**.

Notation. As in v189 and v190: 𝒪(q) = Σ_m q^{m(m+1)/2}/(q²; q²)_m = Σ_n OE(n)qⁿ; τ = t(1 + iσ) with t > 0, Q = e^{−2τ}, g₁(τ) = 𝒪(e^{−τ}); V = Cl₂(π/3) = 1.01494, A₀ = π²/20 = 0.49348, λ = √15, t_n = (V/(4n))^{1/2}; φ = (1 + √5)/2; B_j(A, n) = (A/n)^{(j+1)/2}·I_{j+1}(2√(An)) = (1/2πi)∮ e^{A/τ+nτ}τ^j dτ; a_j are the coefficients of Lemma P192 (b) of v190 (g₁(τ) = e^{A₀/τ}(2/√5)^{1/2}(Σ_{j<J} a_jτ^j + O(|τ|^J)); a_j = α_j, the coefficients of the note, for j ≤ 20); M\*(n) = (1/2πi)∫ g₁(τ)e^{nτ}dτ over the segment from t_n(1 − iλ) to t_n(1 + iλ) (the arc integral of Theorem 195 of v189), W\*(n) the arc integral at q = −1 (v190, proof of Theorem 197). New here:

    ϰ = Re(1/τ) = 1/(t(1 + σ²)),        Φ(u) = −u²/2 + Li₂(e^{iu})/2,        u₀ = i·log φ,        f(u) = A₀ − Φ(u),
    y(w) = w/(1 − w),        ρ̂(z, s) = Σ_{n≥1} (1/(2π²n²))·[y(z·e^{is/(πn)}) + y(z·e^{−is/(πn)})],
    σ₁ = 1/4,    ρ = 0.26,    ρ_G = 0.27,    G = {u: |Re u| < 0.8, 0.005 < Im u < 1.3},
    M_J(n) = (2/√5)^{1/2}·Σ_{j<J} a_j·B_j(A₀, n),        J(n) = ⌊ρ/t_n⌋ = ⌊0.26·(4n/V)^{1/2}⌋ = ⌊0.5162·√n⌋.

Φ is the function Φ₁ of Lemma P187 of v189: Φ(u₀) = A₀, Φ′(u₀) = 0, Φ″(u₀) = −1 − φ/2, and Φ′(u) = −u − (i/2)·log(1 − e^{iu}). C, K denote constants that do not depend on τ, n, j, J.

---

## 0. Summary

1. **Lemma P238 (the remainder of the product as a Laplace integral; §1).** For |z| < 1 and Re τ > 0, exactly:

       log 1/(z; Q)_∞ = Li₂(z)/(2τ) − ½·log(1 − z) + ∫₀^∞ e^{−s/τ}·ρ̂(z, s) ds.

   The integral is the Borel sum of the series Σ_k B_{2k}(2τ)^{2k−1}Li_{2−2k}(z)/(2k)! of Lemma P191 of v190. ρ̂(e^{iu}, ·) is analytic in the disc |s| < π·dist(u, 2πℤ).
2. **Lemmas P239 to P242 (§2 to §4).** With it the integral of Lemma P184 of v189 becomes, on a piece of the path of steepest descent through u₀, an exact Laplace integral in 1/τ:

       g₁(τ) = (2πτ)^{−1/2}·e^{τ/8}·e^{A₀/τ}·∫₀^{σ₁} e^{−σ/τ}·σ^{−1/2}·𝔟(σ) dσ + O(t^{−1/2}·e^{0.2445/t}),        |σ| ≤ λ,

   with a function 𝔟 that is analytic and bounded in the disc |σ| ≤ ρ = 0.26. The two geometric facts that this needs (the inverse of Φ near the saddle is analytic in a disc of radius 0.27 in the variable A₀ − Φ; on the rest of the path the integrand is below e^{0.2445/t}) are proved with certified computations.
3. **Lemma P243 (§5).** |a_j| ≤ K·j!·ρ^{−j} for all j, and for |σ| ≤ λ and every J: |g₁(τ) − (2/√5)^{1/2}e^{A₀/τ}Σ_{j<J} a_jτ^j| ≤ C·t^{−1/2}·e^{0.2445/t} + C·e^{A₀ϰ}·(e^{−σ₁ϰ} + J·𝔐_J(ϰ)), where 𝔐_J(ϰ) is the largest value of Γ(j + ½)·(ρϰ)^{−j} for j between min(J, 0.9σ₁ϰ) and J. For fixed J this is the remainder O(|τ|^J) of v190; for J ≈ ρϰ it is exponentially small.
4. **Theorem 221 (§6).** M\*(n) = M_{J(n)}(n) + O(n^C·e^{c₁√n}) with c₁ = √V/2 + A₀/√V = 0.99355 < √V = 1.00744.
5. **Corollary 73 (§6).** OE(n) = M_{J(n)}(n) + (−1)ⁿ·W\*(n) + O(e^{0.994√n}); and for every J′: OE(n) = M_{J(n)}(n) + (−1)ⁿ·Re[(1 + i)(2/√3)^{1/2}Σ_{j<J′} b_j·B_j(A₁, n)] + O(n^{−3/4−J′/2}·e^{√(Vn)}). So in Theorem 197 of v190 the arc integral at q = 1 is replaced by the series of the note, cut after J(n) terms.
6. **What is not proved here.** Conjecture 1 of the note as stated, with an error O(e^{c√n}), c < √V, for the *series* W as well: this needs the bound of item 3 at q = −1, with any positive rate; the saddle there lies on the unit circle, where Lemma P238 holds only in a truncated form (§8). This is done in v211 (Theorem 223 there). The true rate of the a_j is 2π²/5 = 3.95 (numerical, v48), not 0.26; with the rate 0.26 the Bessel series M(n) is not shown to converge (that needs a rate above A₀ = 0.493; v230 proves the rate 1.95 through the conjugate saddle, Theorem 240 and Corollary 95 there, so M(n) converges).

---

## 1. Lemma P238

**Lemma P238 (proved).** (a) For |z| < 1 and Re τ > 0:

    log 1/(z; Q)_∞ = Li₂(z)/(2τ) − ½·log(1 − z) + ∫₀^∞ e^{−s/τ}·ρ̂(z, s) ds,        |ρ̂(z, s)| ≤ |z|/(6(1 − |z|)) for s ≥ 0.

(b) The function (u, s) ↦ ρ̂(e^{iu}, s) is analytic on Ω = {(u, s) ∈ ℂ²: u ∉ 2πℤ, |s| < π·dist(u, 2πℤ)}, even in s, and bounded on compact subsets of Ω.

*Proof.* (a) log 1/(z; Q)_∞ = Σ_{m≥1} z^m/(m(1 − Q^m)), Q^m = e^{−2mτ}. The partial fractions of the cotangent give 1/(1 − e^{−x}) = 1/x + ½ + Σ_{n≥1} 2x/(x² + 4π²n²) for x ∉ 2πiℤ. With x = 2mτ the first two terms give Li₂(z)/(2τ) and −½log(1 − z), and the third gives Σ_m Σ_n z^m·τ/(m²τ² + π²n²). With ξ = 1/τ and α = m/(πn): τ/(m²τ² + π²n²) = (π²n²)^{−1}·ξ/(ξ² + α²) = (π²n²)^{−1}∫₀^∞ e^{−ξs}cos(αs)ds, since Re ξ > 0 and α is real. The triple expression Σ_{m,n} |z|^m(π²n²)^{−1}∫₀^∞ e^{−s·Re ξ}ds is finite, so sum and integral may be exchanged, and Σ_m z^m·cos(ms/(πn)) = ½[y(z·e^{is/(πn)}) + y(z·e^{−is/(πn)})]. For real s, |y(z·e^{±is/(πn)})| ≤ |z|/(1 − |z|) and Σ_n 1/(π²n²) = 1/6.

(b) The n-th term is analytic where e^{i(u ± s/(πn))} ≠ 1, that is u ± s/(πn) ∉ 2πℤ; this holds if |s|/π < dist(u, 2πℤ). On a compact subset of Ω, dist(u ± s/(πn), 2πℤ) ≥ dist(u, 2πℤ) − |s|/π is bounded below and the imaginary parts are bounded, so |1 − e^{i(u ± s/(πn))}| is bounded below, the terms are O(1/n²) uniformly, and the series converges uniformly. ∎

*Remarks.* 1. ρ̂(z, 0) = y(z)/6, and ∫₀^∞ e^{−s/τ}ρ̂(z, 0)ds = τ·y(z)/6 is the first term B₂·(2τ)·Li₀(z)/2! of the series of Lemma P191 of v190. Expanding ρ̂ in powers of s gives the whole series: ρ̂ is its Borel transform.

2. **This removes the obstacle of v190, Remark 3.** There the factor exp(Σ_k B_{2k}(2τ)^{2k−1}Li_{2−2k}(z)/(2k)!) was expanded in τ at each point of a circle in the plane of 𝗌, and the expansion has the rate π·Im u, which is small near u = 0. Here the factor is not expanded: it is a Laplace integral in the same variable 1/τ as the Gaussian weight, and the two integrals are combined into one (Lemma P242). The singular points of ρ̂ in s, at ±πn(2πk − u), are those rates; what enters now is only that they stay outside a disc (Lemma P240 (c)).

3. **Literature (S. Garoufalidis, R. Kashaev, *Resurgence of Faddeev's quantum dilogarithm*, arXiv:2008.12465v2; read in full on 14 Dec 2026 from the PDF Mario uploaded; the comparison is in `psi_star/literature/triage-2026-12-14.md`, the dictionary is verified numerically by `psi_star/v228/gk_compare.py`).** Part (a) is, up to the base point, formula (24) of that paper (which lacks the term Li₂(−e^z)/(2πiτ) as printed), cited there from Marmi and Sauzin (Mem. Amer. Math. Soc. 164, 2003, Theorem 4.3; not read): with the paper's τ = iτ/π, ξ = is/π and −e^z = w, it reads log 1/(wQ^{1/2}; Q)_∞ = Li₂(w)/(2τ) + ∫₀^∞ e^{−s/τ}ρ̂⁻(w, s)ds, where ρ̂⁻ is ρ̂ with the factor (−1)ⁿ in the n-th term (the paper's series has B_{2n}(½) where ours has B_{2n}; in the proof above, 1/(2·sinh x) takes the place of 1/(1 − e^{−2x})). The singular points of part (b) are the poles of the paper's Theorem 1.1. So Lemma P238 is known; it was found here without the paper. **With the base point z itself it is in M. Aljanabi, K. Mondal, *Quantum modularity and resurgence of the q-Pochhammer symbol*, arXiv:2611.36965v1 (27 Nov 2026; read in full on 14 Dec 2026 from the PDF Mario uploaded)**: their Proposition 3.1 gives the Borel transform (1/(2πi))·Σ_{n≠0} n^{−2}·e(nr₂)/(1 − e(r₁)e^{−ξ/n}) of the correction series of log(e(r₂τ − r₁); e(τ))_∞ for real r₁, r₂; for r₂ = 0, e(−r₁) = z and ξ = is/π it is −ρ̂(z, s)·ds/dξ (verified to 10⁻¹⁵, part D of `gk_compare.py`), and r₂ = ½ gives the form of Garoufalidis–Kashaev. That preprint appeared two weeks before this addendum (session of 11 Dec); we did not know it. The series itself (Lemma P191 of v190) is cited there from Katsurada (Acta Arith. 107, 2003, Theorem 1) and from Wheeler's thesis (Bonn 2023, p. 178); neither was read for this. Lemma P239 (the exponential as a Laplace integral of the convolution exponential) is not in the paper, which works with the logarithm; it is a standard step.

---

## 2. Lemma P239: the exponential

**Lemma P239 (proved, given Lemma P238).** Put E(u, s) = Σ_{k≥1} ρ̂^{∗k}(u, s)/k!, where ρ̂^{∗k} is the k-fold convolution in s of ρ̂(e^{iu}, ·) along the segment from 0 to s.

- (a) E is analytic on Ω. If |ρ̂(e^{iu}, s′)| ≤ c for all s′ on the segment [0, s], then |E(u, s)| ≤ c·e^{2(c|s|)^{1/2}}.
- (b) For Im u > 0 (so |z| < 1, z = e^{iu}) and Re τ > 0:

      1/(z; Q)_∞ = (1 − z)^{−1/2}·e^{Li₂(z)/(2τ)}·[1 + ∫₀^∞ e^{−s/τ}E(u, s) ds],        |1 + ∫₀^∞ e^{−s/τ}E ds| ≤ exp(|z|/(6(1 − |z|)ϰ)).

*Proof.* (a) ρ̂^{∗k}(u, s) = s^{k−1}∫_{Δ} Π_i ρ̂(e^{iu}, sλ_i)dλ over the simplex λ_i ≥ 0, Σλ_i = 1; Ω is star-shaped in s, so this is analytic on Ω, and |ρ̂^{∗k}| ≤ c^k|s|^{k−1}/(k − 1)!. Σ_{k≥1} c^k|s|^{k−1}/(k!(k − 1)!) ≤ c·Σ_{k≥0} (c|s|)^k/(k!)² ≤ c·e^{2(c|s|)^{1/2}}. The series converges uniformly on compact subsets of Ω. (b) For bounded ρ̂ on [0, ∞) the k-th power of the Laplace transform is the Laplace transform of ρ̂^{∗k}; the sum over k may be taken inside by (a) with c = |z|/(6(1 − |z|)). So exp(∫₀^∞ e^{−s/τ}ρ̂ds) = 1 + ∫₀^∞ e^{−s/τ}E ds, and Lemma P238 (a) gives the formula; the bound is |exp(·)| ≤ exp(∫₀^∞ e^{−sϰ}c ds). ∎

---

## 3. Lemmas P240 and P241: the geometry

**Lemma P240 (proved (computer-assisted): parts C1 and C2 of the script).**

- (a) f = A₀ − Φ is analytic on a neighbourhood of the closed rectangle Ḡ, |f′| ≤ 6 there, |f| > ρ_G = 0.27 on the boundary of G, and u₀ is the only zero of f in G (a double zero).
- (b) There is an analytic function 𝗌 on G with 𝗌²/2 = f, 𝗌(u₀) = 0, 𝗌′(u₀) > 0. It maps a subdomain of G one-to-one onto the disc |𝗌| < (2ρ_G)^{1/2}. Its inverse u(𝗌) is analytic in that disc, Φ(u(𝗌)) = A₀ − 𝗌²/2, u(𝗌) ∈ G, and u(−𝗌̄) = −\overline{u(𝗌)}. For real 𝗌 ≠ 0 the sign of Re u(𝗌) is that of 𝗌.
- (c) For all 𝗌 with |𝗌|²/2 ≤ ρ: |𝗌|²/2 + π·|u(𝗌)| > ρ. Hence for |σ| ≤ ρ and 0 ≤ ϑ ≤ 1 the pairs (u(±(2ϑσ)^{1/2}), (1 − ϑ)σ) lie in a compact subset of Ω.

*Proof.* (a) Ḡ lies in |Re u| < π, Im u > 0, where e^{iu} ≠ 1 and |e^{iu}| < 1, so Li₂(e^{iu}) is analytic. f′ = −Φ′ = u + (i/2)log(1 − e^{iu}); on Ḡ: |u| ≤ (0.8² + 1.3²)^{1/2} < 1.53, and 1 − e^{−0.005} ≤ |1 − e^{iu}| ≤ 2 with Re(1 − e^{iu}) > 0, so |log(1 − e^{iu})| ≤ |ln 0.00498| + π/2 < 6.9 and |f′| < 1.53 + 3.45 < 6. Part C1 evaluates f in ball arithmetic at the 28 950 points of spacing δ = 2·10⁻⁴ on the boundary: the smallest value of |f| is 0.2892. Every boundary point is within δ/2 of a grid point along the boundary, so |f| ≥ 0.2892 − 6·10⁻⁴ > 0.27 on the boundary. Between consecutive grid points f moves by at most 6δ = 0.0012 < 0.28, so the image of each boundary segment lies in a disc that does not contain 0, and the change of the argument of f along it is the principal argument of the quotient of the two end values. The sum of these 28 950 arguments is computed in ball arithmetic: it is 2·2π (enclosure [2.0000000 ± 3·10⁻¹²] for the winding number, which is an integer). So f has exactly two zeros in G, with multiplicity. f(u₀) = 0, f′(u₀) = 0, f″(u₀) = 1 + φ/2 ≠ 0: u₀ ∈ G is a double zero, and there is no other.

(b) f(u)/(u − u₀)² is analytic and without zeros on the simply connected domain G, so it has an analytic square root; 𝗌(u) = (u − u₀)·(2f(u)/(u − u₀)²)^{1/2} with the branch that is positive at u₀. On the boundary of G, |𝗌| > (2ρ_G)^{1/2}, and 𝗌 has one simple zero in G; by the argument principle every value 𝗌* with |𝗌*| < (2ρ_G)^{1/2} is taken exactly once in G (the winding number of 𝗌 − 𝗌* along the boundary equals that of 𝗌). So 𝗌 is one-to-one from G ∩ 𝗌^{−1}(disc) onto the disc, and the inverse is analytic. Φ(−ū) = \overline{Φ(u)} and G is symmetric under u ↦ −ū, so u ↦ −\overline{u(−𝗌̄)} is also an inverse with positive derivative at 0, and it equals u(𝗌). For real 𝗌, Re u(𝗌) is then odd, it is positive for small 𝗌 > 0, and it vanishes only if u(𝗌) = u(−𝗌), that is 𝗌 = 0.

(c) For |u| ≥ 0.085, π|u| ≥ 0.267 > ρ. The points of G with |u| < 0.085 lie in the box |Re u| ≤ 0.085, 0.005 ≤ Im u ≤ 0.085. The function N(u) = |f(u)| + π|u| has the Lipschitz constant 6 + π < 9.2 (in fact |f′| ≤ 0.13 + 3.45 on the box, so 7.5 suffices). Part C2 evaluates N on the grid of spacing 5·10⁻⁴ in the box: the smallest value is 0.3290; every point of the box is within 3.6·10⁻⁴ of a grid point, so N ≥ 0.3290 − 0.0027 > ρ on the box. With |f(u(𝗌))| = |𝗌|²/2 this is the inequality. For the pairs: r = ϑσ, s = (1 − ϑ)σ, |s| = |σ| − |r| ≤ ρ − |r| < π·|u(±(2r)^{1/2})|, and dist(u, 2πℤ) = |u| in G; the left side minus the right side is continuous on the compact set of the (σ, ϑ) and negative. ∎

**Lemma P241 (proved (computer-assisted): part C3 of the script).** Let 𝗌₁ = (2σ₁)^{1/2} and u₁ = u(𝗌₁) = 0.53996 + 0.43208·i, and H(u) = (|Φ(u)| + Re Φ(u))/2.

- (a) For every real σ: t·Re(Φ(u)/τ) = (Re Φ + σ·Im Φ)/(1 + σ²) ≤ H(u).
- (b) H(u₁ + x) ≤ 0.2445 for all x ≥ 0, and for Re(u₁ + x) ≥ 8 and |σ| ≤ λ: Re(Φ(u₁ + x)/τ) ≤ −(Re(u₁ + x))²/(64t).

*Proof.* (a) Re(Φ·e^{−iθ})·cos θ = ½(Re Φ + Re(Φ·e^{−2iθ})) ≤ ½(Re Φ + |Φ|), with 1/τ = e^{−iθ}cos θ/t, tan θ = σ.

(b) *The point.* Part C3: on the boundary of the square with centre 0.5399596 + 0.4320840·i and half side 2·10⁻⁶, |f − ¼| ≥ 1.73·10⁻⁶ at 800 grid points of spacing 2·10⁻⁸ (6 times the spacing is 1.2·10⁻⁷), and the winding number of f − ¼ is 1. So f = ¼ has a solution in the square. By Lemma P240 (b) the equation f = ¼ has exactly the two solutions u(±𝗌₁) in G, and the one with positive real part is u₁.

*The line up to Re u = 3.5.* On the strip 0.5 ≤ Re u ≤ 3.6, |Im u − 0.43208| ≤ 10⁻⁵: |Φ′| ≤ |u| + ½|log(1 − e^{iu})| ≤ 3.63 + ½(|ln(1 − e^{−0.43})| + π/2) < 6, and |H(u) − H(u′)| ≤ |Φ(u) − Φ(u′)|. Part C3 evaluates H at the points centre + 2·10⁻⁴·k up to Re u = 3.5: the largest value is 0.24348, at k = 0 (this is A₀ − σ₁, the value at u₁, where Φ is real). Every point u₁ + x of the line is within 10⁻⁴ + 3·10⁻⁶ of a grid point, so H ≤ 0.24348 + 6.3·10⁻⁴ < 0.2445.

*Beyond.* Write u = X + iy₁ and Φ = −u²/2 + δ, |δ| ≤ c_L = Li₂(e^{−y₁})/2 < 0.42. For X ≥ 3.5: Re Φ ≤ −(X² − y₁²)/2 + c_L < 0 and |Im Φ| ≤ Xy₁ + c_L, and for Re Φ < 0, |Φ| + Re Φ = (Im Φ)²/(|Φ| + |Re Φ|) ≤ (Im Φ)²/(2|Re Φ|). So H ≤ (Xy₁ + c_L)²/(2(X² − y₁² − 2c_L)), which decreases in X and is 0.163 at X = 3.5. For X ≥ 8 and |σ| ≤ λ < 3.88: Re Φ + σ·Im Φ ≤ −X²/2 + 0.52 + 3.88·(0.433X + 0.42) ≤ −X²/4, and 1/(1 + σ²) ≥ 1/16. ∎

---

## 4. Lemma P242: the Laplace integral

Put A(u) = e^{iu/2}·(1 − e^{iu})^{−1/2} and a(𝗌) = A(u(𝗌))·u′(𝗌) for |𝗌| < (2ρ_G)^{1/2}; for |r| < ρ_G and 𝗌 = (2r)^{1/2}:

    ã(r) = [a(𝗌) + a(−𝗌)]/√2,        ẽ(r, s) = [a(𝗌)·E(u(𝗌), s) + a(−𝗌)·E(u(−𝗌), s)]/√2,
    𝔟(σ) = ã(σ) + σ·∫₀¹ ϑ^{−1/2}·ẽ(ϑσ, (1 − ϑ)σ) dϑ.

Both ã and ẽ are even in 𝗌, so they are analytic functions of r.

**Lemma P242 (proved, given Lemmas P239, P240, P241 and Lemma P184 of v189).**

- (a) 𝔟 is analytic and bounded on the disc |σ| ≤ ρ, and 𝔟(0) = √2·φ^{1/2}·(1 + φ/2)^{−1/2}, so that 𝔟(0)·Γ(½)/(2π)^{1/2} = (2/√5)^{1/2}.
- (b) There are t₀, C such that for τ = t(1 + iσ), 0 < t ≤ t₀, |σ| ≤ λ:

      g₁(τ) = (2πτ)^{−1/2}·e^{τ/8}·e^{A₀/τ}·[∫₀^{σ₁} e^{−σ/τ}·σ^{−1/2}·𝔟(σ) dσ + ε₁] + ε₂,        |ε₁| ≤ C·t·e^{−σ₁ϰ},    |ε₂| ≤ C·t^{−1/2}·e^{0.2445/t}.

*Proof.* (a) By Lemma P240 (c) the arguments of E in ẽ(ϑσ, (1 − ϑ)σ) stay in a compact subset of Ω for |σ| ≤ ρ, 0 ≤ ϑ ≤ 1; E is analytic and bounded there (Lemmas P238 (b), P239 (a)), and a is analytic on |𝗌|²/2 ≤ ρ. So the integrand is analytic in σ and bounded, and ϑ^{−1/2} is integrable. 𝔟(0) = ã(0) = √2·a(0) = √2·A(u₀)·u′(0), A(u₀) = φ^{−1/2}(1 − 1/φ)^{−1/2} = φ^{1/2}, u′(0) = (−Φ″(u₀))^{−1/2} = (1 + φ/2)^{−1/2}; and 2φ/(2 + φ) = 2/√5.

(b) *The integrand.* In Lemma P184 (c = 1) put u′ = u + iτ/2, so that z = e^{iu′} and −u²/(2τ) = −u′²/(2τ) + iu′/2 + τ/8. With Lemma P239 (b):

    g₁(τ) = (2πτ)^{−1/2}·e^{τ/8}·∫ e^{Φ(u′)/τ}·A(u′)·[1 + ∫₀^∞ e^{−s/τ}E(u′, s) ds] du′

over the line Im u′ = t/2. *The path.* The integrand is analytic in Im u′ > 0 and, for fixed τ, tends to 0 as |Re u′| → ∞ uniformly in t/2 ≤ Im u′ ≤ 1 (Re(Φ/τ) ≤ (−(Re u′)²/2 + C(1 + |Re u′|))/(16t), and the bracket is bounded by Lemma P239 (b)). So for t < 0.01 the line may be replaced by Γ = Γ_L ∪ Γ₀ ∪ Γ_R: Γ₀ = {u(𝗌): −𝗌₁ ≤ 𝗌 ≤ 𝗌₁} ⊂ G, Γ_R = {u₁ + x: x ≥ 0}, Γ_L = {−ū₁ − x: x ≥ 0}; u(−𝗌₁) = −ū₁ by Lemma P240 (b).

*The tails.* On Γ_R: |z| = e^{−Im u₁} < 0.65, |A| ≤ (1 − 0.65)^{−1/2}, the bracket is at most exp(0.31/ϰ) ≤ exp(5t), and by Lemma P241: e^{Re(Φ/τ)} ≤ e^{0.2445/t} for Re u ≤ 8 and ≤ e^{−(Re u)²/(64t)} beyond. So the integral over Γ_R is at most C·e^{0.2445/t}. Γ_L is the mirror image (Φ(−ū) = \overline{Φ(u)}, and Lemma P241 (a) is for all real σ). With |(2πτ)^{−1/2}e^{τ/8}| ≤ C·t^{−1/2} this is ε₂.

*The piece Γ₀.* There Φ(u(𝗌)) = A₀ − 𝗌²/2, and the integral is e^{A₀/τ}·∫_{−𝗌₁}^{𝗌₁} e^{−𝗌²/(2τ)}·a(𝗌)·[1 + ∫₀^∞ e^{−s/τ}E(u(𝗌), s)ds] d𝗌. With r = 𝗌²/2, d𝗌 = dr/(2r)^{1/2}, the two halves 𝗌 > 0 and 𝗌 < 0 combine to

    e^{A₀/τ}·[∫₀^{σ₁} e^{−r/τ}·r^{−1/2}·ã(r) dr + ∫₀^{σ₁}∫₀^∞ e^{−(r+s)/τ}·r^{−1/2}·ẽ(r, s) ds dr].

In the double integral the part r + s ≤ σ₁ is, with σ = r + s and r = ϑσ, ∫₀^{σ₁} e^{−σ/τ}·σ^{1/2}·∫₀¹ ϑ^{−1/2}ẽ(ϑσ, (1 − ϑ)σ)dϑ dσ; together with the first integral this is ∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟(σ)dσ. The part r + s > σ₁ is ε₁. On Γ₀ ⊂ G, Im u > 0.005 (in the script the values lie between 0.4321 and 0.4812), so by Lemmas P238 (a) and P239 (a), |E(u, s)| ≤ c·e^{2(cs)^{1/2}} for real s ≥ 0, with a constant c. By the inequality of the arithmetic and the geometric mean, 2(cs)^{1/2} ≤ t·sϰ + c/(tϰ), and tϰ = 1/(1 + σ²), so c/(tϰ) ≤ 16c. Then ∫_{σ₁−r}^∞ e^{−s(1−t)ϰ}ds = e^{−(σ₁−r)(1−t)ϰ}/((1 − t)ϰ), and e^{−rϰ}·e^{−(σ₁−r)(1−t)ϰ} ≤ e^{−σ₁ϰ}·e^{tσ₁ϰ} ≤ e·e^{−σ₁ϰ}. So |ε₁| ≤ √2·sup|a|·c·e^{16c}·e·e^{−σ₁ϰ}·((1 − t)ϰ)^{−1}·∫₀^{σ₁} r^{−1/2}dr ≤ C·ϰ^{−1}·e^{−σ₁ϰ} = C·t·(1 + σ²)·e^{−σ₁ϰ}, and 1 + σ² ≤ 16. ∎

*Numerical test (part B of the script; not part of the proof).* At τ = 0.03, 0.02, 0.02 + 0.01i, 0.02 − 0.02i, 0.015 + 0.03i, 0.01 + 0.03i the number g₁(τ)·(2πτ)^{1/2}e^{−τ/8}e^{−A₀/τ}, computed from the series of g₁ with 30 digits, differs from the integral over the piece (single and double integral over r + s ≤ σ₁, by quadrature) by 1.6·10⁻⁵, 8.8·10⁻⁸, 2.3·10⁻⁶, 1.3·10⁻⁴, 2.8·10⁻³, 6.2·10⁻³, each time between 0.02 and 0.08 times e^{−σ₁ϰ}. Without the double integral the difference is 1.7·10⁻³ to 8.6·10⁻³ (the term of order τ).

---

## 5. Lemma P243: the bounds with factorials

Let 𝔟(σ) = Σ_j 𝔟_jσ^j for |σ| < ρ, K_b = sup_{|σ|≤ρ}|𝔟|, so |𝔟_j| ≤ K_bρ^{−j}.

**Lemma P243 (proved, given Lemma P242 and Lemma P192 (b) of v190).**

- (a) As formal series, (2/√5)^{1/2}·Σ_j a_jτ^j = (2π)^{−1/2}·e^{τ/8}·Σ_j 𝔟_j·Γ(j + ½)·τ^j, and |a_j| ≤ K·j!·ρ^{−j} for all j ≥ 0.
- (b) For 0 < t ≤ t₀, |σ| ≤ λ and every J ≥ 1:

      |g₁(τ) − (2/√5)^{1/2}·e^{A₀/τ}·Σ_{j<J} a_jτ^j| ≤ C·t^{−1/2}·e^{0.2445/t} + C·e^{A₀ϰ}·(e^{−σ₁ϰ} + J·𝔐_J(ϰ)),        𝔐_J(ϰ) = max{Γ(j + ½)·(ρϰ)^{−j}: j real, min(J, 0.9σ₁ϰ) ≤ j ≤ J}.

*Proof.* For Re τ > 0: ∫₀^{σ₁} e^{−σ/τ}σ^{j−1/2}dσ = Γ(j + ½)τ^{j+1/2} − ∫_{σ₁}^∞ e^{−σ/τ}σ^{j−1/2}dσ. So

    D_J := ∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟(σ)dσ − Σ_{j<J} 𝔟_jΓ(j + ½)τ^{j+1/2} = ∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}(𝔟 − Σ_{j<J} 𝔟_jσ^j)dσ − Σ_{j<J} 𝔟_j∫_{σ₁}^∞ e^{−σ/τ}σ^{j−1/2}dσ.

*First term.* For 0 ≤ σ ≤ σ₁: |𝔟(σ) − Σ_{j<J} 𝔟_jσ^j| ≤ K_b(σ/ρ)^J/(1 − σ₁/ρ) = 26K_b(σ/ρ)^J, so the term is at most 26K_bρ^{−J}Γ(J + ½)ϰ^{−J−1/2}.

*Second term.* Always ∫_{σ₁}^∞ e^{−σϰ}σ^{j−1/2}dσ ≤ Γ(j + ½)ϰ^{−j−1/2}. If j − ½ ≤ 0.9σ₁ϰ: σ^{j−1/2} ≤ σ₁^{j−1/2}e^{(j−1/2)(σ−σ₁)/σ₁} for σ ≥ σ₁ (concavity of the logarithm; for j = 0 simply σ^{−1/2} ≤ σ₁^{−1/2}), so the integral is at most σ₁^{j−1/2}e^{−σ₁ϰ}/(ϰ − (j − ½)/σ₁) ≤ 10σ₁^{j−1/2}e^{−σ₁ϰ}/ϰ; with |𝔟_j| ≤ K_bρ^{−j} and Σ_j (σ₁/ρ)^j = 26 these terms contribute at most 260K_bσ₁^{−1/2}·e^{−σ₁ϰ}/ϰ. The other terms have 0.9σ₁ϰ < j < J and contribute at most K_bϰ^{−1/2}·J·𝔐_J(ϰ).

So |D_J| ≤ C·[ϰ^{−1}·e^{−σ₁ϰ} + ϰ^{−1/2}·J·𝔐_J(ϰ)] (the first term of D_J is the value j = J in 𝔐_J). By Lemma P242 (b):

    g₁(τ) = (2π)^{−1/2}e^{τ/8}e^{A₀/τ}·Σ_{j<J} 𝔟_jΓ(j + ½)τ^j + (2πτ)^{−1/2}e^{τ/8}e^{A₀/τ}(D_J + ε₁) + ε₂.        (1)

(a) For fixed J and real τ = t → 0, (1) gives g₁ = e^{A₀/t}(2π)^{−1/2}e^{t/8}(Σ_{j<J} 𝔟_jΓ(j + ½)t^j + O(t^J)): then ϰ = 1/t, 𝔐_J = Γ(J + ½)(ρ/t)^{−J} as soon as 0.9σ₁/t > J, so D_J = O(t^{J+1/2}), and ε₁, e^{−A₀/t}ε₂ are exponentially small. Lemma P192 (b) of v190 gives the expansion with the a_j. An asymptotic expansion in powers of t is unique, so the two formal series agree. Writing c_i = (2π)^{−1/2}𝔟_iΓ(i + ½), |c_i| ≤ K·i!·ρ^{−i}, we get (2/√5)^{1/2}a_j = Σ_{i+m=j} c_i/(8^m m!), and |a_j| ≤ K·j!·ρ^{−j}·Σ_m (ρ/8)^m/m! (as i! ≤ j!).

(b) The difference between e^{τ/8}Σ_{i<J} c_iτ^i and (2/√5)^{1/2}Σ_{j<J} a_jτ^j is Σ_{i<J} c_iτ^i·Σ_{m≥J−i} (τ/8)^m/m!, at most Σ_{i<J} K·i!·ρ^{−i}|τ|^i·(|τ|/8)^{J−i}e^{|τ|/8}/(J − i)! ≤ K·e^{|τ|/8}·J!·(|τ|/ρ)^J·Σ_m (ρ/8)^m/m!, and |τ| ≤ 1/ϰ, J! ≤ C·J^{1/2}·Γ(J + ½), so it is at most C·J·𝔐_J(ϰ). Insert this and the bounds for D_J, ε₁, ε₂ into (1): |(2πτ)^{−1/2}e^{τ/8}e^{A₀/τ}| ≤ C·|τ|^{−1/2}·e^{A₀ϰ}, and |τ|ϰ = 1/(1 + σ²)^{1/2} ≥ ¼, so |τ|^{−1/2}ϰ^{−1/2} ≤ 2 and |τ|^{−1/2}ϰ^{−1} ≤ C·t^{1/2}, |τ|^{−1/2}·|ε₁| ≤ C·t^{1/2}·e^{−σ₁ϰ}. ∎

---

## 6. Theorem 221 and Corollary 73

**Theorem 221 (proved, given Lemma P243 and Lemma P242).** With J = J(n) = ⌊ρ/t_n⌋ = ⌊0.26·(4n/V)^{1/2}⌋:

    M\*(n) = M_J(n) + O(n^C·e^{c₁√n}),        c₁ = √V/2 + A₀/√V = 0.99355,        M_J(n) = (2/√5)^{1/2}·Σ_{j<J} a_j·(A₀/n)^{(j+1)/2}·I_{j+1}(2√(A₀n)).

*Proof.* Let t = t_n, so nt = V/(4t) = √(Vn)/2, and S_J(τ) = (2/√5)^{1/2}e^{A₀/τ}Σ_{j<J} a_jτ^j. S_J·e^{nτ} is analytic for τ ≠ 0, and M_J(n) = (1/2πi)∮ S_J(τ)e^{nτ}dτ over the closed path that consists of the segment 𝔖 from t(1 − iλ) to t(1 + iλ) and the arc 𝔄 of the circle |τ| = 4t from t(1 + iλ) through −4t to t(1 − iλ) (the end points have the modulus t(1 + λ²)^{1/2} = 4t). So

    M\*(n) − M_J(n) = (1/2πi)∫_𝔖 (g₁ − S_J)e^{nτ}dτ − (1/2πi)∫_𝔄 S_J·e^{nτ}dτ,

and |e^{nτ}| ≤ e^{nt} on both. Stirling: Γ(j + ½) ≤ C·(j/e)^j for j ≥ 1. With J ≤ ρ/t and ϰ = 1/(t(1 + σ²)): J/(ρϰ) ≤ 1 + σ². Each of the following exponents x means a bound C·t^{−C}·e^{x/t}.

*𝔖, |σ| ≤ 1 (Lemma P243 (b)).* e^{A₀ϰ}e^{−σ₁ϰ} ≤ e^{(A₀−σ₁)/t}: x = A₀ − σ₁ = 0.2435. For small t, J ≥ ρ/t − 1 > 0.9σ₁/t ≥ 0.9σ₁ϰ. The function j ↦ Γ(j + ½)(ρϰ)^{−j} is logarithmically convex, so its maximum 𝔐_J on [0.9σ₁ϰ, J] is at an end point. At j = 0.9σ₁ϰ it is at most C(0.9σ₁/(eρ))^{0.9σ₁ϰ} = C·e^{−0.9(1 + ln(ρ/(0.9σ₁)))σ₁ϰ} ≤ C·e^{−1.03σ₁ϰ}: again x ≤ A₀ − σ₁. At j = J it is at most C((1 + σ²)/e)^J ≤ C·e·((1 + σ²)/e)^{ρ/t} (as J ≥ ρ/t − 1 and (1 + σ²)/e < 1), which with e^{A₀ϰ} gives x = 𝓔(σ²), 𝓔(v) = A₀/(1 + v) − ρ(1 − ln(1 + v)). 𝓔′(v) = (ρ(1 + v) − A₀)/(1 + v)² changes sign once, from − to +, so on 0 ≤ v ≤ 1: 𝓔 ≤ max(𝓔(0), 𝓔(1)) = max(A₀ − ρ, A₀/2 − ρ(1 − ln 2)) = max(0.2335, 0.167). The term e^{0.2445/t}: x = 0.2445.

*𝔖, 1 ≤ |σ| ≤ λ.* By Lemma P242 (b) and (a): |g₁| ≤ C·t^{−1/2}e^{A₀ϰ}·∫₀^{σ₁}σ^{−1/2}K_b dσ + |ε₁|e^{A₀ϰ}t^{−1/2}·C + |ε₂|, and A₀ϰ ≤ A₀/(2t): x = max(A₀/2, 0.2445) = 0.2467. By Lemma P243 (a): |S_J| ≤ e^{A₀ϰ}·K·Σ_{j<J} j!(|τ|/ρ)^j ≤ e^{A₀ϰ}·K·J·max(1, J!(|τ|/ρ)^J), and J!(|τ|/ρ)^J ≤ C·J^{1/2}·(J|τ|/(eρ))^J ≤ C·J^{1/2}·((1 + σ²)^{1/2}/e)^J: x = A₀/(1 + σ²) + ρ·max(0, ½ln(1 + σ²) − 1) ≤ max(A₀/2, A₀/16 + ρ(ln 4 − 1)) = max(0.2467, 0.131).

*𝔄.* |τ| = 4t and Re τ ≤ t, so Re(1/τ) = Re τ/(16t²) ≤ 1/(16t), and |S_J| ≤ e^{A₀/(16t)}·K·J·max(1, J!(4t/ρ)^J) ≤ C·J^{3/2}·e^{A₀/(16t)}·(4/e)^{ρ/t}: x = A₀/16 + ρ(ln 4 − 1) = 0.131. The length of 𝔄 is at most 8πt.

The largest exponent is A₀/2 = 0.2467 < V/4 = 0.2537, and nt + A₀/(2t) = (√V/2 + A₀/√V)·√n, since nt_n = √(Vn)/2 and 1/(2t_n) = (n/V)^{1/2}. ∎

**Corollary 73 (proved, given Theorem 221 and Theorems 195 of v189 and 197 of v190).** With J(n) as above:

- (a) OE(n) = M_{J(n)}(n) + (−1)ⁿ·W\*(n) + O(e^{0.994√n}).
- (b) For every J′ ≥ 1: OE(n) = M_{J(n)}(n) + (−1)ⁿ·Re[(1 + i)·(2/√3)^{1/2}·Σ_{j<J′} b_j·(A₁/n)^{(j+1)/2}·I_{j+1}(2√(A₁n))] + O(n^{−3/4−J′/2}·e^{√(Vn)}).
- (c) OE(n) = M_{J(n)}(n) + (−1)ⁿ·(V/(6π²))^{1/4}·n^{−3/4}·e^{√(Vn)}·[cos(√(Vn) + 3π/8) + O(n^{−1/2})].

*Proof.* OE(n) = M\*(n) + (−1)ⁿW\*(n) + O(e^{0.912√n}) (v189, proof of Theorem 195; quoted in the proof of Theorem 197 of v190). (a) is Theorem 221 with n^C·e^{0.99355√n} ≤ C·e^{0.994√n}. (b) and (c) are Theorems 197 and 195 with M\* replaced; the error of Theorem 221 is smaller than n^{−3/4−J′/2}e^{√(Vn)} for every J′, because c₁ < √V. ∎

*Remarks.*

1. **What this is in the terms of the note.** Conjecture 1 there is OE(n) = M(n) + (−1)ⁿW(n) + O(e^{c√n}), c < √V, with two divergent series "in the sense of optimal truncation". After this addendum: the series M, cut after J(n) = ⌊0.5162√n⌋ terms, is M\*(n) up to O(e^{0.994√n}); so the main term of the conjecture is in the stated form, with this choice of the cut and with the coefficients a_j of Lemma P192 (equal to the α_j of the note for j ≤ 20; for all j this is open, v190). For the parity term the same is proved only to every fixed order (b), and with the arc integral W\* in (a).
2. **Other cuts (the same proof; not written out).** The proof uses of J only that J ≤ ρ/t_n and that Γ(J + ½)·(ρ/t_n)^{−J}·e^{A₀/t_n} is below e^{0.2537/t_n}; so every J(n) with 0.72·ρ/t_n ≤ J(n) ≤ ρ/t_n should work (the remainder at σ = 0 is e^{(A₀ − ρκ(1 − ln κ))/t} for J = κρ/t, and ρκ(1 − ln κ) > 0.2398 for κ ≥ 0.72). The smallest term of the series is near j ≈ 3.95·(n/A₀)^{1/2} = 5.6·√n (from the numerical rate of v48), far beyond; the proof does not reach it, because the disc of Lemma P240 has the radius 0.27 (the point u = 0 lies at f = −0.329), not 3.95.
3. **Why 0.994.** The exponent A₀/2 comes from |σ| = 1, where g₁ and S_J are bounded one by one. Estimating the difference up to |σ| = 1.5 would give max(0.2445, A₀ − σ₁) and c = 0.989. Either is enough for (b); the size of M\* − M_J that is observed is far smaller (§7).
4. **The margins.** Needed: σ₁ > A₀ − V/4 = 0.2398 (end of the piece), ρ > σ₁ and ρ > 0.2398 (remainder at σ = 0), and a disc of analyticity of radius above ρ. Available: f = −0.329 at u = 0. Chosen: σ₁ = 0.25, ρ = 0.26, ρ_G = 0.27; certified: |f| ≥ 0.2886 on the boundary of G.

---

## 7. Numerics

`psi_star/v210/borel.py`, 7 checks, 35 seconds.

| part | what | result |
|---|---|---|
| A | Lemma P238 at three pairs (z, τ) | 4.8·10⁻¹¹ (quadrature and a cut of the sum over n) |
| B | Lemma P242 at six τ, \|σ\| up to 3 | differences 0.02 to 0.08 times e^{−σ₁ϰ} (§4) |
| B | 𝔟(0)Γ(½)/(2π)^{1/2} = (2/√5)^{1/2} | 0.945741609003 |
| C1 | boundary of G: min \|f\| at 28 950 points; winding number | 0.2892; [2.0000000 ± 3·10⁻¹²] |
| C2 | box near u = 0: min (\|f\| + π\|u\|) | 0.3290 |
| C3 | u₁; max H on the line up to Re u = 3.5; bound beyond | square of half side 2·10⁻⁶; 0.24348 (+ 6.3·10⁻⁴); 0.163 |
| D | the exponents of Theorem 221 | 0.2445, 0.2435, 0.2335, 0.2467, 0.131, and π²/48 = 0.2056 for the minor arcs, all below V/4 = 0.2537 |

*The theorem against earlier numbers (not recomputed).* J(1600) = 20, and `psi_star/v190/run_log.txt` has M\*(1600) = 2237507493568346266977.976 and (M\* − M₂₀)/M\* = −2.86·10⁻¹⁶: |M\* − M₂₀| = 6.4·10⁵ = e^{0.334·40}, against the bound e^{0.994·40} = 1.9·10¹⁷.

**What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| the bound for the part r + s > σ₁ of the double integral with e^{2(cs)^{1/2}} ≤ e^{sϰ/2 + 2c/ϰ} | gives e^{−σ₁ϰ/2}, exponent A₀ − σ₁/2 = 0.368 > V/4 | the inequality with ε = t instead of ½ (proof of Lemma P242) |
| the terms j < J of the second part of D_J bounded by 2^j(…) | (2σ₁/ρ)^J = e^{0.65J} | the two cases j ≤ 0.9σ₁ϰ and j > 0.9σ₁ϰ; a split at σ₁ϰ/2 gives e^{−0.87σ₁ϰ}, exponent 0.277 > V/4 |
| a cut J = ρ/t with the remainder used on the whole segment \|σ\| ≤ λ | 𝓔(σ²) = 0.257 at σ = 2 and 0.39 at σ = 3 | the outer part is bounded term by term |
| the crude bound \|Φ + u²/2\| ≤ Li₂(e^{−y₁})/2 for the whole tail | H ≤ 0.51 | certified values up to Re u = 3.5, the bound with (Im Φ)²/(2\|Re Φ\|) beyond |
| the plan of v190, Remark 3 (expansion of the amplitude in τ on a circle) | recorded there: rate 0.035 | Lemma P238 instead |

---

## 8. Open

1. The check by the second instance. The points to look at: the exchange of sums and integral in Lemma P238; Lemma P240 (b) (the argument principle for 𝗌) and the Lipschitz constants; the two cases in the proof of Lemma P243; the closed path of Theorem 221.
2. **The same at q = −1**, which would give Conjecture 1 of the note in full (with cuts of both series). Done in v211 (Theorems 222 and 223 there), along the lines that follow; the constants there are not explicit. There the saddle u = −π/6 of Φ_i lies on the unit circle |z| = 1 (v189, Lemma P187), and the path of v189 is the real line, on |z| = e^{−t/2}. Any positive rate suffices (the error has to be below e^{√(Vn)} by a factor e^{−ε√n}), so no certified geometry is needed: only the local inverse near the saddle. What has to be done: Lemma P238 for |z| close to 1 with the integral cut at a small s₁ (the poles of ρ̂ at s = ±πn(2πk − arg z) approach the real axis; the nearest is at π·π/3), with a bound for the rest of the form C·log(1/t)·e^{−s₁ϰ}; and the piece of the real line near the saddle as a Laplace integral with a complex phase. Not attempted.
3. a_j = α_j for all j (v190; proved in v213, Theorem 226); the true rate 2π²/5 of the a_j, and with it the convergence of the Bessel series for fixed n (v49, Remark).
4. The same method for the sums c(n) of Conjecture 2 (v192) and at the other roots of unity.
5. Whether Lemma P238 is in the literature in this form (the Borel transform of the asymptotic series of the q-Pochhammer symbol, or of Faddeev's dilogarithm, is known: Garoufalidis and Kashaev, from memory; not looked up).

## Scripts

`psi_star/v210/borel.py` with `run_log.txt` (7 checks, 35 seconds; numpy, mpmath, python-flint); `psi_star/v210/README.md`.
