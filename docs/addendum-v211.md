# Mock theta search: addendum v211 (the odd-even partitions: Conjecture 1 of the note with both series cut, OE(n) = M_J(n) + (−1)ⁿ·W_{J′}(n) + O(e^{c√n}) with c < √V; the parity series W cut after κ·√n terms equals the arc integral at q = −1 up to an exponentially smaller error; the coefficients b_j are bounded by K·j!·ρ^{−j})

Session of 11 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v210.md`. Task: the same as v210 at q = −1 (v210 §8 item 2), which completes Conjecture 1 of the note on the odd-even partitions in the form with cut series.

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v211/check_v211.py`, own code (mpmath); nothing from `minus.py`; the recipe for the b_j and the Bessel terms from my `psi_star/v190/check_v190.py`; 3 minutes). The proofs of **Lemmas P244 to P247**, **Theorem 222** and **Theorem 223** were read; no gap. The points of §7 item 1: in P244 (b) the cut at s = 1, the bound 1/(2t) for the kernel and the two tails η₁, η₂; in P246 that only the model 𝔪 is moved (analytic on a neighbourhood of U), and the bounds on the arcs for 0 ≤ σ ≤ λ (Lemma P245 (d)); P247 as the proof of P243 of v210 with |e^{A₁/τ}|. Tested: **Lemma P244** (b): on Im u = t/2 near the saddle, log of the bracket minus ∫₀¹ e^{−s/τ}ρ̂_i ds is at most 0.07·e^{−ϰ} (t = 0.08, 0.05, 0.03; σ = −1, 0, 1, 3); the nearest singular point π(π/3 − ½) = 1.72; **Lemma P245**: Φ_i(x₀) = A₁, Φ_i′, Φ_i″, u′(0); (b) the formula on the real axis, both parts increasing with |x − x₀|, the quotient → 1/√3; (c) the angles for σ₁ = 0.05 (2α⁻ = 0.5866, 2α⁺ = 0.4719, as in the table) and 0.01; (d) min cos(2α − θ)/cos θ = 0.809 ≥ 0.8; (e) on [−20, 20]; **Lemma P246**: 𝔟_i(0)Γ(½)/(2π)^{1/2} = (2/√3)^{1/2}; the Laplace integral over [0, σ₁] of the Borel sum (from 27 coefficients b_j) equals g_i(2πτ)^{1/2}e^{−τ/8−A₁/τ} up to 0.007 to 0.06 times e^{−0.157ϰ} for σ₁ = 0.2 and up to 0.17 times e^{−0.04ϰ} for σ₁ = 0.05, at five τ; **Lemma P247** (a): root ratio of the Borel coefficients 0.97, |b_j|·0.28^j/j! ≤ 1 for j ≤ 26; **Theorems 222, 223** with the cut J′ = ⌊√n/4⌋ of v212: W\*(n) by my own quadrature at n = 400, 900, 1600, |W\* − W_{J′}| = e^{0.26√n}, e^{0.48√n}, e^{0.51√n} (|W\*| ≈ e^{0.84√n}), and against exact OE(n) |OE − M_J − (−1)ⁿW_{J′}| = e^{0.11√n} to e^{0.36√n} for n = 400 to 2501. My slip: my first computation of x^± in Lemma P245 (c) found the same root twice (Newton from both sides); replaced by bisection.

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified**. No certified computation is used here: at q = −1 any positive rate is enough, and the constants κ, c of the theorems are not explicit.

Notation. As in v189, v190 and v210: 𝒪(q) = Σ_m q^{m(m+1)/2}/(q²; q²)_m = Σ OE(n)qⁿ; τ = t(1 + iσ), Q = e^{−2τ}, ϰ = Re(1/τ) = 1/(t(1 + σ²)), θ = arg τ; V = Cl₂(π/3), λ = √15, t_n = (V/(4n))^{1/2}; g_i(τ) = Σ_n iⁿe^{−τn(n+1)/2}/(Q; Q)_n; A₁ = iV/2; B_j(A, n) = (A/n)^{(j+1)/2}I_{j+1}(2√(An)) = (1/2πi)∮ e^{A/τ+nτ}τ^j dτ; b_j the coefficients of Lemma P192 (a) of v190 (g_i(τ) = e^{A₁/τ}(2/√3)^{1/2}(Σ_{j<J} b_jτ^j + O(|τ|^J)) for 0 ≤ σ ≤ λ; they are given by the recipe (R) of v190 and equal the β_j of the note for j ≤ 20); W\*(n) = Re[(1 + i)·𝒥(n)], 𝒥(n) = (1/2πi)∫ g_i(τ)e^{nτ}dτ over the segment 𝔖 from t_n(1 − iλ) to t_n(1 + iλ) (v190, proof of Theorem 197); ρ̂, y, Ω, the convolution exponential E, M_J(n) and J(n) = ⌊0.26·(4n/V)^{1/2}⌋ as in v210. New here:

    Φ_i(u) = −u²/2 + Li₂(i·e^{iu})/2,    x₀ = −π/6,    A_i(u) = e^{iu/2}·(1 − i·e^{iu})^{−1/2},    U = {u: |u − x₀| ≤ ½},
    ρ̂_i(u, s) = ρ̂(i·e^{iu}, s),    E_i(u, s) = Σ_{k≥1} ρ̂_i^{∗k}(u, s)/k!,
    W_J(n) = Re[(1 + i)·(2/√3)^{1/2}·Σ_{j<J} b_j·B_j(A₁, n)].

Φ_i is the function of Lemma P187 (a) of v189: Φ_i(x₀) = A₁, Φ_i′(x₀) = 0, Φ_i″(x₀) = −(√3/2)e^{iπ/6}; for real x in [−π/2, 3π/2]: Φ_i(x) = −(3/8)(x − x₀)² + (i/2)·Cl₂(x + π/2). On U the point i·e^{iu} = e^{i(u+π/2)} stays away from 1 (u + π/2 is within ½ of π/3), so Φ_i and A_i are analytic on a neighbourhood of U (A_i with the branch that is the principal one for Im u > 0). C, K are constants that do not depend on τ, n, j, J.

---

## 0. Summary

1. **Lemma P244 (the product near the unit circle; §1).** ρ̂_i and E_i are analytic and bounded on U × {|s| ≤ 1}. On the line Im u = t/2 inside U, for |σ| ≤ λ: the remainder factor of the product is 1 + ∫₀¹ e^{−s/τ}E_i(u, s)ds + O(e^{−ϰ}). (Lemma P238 of v210 is used on |z| = e^{−t/2}, where it is exact; the integral is cut at s = 1, below the first singular point π(π/3 − ½) = 1.7.)
2. **Lemma P245 (the saddle; §2).** The local coordinate 𝗌 with Φ_i = A₁ − 𝗌²/2. The real axis is mapped into the sector 0 ≤ arg 𝗌² ≤ π/2, with arg 𝗌² → π/6 at the saddle; on the circle |𝗌|² = 2σ₁ between the path of steepest descent and the real axis, and on the real axis beyond, the integrand is smaller than at the saddle by a factor e^{−κ₀ϰ}, for all 0 ≤ σ ≤ λ.
3. **Lemma P246 (§3).** For 0 ≤ σ ≤ λ: g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}·[∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟_i(σ)dσ + O(t^{−C}e^{−κ₀ϰ})], with 𝔟_i analytic and bounded in a disc |σ| ≤ ρ_i, σ₁ < ρ_i.
4. **Lemma P247 (§4).** |b_j| ≤ K·j!·ρ_i^{−j} for all j, and the remainder of the expansion of g_i after J terms, as in Lemma P243 of v210.
5. **Theorem 222 (§5).** There is κ\* > 0 such that for every 0 < κ ≤ κ\* and J′(n) = ⌊κ·(4n/V)^{1/2}⌋: W\*(n) = W_{J′(n)}(n) + O(e^{c₂√n}) with a constant c₂ = c₂(κ) < √V.
6. **Theorem 223 (Conjecture 1 with cut series; §5).** For every 0 < κ ≤ κ\* there is c < √V with

       OE(n) = M_{J(n)}(n) + (−1)ⁿ·W_{J′(n)}(n) + O(e^{c√n}),        J(n) = ⌊0.5162·√n⌋,    J′(n) = ⌊κ·(4n/V)^{1/2}⌋.

   M and W are the two series of the note, with the coefficients a_j, b_j of the recipe (R) of v190 (equal to the α_j, β_j of the note: for j ≤ 20 in v190, for every j by Theorem 226 of v213).
7. **What is not proved here.** The constants κ\* and c are not computed (they are in v212: J′(n) = ⌊√n/4⌋, c = 0.994). a_j = α_j, b_j = β_j for all j (two recipes for the same formal series; v190; proved in v213). The true rates of the coefficients (3.95 and about 1.01, numerical) and cuts near the smallest terms. Conjectures 2 and 3 of the note.

---

## 1. Lemma P244

**Lemma P244 (proved, given Lemmas P238 and P239 of v210).**

- (a) ρ̂_i and E_i are analytic on a neighbourhood of U × {|s| ≤ 1} and bounded there.
- (b) There are t₀, C such that for 0 < t ≤ t₀, |σ| ≤ λ and u ∈ U with Im u = t/2, with z = i·e^{iu}:

      1/(z; Q)_∞ = (1 − z)^{−1/2}·e^{Li₂(z)/(2τ)}·[1 + ∫₀¹ e^{−s/τ}E_i(u, s) ds + η],        |η| ≤ C·e^{−ϰ},    |1 + ∫₀¹ e^{−s/τ}E_i ds| ≤ C.

*Proof.* (a) i·e^{iu} = e^{iû} with û = u + π/2, and for u ∈ U, dist(û, 2πℤ) ≥ π/3 − ½ > 0.54, so (û, s) ∈ Ω for |s| ≤ 1 < π·0.54, with a margin; Lemmas P238 (b) and P239 (a) of v210.

(b) |z| = e^{−t/2} < 1, so by Lemma P238 (a): log 1/(z; Q)_∞ = Li₂(z)/(2τ) − ½log(1 − z) + ∫₀¹ e^{−s/τ}ρ̂_i(u, s)ds + η₂, η₂ = ∫₁^∞ e^{−s/τ}ρ̂(z, s)ds. For real s, |ρ̂(z, s)| ≤ |z|/(6(1 − |z|)) ≤ 1/(2t) (as 1 − e^{−t/2} ≥ t/3), so |η₂| ≤ e^{−ϰ}/(2tϰ) = (1 + σ²)e^{−ϰ}/2 ≤ 8e^{−ϰ}. Let c₁ be the bound of |ρ̂_i| on U × [0, 1] from (a) and ρ̂° = ρ̂_i·1_{[0,1]}. As in Lemma P239 (b): exp(∫₀¹ e^{−s/τ}ρ̂_i ds) = 1 + ∫₀^∞ e^{−s/τ}E°(s)ds with E° = Σ_k (ρ̂°)^{∗k}/k!, |E°(s)| ≤ c₁e^{2(c₁s)^{1/2}}, and E° = E_i on [0, 1], because a convolution on [0, s] uses only the values on [0, s]. With 2(c₁s)^{1/2} ≤ t·sϰ + c₁/(tϰ) and tϰ = 1/(1 + σ²): η₁ := ∫₁^∞ e^{−s/τ}E° ds satisfies |η₁| ≤ c₁e^{16c₁}·e^{−(1−t)ϰ}/((1 − t)ϰ) ≤ C·e^{−ϰ}. So the bracket of the lemma is (1 + ∫₀¹ e^{−s/τ}E_i ds + η₁)·e^{η₂}, and |1 + ∫₀¹ e^{−s/τ}E_i ds| ≤ 1 + c₁e^{2c₁^{1/2}}/ϰ ≤ C. ∎

---

## 2. Lemma P245: the saddle

**Lemma P245 (proved, given Lemma P187 (a) of v189).**

- (a) There are 𝗌₀ > 0 and an analytic one-to-one map 𝗌 ↦ u(𝗌) of the disc |𝗌| < 𝗌₀ onto a neighbourhood U₀ of x₀ inside U, with u(0) = x₀, Φ_i(u(𝗌)) = A₁ − 𝗌²/2 and u′(0) = (2/√3)^{1/2}·e^{−iπ/12}. Its inverse is called 𝗌(u).
- (b) For real x with −π/2 < x < 7π/6: A₁ − Φ_i(x) = (3/8)(x − x₀)² + (i/2)(V − Cl₂(x + π/2)); the real and the imaginary part are non-negative, and each increases strictly with |x − x₀|. The quotient of the imaginary by the real part tends to 1/√3 as x → x₀.
- (c) For every sufficiently small σ₁ > 0, with 𝗌₁ = (2σ₁)^{1/2}: there are exactly two real points x⁻ < x₀ < x⁺ in U₀ with |A₁ − Φ_i(x^±)| = σ₁; 𝗌(x⁺) = 𝗌₁e^{iα⁺} and 𝗌(x⁻) = −𝗌₁e^{iα⁻} with 0 < 2α^± ≤ π/5.
- (d) For such σ₁, for 𝗌 = ±𝗌₁e^{iα} with 0 ≤ α ≤ α^±, and for τ with 0 ≤ σ ≤ λ: Re((Φ_i(u(𝗌)) − A₁)/τ) ≤ −0.8·σ₁·ϰ.
- (e) For real x outside (x⁻, x⁺) and 0 ≤ σ ≤ λ: t·Re(Φ_i(x)/τ) ≤ t·Re(A₁/τ) − (3/8)δ²/(1 + σ²), δ = min(x⁺ − x₀, x₀ − x⁻); and Re(A₁/τ) = Vσ/(2t(1 + σ²)) ≤ V/(4t).

*Proof.* (a) A₁ − Φ_i(u) = (u − x₀)²·g(u) with g analytic near x₀ and g(x₀) = −Φ_i″(x₀)/2 = (√3/4)e^{iπ/6} ≠ 0. So 𝗌(u) = (u − x₀)·(2g(u))^{1/2}, with the branch (2g(x₀))^{1/2} = (√3/2)^{1/2}e^{iπ/12}, is analytic near x₀ with 𝗌′(x₀) ≠ 0, and has an analytic inverse on a disc (the inverse function theorem; **classical**).

(b) Lemma P187 (a) of v189 gives the formula on [−π/2, 3π/2]. Cl₂′(x) = −log(2 sin(x/2)) is positive on (0, π/3) and negative on (π/3, 5π/3), so Cl₂ has its maximum V at π/3 and V − Cl₂(x + π/2) increases with |x − x₀| on the interval. Cl₂″(π/3) = −½cot(π/6) = −√3/2, so (V − Cl₂)/2 ≈ (√3/8)(x − x₀)², and the quotient tends to (√3/8)/(3/8).

(c) By (b), |A₁ − Φ_i(x)| increases strictly with |x − x₀| on the real axis, from 0; so for small σ₁ there is exactly one point on each side with the value σ₁, and both lie in U₀. For real x near x₀, 𝗌(x)² = 2(A₁ − Φ_i(x)) lies in the closed first quadrant with an argument that tends to π/6; 𝗌(x) = (x − x₀)(2g(x))^{1/2} has the argument near π/12 for x > x₀ and near π + π/12 for x < x₀. For small σ₁ the arguments 2α^± of 𝗌(x^±)² are below π/5.

(d) Φ_i − A₁ = −σ₁e^{2iα}, and 1/τ = e^{−iθ}cos θ/t with 0 ≤ θ ≤ arctan λ < π/2. So Re((Φ_i − A₁)/τ) = −σ₁·cos(2α − θ)·cos θ/t = −σ₁ϰ·cos(2α − θ)/cos θ. If 2α ≤ 2θ, then |2α − θ| ≤ θ and the quotient is at least 1. Otherwise 0 ≤ θ < α ≤ π/10 and 0 < 2α − θ ≤ π/5, and the quotient is at least cos(π/5) > 0.8.

(e) t·Re(Φ/τ) = (Re Φ + σ·Im Φ)/(1 + σ²); by Lemma P187 (a), Re Φ_i(x) ≤ −(3/8)(x − x₀)² and Im Φ_i(x) ≤ V/2 for all real x, and σ ≥ 0. Re(A₁/τ) = (V/2)·Im(τ)/|τ|², and σ/(1 + σ²) ≤ ½. ∎

---

## 3. Lemma P246: the Laplace integral

Fix σ₁ as in Lemma P245 (c) and ρ_i with σ₁ < ρ_i < min(𝗌₀²/2, 1); κ₀ = min(0.8σ₁, (3/8)δ²). For |𝗌| < 𝗌₀ put a_i(𝗌) = A_i(u(𝗌))·u′(𝗌), and for |r| < 𝗌₀²/2, 𝗌 = (2r)^{1/2}, |s| ≤ 1:

    ã_i(r) = [a_i(𝗌) + a_i(−𝗌)]/√2,    ẽ_i(r, s) = [a_i(𝗌)E_i(u(𝗌), s) + a_i(−𝗌)E_i(u(−𝗌), s)]/√2,    𝔟_i(σ) = ã_i(σ) + σ·∫₀¹ ϑ^{−1/2}·ẽ_i(ϑσ, (1 − ϑ)σ) dϑ.

**Lemma P246 (proved, given Lemmas P244, P245, Lemma P184 of v189 and the bound (★) in the proof of Lemma P189 of v189).**

- (a) 𝔟_i is analytic and bounded on |σ| ≤ ρ_i, and 𝔟_i(0)·Γ(½)/(2π)^{1/2} = (2/√3)^{1/2}.
- (b) There are t₀, C such that for 0 < t ≤ t₀ and 0 ≤ σ ≤ λ:

      g_i(τ) = (2πτ)^{−1/2}·e^{τ/8}·e^{A₁/τ}·[∫₀^{σ₁} e^{−σ/τ}·σ^{−1/2}·𝔟_i(σ) dσ + ε],        |ε| ≤ C·t^{−C}·e^{−κ₀ϰ}.

*Proof.* (a) For |σ| ≤ ρ_i and 0 ≤ ϑ ≤ 1 the points u(±(2ϑσ)^{1/2}) lie in U and |(1 − ϑ)σ| ≤ 1, so by Lemma P244 (a) the integrand is analytic in σ and bounded; ã_i and ẽ_i are even in 𝗌. 𝔟_i(0) = √2·A_i(x₀)·u′(0), A_i(x₀) = e^{−iπ/12}(1 − e^{iπ/3})^{−1/2} = e^{−iπ/12}e^{iπ/6}, u′(0) = (2/√3)^{1/2}e^{−iπ/12}.

(b) *The integrand.* In Lemma P184 of v189 (c = i) put u′ = u + iτ/2: z = i·e^{iu′}, −u²/(2τ) = −u′²/(2τ) + iu′/2 + τ/8, and g_i(τ) = (2πτ)^{−1/2}e^{τ/8}·∫ 𝔦(u′)du′ over the line Im u′ = t/2, where 𝔦 = e^{−u′²/(2τ)}e^{iu′/2}/(z; Q)_∞; on the part of the line in U, 𝔦 = e^{Φ_i(u′)/τ}·A_i(u′)·[1 + ∫₀¹ e^{−s/τ}E_i(u′, s)ds + η] by Lemma P244 (b).

*The far part,* Re u′ ∉ (x⁻, x⁺). The bound (★) of v189 is a bound for the integrand of Lemma P184 at each real u: with x = Re u′ = u − tσ/2 it is at most C·t^{−C}·exp(Re(Φ_i(x)/τ) + λ|x|). By Lemma P245 (e) this is at most C·t^{−C}·|e^{A₁/τ}|·e^{−(3/8)δ²ϰ}·e^{8λ} for |x| ≤ 8, and for |x| ≥ 8, Re Φ_i + σ·Im Φ_i ≤ −(3/8)(x − x₀)² + λV/2 ≤ −x²/8, so the integrand is at most C·t^{−C}e^{−x²/(128t)+λ|x|}, which is smaller. So the far part of the integral is at most C·t^{−C}·|e^{A₁/τ}|·e^{−(3/8)δ²ϰ}.

*The near part,* the segment from x⁻ + it/2 to x⁺ + it/2 (inside U for small t). On it |Φ_i(u′) − Φ_i(Re u′)| ≤ C·t and |τ| ≥ t, so |e^{Φ_i(u′)/τ}| ≤ C·e^{Re(Φ_i(x)/τ)} ≤ C·|e^{A₁/τ}|, and the term with η contributes at most C·|e^{A₁/τ}|·e^{−ϰ}. The rest is the integral of 𝔪(u) = e^{Φ_i(u)/τ}·A_i(u)·[1 + ∫₀¹ e^{−s/τ}E_i(u, s)ds], which is analytic on a neighbourhood of U (Lemma P244 (a)); here the unit circle is no boundary, because the product itself does not occur in 𝔪. By Cauchy's theorem the integral of 𝔪 over the segment equals the integral over the path: from x⁻ + it/2 down to x⁻; the image under u(·) of the arc from 𝗌(x⁻) = −𝗌₁e^{iα⁻} to −𝗌₁ on the circle |𝗌| = 𝗌₁; the image of the real interval [−𝗌₁, 𝗌₁]; the image of the arc from 𝗌₁ to 𝗌₁e^{iα⁺} = 𝗌(x⁺); from x⁺ up to x⁺ + it/2. On the two arcs, by Lemma P245 (d) and the bound of Lemma P244 (b) for the bracket (which holds on all of U, with the same proof), |𝔪| ≤ C·|e^{A₁/τ}|·e^{−0.8σ₁ϰ}; on the two vertical pieces, of length t/2, the same with another C, as at their real end points and |Φ_i(x^± + iy) − Φ_i(x^±)| ≤ C·t. On the image of [−𝗌₁, 𝗌₁], Φ_i = A₁ − 𝗌²/2, and as in the proof of Lemma P242 of v210 (r = 𝗌²/2):

    ∫ 𝔪 du = e^{A₁/τ}·[∫₀^{σ₁} e^{−r/τ}r^{−1/2}ã_i(r)dr + ∫₀^{σ₁}∫₀¹ e^{−(r+s)/τ}r^{−1/2}ẽ_i(r, s)ds dr] = e^{A₁/τ}·[∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟_i(σ)dσ + ε′],

where ε′ is the part of the double integral with r + s > σ₁ (σ₁ < 1, so the part r + s ≤ σ₁ lies in s ≤ 1); E_i is bounded, and ∫_{σ₁−r}^1 e^{−sϰ}ds ≤ e^{−(σ₁−r)ϰ}/ϰ, so |ε′| ≤ C·e^{−σ₁ϰ}/ϰ.

*Together.* Dividing the far part, the term with η, the arcs and the vertical pieces by |e^{A₁/τ}| gives ε with |ε| ≤ C·t^{−C}·(e^{−(3/8)δ²ϰ} + e^{−ϰ} + e^{−0.8σ₁ϰ} + e^{−σ₁ϰ}). ∎

*Remark (why the path may leave the unit disc).* For 𝗌 > 0 the path of steepest descent has Im u < 0, that is |z| > 1, where Lemma P238 does not hold and the product has poles (at z = Q^{−k}; they are near z = 1, far from U). The proof never uses the product there: the product is replaced by the model 𝔪 on the line Im u = t/2, where Lemma P238 is exact, and only 𝔪 is moved.

---

## 4. Lemma P247

Let 𝔟_i(σ) = Σ_j 𝔟_{i,j}σ^j and 𝔐_J(ϰ) = max{Γ(j + ½)·(ρ_iϰ)^{−j}: j real, min(J, 0.9σ₁ϰ) ≤ j ≤ J}.

**Lemma P247 (proved, given Lemma P246 and Lemma P192 (a) of v190).**

- (a) As formal series, (2/√3)^{1/2}·Σ_j b_jτ^j = (2π)^{−1/2}·e^{τ/8}·Σ_j 𝔟_{i,j}·Γ(j + ½)·τ^j, and |b_j| ≤ K·j!·ρ_i^{−j} for all j ≥ 0.
- (b) For 0 < t ≤ t₀, 0 ≤ σ ≤ λ and every J ≥ 1: |g_i(τ) − (2/√3)^{1/2}·e^{A₁/τ}·Σ_{j<J} b_jτ^j| ≤ C·t^{−C}·|e^{A₁/τ}|·(e^{−κ₀ϰ} + J·𝔐_J(ϰ)).

*Proof.* The proof of Lemma P243 of v210, with A₁, 𝔟_i, ρ_i, the constant 1/(1 − σ₁/ρ_i) in the place of 26, and with ε of Lemma P246 in the place of ε₁ and ε₂; A₀ entered there only through |e^{A₀/τ}| = e^{A₀ϰ}, which becomes |e^{A₁/τ}|. In (a) the two expansions are compared on the ray σ = 0, where Lemma P192 (a) of v190 holds and ε is exponentially small. ∎

---

## 5. Theorems 222 and 223

**Theorem 222 (proved, given Lemma P247 and Lemma P189 (b) of v189).** Let κ\* = min(ρ_i/16, 1). For every 0 < κ ≤ κ\* there are c₂ < √V and C such that, with J′ = J′(n) = ⌊κ/t_n⌋ = ⌊κ·(4n/V)^{1/2}⌋:

    |W\*(n) − W_{J′}(n)| ≤ C·e^{c₂√n}.

*Proof.* Let t = t_n (nt = V/(4t) = √(Vn)/2), S(τ) = (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J′} b_jτ^j, and 𝔄 the arc of |τ| = 4t from t(1 + iλ) through −4t to t(1 − iλ), as in Theorem 221 of v210. Then (2/√3)^{1/2}Σ_{j<J′} b_jB_j(A₁, n) = (1/2πi)∮ S·e^{nτ}dτ over 𝔖 followed by 𝔄, and

    𝒥(n) − (2/√3)^{1/2}Σ_{j<J′} b_jB_j(A₁, n) = (1/2πi)∫_𝔖 (g_i − S)e^{nτ}dτ − (1/2πi)∫_𝔄 S·e^{nτ}dτ.

|e^{nτ}| ≤ e^{nt} = e^{V/(4t)} on both paths. J′ ≤ κ/t, so J′|τ| ≤ 4κ ≤ ρ_i/4 on 𝔖 and 𝔄, and by Lemma P247 (a) and Stirling, Σ_{j<J′} |b_j||τ|^j ≤ K·Σ_{j<J′} C·j^{1/2}(j|τ|/(eρ_i))^j ≤ C·J′^{3/2}.

*𝔖, 0 ≤ σ ≤ λ.* |e^{A₁/τ}| ≤ e^{V/(4t)} (Lemma P245 (e)), and ϰ ≥ 1/(16t). In Lemma P247 (b): e^{−κ₀ϰ} ≤ e^{−κ₀/(16t)}; and for j ≤ J′, Γ(j + ½)(ρ_iϰ)^{−j} ≤ C·(j/(eρ_iϰ))^j ≤ C·(16κ/(eρ_i))^j ≤ C·e^{−j}, with j ≥ min(J′, 0.9σ₁ϰ) ≥ min(κ/t − 1, 0.9σ₁/(16t)). So |g_i − S|·e^{nt} ≤ C·t^{−C}·e^{(V/2 − κ₃)/t} with κ₃ = min(κ₀/16, κ, 0.9σ₁/16) > 0.

*𝔖, −λ ≤ σ ≤ 0.* |g_i| ≤ C·t^{−C}e^{V/(8t)} (Lemma P189 (b) of v189), and |S| ≤ C·J′^{3/2}, because |e^{A₁/τ}| = e^{Vσ/(2t(1+σ²))} ≤ 1. So the integrand is at most C·t^{−C}e^{3V/(8t)}.

*𝔄.* Re(A₁/τ) = (V/2)·Im τ/|τ|² ≤ (V/2)·4t/(16t²) = V/(8t), so |S·e^{nτ}| ≤ C·J′^{3/2}·e^{3V/(8t)}; the length of 𝔄 is at most 8πt.

So the difference is O(t^{−C}e^{(V/2−κ₃)/t}) = O(n^C·e^{(1 − 2κ₃/V)√(Vn)}), because 1/t_n = 2(n/V)^{1/2}; W\* − W_{J′} is the real part of (1 + i) times it. Any c₂ with (1 − 2κ₃/V)·√V < c₂ < √V will do. ∎

**Theorem 223 (Conjecture 1 with cut series; proved, given Theorem 222 and Corollary 73 (a) of v210).** For every 0 < κ ≤ κ\* there is c < √V such that

    OE(n) = (2/√5)^{1/2}·Σ_{j<J(n)} a_j·(A₀/n)^{(j+1)/2}·I_{j+1}(2√(A₀n)) + (−1)ⁿ·Re[(1 + i)·(2/√3)^{1/2}·Σ_{j<J′(n)} b_j·(A₁/n)^{(j+1)/2}·I_{j+1}(2√(A₁n))] + O(e^{c√n}),

with J(n) = ⌊0.26·(4n/V)^{1/2}⌋ and J′(n) = ⌊κ·(4n/V)^{1/2}⌋.

*Proof.* Corollary 73 (a) of v210: OE(n) = M_{J(n)}(n) + (−1)ⁿW\*(n) + O(e^{0.994√n}); Theorem 222; c = max(0.994, c₂). ∎

*Remarks.*

1. **Against the note.** Conjecture 1 there: OE(n) = M(n) + (−1)ⁿ·W(n) + O(e^{c√n}) for some c < √Cl₂, with the two series "in the sense of optimal truncation". Theorem 223 is this statement with the cuts J(n), J′(n) named, both below the smallest terms of the series (from the numerical rates of v45 and v48, a_{j+1}/a_j ≈ −j/3.95 and |b_{j+1}/b_j| ≈ 0.986·j, these are near j ≈ 3.95·(n/A₀)^{1/2} = 5.6·√n and j ≈ (2n/V)^{1/2}/0.986 = 1.4·√n). The second clause of the conjecture, "for every c > √Cl₂/2 by Conjecture 3", is not touched: the c of the theorem is close to √V (0.994 from v210 already), and the next terms, of the roots of unity of order 4 with the rate √V/2, are not reached.
2. **The coefficients.** a_j, b_j are the coefficients of the asymptotic expansions of g₁ and g_i, computed by the recipe (R) of v190; that they equal the coefficients α_j, β_j of the formal derivation of the note (v45) is checked exactly for j ≤ 20 in v190 and proved for all j in v213 (Theorem 226). This is an identity between two formal procedures and does not affect the theorem.
3. **Explicit constants (done in v212: J′(n) = ⌊√n/4⌋ and c = 0.994, Theorems 224, 225 there).** κ\* depends on 𝗌₀ and σ₁, which are obtained here from the inverse function theorem and from continuity. They could be made explicit as in Lemma P240 of v210: the nearest obstruction for the inverse of Φ_i is the point u = −π/2 (z = 1), where |A₁ − Φ_i| = |π²/24 + iV/2| = 0.653. Not done; nothing depends on it.
4. **Lemma P247 (a)** is the first bound for the growth of the b_j: at most K·j!·ρ_i^{−j}. Numerically |b_{j+1}/b_j| ≈ 0.986·j (v45).

---

## 6. Numerics

`psi_star/v211/minus.py`, 3 checks, 4 seconds; numpy and mpmath. It illustrates the lemmas; no step of the proofs rests on it.

| part | what | result |
|---|---|---|
| A | A₁ − Φ_i(x) = (3/8)(x − x₀)² + i·(non-negative) at 46 real x | holds |
| A | the angles of Lemma P245 (c) for σ₁ = 0.2, 0.05, 0.01 | 2α⁻ = 0.667, 0.587, 0.550; 2α⁺ = 0.428, 0.472, 0.499 (π/6 = 0.524, π/5 = 0.628); (3/8)δ² = 0.157, 0.042, 0.0085 |
| A | 𝔟_i(0)Γ(½)/(2π)^{1/2} = (2/√3)^{1/2} | 1.074569931824 |
| B | Lemma P246 with σ₁ = 0.2 at seven τ, 0 ≤ σ ≤ 3: g_i(τ)(2πτ)^{1/2}e^{−τ/8}e^{−A₁/τ} (series with 45 digits) against the integrals over the piece | differences 2.8·10⁻⁶ to 1.8·10⁻², between 0.008 and 0.09 times e^{−0.8σ₁ϰ}; without the double integral 1.0·10⁻³ to 2.1·10⁻² |

For σ₁ = 0.2 the angle 2α⁻ exceeds π/5, so this σ₁ is larger than the proof allows; the test in part B shows the formula of Lemma P246 at work there nevertheless (the bound of Lemma P245 (d) is not sharp).

**What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| the arcs of Lemma P245 (d) with the exact range 0 ≤ 2α ≤ π/2 of the real axis | at 2α = π/2 and θ = 0 the factor cos(2α − θ) is 0: no gain | σ₁ is taken small, so that 2α^± ≤ π/5 |
| the path of steepest descent for the product itself | for 𝗌 > 0 it lies in \|z\| > 1, where Lemma P238 of v210 fails | the model 𝔪 is moved, not the product (Remark after Lemma P246) |
| Lemma P238 on \|z\| = 1 with the integral over [0, ∞) | the kernel has poles on the path, at s = πn(2πk − arg z)·(±1) | the integral is cut at s = 1 and the rest is bounded on \|z\| = e^{−t/2} by 8e^{−ϰ} |

---

## 7. Open

1. The check by the second instance. The points to look at: Lemma P244 (b) (the cut at s = 1 and the bound 1/(2t) for the kernel); the change of path in Lemma P246 (that 𝔪 is analytic on U, and the bounds on the arcs for all 0 ≤ σ ≤ λ); the use of the proof of Lemma P243 in Lemma P247.
2. Explicit κ\* and c (Remark 3): done in v212. A larger c-gap: the exponent of v210 for the main series (0.994 against √V = 1.0074) is now the weaker of the two.
3. a_j = α_j, b_j = β_j for all j (done in v213); the true rates.
4. Conjecture 2 of the note (the sums c(n), v192) with the remainder (−1)ⁿV₁(n): the same method at q = −1 with the factor θ₄; and the roots of unity of higher order (Conjecture 3), where the first step would be the next term, of the rate √V/2, in Theorem 223.

## Scripts

`psi_star/v211/minus.py` with `run_log.txt` (3 checks, 4 seconds); `psi_star/v211/README.md`.
