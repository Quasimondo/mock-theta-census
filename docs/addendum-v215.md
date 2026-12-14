# Mock theta search: addendum v215 (the odd-even partitions at the fourth roots of unity: an exact integral with a product in the base −Q; the expansion of 𝒪(i·e^{−τ}) to every order in a sector, with error bounds; on the radius 𝒪(i·e^{−t}) = (3(2 − √3))^{−1/4}·e^{−iCl₂/(8t)} + i·(3(2 + √3))^{−1/4}·e^{iCl₂/(8t)} + O(t))

Session of 11 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v214.md`. Task: the expansion of 𝒪 at q = ±i with error bounds, by the method of v189 and v190 (needed for the clause "every c > √Cl₂/2" of Conjecture 1 of the note and for the remainder in Conjecture 2).

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v215/check_v215.py`, own code (mpmath; the recipe (R₄) in ball arithmetic with python-flint acb_poly); nothing from `fourth.py`; 99 seconds). The proofs of **Lemmas P256 to P259**, **Theorem 227** and **Corollary 77** were read; no gap. Tested: **Lemma P256** (a) for m < 400, (b) the decomposition and (d) the conjugations at three τ (relative 10⁻³⁰), (c) the integral at two (c, τ); **Lemma P257** (a), and (b), (c): with the logarithm of the product summed factor by factor, R⁽⁴⁾_K is the term K times 1 + r with |r| ≤ 0.40|τ| (K ≤ 3, four w, two of them ±e^{iπ/6} on the unit circle, σ = 0, 1, −2, t = 0.004, 0.002); **Lemma P258** on a grid (the largest (Re Φ⁽⁴⁾ − s·Im Φ⁽⁴⁾)/(1 + s²) is 0.0021, against V/32 = 0.0317); **the recipe (R₄)** implemented anew from §4: b^±_1, b^±_2 as in the table, d⁺₀ = i(3(2 + √3))^{−1/4} and d⁻₀ = (3(2 − √3))^{−1/4} to 10⁻⁵⁰, and d^±_j/d^±_0 for j = 1, 2, 3 equal the closed forms of v48 §3 to 5·10⁻⁶⁰ (the upper sign belongs to +iV/8); **Lemma P259** (a): (G_c e^{−iV/(8τ)}/𝔠_± − Σ_{j<J} b_jτ^j)/(b_Jτ^J) = 1 + r, |r| ≤ 32|τ|, c = ±z, σ = 0, 0.5, 1, 2, 3.8, t = 0.02, 0.01, J ≤ 4; (b): t·log|G_c| ≤ −0.024 at σ < 0; **Corollary 77**: the error after J ≤ 5 terms is 0.30 to 0.82 times the next terms (t = 0.04, 0.02, 0.01), 𝒪(i·e^{−0.01}) = 0.9882079 + 0.4192325i; **Theorem 227** (a) at σ = 1. My slips: the logarithm of the product (w; −Q)_∞ was first taken as the principal logarithm of the whole product, which differs by multiples of 2πi on the unit circle; and the closed forms were first compared at 40 digits.

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified**, **literature**.

Notation. 𝒪(q) = Σ_{m≥0} q^{m(m+1)/2}/(q²; q²)_m = Σ OE(n)qⁿ. q = i·e^{−τ}, Q = e^{−2τ}, τ = t(1 + iσ), t > 0; 𝒮 = {τ: |σ| ≤ λ}, λ = √15; V = Cl₂(π/3); z = e^{iπ/4}. For |c| = 1

    G_c(τ) = Σ_{m≥0} c^m·e^{−τm(m+1)/2}/(−Q; −Q)_m.

Φ_i(u) = −u²/2 + Li₂(i·e^{iu})/2 is the potential of v189, and Φ⁽⁴⁾(u) = ¼·Φ_i(2u) = −u²/2 + Li₂(i·e^{2iu})/8. R(z, τ) and R_K(z, τ) are the remainders of Lemma P185 (b) of v189 and Lemma P191 of v190. C denotes constants that may change from line to line.

---

## 0. Summary

1. **Lemma P256 (proved; §1).** i^{m(m+1)/2} is z^{3m} for even m and z^{m+1} for odd m. So 𝒪(i·e^{−τ}) = ½·[z·G_z + G_{z³} − z·G_{−z} + G_{−z³}], and each G_c is an exact integral: G_c(τ) = (2πτ)^{−1/2}·∫_ℝ e^{−u²/(2τ)}/(c·e^{−τ/2+iu}; −Q)_∞ du. The characters c = ±1, whose saddles would give the larger exponential e^{π²/(80τ)}, do not occur.
2. **Lemma P257 (the product in the base −Q; proved, given Lemma P185 of v189 and Lemma P191 of v190; §2).** 1/(w; −Q)_∞ = (−w; Q²)_∞/((w; Q²)_∞·(−w; Q)_∞), so log(1/(w; −Q)_∞) = Li₂(w²)/(8τ) − ½·log(1 − w) + (Bernoulli terms) + (remainder), with the bounds of the earlier lemmas, on |w| ≤ 1 away from ±1. No new estimate of a product is needed.
3. **Lemma P258 (the exponent; proved, given Lemma P187 of v189; §3).** The exponent is Φ⁽⁴⁾(u) = ¼Φ_i(2u): the saddle is at u = −π/12 with the value iV/8, and the inequalities of v189 carry over with the constants divided by 4.
4. **Lemma P259 (the four functions in the sector; proved; §4).** For c = ±z and 0 ≤ σ ≤ λ: G_c(τ) = e^{iV/(8τ)}·𝔠_±·(Σ_{j<J} b^±_jτ^j + O(|τ|^J)) for every J, with coefficients given by a recipe (R₄) in ℚ(i, √3); for −λ ≤ σ ≤ 0: |G_c(τ)| ≤ C·t^{−C}·e^{V/(32t)}. G_{z³} and G_{−z³} are the mirror images.
5. **Theorem 227 (proved; §5).** For 0 ≤ σ ≤ λ: 𝒪(i·e^{−τ}) = e^{iV/(8τ)}·(Σ_{j<J} d⁺_jτ^j + O(|τ|^J)) + O(t^{−C}·e^{V/(32t)}), and for −λ ≤ σ ≤ 0 the same with e^{−iV/(8τ)} and d⁻_j. **Corollary 77:** on the radius, for every J,

       𝒪(i·e^{−t}) = e^{iV/(8t)}·Σ_{j<J} d⁺_j t^j + e^{−iV/(8t)}·Σ_{j<J} d⁻_j t^j + O(t^J),        d⁺₀ = i·(3(2 + √3))^{−1/4},    d⁻₀ = (3(2 − √3))^{−1/4};

   in particular 𝒪 is bounded on the radius at q = ±i, and oscillates with the two frequencies ±V/(8t).
6. **The coefficients are those of v48 (verified to 10⁻⁵⁸ for j ≤ 3).** d^±_j/d^±_0 for j = 1, 2, 3 are the closed forms of v48 §3 (N = 4), which v48 had from the formal method and identified, for j ≤ 2, with the coefficients that Folsom, Males, Rolen and Storzer publish for v₁ at fourth roots. So the formal expansion of v48 at q = i is a theorem to every order, with the coefficients of the recipe (R₄).
7. **Checks (`psi_star/v215/fourth.py`, 40 seconds, 10 checks).** The decomposition and the integral; the product formula with K = 1, 2, 3; the inequalities on grids; the closed forms; Lemma P259 for J ≤ 5 at σ = 0, 0.5, 1, 2, 3.8; Corollary 77 for J ≤ 5 at t = 0.04, 0.02, 0.01.
8. **What is not done.** Nothing about the coefficients OE(n): the contribution of q = ±i is of the size e^{(√V/2)·√n}, below the proved error O(e^{0.994√n}) of Theorem 225 (v212), so it cannot be isolated yet. The circle away from q = ±1, ±i at this accuracy; the series P of Conjecture 2; other roots of unity (§7).

---

## 1. The decomposition and the integral

**Lemma P256 (proved).** (a) For integers m ≥ 0: i^{m(m+1)/2} = z^{3m} if m is even, and = z^{m+1} if m is odd.

(b) For Re τ > 0: 𝒪(i·e^{−τ}) = ½·[z·G_z(τ) + G_{z³}(τ) − z·G_{−z}(τ) + G_{−z³}(τ)].

(c) For Re τ > 0 and |c| = 1: G_c(τ) = (2πτ)^{−1/2}·∫_ℝ e^{−u²/(2τ)}/(c·e^{−τ/2+iu}; −Q)_∞ du, and with ũ = u + iτ/2: G_c(τ) = (2πτ)^{−1/2}·e^{τ/8}·∫_{ℝ+iτ/2} e^{iũ/2}·e^{−ũ²/(2τ)}/(c·e^{iũ}; −Q)_∞ dũ.

(d) G_{c̄}(τ̄) is the complex conjugate of G_c(τ); z̄³ = −z and −z̄³ = z, so G_{z³}(τ) = conj G_{−z}(τ̄) and G_{−z³}(τ) = conj G_z(τ̄). Also 𝒪(−i·e^{−τ}) = conj 𝒪(i·e^{−τ̄}).

*Proof.* (a) m = 2k: i^{k(2k+1)} = (−1)^k·i^k = (−i)^k = z^{6k}. m = 2k + 1: i^{(2k+1)(k+1)} = i^{2k²+3k+1} = (−1)^k·(−i)^k·i = i^{k+1} = z^{2k+2}. (b) With q = i·e^{−τ}: q² = −Q and q^{m(m+1)/2} = i^{m(m+1)/2}·e^{−τm(m+1)/2}. By (a) the coefficient is ½(z^{3m} + (−z³)^m) + ½·z·(z^m − (−z)^m). (c) The proof of Lemma P184 of v189 with the base −Q: c^m·e^{−τm(m+1)/2} = e^{−τm²/2}·ζ^m with ζ = c·e^{−τ/2}, e^{−τm²/2} = (2πτ)^{−1/2}∫e^{−u²/(2τ)+imu}du, the sum and the integral may be exchanged because |ζe^{iu}| = e^{−t/2} < 1 and |(−Q; −Q)_m| ≥ (|Q|; |Q|)_∞ > 0, and Σ_m x^m/(−Q; −Q)_m = 1/(x; −Q)_∞ for |x| < 1 (Euler). The second form as in the remark after Lemma P184. (d) The coefficients of the series are conjugated; OE(n) is real. ∎

**Remark.** The eight characters of ℤ/8 that could occur in i^{m(m+1)/2} reduce to the four with c² = ±i. For c = ±1 the same analysis would give a saddle with the real value π²/80 = ¼·π²/20, larger than every value met below; their absence is what makes 𝒪 bounded on the radius at q = i.

---

## 2. The product in the base −Q

**Lemma P257 (proved, given Lemma P185 of v189 and Lemma P191 of v190).** Let τ ∈ 𝒮 and Q = e^{−2τ}.

(a) For all w: (w; −Q)_∞ = (w; Q²)_∞·(−wQ; Q²)_∞ and (−w; Q)_∞ = (−w; Q²)_∞·(−wQ; Q²)_∞; hence 1/(w; −Q)_∞ = (−w; Q²)_∞/((w; Q²)_∞·(−w; Q)_∞).

(b) For |w| ≤ 1, w ≠ ±1:

    log(1/(w; −Q)_∞) = Li₂(w²)/(8τ) − ½·log(1 − w) + R⁽⁴⁾(w, τ),        R⁽⁴⁾(w, τ) = R(w, 2τ) + R(−w, τ) − R(−w, 2τ),

with |R⁽⁴⁾(w, τ)| ≤ C for |w| ≤ e^{−t/2}, and |R⁽⁴⁾(w, τ)| ≤ C·|τ|·(1/|1 − w| + 1/|1 + w|) for |w| ≤ 1.

(c) Let K ≥ 1, 0 < δ₀ ≤ 1, |τ| ≤ 1/(8K), |w| ≤ 1, |1 − w| ≥ δ₀, |1 + w| ≥ δ₀. Then

    R⁽⁴⁾(w, τ) = Σ_{k=1}^{K−1} (B_{2k}/(2k)!)·[(4τ)^{2k−1}·Li_{2−2k}(w) − (4^{2k−1} − 2^{2k−1})·τ^{2k−1}·Li_{2−2k}(−w)] + R⁽⁴⁾_K(w, τ),        |R⁽⁴⁾_K| ≤ C·|τ|^{2K−1}/δ₀^{2K−1}.

(d) For |w| = e^{−t/2}: log|1/(w; −Q)_∞| ≤ S(t, π − 2tσ), with the function S of Lemma P185 (a) of v189.

*Proof.* (a) (−Q)^n is Q^n for even n and −Q^n for odd n. (b) 2τ ∈ 𝒮, so Lemma P185 (b) of v189 applies to the three pairs (w, 2τ), (−w, τ), (−w, 2τ) (the bases Q², Q, Q²). The main terms are Li₂(w)/(4τ) + Li₂(−w)/(2τ) − Li₂(−w)/(4τ) = (Li₂(w) + Li₂(−w))/(4τ) = Li₂(w²)/(8τ) (the duplication formula, **classical**), and −½log(1 − w) − ½log(1 + w) + ½log(1 + w). The second bound is the second bound of that lemma, three times. The first: for R(−w, τ) it is the first bound of the lemma; for R(±w, 2τ) = Σ_m (±w)^m·r(4mτ)/m its proof applies as it stands (|r(y)| ≤ C·min(|y|, 1) gives Σ_m e^{−mt/2}|r(4mτ)|/m ≤ 4C + C·Σ_{m>1/|τ|} e^{−mt/2}/m, bounded as there). (c) Lemma P191 of v190 for the three pairs, with |2τ| ≤ 1/(4K). (d) Lemma P185 (a) of v189 for the base −Q = e^{−2t+i(π−2tσ)}. ∎

*Check* (script, part B). R⁽⁴⁾_K divided by the term with k = K is 1 + r with |r| ≤ 0.37·|τ| for K = 1, 2, 3 at four points w (two of them ±e^{iπ/6} on the unit circle), σ = 0, 1, 3.8, −2, t = 0.002, 0.001. At σ = 3.8 and t = 0.004 a term beyond all orders is still visible on the unit circle, as in the check of Lemma P191 in v190.

---

## 3. The exponent

**Lemma P258 (proved, given Lemma P187 of v189).** (a) For real u: Re Φ⁽⁴⁾(u) ≤ −(3/8)(u + π/12)², with equality for −π/4 ≤ u ≤ 3π/4; Im Φ⁽⁴⁾(u) = Cl₂(2u + π/2)/8, so |Im Φ⁽⁴⁾(u)| ≤ V/8. Φ⁽⁴⁾(−π/12) = iV/8, Φ⁽⁴⁾′(−π/12) = 0, Φ⁽⁴⁾″(−π/12) = −(√3/2)·e^{iπ/6}.

(b) For real u and 0 ≤ s ≤ λ: Re Φ⁽⁴⁾(u) − s·Im Φ⁽⁴⁾(u) ≤ (1 + s²)·V/32.

*Proof.* Φ⁽⁴⁾(u) = ¼Φ_i(2u), Φ⁽⁴⁾′(u) = ½Φ_i′(2u), Φ⁽⁴⁾″(u) = Φ_i″(2u); Lemma P187 (a), (b) of v189 at 2u, with (3/8)(2u + π/6)²/4 = (3/8)(u + π/12)². ∎

For c = ±z: c² = i, so Li₂((c·e^{iu})²)/8 − u²/2 = Φ⁽⁴⁾(u). On the interval of equality w = c·e^{iu} runs through half of the unit circle, from ±1 to ∓1.

---

## 4. The four functions in the sector

**The recipe (R₄).** For w₀ with w₀² ≠ 1 let Φ″ = −1 − w₀²/(2(1 − w₀²)) and

    S₄(X, τ) = (1/τ)·Σ_{m≥3} 2^{m−3}·Li_{2−m}(w₀²)·X^m/m! + X/2 + ½·Σ_{m≥1} Li_{1−m}(w₀)·X^m/m! + τ/8
             + Σ_{k≥1} (B_{2k}/(2k)!)·Σ_{m≥0} [(4τ)^{2k−1}·Li_{2−2k−m}(w₀) − (4^{2k−1} − 2^{2k−1})·τ^{2k−1}·Li_{2−2k−m}(−w₀)]·X^m/m!.

c⁽⁴⁾_j(w₀) is the coefficient of τ^j in ⟨e^{S₄(X,τ)}⟩, with ⟨X^{2m}⟩ = (2m − 1)!!·(τ/Φ″)^m and ⟨X^{2m+1}⟩ = 0 (X of the weight ½, τ of the weight 1, as in the recipe (R) of v190). c⁽⁴⁾_0 = 1 and c⁽⁴⁾_j(w₀) ∈ ℚ(w₀). Put

    w_± = ±e^{iπ/6},        b^±_j = c⁽⁴⁾_j(w_±) ∈ ℚ(i, √3),        𝔠_± = (2/√3)^{1/2}·e^{−iπ/8}·(1 − w_±)^{−1/2}    (principal root; Re(1 − w_±) > 0).

**Lemma P259 (proved, given Lemmas P256, P257, P258 and Lemma P190 of v190).** Let c = ±z. For every J ≥ 1 there are t₀, C such that for τ = t(1 + iσ), 0 < t ≤ t₀:

(a) for 0 ≤ σ ≤ λ: G_c(τ) = e^{iV/(8τ)}·𝔠_±·(Σ_{j<J} b^±_j·τ^j + ε), |ε| ≤ C|τ|^J; here |e^{iV/(8τ)}| = exp(σV/(8t(1 + σ²)));

(b) for −λ ≤ σ ≤ 0: |G_c(τ)| ≤ C·t^{−C}·e^{V/(32t)}.

*Proof.* It is the proof of Lemma P189 (a), (b) of v189 and of Lemma P192 (a) of v190, with Lemma P257 in the place of Lemmas P185 and P191, and Lemma P258 in the place of Lemma P187.

*A general bound.* In the first integral of Lemma P256 (c) put ζ = c·e^{−τ/2+iu} = e^{−t/2}·c·e^{iu′}, u′ = u − tσ/2. By Lemma P257 (b) the integrand is exp((−u²/2 + Li₂(ζ²)/8)/τ)·(1 − ζ)^{−1/2}·e^{R⁽⁴⁾}, with |1 − ζ|^{−1/2} ≤ 2t^{−1/2} and |e^{R⁽⁴⁾}| ≤ C. Further |Li₂(ζ²) − Li₂(i·e^{2iu′})| ≤ Σ_k (1 − e^{−kt})/k² ≤ C·t(1 + log(1/t)), and −u²/2 = −u′²/2 − u′tσ/2 − t²σ²/8 with |tσ/τ| ≤ λ. So

    |G_c(τ)| ≤ C·t^{−C}·∫_ℝ exp(Re(Φ⁽⁴⁾(u′)/τ) + λ|u′|) du′,        Re(Φ⁽⁴⁾/τ) = (Re Φ⁽⁴⁾ + σ·Im Φ⁽⁴⁾)/(t(1 + σ²)).        (★₄)

(b) From (★₄): Lemma P258 (b) with s = −σ for |u′| ≤ 8; for |u′| ≥ 8, by Lemma P258 (a), Re Φ⁽⁴⁾ − s·Im Φ⁽⁴⁾ ≤ −(3/8)(u′ + π/12)² + λV/8 ≤ −u′²/8.

(a) Use the second form of Lemma P256 (c): G_c(τ) = (2πτ)^{−1/2}·e^{τ/8}·∫_ℓ A(ũ, τ)·e^{Φ⁽⁴⁾(ũ)/τ}dũ, ℓ = ℝ + iτ/2, A = e^{iũ/2}·(1 − w)^{−1/2}·e^{R⁽⁴⁾(w,τ)}, w = c·e^{iũ}; on ℓ, |w| = e^{−t/2}. The integrand is analytic in ũ where |w| ≤ 1, w ≠ 1 (the zeros of (w; −Q)_∞ are 1 and points outside the closed unit disc), and it has this form where also w ≠ −1. Let ũ₀ = −π/12 and δ = ¼. Replace the part of ℓ over |Re ũ − ũ₀| ≤ δ by the two vertical segments down to the real axis and the real interval I = [ũ₀ − δ, ũ₀ + δ]. On I and on the segments |w| ≤ 1 and arg(±w) ∈ [π/6 − ¼, π/6 + ¼], so |1 − w| ≥ ¼ and |1 + w| ≥ ¼. By Lemma P257 (c) with 2K − 1 ≥ J: A(ũ, τ) = Σ_{k<J} 𝔞_k(ũ)τ^k + O(|τ|^J) uniformly there, with functions 𝔞_k analytic near ũ₀ (products of e^{iũ/2}(1 − w)^{−1/2} with polynomials in the Li_{2−2k}(±w)).

On I, by Lemma P258 (a) and σ ≥ 0: Re((Φ⁽⁴⁾(v) − iV/8)/τ) = (Re Φ⁽⁴⁾(v) + σ(Im Φ⁽⁴⁾(v) − V/8))/(t(1 + σ²)) ≤ −(3/8)(v − ũ₀)²/(16t) ≤ −(3/128)(v − ũ₀)²/|τ|. Lemma P190 of v190 applies with κ = 3/128, β = −Φ⁽⁴⁾″(ũ₀) = (√3/2)e^{iπ/6}, and gives ∫_I = e^{iV/(8τ)}·(2πτ/β)^{1/2}·(Σ_{j<J} c̃_jτ^j + O(|τ|^J)).

On the two segments |Φ⁽⁴⁾(ũ) − Φ⁽⁴⁾(Re ũ)| ≤ Ct, so the integrand is at most C·|e^{iV/(8τ)}|·e^{−3δ²/(128t)}, on a length t/2. On the rest of ℓ the bound that led to (★₄), with Im Φ⁽⁴⁾ ≤ V/8, σ ≥ 0 and Lemma P258 (a), gives at most C·t^{−C}·|e^{iV/(8τ)}|·exp(−(3/8)(u′ − ũ₀)²/(16t) + λ|u′|) with |u′ − ũ₀| ≥ δ; its integral is O(t^{−C}e^{−c/t})·|e^{iV/(8τ)}|.

*The constant and the recipe.* w₀ = c·e^{iũ₀} = ±z·e^{−iπ/12} = w_±. With ũ = ũ₀ + v and X = iv: w = w₀e^X and w² = w₀²e^{2X}, so Φ⁽⁴⁾(ũ₀ + v) − Φ⁽⁴⁾(ũ₀) = Φ″v²/2 + (1/8)·Σ_{m≥3} Li_{2−m}(w₀²)(2X)^m/m!, Φ″ = −1 − ½·Li₀(w₀²); e^{iũ/2} = e^{iũ₀/2}e^{X/2}; (1 − w)^{−1/2} = (1 − w₀)^{−1/2}·exp(½Σ_{m≥1} Li_{1−m}(w₀)X^m/m!); and the terms of Lemma P257 (c) are expanded by Li_n(±w₀e^X) = Σ_m Li_{n−m}(±w₀)X^m/m!. With the factor e^{τ/8} the formal integrand of Lemma P190 is c̃₀·e^{S₄(X,τ)}, c̃₀ = e^{iũ₀/2}(1 − w₀)^{−1/2}, and ⟨v^{2m}⟩ = (2m − 1)!!(τ/β)^m becomes ⟨X^{2m}⟩ = (2m − 1)!!(τ/Φ″)^m. So c̃_j = c̃₀·c⁽⁴⁾_j(w_±), and the constant is (2πτ)^{−1/2}(2πτ/β)^{1/2}·c̃₀ = β^{−1/2}·e^{−iπ/24}·(1 − w_±)^{−1/2} = (2/√3)^{1/2}·e^{−iπ/12}·e^{−iπ/24}·(1 − w_±)^{−1/2} = 𝔠_±. ∎

*Check* (script, part E). (a): (G_c·e^{−iV/(8τ)}/𝔠_± − Σ_{j<J} b^±_jτ^j)/(b^±_Jτ^J) = 1 + r with |r| ≤ 42·|τ| for J = 1, …, 5, c = ±z, σ = 0, 0.5, 1, 2, 3.8, t = 0.02, 0.01. (b): at σ = −0.3, −1, −2, −3.8 and t = 0.02, 0.01, 0.005 the largest value of t·log|G_c| is −0.024, against V/32 = 0.032: the bound holds with room; it is not sharp.

---

## 5. The theorem

Let

    d⁺_j = (z/2)·(𝔠₊·b⁺_j − 𝔠₋·b⁻_j),        d⁻_j = ½·conj(𝔠₊·b⁺_j + 𝔠₋·b⁻_j).

**Theorem 227 (the odd-even partitions at q = i; proved, given Lemmas P256 and P259).** For every J ≥ 1 there are t₀, C such that for τ = t(1 + iσ), 0 < t ≤ t₀:

(a) for 0 ≤ σ ≤ λ: 𝒪(i·e^{−τ}) = e^{iV/(8τ)}·(Σ_{j<J} d⁺_j·τ^j + ε) + 𝔈, with |ε| ≤ C|τ|^J and |𝔈| ≤ C·t^{−C}·e^{V/(32t)} (v217, Theorem 230 (b): e^{0.035/(4t)});

(b) for −λ ≤ σ ≤ 0: 𝒪(i·e^{−τ}) = e^{−iV/(8τ)}·(Σ_{j<J} d⁻_j·τ^j + ε) + 𝔈, with the same bounds;

(c) 𝒪(−i·e^{−τ}) = conj 𝒪(i·e^{−τ̄}).

*Proof.* (a) By Lemma P256 (b), (d): 𝒪(i·e^{−τ}) = (z/2)(G_z(τ) − G_{−z}(τ)) + ½·conj(G_{−z}(τ̄) + G_z(τ̄)). Lemma P259 (a) for the first bracket; τ̄ has −λ ≤ σ ≤ 0, so Lemma P259 (b) for the second. (b) Now τ̄ has σ ≥ 0: Lemma P259 (a) at τ̄ gives conj G_c(τ̄) = e^{−iV/(8τ)}·conj(𝔠_±)·(Σ conj(b^±_j)τ^j + O(|τ|^J)), and Lemma P259 (b) bounds the first bracket. (c) Lemma P256 (d). ∎

In (a) the first term is the larger one where σ/(1 + σ²) > ¼, that is for 2 − √3 < σ < 2 + √3; at σ = 1, the direction that matters for the coefficients, it is e^{V/(16t)} against e^{V/(32t)}.

**Corollary 77 (on the radius; proved).** For every J ≥ 1, as t → 0+:

    𝒪(i·e^{−t}) = e^{iV/(8t)}·Σ_{j<J} d⁺_j·t^j + e^{−iV/(8t)}·Σ_{j<J} d⁻_j·t^j + O(t^J),

with d⁺₀ = i·(3(2 + √3))^{−1/4} = 0.5466795·i and d⁻₀ = (3(2 − √3))^{−1/4} = 1.0561037.

*Proof.* At σ = 0 both brackets in the proof of Theorem 227 are in the range of Lemma P259 (a). The constants: with s = sin(π/12), c = cos(π/12): 1 − e^{iπ/6} = 2s·e^{−5πi/12}, 1 + e^{iπ/6} = 2c·e^{iπ/12}, 2s·2c = 1 and (2s)² = 2 − √3. So 𝔠₊ = (2/√3)^{1/2}(2s)^{−1/2}e^{iπ/12} and 𝔠₋ = (2/√3)^{1/2}(2s)^{1/2}e^{−iπ/6}. Then d⁺₀ = ½(2/√3)^{1/2}·[(2s)^{−1/2}e^{iπ/3} − (2s)^{1/2}e^{iπ/12}]; its real part is (2s)^{−1/2}(½ − 2sc) = 0, and its imaginary part (2s)^{−1/2}(√3/2 − 2s²) = (2s)^{−1/2}(√3 − 1), so d⁺₀ = (i/2)(2/√3)^{1/2}(√3 − 1)(2 − √3)^{−1/4}, and |d⁺₀|⁴ = (√3 − 1)⁴/(12(2 − √3)) = (2 − √3)/3 = 1/(3(2 + √3)). And d⁻₀ = ½(2/√3)^{1/2}·[(2s)^{−1/2}e^{−iπ/12} + (2s)^{1/2}e^{iπ/6}]; the imaginary part is (2s)^{−1/2}(−s + s) = 0 and the real part (2s)^{−1/2}(c + √3·s) = (2s)^{−1/2}·√2, so d⁻₀ = 3^{−1/4}(2 − √3)^{−1/4}. ∎

*Check* (script, parts D, F). The closed forms to 10⁻⁵⁰. |𝒪(i·e^{−t}) − (the two sums with J terms)| is between 0.30 and 0.82 times (|d⁺_J| + |d⁻_J|)·t^J for J = 1, …, 5 and t = 0.04, 0.02, 0.01. For instance 𝒪(i·e^{−0.01}) = 0.988208 + 0.419232i, and the two leading terms give 0.982797 + 0.415875i.

**The coefficients of v48 (verified).** v48 §3 gives, from the formal expansion and by PSLQ, for N = 4: c₁/c₀ = −(1/3 ± 77√3/216)·i, c₂/c₀ = −89449/31104 ∓ 647√3/648, c₃/c₀ = (1281421/93312 ± 1342779241√3/100776960)·i for the exponents ±iV/8. The numbers d^±_j/d^±_0 of the recipe (R₄) agree with them to 2·10⁻⁵⁸ (script, part D). By v48 the first two are the coefficients that Folsom, Males, Rolen and Storzer (arXiv:2305.16654, Theorem 1.2) publish for v₁(q) = Σ q^{m(m+1)/2}/(−q²; q²)_m at the fourth roots of unity, with z = −w, and the constants are their 2γ^∓ (**literature**, as recorded in v47 and v48; not reread here).

---

## 6. Numerics

| quantity | value | where |
|---|---|---|
| decomposition of 𝒪(i·e^{−τ}), three τ | relative 9·10⁻⁵⁸ | part A |
| the integral of Lemma P256 (c), two (c, τ) | relative 3·10⁻²³ | part A |
| R⁽⁴⁾_K against the next term, K ≤ 3 | deviation ≤ 0.37·\|τ\| | part B |
| largest (Re Φ⁽⁴⁾ − s·Im Φ⁽⁴⁾)/(1 + s²) on the grid | 0.0018 (V/32 = 0.0317) | part C |
| b⁺₁, b⁺₂ | 0.1220085 − 0.4954356i, −2.2428075 − 0.6329962i | part D |
| b⁻₁, b⁻₂ | −0.4553418 − 0.1621022i, −0.5134296 + 2.3623741i | part D |
| d⁺₀, d⁻₀ | 0.54667951372141658847·i, 1.0561037220133307251 | part D |
| Lemma P259 (a), J ≤ 5 | deviation ≤ 42·\|τ\| | part E |
| Corollary 77, J ≤ 5 | error 0.30 to 0.82 times the next terms | part F |

---

## 7. Remarks and open items

1. **What this is in the note.** The expansion at the roots of order 4 was derived formally in v48 (and found numerically before by the second instance, stress test round 4b). It is now proved on the radius and in the sector |σ| ≤ √15 to every order. It is the first proved expansion of 𝒪 at a root of unity where 𝒪 stays bounded.

2. **The coefficients OE(n) (not done).** By the circle method the two exponentials at q = ±i would contribute terms of the size e^{(√V/2)·√n} = e^{0.5037√n} (the terms Z₄(n) of v48 §6). To isolate them one needs (i) the two main series cut with an error below that size, where Theorem 225 has 0.994; (ii) a bound for 𝒪 on the rest of the circle below e^{V/(16t)} (v217, Theorem 230: e^{π²/(180t)} outside sectors of the width √224·t at ±1 and √15·t at ±i). For (ii) the majorant of Lemma P186 of v189 is not enough: at roots of order 3 and 6 of q it gives π²/(108t) = 0.091/t, above V/(16t) = 0.063/t, so these roots need the saddle point treatment too (done in v216: Corollary 80 there); from the order 8 on (π²/(192t) = 0.051/t) the majorant suffices.

3. **Conjecture 2.** For c(n), the coefficients of θ₄·𝒪, the main series at q = 1 is absent, and (i) is the cut of the tetrahedron series with an error below e^{(√V/2)√n}; this needs a rate of about 0.36 to 0.49 in the remainder bound of v212 (0.28 there). With Theorem 227 and the theorem of Folsom, Males, Rolen and Storzer the remainder would then be (−1)ⁿV₁(n) up to a relative error O(n^{−J/2}), not yet the statement of the conjecture, which needs the series P itself at q = ±i.

4. **Other roots of unity (the orders 3 and 6 are done in v216).** The same steps apply at q = ζ·e^{−τ} for a root ζ of order N: ζ^{m(m+1)/2} is a finite sum of characters, the base is ζ²Q, and (w; ζ²Q)_∞ is a product of N′ products in the base Q^{N′} (N′ the order of ζ²), each covered by Lemma P191 after the splitting of Lemma P257 (a). The exponent is a multiple of Φ₁ or Φ_i at a rescaled argument. Not carried out.

5. **What did not work, or needed care.**

| what | test and outcome | what it means |
|---|---|---|
| the eight characters of ℤ/8 | the coefficients of c = ±1 and of all even powers of z vanish (Lemma P256 (a)) | without this the terms e^{π²/(80τ)} would have to cancel by hand |
| the product formula at σ = 3.8, t = 0.004, w on the unit circle | deviation 82 times the next term for K = 3; at t = 0.002 it is 0.003 | a term beyond all orders at the edge of the sector, as in v190; the check uses t ≤ 0.002 |
| the bound (b) of Lemma P259 | the computed \|G_c\| for σ < 0 is exponentially small, not of the size e^{V/(32t)} | (b) is not sharp; presumably the expansion (a) continues to some σ < 0; v217 (Lemma P266) improves V/32 to 0.035/4 |

6. **For the second instance.** Lemma P256 (a), (b); that R(±w, 2τ) is bounded on |w| = e^{−t/2} (the proof of Lemma P257 (b)); the recipe (R₄) against the proof; the closed forms of d^±₀.

---

## Scripts

`psi_star/v215/fourth.py` with `run_log.txt` (10 checks, 40 seconds; mpmath); `psi_star/v215/README.md`.
