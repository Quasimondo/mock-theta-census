# Mock theta search: addendum v212 (the odd-even partitions: Conjecture 1 with explicit cuts and an explicit error, OE(n) = M_J(n) + (−1)ⁿ·W_{J′}(n) + O(e^{0.994√n}) with J = ⌊0.5162·√n⌋, J′ = ⌊√n/4⌋; the parity series against its arc integral up to O(e^{0.907√n}); |b_j| ≤ K·j!·0.28^{−j}; a probe of the equality of the two recipes for the coefficients)

Session of 11 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v211.md`. Task: explicit constants κ and c in Theorems 222 and 223 of v211 (v211 §7 item 2), and a short look at the equality a_j = α_j, b_j = β_j for all j.

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v212/check_v212.py`, own code (python-flint ball arithmetic, mpmath); nothing from `explicit.py` or `probe_formal.py`; 3 seconds). The proofs of **Lemmas P248, P249, P250** and **Theorems 224, 225** were read; no gap (Lemma P250 lists correctly what the proofs of v211 use of U, 𝗌₀, σ₁, ρ_i). Tested: **Lemma P248** in ball arithmetic: arb's principal Li₂ agrees with mpmath at four points of G_i (two with |z| > 1, where the branch matters); min |f_i| = 0.3866 on the boundary of G_i (40 700 points), winding number [2.0000000 ± 3·10⁻¹²]; the bounds 0.091 ≤ |1 − e^{iû}| ≤ 3.63 and |f_i′| ≤ 3.77 < 6 (sampled 1.58); π/2 − 1.42 = 0.150796 and π·0.1507 > 0.4 (*24 Dec 2026:* my check printed this rounded to 0.1508 and so missed that the text's bound 0.1508 was rounded up; the Lean formalisation found it, now 0.1507 in the lemma); **Lemma P249**: x⁻ = −1.170830807, x⁺ = 0.172992335 by bisection with certified signs (brackets 3·10⁻¹⁴), 2α⁻ = 0.66737, 2α⁺ = 0.42794, δ = 0.64723, κ₀ = 0.15709 = σ₁cos 2α⁻; (b) min cos(2α − θ)/cos θ = cos 2α⁻ (attained); (c) on a grid of x outside (x⁻, x⁺) and σ in [0, λ]; **Theorem 224**: the constants 3.5, κ = √V/8, 0.662, 0.827, 0.4408, max 𝒢 = 0.4328 at σ = 2, 𝒢(1) = 0.3682, 0.2595, 0.45V = 0.4567, 3V/8, 0.9√V = 0.9067, J′ = ⌊√n/4⌋; and, from the numbers of my check of v211, the observed exponents of W\* − W_{J′} (at most 0.51) and of OE − M_J − (−1)ⁿW_{J′} (at most 0.36) for n ≤ 2501 lie below 0.9067 and 0.994 (**Theorem 225**). **Observation M85** is tested for all orders with my check of v213 (Corollary 74 there).

Labels: **proved** (a complete argument is written here), **proved (computer-assisted)** (finitely many inequalities verified by ball arithmetic at grid points, with Lipschitz constants proved here; `psi_star/v212/explicit.py`, part C), **proved, given …**, **verified**, **derivation** (a plan with steps that are not written as proofs).

Notation. As in v211 and v210: τ = t(1 + iσ), ϰ = Re(1/τ) = 1/(t(1 + σ²)), θ = arg τ; V = Cl₂(π/3), λ = √15, t_n = (V/(4n))^{1/2}; Φ_i(u) = −u²/2 + Li₂(i·e^{iu})/2, x₀ = −π/6, A₁ = iV/2, f_i = A₁ − Φ_i; g_i, b_j, W\*(n), W_J(n), M_J(n), ρ̂_i, E_i, 𝔐_J as there. The constants fixed here:

    G_i = {u: −1.42 < Re u < 0.55, −1.1 < Im u < 1.0},    σ₁ = 0.2,    𝗌₁ = (2σ₁)^{1/2},    ρ_i = 0.28,    ρ_G = 0.30,    s₁ = 0.4,
    κ = √V/8 = 0.12593,    J′(n) = ⌊κ/t_n⌋ = ⌊√n/4⌋,    J(n) = ⌊0.26/t_n⌋ = ⌊0.5162·√n⌋.

---

## 0. Summary

1. **Lemma P248 (the inverse of Φ_i; computer-assisted; §1).** |f_i| > 0.30 on the boundary of G_i, and x₀ is the only zero of f_i in G_i; so the coordinate 𝗌 with Φ_i = A₁ − 𝗌²/2 has an analytic inverse u(𝗌) on the disc |𝗌|²/2 < 0.30, with values in G_i. G_i has the distance 0.1507 from the point u = −π/2 (z = 1), so ρ̂_i and E_i are analytic and bounded on Ḡ_i × {|s| ≤ 0.4}.
2. **Lemma P249 (the real axis; computer-assisted; §1).** For σ₁ = 0.2: x⁻ = −1.170831, x⁺ = 0.172992, 2α⁻ = 0.66737, 2α⁺ = 0.42794, δ = x₀ − x⁻ = 0.64723, and κ₀ := (3/8)δ² = σ₁·cos(2α⁻) = 0.15709. On the two arcs and on the real axis outside (x⁻, x⁺) the gain is e^{−κ₀ϰ}, for all 0 ≤ σ ≤ λ.
3. **Lemma P250 (§2).** Lemmas P246 and P247 of v211 with these constants: g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}[∫₀^{0.2} e^{−σ/τ}σ^{−1/2}𝔟_i(σ)dσ + O(t^{−C}e^{−κ₀ϰ})] for 0 ≤ σ ≤ λ, 𝔟_i analytic and bounded in |σ| ≤ 0.28, and |b_j| ≤ K·j!·0.28^{−j}.
4. **Theorem 224 (§3).** W\*(n) = W_{⌊√n/4⌋}(n) + O(n^C·e^{0.9·√V·√n}), and 0.9·√V = 0.9067.
5. **Theorem 225 (§3).** OE(n) = M_{J(n)}(n) + (−1)ⁿ·W_{J′(n)}(n) + O(e^{0.994√n}), J(n) = ⌊0.5162·√n⌋, J′(n) = ⌊√n/4⌋; √V = 1.00744. The error is that of v210 for the main series. *(Stress round 26a, 24 Dec 2026: against exact OE(n) at 23 values of n from 10³ to 10⁵ the error has log|E|/√n = 0.288, 0.420, 0.473 at n = 10³, 10⁴, 10⁵, slowly rising, apparently towards about ½; so the bound e^{0.994√n} holds with a wide margin (|E|/e^{0.994√n} ≤ 2·10⁻¹⁰). The arc integrals of Theorems 221, 222, 224 behave alike (exponents ≤ 0.47 and ≤ 0.66).)*
6. **Observation M85 (the two recipes; §4).** The formal recipe of v45, by which the coefficients α_j, β_j of the note are defined, gives for A = 0 (where the sum is an infinite product by Euler) exactly the known expansion of the product: verified to the order 8 at three rational points. With it the equality a_j = α_j, b_j = β_j for all j is reduced, in a plan that is not a proof, to this statement for all orders; a way to prove it is sketched. Both the observation for all orders and the equality are proved in v213 (Corollary 74 and Theorem 226 there), by another route: the recipe of v45 is justified for real s, where the terms are positive.

---

## 1. Lemmas P248 and P249

**Lemma P248 (proved (computer-assisted): part C1 of the script).**

- (a) f_i is analytic on a neighbourhood of Ḡ_i, |f_i′| ≤ 6 there, |f_i| > ρ_G = 0.30 on the boundary of G_i, and x₀ is the only zero of f_i in G_i, a double zero.
- (b) There is an analytic 𝗌 on G_i with 𝗌²/2 = f_i, 𝗌(x₀) = 0, 𝗌′(x₀) = (√3/2)^{1/2}e^{iπ/12}; it maps a subdomain of G_i one-to-one onto the disc |𝗌| < (2ρ_G)^{1/2}; the inverse u(𝗌) is analytic there, Φ_i(u(𝗌)) = A₁ − 𝗌²/2, u(𝗌) ∈ G_i. Every point u of G_i with |f_i(u)| < ρ_G is u(𝗌(u)).
- (c) |u + π/2| ≥ 0.1507 on Ḡ_i. Hence ρ̂_i and E_i are analytic on a neighbourhood of Ḡ_i × {|s| ≤ 0.4} and bounded there.

*Proof.* (a) With û = u + π/2, i·e^{iu} = e^{iû}, and on Ḡ_i: 0.1507 ≤ Re û ≤ 2.1208, |Im û| ≤ 1.1. Li₂(e^{iû}) is analytic for 0 < Re û < 2π (the cut of Li₂ is e^{iû} ∈ [1, ∞), that is Re û ∈ 2πℤ, Im û ≤ 0), and the principal branch is the continuation from Im û > 0. f_i′ = u + (i/2)·log(1 − e^{iû}), with 1 − e^{iû} = −2i·sin(û/2)·e^{iû/2}: on Ḡ_i, |e^{iû/2}| ∈ [e^{−0.5}, e^{0.55}], |sin(û/2)|² = sin²(Re û/2) + sinh²(Im û/2) ∈ [sin²(0.0753), sin²(1.0604) + sinh²(0.55)], so 0.091 ≤ |1 − e^{iû}| ≤ 3.7; the imaginary part of the logarithm is −π/2 + arg sin(û/2) + Re û/2 with |arg sin(û/2)| < π/2 (the real part of sin(û/2) is positive), so it lies in (−π, 1.07). Hence |log(1 − e^{iû})| ≤ (2.4² + π²)^{1/2} < 4, and |f_i′| ≤ (1.42² + 1.1²)^{1/2} + 2 < 6. Part C1: at the 40 700 points of spacing 2·10⁻⁴ on the boundary the smallest value of |f_i| is 0.3866, so |f_i| ≥ 0.3866 − 6·10⁻⁴ on the boundary; consecutive values differ by at most 0.0012; the winding number of f_i is 2 (enclosure [2.0000000 ± 3·10⁻¹²]). f_i(x₀) = f_i′(x₀) = 0 and f_i″(x₀) = (√3/2)e^{iπ/6} ≠ 0 (v189, Lemma P187 (a)).

(b) As Lemma P240 (b) of v210: f_i/(u − x₀)² has no zero on the simply connected G_i, 𝗌 = (u − x₀)(2f_i/(u − x₀)²)^{1/2}, and the argument principle on the boundary, where |𝗌| > (2ρ_G)^{1/2}. The last sentence: 𝗌(u) lies in the disc, and u(𝗌(u)) and u are two points of G_i with the same value of 𝗌.

(c) Re(u + π/2) ≥ π/2 − 1.42 = 0.150796 > 0.1507. For u ∈ Ḡ_i the nearest point of 2πℤ to û is 0, so π·dist(û, 2πℤ) ≥ 0.4737 > 0.4; Lemmas P238 (b) and P239 (a) of v210. ∎ *(Corrected 24 Dec 2026 by Claude Opus 5.5, after the Lean formalisation `n71_b_P248_c`: the printed bound was 0.1508, but π/2 − 1.42 = 0.150796 < 0.1508; with 0.1507 every step holds, since π·0.1507 = 0.4734 > 0.4 and 2·sin(0.0753)·e^{−0.5} = 0.0913 ≥ 0.091. The same rounding is corrected in v218 and v219.)*

**Lemma P249 (proved (computer-assisted): part C2 of the script; given Lemma P245 (b) of v211).** Let σ₁ = 0.2.

- (a) There are exactly two real points x⁻ < x₀ < x⁺ in (−π/2, 7π/6) with |f_i(x^±)| = σ₁: x⁻ = −1.170830807…, x⁺ = 0.172992335…. Both lie in G_i. With 2α^± = arg f_i(x^±): 2α⁻ = 0.66737…, 2α⁺ = 0.42794…, and 𝗌(x⁺) = 𝗌₁e^{iα⁺}, 𝗌(x⁻) = −𝗌₁e^{iα⁻}. δ := x₀ − x⁻ = 0.64723… < x⁺ − x₀, and κ₀ := (3/8)δ² = σ₁·cos(2α⁻) = 0.15709….
- (b) For 𝗌 = ±𝗌₁e^{iα} with 0 ≤ α ≤ α^± and 0 ≤ σ ≤ λ: Re((Φ_i(u(𝗌)) − A₁)/τ) ≤ −κ₀ϰ.
- (c) For real x outside (x⁻, x⁺) and 0 ≤ σ ≤ λ: Re(Φ_i(x)/τ) ≤ Re(A₁/τ) − κ₀ϰ.

*Proof.* (a) By Lemma P245 (b) of v211, |f_i(x)| increases strictly with |x − x₀| on the interval, from 0, and f_i(x) = (3/8)(x − x₀)² + (i/2)(V − Cl₂(x + π/2)) lies in the closed first quadrant. Part C2 brackets each of the two points in an interval of length 10⁻¹² by bisection, with the comparisons |f_i| ≶ σ₁ certified in ball arithmetic, and encloses the arguments. The real part of f_i(x⁻) is (3/8)δ² and equals σ₁cos(2α⁻). The signs of 𝗌(x^±) are those of Lemma P245 (c) of v211: 𝗌(x)² = 2f_i(x) has its argument in [0, π/2], 𝗌(x) is continuous without zero on each side of x₀, and near x₀ it is (x − x₀)(√3/2)^{1/2}e^{iπ/12}(1 + o(1)).

(b) As in Lemma P245 (d) of v211: the left side is −σ₁ϰ·cos(2α − θ)/cos θ. If 2α ≤ 2θ the quotient is at least 1 ≥ cos(2α⁻). Otherwise 0 ≤ θ < α and 0 < 2α − θ ≤ 2α ≤ 2α⁻ < π/2 (α⁺ < α⁻), so the quotient is at least cos(2α⁻). In both cases the left side is at most −σ₁cos(2α⁻)ϰ.

(c) Lemma P245 (e) of v211 with min(x⁺ − x₀, x₀ − x⁻) = δ. ∎

---

## 2. Lemma P250

Define a_i(𝗌), ã_i, ẽ_i and 𝔟_i as in v211 §3, with the inverse u(𝗌) of Lemma P248.

**Lemma P250 (proved, given Lemmas P248, P249 and the proofs of Lemmas P244, P246, P247 of v211).**

- (a) 𝔟_i is analytic and bounded on |σ| ≤ ρ_i = 0.28.
- (b) For 0 < t ≤ t₀ and 0 ≤ σ ≤ λ: g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}·[∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟_i(σ)dσ + ε], |ε| ≤ C·t^{−C}·e^{−κ₀ϰ}.
- (c) |b_j| ≤ K·j!·ρ_i^{−j} for all j, and for 0 ≤ σ ≤ λ and all J ≥ 1: |g_i(τ) − (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J} b_jτ^j| ≤ C·t^{−C}·|e^{A₁/τ}|·(e^{−κ₀ϰ} + J·𝔐_J(ϰ)), 𝔐_J(ϰ) the largest value of Γ(j + ½)(ρ_iϰ)^{−j} for j between min(J, 0.9σ₁ϰ) and J.

*Proof.* The proofs of v211 used of the set U, of 𝗌₀, σ₁ and ρ_i only the following, which hold now with Ḡ_i in the place of U and the cut s₁ = 0.4 in the place of 1.

- *Lemma P244 of v211.* ρ̂_i and E_i are analytic and bounded on Ḡ_i × {|s| ≤ s₁} (Lemma P248 (c)); the rest of the Laplace integral beyond s₁ is at most 8e^{−s₁ϰ} on Im u = t/2, and the rest of the exponential at most C·e^{−s₁ϰ}, by the same two estimates. So the bracket is 1 + ∫₀^{s₁} e^{−s/τ}E_i ds + η with |η| ≤ C·e^{−0.4ϰ}.
- *(a).* For |σ| ≤ ρ_i and 0 ≤ ϑ ≤ 1: |ϑσ| ≤ 0.28 < ρ_G, so u(±(2ϑσ)^{1/2}) ∈ G_i, and |(1 − ϑ)σ| ≤ 0.28 < s₁.
- *The far part* of the line: Lemma P249 (c). *The near part:* the segment from x⁻ + it/2 to x⁺ + it/2 lies in G_i, and |Φ_i′| ≤ 6 on Ḡ_i. *The path for the model 𝔪:* the images under u(·) of the two arcs of |𝗌| = 𝗌₁ and of [−𝗌₁, 𝗌₁] lie in G_i (σ₁ < ρ_G), their end points on the real axis are x^± (Lemmas P248 (b), P249 (a)), and 𝔪 is analytic on a neighbourhood of Ḡ_i, which is simply connected. On the arcs and the vertical pieces the gain is e^{−κ₀ϰ} (Lemma P249 (b)). *The double integral:* σ₁ ≤ s₁, so the part r + s ≤ σ₁ lies in s ≤ s₁, and the part r + s > σ₁ is at most C·e^{−σ₁ϰ}/ϰ.
- The exponents are κ₀ (far part, arcs, vertical pieces), s₁ = 0.4 and σ₁ = 0.2; the smallest is κ₀ = 0.15709. This is (b).
- *(c)* is the proof of Lemma P247 of v211 (that of Lemma P243 of v210) with these constants; 1/(1 − σ₁/ρ_i) = 3.5. ∎

---

## 3. Theorems 224 and 225

**Theorem 224 (proved, given Lemma P250, and Lemma P189 (a), (b) of v189).** With J′ = J′(n) = ⌊√n/4⌋:

    W\*(n) = W_{J′}(n) + O(n^C·e^{0.9·√V·√n}),        0.9·√V = 0.90670.

*Proof.* As for Theorem 222 of v211, with t = t_n, κ = √V/8 (so that κ/t_n = √n/4), S(τ) = (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J′} b_jτ^j, the segment 𝔖 and the arc 𝔄. On both paths |τ| ≤ 4t, so j|τ| ≤ 4κ for j < J′, and 4κ/(eρ_i) = 0.662 < 1: Σ_{j<J′} |b_j||τ|^j ≤ C·J′^{3/2}. An exponent x below means a bound C·t^{−C}·e^{x/t} for the integrand including |e^{nτ}| ≤ e^{V/(4t)}; and |e^{A₁/τ}| = e^{Vσ/(2t(1+σ²))}.

*𝔖, 0 ≤ σ ≤ 2 (Lemma P250 (c)).* The term e^{−κ₀ϰ}: x = V/4 + (Vσ/2 − κ₀)/(1 + σ²) ≤ V/4 + ((κ₀² + V²/4)^{1/2} − κ₀)/2 = 0.4408 (the maximum of (aσ − g)/(1 + σ²) over σ is ((g² + a²)^{1/2} − g)/2). The term with 𝔐_{J′}: the maximum is at an end point (logarithmic convexity). At j = 0.9σ₁ϰ: Γ(j + ½)(ρ_iϰ)^{−j} ≤ C·(0.9σ₁/(eρ_i))^{0.9σ₁ϰ} = C·e^{−0.2595ϰ}, smaller than e^{−κ₀ϰ}. At j = J′: at most C·(J′/(eρ_iϰ))^{J′}, and J′/(ρ_iϰ) ≤ κ(1 + σ²)/ρ_i with κ(1 + σ²)/(eρ_i) ≤ 5κ/(eρ_i) = 0.827 < 1 for σ ≤ 2, so it is at most C·(κ(1 + σ²)/(eρ_i))^{κ/t−1}: x = 𝒢(σ) := V/4 + Vσ/(2(1 + σ²)) + κ·(ln(κ(1 + σ²)/ρ_i) − 1). On [0, 2], |𝒢′| ≤ V/2 + κ ≤ 0.64, and the largest value of 𝒢 on a grid of spacing 10⁻⁴ is 0.4328 (at σ = 2; 𝒢(1) = 0.3682): x ≤ 0.4329.

*𝔖, 2 ≤ σ ≤ λ.* |g_i| ≤ C·|e^{A₁/τ}| (Lemma P189 (a) of v189) and |S| ≤ C·J′^{3/2}·|e^{A₁/τ}|; σ/(1 + σ²) decreases for σ ≥ 1: x ≤ V/4 + V/5 = 0.45·V = 0.4567.

*𝔖, −λ ≤ σ ≤ 0, and 𝔄.* As in Theorem 222 of v211: x = 3V/8 = 0.3806.

The largest exponent is 0.45·V, and e^{0.45V/t_n} = e^{0.9√V·√n} because 1/t_n = 2(n/V)^{1/2}. ∎

**Theorem 225 (Conjecture 1 with explicit cuts; proved, given Theorem 224 and Corollary 73 (a) of v210).**

    OE(n) = (2/√5)^{1/2}·Σ_{j<⌊0.5162√n⌋} a_j·(A₀/n)^{(j+1)/2}·I_{j+1}(2√(A₀n)) + (−1)ⁿ·Re[(1 + i)·(2/√3)^{1/2}·Σ_{j<⌊√n/4⌋} b_j·(A₁/n)^{(j+1)/2}·I_{j+1}(2√(A₁n))] + O(e^{0.994√n}),

with A₀ = π²/20, A₁ = i·Cl₂(π/3)/2, and √(Cl₂(π/3)) = 1.00744. (The first cut is J(n) = ⌊0.26·(4n/V)^{1/2}⌋; 0.26·2/√V = 0.51615.)

*Proof.* Corollary 73 (a) of v210 and Theorem 224; n^C·e^{0.9067√n} ≤ C·e^{0.994√n}. ∎

*Remarks.*

1. **Where the error now comes from.** 0.994 is the bound of v210 for the main series (c₁ = √V/2 + A₀/√V = 0.99355), which comes from bounding g₁ and its cut series one by one at |σ| = 1 (v210, Remark 3 to Theorem 221). The parity series contributes 0.907, the minor arcs 0.912 (v189). The true next terms have the rate √V/2 = 0.504.
2. **Other cuts for W.** The proof uses of κ only 4κ/(eρ_i) < 1, 5κ/(eρ_i) < 1 and the value of 𝒢; smaller κ work as well (the gain at σ = 1 is κ(1 + ln(ρ_i/(2κ))), positive for all 0 < κ < eρ_i/2). Not written out.
3. **The disc could be larger.** The certified minimum of |f_i| on the boundary of G_i is 0.386, and the obstruction is at 0.653 (v211, Remark 3); ρ_i = 0.28 was chosen with s₁ = 0.4 < π·0.1507. Nothing in Theorem 225 would improve.

---

## 4. Observation M85: the two recipes

The coefficients α_j, β_j of the note are defined by the formal recipe of v45 (`psi_star/v45/formal.py`): in F_s(e^{−h}) = Σ_m s^m·Q^{Am²/2+Bm}/(Q; Q)_m, Q = e^{−h}, the summand is expanded with the series of Lemma P191 of v190, the sum over m is replaced by an integral, and the integral is expanded at the saddle. The coefficients a_j, b_j of the theorems are those of the recipe (R) of v190: the same for the integral of Lemma P184 of v189. They agree for j ≤ 20 (v190), and for every j by Theorem 226 of v213.

**Observation M85 (verified here exactly, to the order 8, at s = 1/3, 3/4, 1/6; proved, given Lemma P252 of v213: Corollary 74 there).** For A = 0 and B = 0 the coefficients a₁, a₂, … of the recipe of v45 are those of exp(Σ_{k≥1} B_{2k}·h^{2k−1}·Li_{2−2k}(s)/(2k)!), that is of the expansion e^{Li₂(s)/h}·(1 − s)^{−1/2}·exp(Σ_k …) of the product 1/(s; Q)_∞ = Σ_m s^m/(Q; Q)_m (Euler).

`psi_star/v212/probe_formal.py`: a₁ = 1/24, a₂ = 1/1152, a₃ = −859/414720 at s = 1/3, and all eight coefficients agree at the three points.

**Why this is the point (derivation; not a proof).** e^{−τm²/2} is exactly a Gaussian integral over u (the proof of Lemma P184), so the sum of the note is Σ_m ∫ du e^{−u²/(2τ)}·(z·e^{iu})^m/(Q; Q)_m. The recipe (R) sums over m first, exactly, by Euler, and then expands the integral over u. The recipe of v45 integrates over u first, exactly, and then replaces the sum over m by an integral and expands it. If "replace the sum over m by an integral and expand at the saddle" gives, for the inner sum Σ_m w^m/(Q; Q)_m alone, the expansion of its exact value 1/(w; Q)_∞, as formal series in τ with coefficients analytic in w (this is Observation M85 for all orders and all w), then both recipes are the two iterated expansions of one formal double integral at a non-degenerate critical point, and these agree (the formal version of Fubini's theorem for Gaussian expansions; **classical**, not written out here).

**A way to prove Observation M85 for all orders (derivation).** Let 𝒢(w) be the formal expansion of ∫ w^m/(Q; Q)_m dm. (1) From (1 − Q^m)/(Q; Q)_m = 1/(Q; Q)_{m−1} and the invariance of a formal saddle-point expansion under the shift m ↦ m − 1: 𝒢(w) − 𝒢(wQ) = w·𝒢(w), the equation of 𝒫(w) = 1/(w; Q)_∞. (2) So the quotient ℛ = 𝒢/𝒫, a formal power series in τ with coefficients r_j(w) (the exponential factors agree: the saddle value is Li₂(w)/(2τ)), satisfies ℛ(w·e^{−2τ}) = ℛ(w); comparing powers of τ gives r_j′ = 0 for all j one after the other, so ℛ does not depend on w. (3) The constant series is found at one place, for instance in the limit w → −∞, where Li_{−n}(w) → 0 for n ≥ 1 and Li₂(w) is a quadratic polynomial in log(−w) up to Li₂(1/w), so that the integral over m becomes Gaussian in the limit. Step (3) was not carried out, and v213 does not need it (it proves M85 from the positivity of the terms for 0 < s < 1); M85 at three points and v190 for j ≤ 20 say that the constant is 1 to the orders tested.

---

## 5. Numerics

`psi_star/v212/explicit.py`, 3 checks, 1 second; `probe_formal.py`, 3 checks.

| part | what | result |
|---|---|---|
| C1 | boundary of G_i: min \|f_i\| at 40 700 points; winding number | 0.3866; [2.0000000 ± 3·10⁻¹²] |
| C2 | x⁻, x⁺ (intervals of length 10⁻¹²); 2α⁻, 2α⁺; δ; κ₀ | −1.170830807, 0.172992335; 0.66737, 0.42794; 0.64723; 0.15709 |
| D | exponents of Theorem 224 | 0.4408, 0.4329, 0.4567 = 0.45V, 0.3806; V/2 = 0.5075 |
| probe | Observation M85 | 8 coefficients at 3 points, exact |

The formula of Lemma P250 (b) with σ₁ = 0.2 is the one tested numerically in v211 (part B of `psi_star/v211/minus.py`: differences between 0.008 and 0.09 times e^{−0.8σ₁ϰ} at seven τ; 0.8σ₁ = 0.16 against κ₀ = 0.157).

**What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| the remainder with the cut J′ = κ/t on the whole range 0 ≤ σ ≤ λ | 𝒢(λ) = 0.499, just below V/2 = 0.5075 | for σ ≥ 2 the function and the cut series are bounded one by one (0.45V) |
| a scan of the preimage of the disc \|f_i\| ≤ 0.4 with 60 directions and 400 steps (mpmath) | did not finish in two minutes | 24 directions and 60 steps for the choice of G_i; the certified check uses python-flint (1 second) |

---

## 6. Open

1. The check by the second instance (with v210 and v211).
2. Observation M85 for all orders (§4, step (3)), and with it a_j = α_j, b_j = β_j for all j; the formal Fubini step written out. Done in v213 by another route (Corollary 74, Theorem 226 there); the formal Fubini step is not used.
3. A smaller error in Theorem 225: the estimate of v210 at |σ| = 1 (0.989 is within reach by its Remark 3; anything below about 0.91 needs the minor arcs of v189 and the roots of order 4).
4. Conjectures 2 and 3 of the note.

## Scripts

`psi_star/v212/explicit.py` with `run_log.txt` (3 checks, 1 second; python-flint, numpy); `psi_star/v212/probe_formal.py` with `probe_log.txt` (imports `../v45/formal.py`); `psi_star/v212/README.md`.
