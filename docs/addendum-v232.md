# Mock theta search: addendum v232 (the odd-even partitions: Conjecture 1 with the sharp exponent. OE(n) = M_J(n) + (−1)ⁿW_J(n) + F₄(n) + O(n^{−5/4}e^{(√V/2)√n}) with J = ⌊√n/2⌋ and an explicit term F₄ of the fourth roots of unity of the size n^{−3/4}e^{(√V/2)√n}; so the conjecture holds with c = √V/2 and with no smaller c. The new step: the path of steepest descent at q = 1 is a graph over the real axis, which gives the Laplace form with the full gain for every direction of τ without a computer-assisted step)

Session of 16 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v231.md`. Task: Conjecture 1 of the note (`docs/odd-even-partitions-note-v4.md`) with every c > √Cl₂/2; the plan of v230 §5.

**Independent check** (Claude Opus, 16 Dec 2026, `psi_star/v232/check_v232.py`, own code from the text, nothing from `sharp.py`; the α_j, β_j from my own `recipe_ball` of `psi_star/v214/check_v214.py` at 700 bits; mpmath, python-flint; 2 minutes; 25 checks, all passed; output `run_log_check_v232.txt`). I read **Lemma P303**, **Lemma P304**, **Lemma P305**, **Theorem 243** and **Corollary 97** with the eight points of §7 item 5, and found no gap: (i) ∂ Im Φ/∂y = Re Φ′ = −x + ½arg(1 − z) with −π/2 < arg(1 − z) ≤ 0 for 0 < x < π, so Im Φ(x + iy) ≤ ½Cl₂(x) − xy, which gives one zero and y ≤ Cl₂(x)/(2x); (ii) u(𝗌) of v210 is a zero of Im Φ with 0 < Re u < π, so on the graph (the other zeros in the strip are on the imaginary axis); (iii) on Ω′ = {Im u > 0, |Im s| < π·Im u} every term of ρ̂ has |ze^{±is/(πn)}| < 1, so 𝔟 is analytic in a complex neighbourhood of (0, γ₀] and agrees with the continuation of Theorem 240 of v230 on (0, 0.26), hence on (0, γ₀]; (iv) on all of Γ, Im u ≥ y₃ > 0, and the bracket of Lemma P239 (b) is at most exp(C(1 + Λ²)t); the essential point, |e^{Φ/τ}| = e^{Φϰ} ≤ 1 on Γ₁^± because Φ is real there, holds for every σ; (v) γ₀ = A₀ < ρ₁, and the term e^{A₀ϰ}e^{−γ₀ϰ} is 1; (vi) on the arcs of radius √10·t, Re(A₀/τ + nτ) = (A₀/r₁ + nr₁)cos θ, and n − J/r₁ = 0.0236/t²; (vii) the closed contours at ±i (the lower ray where Re(iV/(8τ)) = V·Im τ/(8|τ|²) ≤ 0) and the Gaussian bound V/(8t) − V(1 − σ)²/(256t), which I checked on a grid of 0 ≤ σ ≤ √15; (viii) a₊² + a₋² = 3^{−1/2}((2 − √3)^{1/2} + (2 + √3)^{1/2}) = √2, and the amplitude of the bracket of Corollary 97 (a) is (a₊² + a₋²)^{1/2} for both parities of n. I recomputed every exponent of the proof of Theorem 243; for the J-term I took the maximum over m² ∈ [1, 10] (0.08595, at σ = 0; the function A₀/m² + κ_J ln m² has its minimum inside, at m² = A₀/κ_J). Tested with my own code: Lemma P303 (the sign of Re Φ′ + x on a grid with y = 0 included; one sign change of Im Φ in y; Φ real and decreasing on the graph at 299 points; the ends log φ, A₀, −13π²/24; y ≤ Cl₂(x)/(2x); y₃ = 0.0407535; H ≤ h ≤ h(2.8) = 0.031657 on the exit line to x = 42.7; the tail inequality for Λ = √224; u(𝗌) continued by Newton from u₀ lies on the graph to 10⁻³³); Lemma P305: |g₁|/e^{A₀ϰ} between 0.935 and 0.970 at sixteen new τ (σ up to ±14.9), and |g₁ − S_J| far below the bound at |σ| ≤ 3; **Theorem 243** at 16 new n (900 to 903, 2500 to 2503, 4900 to 4903, 8100 to 8103; OE(n) exact): the remainder in the unit n^{−5/4}e^{√(Vn)/2} is at most 3.52 and falls to 1.24 at n = 8100, with the period 4 of §7 remark 3; it does not change with the cut J = 25, 35, 45, 50 at n = 8100; **Corollary 97**: |OE − M_J − (−1)ⁿW_J|·n^{3/4}e^{−w} ≤ 0.3958 < 0.40042 at the 16 n, F₄ against its leading form, K₄2^{1/4} = V^{1/4}/√(2π), and the tail exponent 0.29991. My code had no slips that changed a result.

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified**, **numerical**.

Notation. As in v210, v218 and v230. 𝒪(q) = Σ_m q^{m(m+1)/2}/(q²; q²)_m = Σ_n OE(n)qⁿ. V = Cl₂(π/3) = 1.01494, A₀ = π²/20 = 0.49348, A₁ = iV/2, φ = (1 + √5)/2. τ = t(1 + iσ), m = (1 + σ²)^{1/2}, ϰ = Re(1/τ) = 1/(tm²), Q = e^{−2τ}; g₁(τ) = 𝒪(e^{−τ}), g_i(τ) = Σ_m i^m e^{−τm(m+1)/2}/(Q; Q)_m. u = x + iy, z = e^{iu},

    Φ(u) = −u²/2 + Li₂(e^{iu})/2    (Im u ≥ 0),        Φ′(u) = −u − (i/2)·log(1 − e^{iu}),        u₀ = i·log φ,    Φ(u₀) = A₀,
    H(u) = (|Φ(u)| + Re Φ(u))/2,        A(u) = e^{iu/2}(1 − e^{iu})^{−1/2}.

ρ̂, E are the functions of Lemmas P238, P239 of v210; u(𝗌), a(𝗌) = A(u(𝗌))u′(𝗌), ã, ẽ, 𝔟 those of Lemma P240 and §4 of v210; 𝔟 = Σ_j 𝔟_jσ^j. α_j, β_j are the coefficients of the note (v213), B_j(A, n) = (A/n)^{(j+1)/2}·I_{j+1}(2√(An)) = (1/2πi)∮ e^{A/τ+nτ}τ^j dτ,

    M_J(n) = (2/√5)^{1/2}·Σ_{j<J} α_j·B_j(A₀, n),        W_J(n) = Re[(1 + i)·(2/√3)^{1/2}·Σ_{j<J} β_j·B_j(A₁, n)],        a_± = (3(2 ± √3))^{−1/4}.

ρ₁ = 1.95 (Theorem 240 of v230), γ₀ = A₀, x₃ = 14/5, Λ = √224, λ = √15, R = 0.385 (v218). C denotes constants that do not depend on τ, n, j, J (they may depend on Λ).

---

## 0. Summary

1. **Theorem 243 (proved, given the lemmas here and v189 to v230).** With J = J(n) = ⌊√n/2⌋, as n → ∞:

       OE(n) = M_J(n) + (−1)ⁿ·W_J(n) + F₄(n) + O(n^{−5/4}·e^{(√V/2)·√n}),
       F₄(n) = 2·Re{ i^{−n}·[ i·a₊·B₀(iV/8, n) + a₋·B₀(−iV/8, n) ] }
             = (V^{1/4}/(2^{3/4}√π))·n^{−3/4}·e^{√(Vn)/2}·[ a₊·cos(√(Vn)/2 + 5π/8 − πn/2) + a₋·cos(√(Vn)/2 + π/8 + πn/2) ]·(1 + O(n^{−1/2})).

   M_J is the series M of the note cut after J terms (size e^{2√(A₀n)} = e^{1.405√n}), W_J the series W (size e^{√(Vn)}), F₄ the contribution of q = ±i.
2. **Corollary 97 (Conjecture 1).** OE(n) = M(n) + (−1)ⁿW_{J(n)}(n) + O(n^{−3/4}e^{(√V/2)√n}), with M(n) the full (convergent) series or its cut M_J, and limsup |OE(n) − M(n) − (−1)ⁿW_{J(n)}(n)|·n^{3/4}·e^{−(√V/2)√n} = V^{1/4}/√(2π) = 0.40042. So Conjecture 1 of the note holds with c = √V/2 = 0.50372 (with the series W cut at ⌊√n/2⌋ terms) and with no smaller c: the note's "every c > √Cl₂/2" is right and cannot be improved.
3. **Lemma P303 (the geometry at q = 1; proved; §1).** In the half-strip 0 < Re u < π, Im u > 0 the zero set of Im Φ is a graph y = y(x) over the real axis, from u₀ to π; on it Φ decreases from A₀ to −13π²/24. So the two arcs of steepest descent through the saddle are known in closed terms for their whole length, with y(x) ≤ Cl₂(x)/(2x). The reason is one inequality: ∂ Im Φ/∂y = −x + ½·arg(1 − z) ≤ −x.
4. **Lemmas P304, P305 (the Laplace form and the cut series in every direction; §2, §3).** For |σ| ≤ Λ (any fixed Λ):

       g₁(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₀/τ}·[∫₀^{A₀} e^{−σ′/τ}σ′^{−1/2}𝔟(σ′) dσ′ + O(t·e^{−A₀ϰ})] + O(t^{−1/2}·e^{0.032/t}),

   in the place of the gain ¼, the tails e^{0.2445/t} and |σ| ≤ √15 of Lemma P242 of v210. Hence |g₁(τ)| ≤ C·t^{−1/2}·(e^{A₀ϰ} + e^{0.032/t}) for all |σ| ≤ Λ (v217 had the exponent b(σ), above V/16 for |σ| < 8.3), and the cut series with the rate 1.95 of v230.
5. **What changed against the plan of v230 §5.** Steps 1 and 2 there (certified lifts of the arcs up to 0.45, certified tails) are replaced by Lemma P303, which needs no certificate and gives the whole arcs. The other steps are carried out as planned; the sectors at q = −1 and q = ±i are those of Theorem 231 of v218 without the theta function.
6. **Numerics (§6).** At 14 values of n from 400 to 6403: |OE(n) − M_J − (−1)ⁿW_J − F₄|·n^{5/4}·e^{−√(Vn)/2} ≤ 3.3, with a pattern of period 3 in n (corrected 24 Dec 2026 from "period 4", after stress test 23c: at n ≈ 1000 … 4000 the remainder repeats −0.5, −2.9, +3.4, the contribution of the third roots of unity, of size n^{−3/4}e^{2√(A₀n)/3}; it sets the O-constant at moderate n); it does not depend on the cut between 20 and 60 terms at n = 6400. |g₁(τ)| is 0.94 to 0.95 times e^{A₀ϰ} at 12 points with 3 ≤ σ ≤ 14.9.
7. **Not proved.** The remainder below e^{(√V/2)√n} (it needs the series at q = ±i cut as well, as v219 does for θ₄·𝒪, and then the roots of orders 3 and 6). Convergence of the full series W (it needs |β_j| ≤ K·j!·ρ^{−j} with ρ > V/2 = 0.507; proved: 0.385; numerical: 1.015).

---

## 1. The path of steepest descent is a graph

**Lemma P303 (proved).**

(a) For u = x + iy with 0 < x < π and y ≥ 0: ∂ Im Φ/∂y = Re Φ′(u) = −x + ½·arg(1 − e^{iu}) ≤ −x. For every 0 < x < π there is exactly one y = y(x) > 0 with Im Φ(x + iy) = 0, and

    0 < y(x) ≤ Cl₂(x)/(2x) ≤ (π − x)·log 2/(2x).

(b) y is real-analytic on (0, π), y(x) → log φ as x → 0, y(x) → 0 as x → π, and y extends to an even real-analytic function near 0.

(c) Φ_c(x) := Φ(x + iy(x)) is real and strictly decreasing on (0, π), with Φ_c′ = |Φ′|²/Re Φ′ < 0, Φ_c(0⁺) = A₀ and Φ_c(π⁻) = −13π²/24.

(d) So r = A₀ − Φ_c(x) maps (0, π) analytically and one-to-one onto (0, 71π²/120), with analytic inverse x(r). Put u₊(r) = x(r) + i·y(x(r)) and u₋(r) = −conj u₊(r); then Φ(u_±(r)) = A₀ − r. For 0 < r < ρ_G = 0.27: u_±(r) = u(±(2r)^{1/2}), the function of Lemma P240 of v210.

(e) *The exit.* y₃ := y(x₃) < 0.0424 (x₃ = 14/5). For u = x + iy₃ with x ≥ x₃: Re Φ(u) < 0 and

    H(u) ≤ h(x) := (x·y₃ + V/2)²/(4·(x²/2 − y₃²/2 − π²/12)) ≤ h(x₃) < 0.032.

For every Λ there is X_Λ such that for x ≥ X_Λ and |σ| ≤ Λ: t·Re(Φ(x + iy₃)/τ) ≤ −x²/(4(1 + Λ²)).

*Proof.* (a) ∂Φ/∂y = iΦ′, so ∂ Im Φ/∂y = Re Φ′ = −x + ½·Im log(1 − z). With r = e^{−y} ≤ 1: Re(1 − re^{ix}) = 1 − r·cos x > 0 and Im(1 − re^{ix}) = −r·sin x ≤ 0, so −π/2 < arg(1 − z) ≤ 0. Hence Im Φ(x + iy) is strictly decreasing in y, and Im Φ(x + iy) ≤ Im Φ(x) − xy. Im Φ(x) = ½·Im Li₂(e^{ix}) = ½·Cl₂(x) > 0 for 0 < x < π (classical; Li₂ is continuous on the closed disc). So there is exactly one zero y(x), and 0 = Im Φ(x + iy(x)) ≤ ½Cl₂(x) − x·y(x). Cl₂(x) = ∫_x^π log(2·sin(θ/2)) dθ ≤ (π − x)·log 2.

(b) Analytic on (0, π) by the implicit function theorem (∂ Im Φ/∂y ≠ 0). y(x) → 0 at π by (a). Near x = 0: Φ(−ū) = conj Φ(u), so Im Φ is odd in x, and G(x, y) = Im Φ(x + iy)/x is real-analytic and even in x, with G(0, y) = Im Φ′(iy) = −y − ½·log(1 − e^{−y}) =: k(y). k′(y) = −1 − ½e^{−y}/(1 − e^{−y}) < 0, and k(y) = 0 means 1 − e^{−y} = e^{−2y}, that is e^{−y} = 1/φ. So the zero set of G near (0, log φ) is an even analytic graph, and for small x > 0 it is the zero of (a), by uniqueness.

(c) On the graph Im Φ = 0, so Φ_c is real. Φ_c′(x) = Φ′(u)·(1 + iy′(x)) is real; its imaginary part Im Φ′ + y′·Re Φ′ = 0 gives y′ = −Im Φ′/Re Φ′, and then Φ_c′ = Re Φ′ − y′·Im Φ′ = |Φ′|²/Re Φ′, negative by (a) (Re Φ′ ≤ −x < 0; in particular Φ′ ≠ 0). At x → 0: u → u₀, Φ → A₀. At x → π: u → π, Φ(π) = −π²/2 + Li₂(−1)/2 = −13π²/24.

(d) The first sentence is (c); A₀ + 13π²/24 = 71π²/120. Φ(−ū) = conj Φ(u) and Φ(u₊) real give Φ(u₋) = A₀ − r. Let 0 < 𝗌 < (2ρ_G)^{1/2} be real. By Lemma P240 (b) of v210: Φ(u(𝗌)) = A₀ − 𝗌²/2 is real, u(𝗌) ∈ G ⊂ {|x| < 0.8, y > 0}, and Re u(𝗌) > 0. So u(𝗌) is a zero of Im Φ with 0 < x < π, hence on the graph, at the point with Φ_c = A₀ − 𝗌²/2; that is u₊(𝗌²/2). u(−𝗌) = −conj u(𝗌) = u₋(𝗌²/2).

(e) By (a), y₃ ≤ (π − 2.8)·log 2/5.6 < 0.3416·0.6932/5.6 < 0.0424. For |z| ≤ 1: |Li₂(z)| ≤ π²/6, and |Im Li₂(z)| ≤ V (Im Li₂ is harmonic in the disc and continuous on its closure, with the boundary values Cl₂, and |Cl₂| ≤ Cl₂(π/3) = V; classical). So Re Φ(x + iy₃) = −(x² − y₃²)/2 + ½·Re Li₂(z) ≤ −x²/2 + y₃²/2 + π²/12, which is below −3.09 for x ≥ 2.8, and |Im Φ(x + iy₃)| = |−x·y₃ + ½·Im Li₂(z)| ≤ x·y₃ + V/2. For Re Φ < 0: |Φ| + Re Φ = (Im Φ)²/(|Φ| − Re Φ) ≤ (Im Φ)²/(2|Re Φ|), so H ≤ (Im Φ)²/(4|Re Φ|) ≤ h(x). h is decreasing: with h = (ax + b)²/(2x² − c), a = y₃, b = V/2, c = 2y₃² + π²/3, the logarithmic derivative 2a/(ax + b) − 4x/(2x² − c) is negative because 2a(2x² − c) < 4x(ax + b). h increases with y₃, and with y₃ = 0.0424: h(2.8) = (0.11872 + 0.50747)²/(4·(3.92 − 0.0009 − 0.82247)) = 0.39211/12.3867 < 0.0317. Last, t·Re(Φ/τ) = (Re Φ + σ·Im Φ)/(1 + σ²) ≤ (−x²/2 + 0.83 + Λ(0.0424x + 0.51))/(1 + σ²), and the numerator is at most −x²/4 for x ≥ X_Λ := 4Λ + 4. ∎

*Remark.* The zero set of Im Φ in the half-strip |x| < π, y > 0 is the graph, its mirror image, and the imaginary axis, on which Φ(iy) = y²/2 + Li₂(e^{−y})/2 ≥ A₀ (convex, with the minimum at log φ). The saddle u₀ is the crossing point.

---

## 2. The Laplace form in every direction

Let Ω′ = {(u, s) ∈ ℂ²: Im u > 0, |Im s| < π·Im u}. Each term of ρ̂(e^{iu}, s) = Σ_n (2π²n²)^{−1}[y(ze^{is/(πn)}) + y(ze^{−is/(πn)})] is analytic on Ω′ (there |ze^{±is/(πn)}| < 1 for all n ≥ 1) and the series converges uniformly on compact subsets; so ρ̂(e^{iu}, s) and, by the proof of Lemma P239 (a) of v210, E(u, s) are analytic on Ω′ and bounded on compact subsets (Ω′ is convex in s for fixed u).

For real 𝗌 with 0 < 𝗌²/2 < 71π²/120 put u(±𝗌) = u_±(𝗌²/2) (𝗌 > 0) and u(0) = u₀. By Lemma P303 (d) this is the function of v210 for |𝗌| < (2ρ_G)^{1/2} and a real-analytic function of 𝗌 on the whole interval; a, ã, ẽ, 𝔟 are defined by the formulas of v210 §4 for real 0 ≤ r, σ ≤ γ₀ and real s ≥ 0.

**Lemma P304 (proved, given Lemma P303, Lemmas P238 to P242 of v210, Lemma P184 of v189 and Theorem 240 of v230).**

(a) The function 𝔟 so defined on [0, γ₀] is the analytic continuation of the function 𝔟 of Lemma P242 of v210, and 𝔟(σ) = Σ_j 𝔟_jσ^j there, with |𝔟_j| ≤ K_b·ρ₁^{−j}.

(b) For every Λ > 0 there are t₀, C such that for τ = t(1 + iσ), 0 < t ≤ t₀, |σ| ≤ Λ:

    g₁(τ) = (2πτ)^{−1/2}·e^{τ/8}·e^{A₀/τ}·[∫₀^{γ₀} e^{−σ′/τ}·σ′^{−1/2}·𝔟(σ′) dσ′ + ε₁] + ε₂,        |ε₁| ≤ C·t·e^{−γ₀ϰ},    |ε₂| ≤ C·t^{−1/2}·e^{0.032/t}.

*Proof.* (a) ã(r) and ẽ(r, s) are even in 𝗌 = (2r)^{1/2}; near r = 0 they are the analytic functions of v210, and for r in a complex neighbourhood of (0, γ₀] they are analytic because u_±(r) is (Lemma P303 (d)) and E is analytic on Ω′. The points u_±(r), 0 ≤ r ≤ γ₀, form a compact set in Im u > 0. So for σ in a complex neighbourhood of (0, γ₀] the pairs (u_±(ϑσ), (1 − ϑ)σ), 0 ≤ ϑ ≤ 1, lie in a compact subset of Ω′, and 𝔟(σ) = ã(σ) + σ∫₀¹ ϑ^{−1/2}ẽ(ϑσ, (1 − ϑ)σ)dϑ is analytic there. On (0, 0.26) it is the function of v210. By Theorem 240 (b) of v230 that function continues to the disc |σ| < 1.95, where it is bounded with |𝔟_j| ≤ K_bρ₁^{−j}; by the identity theorem the two continuations agree on (0, γ₀] (γ₀ < 1.95).

(b) The proof of Lemma P242 (b) of v210, with another path. As there, g₁(τ) = (2πτ)^{−1/2}e^{τ/8}∫ e^{Φ(u)/τ}A(u)[1 + ∫₀^∞ e^{−s/τ}E(u, s)ds]du over the line Im u = t/2, the integrand is analytic in Im u > 0, and for fixed τ it tends to 0 as |Re u| → ∞ uniformly in t/2 ≤ Im u ≤ 1 (the estimate there with 1 + Λ² in the place of 16). So for small t the line may be replaced by Γ = Γ_L ∪ Γ₁⁻ ∪ Γ₀ ∪ Γ₁⁺ ∪ Γ_R:

    Γ₀ = {u_±(r): 0 ≤ r ≤ γ₀},    Γ₁^± = {u_±(r): γ₀ ≤ r ≤ r₃}  (r₃ = A₀ − Φ_c(x₃)),    Γ_R = {x + iy₃: x ≥ x₃},    Γ_L = −conj Γ_R.

On all of Γ: Im u ≥ y_min > 0 (y is continuous and positive on [0, x₃]; t/2 < y_min is what "small t" means above), so |z| ≤ e^{−y_min}, |A| ≤ (1 − e^{−y_min})^{−1/2}, and by Lemma P239 (b) the bracket is at most exp(C/ϰ) ≤ exp(C(1 + Λ²)t).

*Γ₁^±.* Φ is real and Φ ≤ A₀ − γ₀ = 0, so |e^{Φ/τ}| = e^{Φϰ} ≤ 1; the length is finite. Contribution O(1).

*Γ_R, Γ_L.* By Lemma P241 (a) of v210 (for every real σ: t·Re(Φ/τ) ≤ H) and Lemma P303 (e): |e^{Φ/τ}| ≤ e^{0.032/t} for x ≤ X_Λ and ≤ e^{−x²/(4(1+Λ²)t)} beyond. Contribution C·e^{0.032/t}. Γ_L is the mirror image (H(−ū) = H(u)). With |(2πτ)^{−1/2}e^{τ/8}| ≤ C·t^{−1/2} these two items are ε₂.

*Γ₀.* Φ(u_±(r)) = A₀ − r, and the computation of v210 (the two halves combined, r + s = σ′, r = ϑσ′) gives e^{A₀/τ}·[∫₀^{γ₀} e^{−σ′/τ}σ′^{−1/2}𝔟(σ′)dσ′ + ε₁], where ε₁ is the part r + s > γ₀ of the double integral. As there, |E(u, s)| ≤ c·e^{2(cs)^{1/2}} for real s ≥ 0 on Γ₀, 2(cs)^{1/2} ≤ t·sϰ + c/(tϰ) with c/(tϰ) ≤ c(1 + Λ²), and |ε₁| ≤ C·ϰ^{−1}·e^{−γ₀ϰ} ≤ C(1 + Λ²)·t·e^{−γ₀ϰ}. ∎

---

## 3. The cut series at q = 1

**Lemma P305 (proved, given Lemma P304, Theorem 240 of v230 and Theorem 226 of v213).** For every Λ > 0 there are t₀, C such that for 0 < t ≤ t₀ and |σ| ≤ Λ:

(a) for every J ≥ 1:

    |g₁(τ) − (2/√5)^{1/2}·e^{A₀/τ}·Σ_{j<J} α_jτ^j| ≤ C·t^{−1/2}·e^{0.032/t} + C·(1 + e^{A₀ϰ}·J·𝔐_J(ϰ)),        𝔐_J(ϰ) = max{Γ(j + ½)·(ρ₁ϰ)^{−j}: j real, min(J, 0.9γ₀ϰ) ≤ j ≤ J};

(b) |g₁(τ)| ≤ C·t^{−1/2}·(e^{A₀ϰ} + e^{0.032/t}).

*Proof.* (a) The proof of Lemma P243 (b) of v210 with γ₀ in the place of σ₁ and ρ₁ in the place of ρ: the constants 1/(1 − γ₀/ρ₁) < 1.34 and γ₀^{−1/2} are bounded, |τ|ϰ = 1/m ≥ (1 + Λ²)^{−1/2}, |τ| ≤ 1/ϰ; the coefficients of the proof are the α_j (Lemma P243 (a) of v210 and Theorem 226 of v213) with |α_j| ≤ K·j!·ρ₁^{−j} (Theorem 240 (c) of v230). The term e^{A₀ϰ}·e^{−γ₀ϰ} of that proof is 1, because γ₀ = A₀. (b) In Lemma P304 (b) the integral is at most sup|𝔟|·∫₀^{γ₀} σ′^{−1/2}dσ′, and |ε₁| ≤ C. ∎

---

## 4. The theorem

**Theorem 243 (proved, given Lemma P305, Lemma P271 of v218, Lemma P250 of v212, Lemma P267 and Theorem 230 of v217, Theorem 227 of v215, Theorem 226 of v213).** With J = J(n) = ⌊√n/2⌋, as n → ∞:

    OE(n) = M_J(n) + (−1)ⁿ·W_J(n) + F₄(n) + O(n^{−5/4}·e^{(√V/2)·√n}),        F₄(n) = 2·Re{ i^{−n}·[ i·a₊·B₀(iV/8, n) + a₋·B₀(−iV/8, n) ] }.

*Proof.* The frame is that of Theorem 231 of v218. Let t = t_n = √V/(4√n), so nt = V/(16t) and e^{V/(8t)} = e^{(√V/2)√n}; J = ⌊κ_J/t⌋ with κ_J = √V/8 = 0.12593. An exponent x means a bound C·t^{−C}·e^{x/t} for an integrand including |e^{nτ}|; the limit is V/8 = 0.12687. By Cauchy's formula on |q| = e^{−t}, OE(n) is the sum of the integrals over the sectors |σ| ≤ Λ at q = 1 and q = −1, the sectors |σ| ≤ λ at q = ±i, and the rest.

*The rest.* Theorem 230 (a) of v217: |𝒪(q)| ≤ exp(π²/(180t) + C·t^{−1/2}·log(1/t)); x = V/16 + π²/180 + o(1) = 0.11827.

*The sector at q = 1.* The part is (1/2πi)∫_{|σ|≤Λ} g₁(τ)e^{nτ}dτ. Let S(τ) = (2/√5)^{1/2}e^{A₀/τ}Σ_{j<J} α_jτ^j.
- 3 ≤ |σ| ≤ Λ: Lemma P305 (b): x = V/16 + max(A₀/10, 0.032) = 0.11278.
- |σ| ≤ 3, Lemma P305 (a). The term e^{0.032/t}: x = 0.09543. The term 1: x = V/16. The term with 𝔐_J: the maximum is at an end (logarithmic convexity in j). At j = 0.9γ₀ϰ (if this is below J): Γ(j + ½)(ρ₁ϰ)^{−j} ≤ C·exp(−γ₀ϰ·0.9(1 + ln(ρ₁/(0.9γ₀)))) ≤ C·e^{−γ₀ϰ}, as 0.9(1 + ln(ρ₁/(0.9γ₀))) = 2.23 ≥ 1; with e^{A₀ϰ} this is x = V/16. At j = J: at most C·(J/(eρ₁ϰ))^J ≤ C·(κ_Jm²/(eρ₁))^{κ_J/t−1} (κ_Jm²/(eρ₁) ≤ 0.238): x = V/16 + A₀/m² + κ_J(ln(κ_Jm²/ρ₁) − 1) ≤ 0.08595 (part D; the largest value is at σ = 0).
- What remains is (2/√5)^{1/2}Σ_{j<J} α_j·(1/2πi)∫_{|σ|≤3} e^{A₀/τ+nτ}τ^jdτ. Complete the segment to a closed contour through −∞: after it, the arc |τ| = r₁ := √10·t from t(1 + 3i) to ir₁ and the ray Im τ = r₁ from ir₁ to −∞ + ir₁; before it, the mirror images. On the arcs, τ = r₁e^{iθ}: Re(A₀/τ + nτ) = (A₀/r₁ + nr₁)·cos θ, which decreases from its value A₀/(10t) + V/(16t) at the ends of the segment; and Σ_{j<J} |α_j|r₁^j ≤ C·J^{3/2}, because J·r₁/(eρ₁) ≤ κ_J√10/(eρ₁) = 0.0751 < 1. So x = V/16 + A₀/10 = 0.11278. On the rays, τ = ξ ± ir₁ with ξ ≤ 0: Re(A₀/τ) = A₀ξ/|τ|² ≤ 0, |e^{nτ}| = e^{nξ}, |τ|^j ≤ (|ξ| + r₁)^j ≤ r₁^j·e^{j|ξ|/r₁}, and n − J/r₁ ≥ (V/16 − κ_J/√10)/t² = 0.0236/t² > 0: x ≤ 0. The integrand is analytic in τ ≠ 0, so the integral over the closed contour is B_j(A₀, n).

So the sector gives M_J(n) + O(t^{−C}e^{0.11278/t}).

*The sector at q = −1.* The proof of Theorem 231 of v218 without the factor θ₃: the part is (−1)ⁿ·2·Re 𝔍, 𝔍 = (1/2πi)∫_{|σ|≤Λ} ½(1 + i)·g_i(τ)e^{nτ}dτ, and the bounds for g_i used there (Lemma P267 (b) of v217 for σ ≤ 0 and for 8 ≤ σ ≤ Λ, Lemma P271 of v218 for 0.4 ≤ σ ≤ 8, Lemma P250 of v212 for 0 ≤ σ ≤ 0.4) give the exponents 0.09843, 0.12589, 0.12435 and 0.12207, 0.10308 and 0.03056 (part D); the factor (π/τ)^{1/2} and the term with ϑ are absent. What remains is ½(1 + i)(2/√3)^{1/2}Σ_{j<J} β_j·(1/2πi)∫_{0≤σ≤8} e^{A₁/τ+nτ}τ^jdτ, and the contour is completed as there (the ray Im τ = −t and the arc |τ| = t before the segment, the arc |τ| = √65·t and the ray Im τ = √65·t after it), with the same estimates for τ^j in the place of τ^{j−1/2}: on the lower ray ∫_{−∞}^0 e^{nξ}(|ξ| + t)^jdξ ≤ e^{nt}·j!/n^{j+1} and |β_j|·j!/n^j ≤ C·j·(j²/(e²Rn))^j ≤ C (x = V/16); on the upper arc x = 0.12589; on the upper ray x ≤ 0.063. The closed contour gives B_j(A₁, n). So the sector gives (−1)ⁿ·Re[(1 + i)(2/√3)^{1/2}Σ_{j<J} β_jB_j(A₁, n)] = (−1)ⁿW_J(n), up to O(t^{−C}e^{0.12589/t}).

*The sector at q = i.* The part is i^{−n}(1/2πi)∫_{|σ|≤λ} 𝒪(ie^{−τ})e^{nτ}dτ. For 0 ≤ σ ≤ λ: 𝒪(ie^{−τ}) = e^{iV/(8τ)}(d⁺₀ + ε₁) + 𝔈 with d⁺₀ = i·a₊, |ε₁| ≤ C|τ|, |𝔈| ≤ C·t^{−C}e^{0.00875/t} (Theorem 227 of v215, Theorem 230 (b) of v217; the constants as in v218); for −λ ≤ σ ≤ 0 the same with e^{−iV/(8τ)} and d⁻₀ = a₋.
- 𝔈: x = V/16 + 0.00875.
- ε₁: |e^{iV/(8τ)+nτ}| ≤ exp(V/(8t) − (V/(256t))(1 − σ)²) for 0 ≤ σ ≤ λ (v218), so ∫ C|τ|·|e^{iV/(8τ)+nτ}|·t dσ ≤ C·t²·t^{1/2}·e^{V/(8t)} = O(n^{−5/4}e^{(√V/2)√n}). The same for σ ≤ 0.
- The main term, 0 ≤ σ ≤ λ: d⁺₀·(1/2πi)∫ e^{iV/(8τ)+nτ}dτ over the segment from t to t(1 + iλ). Complete it by the ray Im τ = −t from −∞ − it to t − it, the segment from t − it to t, and the ray Im τ = λt from t(1 + iλ) to −∞ + iλt. Below, Re(iV/(8τ)) = V·Im τ/(8|τ|²) ≤ 0: x = V/16. On the upper ray Re(iV/(8τ)) ≤ V/(8λt) and Re(nτ) ≤ nt: x ≤ V/16 + V/(8λ) = 0.09619. So the integral is B₀(iV/8, n) up to these. For −λ ≤ σ ≤ 0 in the same way B₀(−iV/8, n) with d⁻₀.

So the sector at i gives i^{−n}[i·a₊·B₀(iV/8, n) + a₋·B₀(−iV/8, n)] + O(n^{−5/4}e^{(√V/2)√n}), and the sector at −i the complex conjugate (𝒪 has real coefficients). The sum is F₄(n).

All exponents other than those of the terms kept are at most 0.12589 < V/8 (part D), so these terms are O(e^{(√V/2 − 0.003)√n}). ∎

---

## 5. Consequences

**Corollary 97 (proved, given Theorem 243 and Theorem 240 of v230).**

(a) F₄(n) = K₄·n^{−3/4}·e^{w}·[a₊·cos(w + 5π/8 − πn/2) + a₋·cos(w + π/8 + πn/2)] + O(n^{−5/4}e^{w}), with w = √(Vn)/2 and K₄ = (2V)^{1/4}/(2√π) = V^{1/4}/(2^{3/4}√π).

(b) OE(n) = M_{J(n)}(n) + (−1)ⁿW_{J(n)}(n) + O(n^{−3/4}·e^{(√V/2)√n}), and

    limsup_{n→∞} |OE(n) − M_{J(n)}(n) − (−1)ⁿW_{J(n)}(n)|·n^{3/4}·e^{−(√V/2)√n} = K₄·(a₊² + a₋²)^{1/2} = V^{1/4}/√(2π) = 0.40042.

(c) The series M(n) = (2/√5)^{1/2}Σ_{j≥0} α_jB_j(A₀, n) converges (Corollary 95 of v230), and |M(n) − M_{J(n)}(n)| ≤ C·e^{0.3√n}. So (b) and Theorem 243 hold with M(n) in the place of M_{J(n)}(n).

So Conjecture 1 of the note, OE(n) = M(n) + (−1)ⁿW(n) + O(e^{c√n}), holds with W cut after ⌊√n/2⌋ terms for c = √V/2 with the factor n^{−3/4}, hence for every c > √V/2, and for no c < √V/2.

*Proof.* (a) 2√(±iVn/8) = (1 ± i)w, (±iV/(8n))^{1/2} = (1 ± i)w/(2n), and I₁(ξ) = e^{ξ}(2πξ)^{−1/2}(1 + O(1/|ξ|)) for |arg ξ| ≤ π/4 (classical). So B₀(±iV/8, n) = ((1 ± i)w)^{1/2}·e^{(1±i)w}/(2n(2π)^{1/2})·(1 + O(n^{−1/2})), ((1 ± i)w)^{1/2} = 2^{1/4}w^{1/2}e^{±iπ/8}, and

    F₄(n) = (2^{1/4}w^{1/2}e^{w}/(n(2π)^{1/2}))·Re{ i^{−n}[ i·a₊e^{i(w+π/8)} + a₋e^{−i(w+π/8)} ] }·(1 + O(n^{−1/2})),

with w^{1/2} = V^{1/4}n^{1/4}/√2; the real part is a₊cos(w + 5π/8 − πn/2) + a₋cos(w + π/8 + πn/2).

(b) The first statement is Theorem 243 with (a). With θ = w + π/8 the bracket of (a) is ±(a₋cos θ − a₊sin θ) for even n and ±(a₊cos θ − a₋sin θ) for odd n, of the amplitude (a₊² + a₋²)^{1/2} in both cases; w(n + 4) − w(n) → 0 while w → ∞, so along n ≡ 0 (mod 4) the bracket comes arbitrarily close to its amplitude. a₊² + a₋² = 3^{−1/2}[(2 − √3)^{1/2} + (2 + √3)^{1/2}] = 3^{−1/2}·6^{1/2} = √2, and K₄·2^{1/4} = V^{1/4}/√(2π).

(c) I_ν(ξ) ≤ (ξ/2)^ν·e^{ξ²/(4(ν+1))}/Γ(ν + 1) for ξ > 0 (compare the series term by term), so 0 < B_j(A₀, n) ≤ A₀^{j+1}·e^{A₀n/(j+2)}/(j + 1)!, and |α_jB_j(A₀, n)| ≤ K·(A₀/ρ₁)^j·e^{A₀n/(j+2)}. For j ≥ J(n): j + 2 ≥ √n/2, so the tail is at most C·(A₀/ρ₁)^{√n/2}·e^{2A₀√n} = C·e^{(2A₀ − ½ln(ρ₁/A₀))√n}, and 2A₀ − ½·ln(ρ₁/A₀) = 0.29991 < √V/2. ∎

---

## 6. Numerics

`psi_star/v232/sharp.py` (80 seconds; mpmath, numpy; the exact α_j, β_j from `psi_star/v214/large_orders.py`). 15 checks, all passed.

| part | what | result |
|---|---|---|
| A1 | −½·arg(1 − e^{−y+ix}) ≥ 0 on a grid of 0 < x < π, 0 ≤ y ≤ 3 | holds (Lemma P303 (a)) |
| A2 | x = kπ/200: the zero y(x), Φ real and decreasing | holds; e.g. y(π/2) = 0.23680, Φ = −1.27390 |
| A3 | the ends | y(0⁺) = 0.4812118251 = log φ; Φ → −5.34603 = −13π²/24 |
| A4 | the end point u₁ = 0.53996 + 0.43208i of v210 | on the graph, A₀ − Φ = 0.25 |
| — | Φ = 0 on the graph (the end of the Laplace piece) | x = 0.774409, y = 0.391176 |
| A5, A5′ | y(2.8), and y(x) ≤ Cl₂(x)/(2x) | 0.040754 ≤ 0.041984 ≤ 0.042281; the inequality at 99 points |
| A6 | the tail from x₃ = 2.8: largest H, the bound h | 0.0093; h(2.8) = 0.03166, h decreasing and above H |
| B1 | \|g₁ − S_J\| at t = 0.02, 0.01, σ = 0, 1, 2, 3, J = ⌊√V/(8t)⌋ | 0.030, 1.1·10⁻⁶, 1.0·10⁻⁸, 6.7·10⁻⁹; 0.0022, 2.7·10⁻¹², 2.4·10⁻¹⁶, 1.1·10⁻¹⁶ |
| B2 | \|g₁(τ)\|/e^{A₀ϰ} at t = 0.01, 0.005, σ = 3, 4, 6, 8, 11, 14.9 | between 0.943 and 0.946 at all 12 points |
| C1 | (OE − M_J − (−1)ⁿW_J − F₄)·n^{5/4}·e^{−√(Vn)/2}, n = 400, …, 403; 1600, …, 1603; 3600, 3601; 6400, …, 6403 | −0.40, −2.66, 3.26, −0.26; −0.50, −2.72, 3.24, −0.48; 2.45, −0.31; −0.30, −1.41, 1.64, −0.16 |
| — | n = 6400: (OE − M_J − (−1)ⁿW_J)·n^{3/4}e^{−√(Vn)/2} against F₄ in the same unit | −0.38055, −0.37679 |
| — | n = 6400, cuts J = 20, 30, 40, 50, 60 | −0.3009 each |
| C2 | F₄ against its leading form | difference below n^{−5/4}e^{√(Vn)/2} |
| D1 | the exponents of the proof | largest 0.12589 (q = −1, 8 ≤ σ ≤ Λ), limit 0.12687 |
| D2 | the tail of M | 0.29991 < 0.50372 |

In B1 the remainder is far below the bound of Lemma P305 (a) (which is of the size t^{−1/2}e^{0.032/t}, 35 and 245 at these t): the true remainder at the optimal cut is governed by the numerical rate 2π²/5 of the α_j.

---

## 7. Remarks

1. **Why the certificates of v210 and the plan of v230 §5 are not needed at q = 1.** In v210 the inverse of Φ near the saddle was certified on a disc (to have 𝔟 analytic in a complex disc), and the path beyond it was a horizontal line with a certified bound. The disc is now supplied by Theorem 240 of v230 (through the conjugate saddle), and for the path only real r matters; along real r the inverse exists for the whole arc by the monotonicity of Lemma P303. The same inequality for the phase of v231 (there ∂ Im V/∂y has a sign as well) suggested looking for it here.

2. **Where the margin is small.** As in v218: the arc 8 ≤ σ ≤ Λ at q = −1 (0.12589 against 0.12687). At q = 1 the largest exponent is 0.11278.

3. **The next term (numerical).** The values of C1 repeat with the period 3 in n and are bounded by 3.3 for the n tested (corrected 24 Dec 2026 from "period 4"; stress test 23c). *(Stress test 24b, 24 Dec 2026: the period-3 pattern is exactly the q = ω term, and holds to n ≈ 12 000; from n ≈ 2·10⁴ a period-4 part of the same size, the second q = ±i term (j = 1, relative size n^{−1/2}e^{0.035√n}), is mixed in, and it would dominate beyond n ≈ 5·10⁴. Stress test 25a, to n = 10⁵: the ±i part overtakes the ω part at n ≈ 3.4·10⁴ against its envelope, and in every window from n ≈ 4·10⁴ on; at n = 10⁵ the remainder is still ≤ 0.198 in the units of the theorem.)* At these n the pattern is the term of the third roots of unity (Theorem 228 of v216), of relative size n^{1/2}e^{−0.0357√n} against the bound, which peaks near n = 800 and decays slowly; the term with d^±₁ at q = ±i of Theorem 227 and the next term of I₁ are smaller there. Not evaluated.

4. **What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| the horizontal line through the saddle as the path for complex τ (concavity of Re Φ along horizontal lines, Re Φ″ ≤ −¾ in Im u > 0, as in v231) | for σ ≠ 0 the second derivative of Re(Φ/τ) along the line is Re Φ″ + σ·Im Φ″, negative on the line Im u = log φ only for \|σ\| < 2.42 | concavity alone does not give the directions needed (\|σ\| up to 15); the graph of Lemma P303, on which Φ is real, serves every direction at once |
| straight lines through u₀ in the direction e^{i·arg(τ)/2} (on them Re(Φ/τ) is concave for every σ) | one half of the line leaves the upper half-plane at a point where the universal bound H is about 0.25 | abandoned for the graph |
| leaving the graph at x₃ = 2.5 | the simple bound gives h = 0.0625 with y₃ ≤ 0.1, against the limit 0.0634 | x₃ = 2.8 with y₃ ≤ Cl₂(x₃)/(2x₃): 0.032 |
| first run of part C with A₀ and V computed to 30 digits | the difference at n = 6400 came out as 78 in the unit of C1 (M_J is of the size 10⁴⁹) | constants to 90 digits; then −0.30 |

5. **For the second instance.** Points worth checking by hand: (i) Lemma P303 (a), the sign of arg(1 − z) and the bound y ≤ Cl₂/(2x); (ii) Lemma P303 (d), that u(𝗌) of v210 lies on the graph and not on the imaginary axis; (iii) Lemma P304 (a), the identification of 𝔟 on (0, γ₀] with the power series of radius 1.95 (the set Ω′ is new; v210 used Ω); (iv) Lemma P304 (b), that the bracket and A are bounded on all of Γ uniformly in |σ| ≤ Λ; (v) that the proof of Lemma P243 (b) of v210 goes through with γ₀ = A₀ and ρ₁ = 1.95; (vi) the closed contour at q = 1 (arcs of the radius √10·t, rays) and the inequality n − J/r₁ > 0; (vii) the sectors at −1 and ±i against the proof of Theorem 231 of v218, with integer powers of τ; (viii) Corollary 97 (b): a₊² + a₋² = √2.

---

## 8. Open

1. The remainder below e^{(√V/2)√n}: cut series at q = ±i (v219 does it for θ₄·𝒪), then the roots of orders 3 and 6, and the all-roots sum.
2. The rate of the β_j (0.385 proved, 1.015 numerical): with a rate above V/2 = 0.507 the full series W(n) converges and Theorem 243 holds with W(n); the conjugate-saddle argument of v230 gives no gain at q = −1 (there the conjugate saddle is the mirror image).
3. The term of the size n^{−5/4}e^{(√V/2)√n} (remark 3).

## Scripts

`psi_star/v232/`: `sharp.py` (80 seconds; mpmath, numpy; needs `psi_star/v214/large_orders.py`) with `run_log.txt` (15 checks, all passed) and `README.md`.
