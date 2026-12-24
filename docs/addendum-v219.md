# Mock theta search: addendum v219 (the odd-even partitions: the series of the fourth roots of unity cut at ⌊√n/8⌋ terms, so that the coefficients c(n) of θ₄·𝒪 are the two cut series up to O(e^{0.4999√n}), exponentially below the terms of the fourth roots; F₄ is the main term of Folsom, Males, Rolen and Storzer for V₁(n); the two statements of Conjecture 2 are equivalent)

Session of 11 and 12 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v218.md`. Task: the two items named there: the comparison of F₄ with the published formula for V₁(n), and the cut of the series at q = ±i.

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v219/check_v219.py`, own code; nothing from `fourth_cut.py`; the recipe (R₄) of my check of v215 and the β_j of my check of v214; 5 minutes). The proofs of **Lemmas P272, P273**, **Theorem 232** and **Corollaries 83, 84** were read; no gap. The points of §5 item 4: the identity for ρ̂⁽⁴⁾ and the factor 2 from the base Q²; the list of what the proofs of v211 use (in P273 the set Ḡ⁽⁴⁾ = ½Ḡ_i keeps ν = u + arg c at the distance 0.0754 from πℤ for both c, so the branch point w = −1 is as far as w = 1); the lower ray of the completion (j²/(e²ρ⁽⁴⁾n) < 1 because J₄ ≤ √n/8). Corollary 83 (a) was not compared with the paper of Folsom, Males, Rolen and Storzer itself, only with the form recorded in v47. Tested: **Lemma P272** (a) at the two points of the text (differences 2·10⁻¹⁴, 2·10⁻¹³) and the bound 5|w|/(6(1 − |w|)); d⁺₁, d⁻₁ and |d_j/d_{j−1}|/j at j = 4, 8, 12 as in the table; |d^±_j|·0.096^j/j! ≤ 0.55 (j ≤ 13); **Lemma P273** (c): the remainder after 4 and 8 terms is 0.72 to 2.25 times the next term at |τ| = 0.03, σ = 0, 1, 2, 3.8; the constants x^±₍₄₎, ρ_G/4, κ₀/4, 2.09; **Corollary 83** (a): (−1)ⁿM(n) = F₄(n) for n < 200; **Theorem 232** and **Corollary 84** against exact c(n), V₁(n) and p(n) (p defined by (L1); (L1) itself is checked in my check of v220): the table of §5 at n = 1600, 3600, 6400, 6401, |c − C₄₀ − C⁽⁴⁾_{J₄}|e^{−w} at n = 6400 for J₄ = 1 to 12, ((−1)ⁿV₁ − F₄)·n·e^{−w} at n = 6400 to 6403; all exponents of the proof (0.11023, 0.11485, 0.0791, 0.09864, 0.09414, 0.483, x\* = 0.125892, 0.499847).

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **literature**, **verified**, **interpretation**.

Notation. As in v218: 𝒪, θ₄, c(n), V = Cl₂(π/3), √V = 1.00744, τ = t(1 + iσ), ϰ = Re(1/τ) = 1/(t(1 + σ²)), Q = e^{−2τ}, λ = √15, w = √(Vn)/2 where a number is meant (otherwise w is the argument of a product), β_j, 𝔅^{½}_j(A, n), C_J(n) = (−1)ⁿ√π·Re[(1 + i)(2/√3)^{1/2}Σ_{j<J} β_j𝔅^{½}_j(iV/2, n)], F₄, a_± = (3(2 ± √3))^{−1/4}. From v215: z = e^{iπ/4}, G_c(τ) = Σ_m c^m e^{−τm(m+1)/2}/(−Q; −Q)_m, Φ⁽⁴⁾(u) = −u²/2 + Li₂(i·e^{2iu})/8 = ¼Φ_i(2u), ũ₀ = −π/12, w_± = ±e^{iπ/6}, 𝔠_±, b^±_j (the recipe (R₄)), d⁺_j = (z/2)(𝔠₊b⁺_j − 𝔠₋b⁻_j), d⁻_j = ½·conj(𝔠₊b⁺_j + 𝔠₋b⁻_j); d⁺₀ = i·a₊, d⁻₀ = a₋. From v210 to v212 and v218: ρ̂, E, f = iV/2 − Φ_i, G_i, 𝗌, u(𝗌), ρ_G = 0.3855, the points x^± and the constants σ₁ = 0.2, κ₀ = 0.15709 of Lemma P249 of v212. V₁(n), p(n): the coefficients of v₁ and P, with c(n) = (−1)ⁿV₁(n) − 2p(n) (Ramanujan; (L1) of v192). The series of the fourth roots:

    C⁽⁴⁾_J(n) = √π·Re{i^{−n}(1 − i)·Σ_{j<J} [d⁺_j·𝔅^{½}_j(iV/8, n) + d⁻_j·𝔅^{½}_j(−iV/8, n)]}.

Its first term is F₄(n) + O(n^{−1/2}e^{−w}) (v218, the end of the proof of Theorem 231). C denotes constants that may change from line to line.

---

## 0. Summary

1. **Theorem 232 (the coefficients of θ₄·𝒪 with both series cut; proved, given Lemma P273 and the proof of Theorem 231 of v218; §3).** With J = ⌊√n/2⌋ and J₄ = ⌊√n/8⌋:

       c(n) = C_J(n) + C⁽⁴⁾_{J₄}(n) + O(e^{0.4999·√n}).

   The terms of the fourth roots have the size e^{(√V/2)√n} = e^{0.50372√n}; the error is exponentially smaller. The exponent is 129√V/260 = 0.49985: it comes from the arc 8 ≤ σ ≤ √224 at q = −1 (v218), not from q = ±i.
2. **Corollary 83 (the formula of Folsom, Males, Rolen and Storzer; §4).** (a) (proved) (−1)ⁿ times the main term of their Theorem 1.3 for V₁(n), as recorded in v47, is F₄(n), identically in n. (b) (proved, given that theorem and Ramanujan's identity, both literature) −2p(n) = C_{J(n)}(n) + O(n^{−1}e^{(√V/2)√n}).
3. **Corollary 84 (the two statements of Conjecture 2 are equivalent; proved, given Theorem 232 and Ramanujan's identity; §4).** For every c′ ≥ 0.4999: (−1)ⁿV₁(n) = C⁽⁴⁾_{J₄(n)}(n) + O(e^{c′√n}) if and only if −2p(n) = C_{J(n)}(n) + O(e^{c′√n}).
4. **Lemma P272 (the product in the base −Q as a Laplace integral; proved; §1)** and **Lemma P273 (the Laplace form and the bound with factorials for G_{±z}; proved, given the lemmas of v211, v212, v218; §2)**: |d^±_j| ≤ K·j!·0.096^{−j}, and the remainder of the expansion at q = ±i after J terms is at most C·t^{−C}|e^{iV/(8τ)}|(e^{−0.0392ϰ} + J·max Γ(j + ½)(0.096ϰ)^{−j}). No new certified computation: Φ⁽⁴⁾(u) = ¼Φ_i(2u), so the geometry of v212 and v218 is used at half the scale.
5. **Numerics (§5).** The coefficients d^±_j to j = 12 (quotients |d_j/d_{j−1}|/j rising to 3.62, towards 4/V = 3.94). At n = 6400 (J = 40, J₄ = 10): c − C_J − C⁽⁴⁾_{J₄} = 0.00598·e^{√(Vn)/3}, and −2p − C_J is the same number to three digits; (−1)ⁿV₁ − C⁽⁴⁾_{J₄} = −8·10⁻⁶·e^{√(Vn)/3}. So numerically both statements of Corollary 84 hold far below the proved error, with what looks like the terms of the sixth roots in p(n).
6. **What is not proved.** The statements of Corollary 84 themselves (proved in v220, Theorem 233 and Corollary 85: P needs only a bound at q = ±i, which its series gives term by term); an error below e^{0.4999√n}, down to the terms of the sixth roots.

---

## 1. The product in the base −Q

**Lemma P272 (proved, given Lemmas P238, P239 of v210 and Lemma P257 (a) of v215).** Let Re τ > 0 and ρ̂⁽⁴⁾(w, s) = 2ρ̂(w, 2s) + ρ̂(−w, s) − 2ρ̂(−w, 2s).

(a) For |w| < 1: log(1/(w; −Q)_∞) = Li₂(w²)/(8τ) − ½log(1 − w) + ∫₀^∞ e^{−s/τ}ρ̂⁽⁴⁾(w, s)ds, and |ρ̂⁽⁴⁾(w, s)| ≤ 5|w|/(6(1 − |w|)) for real s.

(b) With w = e^{iν}: ρ̂⁽⁴⁾ and E⁽⁴⁾ = Σ_{k≥1} (ρ̂⁽⁴⁾)^{∗k}/k! are analytic on Ω⁽⁴⁾ = {(ν, s): |s| < (π/2)·dist(ν, πℤ)}, which is star-shaped in s; if |ρ̂⁽⁴⁾| ≤ c on the segment from 0 to s, then |E⁽⁴⁾(ν, s)| ≤ c·e^{2(c|s|)^{1/2}}; and for Im ν > 0: 1/(w; −Q)_∞ = (1 − w)^{−1/2}·e^{Li₂(w²)/(8τ)}·[1 + ∫₀^∞ e^{−s/τ}E⁽⁴⁾(ν, s)ds].

*Proof.* (a) 1/(w; −Q)_∞ = (−w; Q²)_∞/((w; Q²)_∞(−w; Q)_∞) (Lemma P257 (a)). Lemma P238 (a) of v210 for the pairs (w, 2τ), (−w, τ), (−w, 2τ), where Q² = e^{−2(2τ)}: log 1/(w; Q²)_∞ = Li₂(w)/(4τ) − ½log(1 − w) + ∫₀^∞ e^{−s/(2τ)}ρ̂(w, s)ds, and the integral is ∫₀^∞ e^{−s/τ}·2ρ̂(w, 2s)ds. The main terms add up to (Li₂(w) + Li₂(−w))/(4τ) = Li₂(w²)/(8τ), the logarithms to −½log(1 − w), as in Lemma P257 (b). The bound: |ρ̂(±w, ·)| ≤ |w|/(6(1 − |w|)) for real arguments (Lemma P238 (b)). (b) ρ̂(e^{iν}, s) is analytic for |s| < π·dist(ν, 2πℤ); so ρ̂(w, 2s) is analytic for |s| < (π/2)dist(ν, 2πℤ), and ρ̂(−w, s), ρ̂(−w, 2s) (−w = e^{i(ν+π)}) for |s| < (π/2)dist(ν, π + 2πℤ). The rest is the proof of Lemma P239 of v210, which uses of the kernel only that it is analytic on a set that is star-shaped in s. ∎

*Check* (script, part A). At w = 0.8e^{0.7i}, τ = 0.3e^{0.5i} and w = 0.7e^{2.6i}, τ = 0.4e^{−0.3i}, with the integral computed from the definition of ρ̂: the two sides of (a) agree to 9·10⁻¹⁰ and 3·10⁻⁹.

---

## 2. The Laplace form at the fourth roots

Let c = ±z (so c² = i), w = c·e^{iu}, and

    G⁽⁴⁾ = ½·G_i = [−0.71, 0.275] × [−0.55, 0.5],    f⁽⁴⁾(u) = iV/8 − Φ⁽⁴⁾(u) = ¼·f(2u),    𝗌⁽⁴⁾(u) = ½·𝗌(2u),    u⁽⁴⁾(𝗌) = ½·u(2𝗌)  (for 𝗌²/2 < ρ_G/4),

so that Φ⁽⁴⁾(u⁽⁴⁾(𝗌)) = iV/8 − 𝗌²/2 and u⁽⁴⁾′(0) = u′(0) = (2/√3)^{1/2}e^{−iπ/12}. Let A_c(u) = e^{iu/2}(1 − c·e^{iu})^{−1/2}, E_c(u, s) = E⁽⁴⁾(u + arg c, s), a_c(𝗌) = A_c(u⁽⁴⁾(𝗌))·u⁽⁴⁾′(𝗌), and ã_c, ẽ_c, 𝔟_c as in v211 §3:

    ã_c(r) = [a_c(𝗌) + a_c(−𝗌)]/√2,    ẽ_c(r, s) = [a_c(𝗌)E_c(u⁽⁴⁾(𝗌), s) + a_c(−𝗌)E_c(u⁽⁴⁾(−𝗌), s)]/√2  (𝗌 = (2r)^{1/2}),    𝔟_c(ξ) = ã_c(ξ) + ξ∫₀¹ ϑ^{−1/2}ẽ_c(ϑξ, (1 − ϑ)ξ)dϑ.

The constants: σ₁⁽⁴⁾ = 0.05, ρ⁽⁴⁾ = 0.096, s₁⁽⁴⁾ = 0.1, κ₀⁽⁴⁾ = 0.0392 (they are σ₁/4, a number below ρ_G/4 = 0.096375, 0.4/4, and a number below κ₀/4 = 0.03927).

**Lemma P273 (proved, given Lemma P272, Lemma P269 (a) of v218, Lemmas P248, P249 of v212, Lemmas P256, P258, P259 of v215, and the proofs of Lemmas P244, P246, P247 of v211).** Let c = ±z, with the upper sign for z.

(a) 𝔟_c is analytic and bounded on |ξ| ≤ ρ⁽⁴⁾, and 𝔟_c(0)·Γ(½)/(2π)^{1/2} = 𝔠_±.

(b) There are t₀, C such that for 0 < t ≤ t₀ and 0 ≤ σ ≤ λ:

    G_c(τ) = (2πτ)^{−1/2}·e^{τ/8}·e^{iV/(8τ)}·[∫₀^{0.05} e^{−ξ/τ}ξ^{−1/2}𝔟_c(ξ)dξ + ε],        |ε| ≤ C·t^{−C}·e^{−κ₀⁽⁴⁾ϰ}.

(c) |b^±_j| ≤ K·j!·(ρ⁽⁴⁾)^{−j} and |d^±_j| ≤ K·j!·(ρ⁽⁴⁾)^{−j} for all j; and for 0 < t ≤ t₀, 0 ≤ σ ≤ λ and every J ≥ 1:

    |G_c(τ) − e^{iV/(8τ)}·𝔠_±·Σ_{j<J} b^±_jτ^j| ≤ C·t^{−C}·|e^{iV/(8τ)}|·(e^{−κ₀⁽⁴⁾ϰ} + J·𝔐⁽⁴⁾_J(ϰ)),        𝔐⁽⁴⁾_J(ϰ) = max{Γ(j + ½)(ρ⁽⁴⁾ϰ)^{−j}: min(J, 0.9σ₁⁽⁴⁾ϰ) ≤ j ≤ J}.

*Proof.* It is the proof of Lemma P250 of v212 (that is, the proofs of Lemmas P244, P246, P247 of v211 as used there), with Φ⁽⁴⁾, A_c, E_c, G⁽⁴⁾, u⁽⁴⁾ in the place of Φ_i, A_i, E_i, G_i, u. What those proofs use holds for the following reasons.

- *The set and the kernel (Lemma P248 (c) of v212, Lemma P244 of v211).* For u ∈ Ḡ⁽⁴⁾ let ν = u + arg c. For c = z, ν = (2u + π/2)/2, and 2u + π/2 has its real part in [0.1507, 2.1208] (Ḡ_i); so Re ν ∈ [0.0753, 1.0604] and dist(ν, πℤ) ≥ 0.0753. For c = −z, ν − π is the same number. So (π/2)dist(ν, πℤ) ≥ 0.1182 > s₁⁽⁴⁾ *(0.1508, 0.0754, 0.1184 corrected to 0.1507, 0.0753, 0.1182 on 24 Dec 2026, see v212 Lemma P248 (c))*, and by Lemma P272 (b) ρ̂⁽⁴⁾ and E_c are analytic and bounded on a neighbourhood of Ḡ⁽⁴⁾ × {|s| ≤ 0.1}. Also 0 < Re ν < 2π on Ḡ⁽⁴⁾ in both cases, so A_c is analytic there. On Im u = t/2, |w| = e^{−t/2} and |ρ̂⁽⁴⁾(w, s)| ≤ 5/(2t) for real s (Lemma P272 (a)); the two estimates of Lemma P244 (b) give 1/(w; −Q)_∞ = (1 − w)^{−1/2}e^{Li₂(w²)/(8τ)}[1 + ∫₀^{0.1} e^{−s/τ}E_c ds + η], |η| ≤ C·e^{−0.1ϰ}, and the bracket without η is bounded on Ḡ⁽⁴⁾.
- *The coordinate (Lemma P248 (a), (b) of v212 with Lemma P269 (a) of v218).* f⁽⁴⁾(u) = ¼f(2u): |f⁽⁴⁾| ≥ ρ_G/4 on the boundary of G⁽⁴⁾, the only zero is ũ₀, a double zero, |f⁽⁴⁾′| ≤ 3; 𝗌⁽⁴⁾ and u⁽⁴⁾ are as stated, u⁽⁴⁾(𝗌) ∈ G⁽⁴⁾ for 𝗌²/2 < ρ_G/4.
- *(a).* For |ξ| ≤ ρ⁽⁴⁾ and 0 ≤ ϑ ≤ 1: |ϑξ| < ρ_G/4 and |(1 − ϑ)ξ| ≤ 0.096 < s₁⁽⁴⁾. 𝔟_c(0) = √2·A_c(ũ₀)·u⁽⁴⁾′(0) = √2·e^{−iπ/24}(1 − w_±)^{−1/2}(2/√3)^{1/2}e^{−iπ/12} = √2·𝔠_±.
- *The points and the gains (Lemma P249 of v212).* x^±₍₄₎ = x^±/2 = −0.585415…, 0.086496… are the real points with |f⁽⁴⁾| = σ₁/4 = σ₁⁽⁴⁾; 𝗌⁽⁴⁾(x^±₍₄₎) = ½𝗌(x^±). For 𝗌 on the two arcs: Re((Φ⁽⁴⁾(u⁽⁴⁾(𝗌)) − iV/8)/τ) = ¼·Re((Φ_i(u(2𝗌)) − iV/2)/τ) ≤ −(κ₀/4)ϰ. For real x outside (x⁻₍₄₎, x⁺₍₄₎): Re(Φ⁽⁴⁾(x)/τ) = ¼Re(Φ_i(2x)/τ) ≤ Re(iV/(8τ)) − (κ₀/4)ϰ.
- *The integrand and the far part.* Lemma P256 (c) of v215 (second form): G_c(τ) = (2πτ)^{−1/2}e^{τ/8}∫ 𝔦_c(ũ)dũ over Im ũ = t/2, 𝔦_c = e^{−ũ²/(2τ)}e^{iũ/2}/(c·e^{iũ}; −Q)_∞ = e^{Φ⁽⁴⁾(ũ)/τ}A_c(ũ)[1 + ∫₀^{0.1} e^{−s/τ}E_c ds + η] on the part of the line in G⁽⁴⁾ (c² = i). The bound (★₄) of v215 is a bound for the integrand at each real u: C·t^{−C}exp(Re(Φ⁽⁴⁾(x)/τ) + λ|x|); with Lemma P258 (a) of v215 for |x| ≥ 8 as there.
- The exponents are κ₀/4 = 0.03927 (far part, arcs, vertical pieces), s₁⁽⁴⁾ = 0.1 and σ₁⁽⁴⁾ = 0.05. This is (b).
- *(c).* The proof of Lemma P247 of v211 with 1/(1 − σ₁⁽⁴⁾/ρ⁽⁴⁾) = 2.09; in the formal identity 𝔠_±Σ_j b^±_jτ^j = (2π)^{−1/2}e^{τ/8}Σ_j 𝔟_{c,j}Γ(j + ½)τ^j the two expansions are compared on the ray σ = 0, with Lemma P259 (a) of v215. The d^±_j are combinations of the b^±_j with fixed constants. ∎

*Check* (script, part C). At |τ| = 0.03 and σ = 0, 1, 2, 3.8, the remainder after J = 4 and J = 8 terms is between 0.72 and 2.3 times the next term, for both c.

---

## 3. The theorem

**Theorem 232 (proved, given Lemma P273, Theorem 231 of v218 with its proof, Theorem 227 of v215 with Lemma P266 of v217, and Lemmas P198, P199 of v192).** With J = J(n) = ⌊√n/2⌋ and J₄ = J₄(n) = ⌊√n/8⌋, as n → ∞:

    c(n) = C_J(n) + C⁽⁴⁾_{J₄}(n) + O(e^{0.4999·√n}).

*Proof.* The proof of Theorem 231 of v218, with the same circle (t = √V/(4√n)) and the same exponents x; only the sectors at q = ±i are treated differently. Away from them the largest exponent found there is x\* := V/16 + a(8) = V/16 + 4V/65 = 0.125892 (the arc 8 ≤ σ ≤ √224 at q = −1 and the upper arc of the completion), and C·t^{−C}e^{x\*/t} = C·n^{C}·e^{(129√V/260)√n} with 129√V/260 = 0.499847.

*The sector at q = i,* 0 ≤ σ ≤ λ. 𝒪(i·e^{−τ}) = (z/2)(G_z(τ) − G_{−z}(τ)) + ½·conj(G_{−z}(τ̄) + G_z(τ̄)) (Lemma P256 of v215); the second term is at most C·t^{−C}e^{0.035/(4t)} (v217): x = V/16 + 0.00875. Let κ₄ = √V/32 = 0.03148, so that J₄ ≤ κ₄/t, and S₄(τ) = e^{iV/(8τ)}Σ_{j<J₄} d⁺_jτ^j. |e^{iV/(8τ)}| = e^{a₄(σ)/t}, a₄(σ) = Vσ/(8(1 + σ²)). By Lemma P273 (c), |(z/2)(G_z − G_{−z}) − S₄| ≤ C·t^{−C}e^{a₄/t}(e^{−κ₀⁽⁴⁾ϰ} + J₄𝔐⁽⁴⁾_{J₄}(ϰ)):
- e^{−κ₀⁽⁴⁾ϰ}: x = V/16 + a₄(σ) − 0.0392/(1 + σ²) ≤ 0.11023;
- 𝔐⁽⁴⁾ at j = J₄: Γ(j + ½)(ρ⁽⁴⁾ϰ)^{−j} ≤ C(J₄/(eρ⁽⁴⁾ϰ))^{J₄}, and J₄/ϰ ≤ κ₄(1 + σ²): x = V/16 + a₄(σ) + κ₄(ln(κ₄(1 + σ²)/ρ⁽⁴⁾) − 1) ≤ 0.11485 (the largest value is at σ = λ);
- 𝔐⁽⁴⁾ at j = 0.9σ₁⁽⁴⁾ϰ: at most C·exp(−0.9σ₁⁽⁴⁾ϰ(1 + ln(ρ⁽⁴⁾/(0.9σ₁⁽⁴⁾)))) = C·e^{−0.0791ϰ}: x ≤ 0.09864.

θ₄(i·e^{−τ}) = (π/τ)^{1/2}(½(1 − i) + ϑ₄), |ϑ₄| ≤ C·e^{−π²ϰ/4} (v218), and |S₄| ≤ C·J^{3/2}e^{a₄/t} on the segment (|τ| ≤ 4t, and 4κ₄/(eρ⁽⁴⁾) = 0.483 < 1): the term with ϑ₄ has x < V/16. What remains is ½(1 − i)√π·Σ_{j<J₄} d⁺_j·(1/2πi)∫ e^{iV/(8τ)+nτ}τ^{j−1/2}dτ over the segment from t to t(1 + iλ). Complete it to a contour of Lemma P199 (a) of v192 as in v218: before it, the ray Im τ = −t and the arc |τ| = t from −it to t; after it, the arc |τ| = 4t from t(1 + iλ) to 4it and the ray Im τ = 4t.
- Lower ray and arc: Re(iV/(8τ)) ≤ 0; on the arc Σ|d⁺_j|t^j ≤ C; on the ray |d⁺_j|·∫ e^{nx}(|x| + t)^jdx ≤ K·(j!)²e^{nt}/((ρ⁽⁴⁾)^jn^{j+1}) ≤ C·e^{nt}, because j²/(e²ρ⁽⁴⁾n) ≤ 1/(64e²·0.096) < 1. x = V/16.
- Upper arc: 4nt·cos θ + V·sin θ/(32t) = (V/t)(cos θ/4 + sin θ/32) decreases for tan θ > 1/8, so its largest value is at t(1 + iλ): x = V/16 + a₄(λ) = 0.09414, with Σ|d⁺_j|(4t)^j ≤ C·J^{3/2}.
- Upper ray: Re(iV/(8τ)) ≤ V/(32t), Re(nτ) ≤ 0, (|x| + 4t)^j ≤ (4t)^je^{j|x|/(4t)} and n − J₄/(4t) > 0: x ≤ V/32.

So this half of the sector gives ½(1 − i)√π·Σ_{j<J₄} d⁺_j𝔅^{½}_j(iV/8, n) + O(t^{−C}e^{0.115/t}). For −λ ≤ σ ≤ 0 the same with the complex conjugate functions (Theorem 227 (b) of v215: the first bracket is the small one, and conj G_c(τ̄) is treated by Lemma P273 at τ̄): ½(1 − i)√π·Σ_{j<J₄} d⁻_j𝔅^{½}_j(−iV/8, n). With the factor i^{−n}, and the complex conjugate from the sector at q = −i, the two sectors give C⁽⁴⁾_{J₄}(n) + O(t^{−C}e^{0.115/t}).

All exponents are at most x\*, and n^{C}e^{0.499847√n} = O(e^{0.4999√n}). ∎

---

## 4. Consequences

**Corollary 83 (the formula of Folsom, Males, Rolen and Storzer).** Their Theorem 1.3 (arXiv:2305.16654; **literature**, in the form recorded in v47 §1, where it was read and tested numerically) says

    V₁(n) = M(n)·(1 + O(n^{−1/2})) + O(n^{−1/2}e^{w/2}),    M(n) = (−1)^{⌊n/2⌋}·n^{−1/2}·e^{w}·(γ⁺ + (−1)ⁿγ⁻)·(cos w − (−1)ⁿ sin w),    w = √(Vn)/2,

with γ⁺ = 1/(2(3(2 − √3))^{1/4}) = a₋/2 and γ⁻ = 1/(2(3(2 + √3))^{1/4}) = a₊/2 (their √(2|V|n) is w: their V is i·Cl₂/8).

(a) (**proved**) (−1)ⁿM(n) = F₄(n) for every n ≥ 1.

(b) (**proved, given** that theorem, Theorem 231 of v218 and (L1)) −2p(n) = C_{J(n)}(n) + O(n^{−1}·e^{(√V/2)√n}).

*Proof.* (a) The assignment of γ^± is that of v47 §1; both M(n) and F₄(n) were tested against the exact V₁(n) (v47; part D here), which fixes the sign for odd n. For even n: F₄(n) = (−1)^{n/2}(a₊ + a₋)cos(w + π/4)e^{w}/√(2n) (v218), and cos(w + π/4) = (cos w − sin w)/√2, so F₄ = (−1)^{n/2}n^{−1/2}e^{w}·½(a₊ + a₋)(cos w − sin w) = M(n). For odd n: F₄(n) = (−1)^{(n−1)/2}(a₊ − a₋)sin(w + π/4)e^{w}/√(2n) = (−1)^{(n−1)/2}n^{−1/2}e^{w}·½(a₊ − a₋)(cos w + sin w) = −(−1)^{⌊n/2⌋}n^{−1/2}e^{w}(γ⁺ − γ⁻)(cos w + sin w) = −M(n). (b) −2p(n) = c(n) − (−1)ⁿV₁(n) = C_J(n) + F₄(n) − (−1)ⁿM(n) + O(n^{−1}e^{w}) by Theorem 231 and |M(n)| ≤ C·n^{−1/2}e^{w}. ∎

So the term of the fourth roots in c(n), found in v218 from 𝒪 and θ₄, is the main term of V₁(n) of the literature, as Conjecture 2 says; the constants a_± of v215 are their γ^∓ times 2.

**Corollary 84 (the two statements of Conjecture 2 are equivalent; proved, given Theorem 232 and (L1)).** Let c′ ≥ 0.4999, J = ⌊√n/2⌋, J₄ = ⌊√n/8⌋. Then

    (−1)ⁿV₁(n) = C⁽⁴⁾_{J₄}(n) + O(e^{c′√n})    if and only if    −2p(n) = C_J(n) + O(e^{c′√n}).

*Proof.* (−1)ⁿV₁(n) − C⁽⁴⁾_{J₄}(n) = c(n) − C_J(n) − C⁽⁴⁾_{J₄}(n) + (2p(n) + C_J(n)), and the first three terms are O(e^{0.4999√n}). ∎

The first statement is about v₁ alone (the series of FMRS at the roots of the order 4, cut), the second about P alone. Conjecture 2 of the note asked for c(n) = C(n) + (−1)ⁿV₁(n) + O(e^{c′√n}) with c′ < √V/2 and for −2p(n) = C(n) + O(e^{c′√n}); with the series cut, the first of these is the second statement above. Both are proved in v220.

---

## 5. Numerics and remarks

| quantity | value | where |
|---|---|---|
| Lemma P272 (a), two points | 9·10⁻¹⁰, 3·10⁻⁹ | part A |
| d⁺₁, d⁻₁ | 0.519770510954063, 0.300050372539102·i | part B |
| \|d_j/d_{j−1}\|/j for d⁺ (d⁻), j = 4, 8, 12 | 2.968 (3.011), 3.453 (3.463), 3.615 (3.619); 4/V = 3.941; proved: 1/0.096 = 10.4 | part B |
| G_c, remainder after 4 and 8 terms over the next term, \|τ\| = 0.03 | 0.72 to 2.3 | part C |
| Ramanujan's identity c(n) = (−1)ⁿV₁(n) − 2p(n) | holds for n ≤ 6500 | part D |
| (−1)ⁿM(n) − F₄(n), n < 200 | 0 (to 10⁻⁷⁰·e^w) | part D |
| ((−1)ⁿV₁ − F₄)·n·e^{−w} at n = 6400, 6401, 6402, 6403 | −0.177, 0.0289, 0.1776, −0.0286 | part D |
| (c − C_J − F₄)·n·e^{−w} there | −0.1769, 0.02891, 0.1776, −0.02866 | part D |
| (c − C_J − C⁽⁴⁾_{J₄})·e^{−√(Vn)/3} at n = 1600, 3600, 6400, 6401 | 0.0116, −0.00442, 0.00598, 0.000621 | part D |
| (−2p − C_J)·e^{−√(Vn)/3} there | 0.0118, −0.0043, 0.00598, 0.000621 | part D |
| ((−1)ⁿV₁ − C⁽⁴⁾_{J₄})·e^{−√(Vn)/3} there | −1.2·10⁻⁴, −1.2·10⁻⁴, −8.3·10⁻⁶, 3.2·10⁻⁷ | part D |
| n = 6400: \|c − C₄₀ − C⁽⁴⁾_{J₄}\|·e^{−w}, J₄ = 1, 2, 4, 6, 8, 10, 12 | 2.8·10⁻⁵, 1.5·10⁻⁷, 9.9·10⁻⁹, 8.8·10⁻⁹, 8.8·10⁻⁹, 8.8·10⁻⁹, 8.8·10⁻⁹ | part D |
| the exponents at ±i; x\*; 4x\*/√V | at most 0.11485; 0.125892; 0.499847 | part E |

1. **What the numbers say beyond the proofs (verified; the reading is an interpretation).** After both cut series the rest of c(n) is about 0.006·e^{√(Vn)/3} at n = 6400, and it is the rest of −2p(n) after C_J to three digits; the rest of (−1)ⁿV₁(n) after the series of the fourth roots is a thousand times smaller. e^{√(Vn)/3} is the size of the terms of the roots of the order 6 (v216: exponents ±iV/18). This fits the experiments of v192: P carries the orders 2, 6, 10, and v₁ the orders divisible by 4. So both statements of Corollary 84 hold numerically with a wide margin.

2. **Why there are no terms of the order 3 in c(n).** θ₄(q) = (q; q)²_∞/(q²; q²)_∞ is exponentially small near the roots of odd order (**classical**), like e^{−π²/(4N²τ)}, which is more than the growth e^{π²/(20N²τ)} of 𝒪 there (v48). So the bound e^{π²/(180t)} of Corollary 81 of v217 for the rest of the circle is not sharp for θ₄·𝒪; it is not what limits Theorem 232.

3. **What limits the error.** The arc 8 ≤ σ ≤ √224 at q = −1, where v218 uses only the size of the leading exponential. To come down to the terms of the sixth roots one needs: the cut at q = −1 on a longer arc (a larger radius R, or the true rate); a bound for θ₄·𝒪 on the rest of the circle that uses the smallness of θ₄; and the two series of the sixth roots.

4. **For the second instance.** The identity for ρ̂⁽⁴⁾ and the factor 2 from the base Q²; that the proofs of v211 use nothing of Φ_i beyond what is listed in the proof of Lemma P273 (in particular the amplitude A_c for c = −z, where the branch point of the product near the saddle is w = −1); the lower ray in the completion (J₄/t < n here, J/t > n at q = −1); Corollary 83 (a) against the paper itself.

---

## 6. Open

1. **Either statement of Corollary 84** (done in v220: −2p(n) = C_J(n) + O(e^{0.4999√n}), by a bound for P on the circle away from q = −1 and for v₁ near q = 1; no expansion of P or v₁ is needed).
2. **The error down to the sixth roots** (remark 3; v221 reduces it to the arc at q = −1, Corollary 88 there; v225 proves that statement, Theorem 236 and Corollary 91).
3. **The term of the sixth roots in p(n)**, which the numbers show: its leading term from Theorem 229 of v216 and θ₄ at the sixth roots (evaluated in v221: S₆(n) = 3^{−7/12}n^{−1/2}e^{√(Vn)/3}cos(√(Vn)/3 + πn/3 + π/4), and the whole series tested against p(n)).

---

## Scripts

`psi_star/v219/fourth_cut.py` with `run_log.txt` (9 checks, 36 seconds; mpmath, numpy; python-flint through the engine of `psi_star/v214/large_orders.py`), `psi_star/v219/README.md`.
