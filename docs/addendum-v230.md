# Mock theta search: addendum v230 (the odd-even partitions: the conjugate saddle at q = 1. The saddle series is one rational function of the saddle point, and the Galois conjugate of the saddle of the main series is a saddle on the next sheet, far from the branch points; so the Borel function of the main series is analytic in the disc of radius 1.95 (0.26 in v210), |α_j| ≤ K·j!·1.95^{−j}, and the Bessel series M(n) of the note converges; what this gives for the sharp exponent in Conjecture 1, and what is still missing)

Session of 14 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v229.md`. Task: Conjecture 1 of the note with every c > √Cl₂/2. This addendum finds what blocks it at q = 1 and removes the block; the theorem for OE(n) itself is not proved here (§5 gives the remaining steps).

**Independent check** (Claude Opus, 15 Dec 2026, `psi_star/v230/check_v230.py`; own code throughout, nothing from `conjugate.py` or `large_orders.py`). All proofs were read line by line, with the five points listed for the second instance in §7; no gap. **Lemma P299** by my own certificate: the boundary of G̃ cut into 454 axis-parallel segments, f̃ enclosed in python-flint balls on each whole segment (no Lipschitz constant needed), |f̃| ≥ 2.00007 > 2.0 on every segment; the winding number from the arguments of the quotients of the end values, each segment's image lying in a disc that misses 0, is 2 (to 10⁻¹⁶). In the strip 𝕊 the continuations of Li₂(e^{iû}) and log(1 − e^{iû}) are the principal branches (e^{iû} never lies on [1, ∞) there); they agree with the formula of the text below the axis to 5·10⁻⁴¹. f̃(û^σ) = f̃′(û^σ) = 0 and f̃″ = 1 − 1/(2φ) = 0.690983 (10⁻⁴²); π·dist(G̃, 2πℤ) = 2.1727; max |f̃′| on a 61 × 61 grid of the rectangle is 3.24 (the text's bound 7.2 is safe); from 25 starting points Newton's method finds no critical point of Φ⁽⁻¹⁾ in the strip other than û^σ. **Lemma P298** and **Theorem 240** (a) by a second implementation of the saddle series (Taylor coefficients of the phase, of A and of the ε_i computed numerically, the coordinate 𝗌 and its inverse as power series, T_j = Σ_{m+i=j}(2m − 1)!!·h_{i,2m}/h_{0,0}): ϱ_j(φ) and ϱ_j(−1/φ) for j ≤ 5 agree with the table of §6; e^{τ/8}Σϱ_j(φ)τ^j equals my α_j (recipe_ball of v214) for j ≤ 6 to 2·10⁻⁴⁶ (α₁ = −√5/40, α₂ = 69/3200); at the saddle π/3 it gives my β_j (β₁ = −(17√3/216)i) to 7·10⁻⁴⁸; Σϱ_j(−1/φ)τ^j = e^{−τ/4}Σϱ_j(φ)(−τ)^j for j ≤ 6 to 2·10⁻⁴⁶, and fails without the factor e^{−τ/4}. Theorem 240 (b), (c) on my α_j, j ≤ 60: max |α_j|·1.95^j/j! = 1 (at j = 0), 2·10⁻²¹ at j = 60, and (|α_j|/j!)^{1/j} = 0.20582, 0.22444, 0.23211 at j = 20, 40, 60, as in the table; Γ(i + ½) ≤ 2Γ(j + ½) for i ≤ j ≤ 60. **Corollary 95** (a): at n = 50 and 400 the terms of M(n) are at most 0.011·(A₀/1.95)^j·e^{2√(A₀n)}, and the series converges fast (M(400) = 3 931 807 051.17 against OE(400) = 3 930 015 413; |OE − M| is 0.004·e^{0.994√n}); (b), (c) were read. One slip in the text (a remark, not used in a proof): §2, remark "why here and not at u₀", says that the other critical points of Φ⁽⁻¹⁾ on the closure of 𝕊 are i·log φ and 2π + i·log φ; there f̃′ = ∓π, so they are critical points of Φ (the sheet 0), not of Φ⁽⁻¹⁾; |f̃| = 4.2274 there, as stated. Φ⁽⁻¹⁾ has no critical point in 𝕊 other than û^σ (z² + z = 1 and the principal branch exclude z = 1/φ). My slip: the first run took the α_j from recipe_ball at 300 bits, where α₆₀ has no correct digit (it gave 0.301 at j = 60); at 600 bits, as in my check of v214, the value is right.

Labels: **proved** (a complete argument is written here), **proved (computer-assisted)** (the argument uses inequalities certified by the script in ball arithmetic at grid points, with a Lipschitz constant proved here), **proved, given …**, **classical**, **verified**, **numerical**, **derivation** (steps that are not written as proofs).

Notation. As in v210 and v213. V = Cl₂(π/3) = 1.01494, A₀ = π²/20 = 0.49348, φ = (1 + √5)/2. q = e^{−τ}, τ = t(1 + iσ), ϰ = Re(1/τ) = 1/(t(1 + σ²)), Q = e^{−2τ}. g₁(τ) = 𝒪(e^{−τ}) = Σ_m e^{−τm(m+1)/2}/(Q; Q)_m. û is the variable of the integrand at q = 1 (called u in v210), z = e^{iû}, y = z/(1 − z). Φ(û) = −û²/2 + Li₂(e^{iû})/2, with the saddle u₀ = i·log φ (z = 1/φ, y = φ), Φ(u₀) = A₀, f = A₀ − Φ. A(û) = e^{iû/2}(1 − e^{iû})^{−1/2}. ρ̂, E and the set Ω = {(û, s): û ∉ 2πℤ, |s| < π·dist(û, 2πℤ)} are those of Lemmas P238, P239 of v210. 𝔟 is the function of Lemma P242 of v210 (§4 there), 𝔟 = Σ_j 𝔟_jσ^j; α_j are the coefficients of the main series of the note (a_j in v210; equal by Theorem 226 of v213). c_j(y₀) are the rational functions of Lemma P251 of v213 (c₀ = 1, c_j(φ) = α_j). The strip 𝕊 = {0 < Re û < 2π}; on 𝕊 the functions Li₂(e^{iû}), log(1 − e^{iû}) and A(û) are continued analytically from Im û > 0 (for Im û < 0: Li₂(e^{iû}) = −Li₂(e^{−iû}) − π²/6 + (û − π)²/2 and log(1 − e^{iû}) = i(û − π) + log(1 − e^{−iû}), as in Lemma P289 (b) of v227).

    Φ⁽⁻¹⁾(û) = Φ(û) + π·û − π²/2 = −(û − π)²/2 + Li₂(e^{iû})/2    on 𝕊    (the phase on the sheet −1; it is the phase of g₋₁ in the variable û − π),
    û^σ = π − i·log φ    (z = −φ, y = −1/φ, the conjugate of φ in ℚ(√5)),    f̃ = −A₀ − Φ⁽⁻¹⁾,
    G̃ = {û: π − 2.45 < Re û < π + 2.45, −3.2 < Im û < 2.2} ⊂ 𝕊,    R = 1.95. *(Stress test 24a, 24 Dec 2026: the nearest singularity of the Borel function of α_j is at −3.94781 (Domb–Sykes), i.e. 2π²/5, the true rate of the text; R = 1.95 is 49% of it. The parity α_j ∈ ℚ (j even), ∈ ℚ√5 (j odd) implied by Theorem 240 (a) and Lemma P298 (b) is confirmed by PSLQ for j ≤ 18.)*

---

## 0. Summary

1. **What blocks the sharp exponent at q = 1 (derivation; §5).** For OE(n) = M(n) + (−1)ⁿW(n) + O(e^{c√n}) with every c > √V/2 the main series must be controlled up to a relative error e^{−(A₀−V/16)/t} on the circle of the radius t = √V/(4√n). With bounds |α_j| ≤ K·j!·ρ^{−j} this needs ρ > A₀ − V/16 = 0.4301, on every contour. The method of v210 (the inverse of the phase on a rectangle around the saddle) cannot give more than π²/30 = 0.3290: this is |f| at the point û = 0, where the two factors of the split integrand are singular (the product is not; v214). v210 had 0.26.
2. **Lemma P298 (the saddle series is universal; proved; §1).** For a saddle û\* of Φ plus a linear function, on any sheet, the normalised coefficients 𝔟_jΓ(j + ½)/(𝔟₀Γ(½)) of the Borel function built as in v210 are values ϱ_j(y\*) of rational functions ϱ_j ∈ ℚ[y, (1 + y/2)^{−1}] at y\* = z\*/(1 − z\*); they do not depend on the sheet. At y = φ and at y = −1/φ: e^{τ/8}·Σϱ_j(y)τ^j = Σc_j(y)τ^j, and Σϱ_j(−1/φ)τ^j = e^{−τ/4}·Σϱ_j(φ)(−τ)^j.
3. **Lemma P299 (the conjugate saddle; proved (computer-assisted); §2).** The point û^σ = π − i·log φ is a saddle of Φ⁽⁻¹⁾ with the value −A₀, in the middle of the strip 𝕊, at the distance 3.18 from the branch points 0 and 2π. On the boundary of G̃, |f̃| > 2.0, and û^σ is the only zero of f̃ in G̃. So the Borel function 𝔟^σ of this saddle is analytic and bounded on |σ| ≤ 1.95.
4. **Theorem 240 (the main series; proved (computer-assisted), given Lemmas P298, P299, Lemmas P242, P243 of v210 and Theorem 226, Corollary 76 of v213; §3).** (a) Σ𝔟^σ_jΓ(j + ½)τ^j/𝔟^σ₀ = e^{−τ/4}·Σ𝔟_jΓ(j + ½)(−τ)^j/𝔟₀. (b) |𝔟_j| ≤ K·1.95^{−j}: the function 𝔟 of v210 continues analytically to the disc |σ| < 1.95. (c) |α_j| ≤ K·j!·1.95^{−j} for all j.
5. **Corollary 95 (§4).** (a) (proved, given Theorem 240) The Bessel series M(n) = (2/√5)^{1/2}·Σ_{j≥0} α_j·(A₀/n)^{(j+1)/2}·I_{j+1}(2√(A₀n)) of the note converges absolutely for every n ≥ 1, and M(n) − M_J(n) = O((A₀/1.95)^J·e^{2√(A₀n)}). (b) (proved, given Theorem 240 and Theorem 225 of v212) OE(n) = M(n) + (−1)ⁿ·W_{⌊√n/4⌋}(n) + O(e^{0.994√n}) with the full series M(n). (c) (proved, given Theorem 240 and the proof of Lemma P243 (b) of v210) The remainder bound of Lemma P243 (b) holds with 1.95 in the place of ρ = 0.26.
6. **Numerics (§6).** The certificate: 103 004 boundary points, smallest |f̃| = 2.01045, winding number 2. The recipe of Lemma P298 gives β₁ = −(17√3/216)i at y = e^{2πi/3} and the exact α_j for j ≤ 9 at y = φ (10⁻³¹); the relation of Theorem 240 (a) holds for j ≤ 9 to 2·10⁻³¹. |α_j|·1.95^j/j! ≤ 1 for j ≤ 80 (it is 10⁻²⁷ at j = 80).
7. **What is not proved.** The theorem for OE(n) with the error O(e^{(√V/2+ε)√n}). §5 lists the steps that remain; the coefficient bound was the one without a known route. The true rate 2π²/5 = 3.948 of the α_j (the box could be enlarged towards 3.6, not to the rate). Nothing of this kind at q = −1: there the two saddles are complex conjugates of each other and lie symmetrically (§7 remark 3).

---

## 1. The saddle series is universal

**Setting.** Let D ⊂ ℂ ∖ 2πℤ be a simply connected domain on which Li₂(e^{iû}) and (1 − e^{iû})^{−1/2} are continued analytically (some branches), 𝚽 = −û²/2 + Li₂(e^{iû})/2 + ℓ(û) with a polynomial ℓ of degree at most 1, and 𝐀 = c·e^{iû/2}·(1 − e^{iû})^{−1/2} with a constant c ≠ 0. Let û\* ∈ D be a critical point of 𝚽, z\* = e^{iû\*}, y\* = z\*/(1 − z\*), β = −𝚽″(û\*) = 1 + y\*/2 ≠ 0. As in v210 §3, §4: 𝗌 is the coordinate near û\* with 𝗌²/2 = 𝚽(û\*) − 𝚽(û) (one of the two), u(𝗌) its inverse, a(𝗌) = 𝐀(u(𝗌))·u′(𝗌), and for 𝗌 = (2r)^{1/2}

    ã(r) = [a(𝗌) + a(−𝗌)]/√2,    ẽ(r, s) = [a(𝗌)E(u(𝗌), s) + a(−𝗌)E(u(−𝗌), s)]/√2,    𝔟\*(σ) = ã(σ) + σ·∫₀¹ ϑ^{−1/2}·ẽ(ϑσ, (1 − ϑ)σ) dϑ,

analytic near σ = 0 (E is analytic on Ω, and near (û\*, 0) the arguments stay in a compact subset of Ω). Write 𝔟\* = Σ𝔟\*_jσ^j and T_j = 𝔟\*_jΓ(j + ½)/(𝔟\*₀Γ(½)).

**Lemma P298 (the saddle series; proved, given Lemmas P238, P239 and P243 (a) of v210 and Theorem 226, Corollary 76 of v213).** (a) There are rational functions ϱ_j ∈ 𝕂 := ℚ[y, (1 + y/2)^{−1}], ϱ₀ = 1, depending on nothing but j, such that T_j = ϱ_j(y\*) in every setting as above (every D, every branch, every ℓ, c, and both choices of 𝗌).

(b) For y = φ and for y = −1/φ: e^{τ/8}·Σ_j ϱ_j(y)τ^j = Σ_j c_j(y)τ^j as formal series.

(c) Σ_j ϱ_j(−1/φ)·τ^j = e^{−τ/4}·Σ_j ϱ_j(φ)·(−τ)^j.

*Proof.* (a) *The function E near s = 0.* By the proof of Lemma P238 (a) of v210 and its Remark 1, for |s| < π·dist(û, 2πℤ): ρ̂(z, s) = Σ_{k≥1} B_{2k}·2^{2k−1}·Li_{2−2k}(z)·s^{2k−2}/((2k)!(2k − 2)!), the Borel transform of the series L(τ) = Σ_{k≥1} B_{2k}(2τ)^{2k−1}Li_{2−2k}(z)/(2k)! (τ^{m+1} ↦ s^m/m!). The convolution of s^a/a! and s^b/b! along a segment from 0 is s^{a+b+1}/(a + b + 1)!, so the Borel transform turns products of series without constant term into convolutions, and E = Σ_{k≥1} ρ̂^{∗k}/k! is the Borel transform of e^{L} − 1:

    E(û, s) = Σ_{i≥1} ε_i(û)·s^{i−1}/(i − 1)!,    Σ_{i≥0} ε_i(û)τ^i = exp(Σ_{k≥1} B_{2k}(2τ)^{2k−1}Li_{2−2k}(z)/(2k)!),    ε₀ = 1,

near s = 0. *The coefficients of 𝔟\*.* Let a(𝗌)·ε_i(u(𝗌)) = Σ_k h_{i,k}𝗌^k. Then ã(r) = √2·Σ_m h_{0,2m}(2r)^m and ẽ(r, s) = √2·Σ_{m, i≥1} h_{i,2m}(2r)^m s^{i−1}/(i − 1)!. With σ·∫₀¹ ϑ^{−1/2}(ϑσ)^m((1 − ϑ)σ)^{i−1}dϑ = σ^{m+i}·Γ(m + ½)(i − 1)!/Γ(m + i + ½):

    𝔟\*_j·Γ(j + ½) = √2·Σ_{m+i=j} 2^m·Γ(m + ½)·h_{i,2m} = √(2π)·Σ_{m+i=j} (2m − 1)!!·h_{i,2m}        ((−1)!! = 1).

*The field.* Put X = i(û − û\*). With θ = z·d/dz: Li_{−n}(z) = θⁿy =: p_n(y), p₀ = y, p_{n+1} = y(1 + y)·p_n′ (polynomials with integer coefficients), and d/dû = i·θ on functions of z. So 𝚽″ = −1 − y/2 and 𝚽^{(k)} = −i^{k−2}p_{k−2}(y)/2 for k ≥ 3 (ℓ does not enter). With x = û − û\* = −iX: x² = −X² and i^{k−2}x^k = −X^k, so

    𝚽(û\*) − 𝚽(û) = (β/2)x² + Σ_{k≥3} i^{k−2}p_{k−2}(y\*)x^k/(2·k!) = −(β/2)·X²·(1 + Σ_{k≥1} c_kX^k),    c_k = p_k(y\*)/(β·(k + 2)!) ∈ 𝕂(y\*),

where 𝕂(y\*) denotes the values at y\* of the elements of 𝕂. Put S = i·𝗌/β^{1/2} for the root β^{1/2} = 𝗌′(û\*). Then S² = −𝗌²/β = X²(1 + Σc_kX^k), and S = X + … (because 𝗌 = β^{1/2}x + … and ix = X), so S = X·(1 + Σc_kX^k)^{1/2} and X = S·(1 + Σ_{k≥1} d_kS^k) with d_k ∈ 𝕂(y\*). Next, z = z\*e^{ix} = z\*e^{X}, (1 − z)/(1 − z\*) = 1 − y\*(e^{X} − 1) and y = y\*e^{X}/(1 − y\*(e^{X} − 1)) are power series in X with coefficients in ℚ[y\*]; so 𝐀(û)/𝐀(û\*) = e^{X/2}(1 − y\*(e^X − 1))^{−1/2} and every ε_i(û) (a polynomial in the p_n(y) with rational coefficients) are power series in X over ℚ[y\*]. Finally u′(𝗌) = dx/d𝗌 = (−i)·(dX/dS)·(i/β^{1/2}) = β^{−1/2}·dX/dS. Together

    a(𝗌)·ε_i(u(𝗌)) = 𝐀(û\*)·β^{−1/2}·Σ_k g_{i,k}S^k,    g_{i,k} ∈ 𝕂(y\*),    g_{0,0} = 1,

where the g_{i,k} are obtained from y\* by a procedure that does not involve D, the branches, ℓ, c or the choice of 𝗌. With S^{2m} = (−β)^{−m}𝗌^{2m}: h_{i,2m} = 𝐀(û\*)β^{−1/2}(−β)^{−m}g_{i,2m}, and T_j = Σ_{m+i=j} (2m − 1)!!·(−β)^{−m}·g_{i,2m}(y\*) =: ϱ_j(y\*). (The other choice of 𝗌 replaces 𝗌 by −𝗌 and changes neither ã nor ẽ.)

(b) At y = φ the setting is that of v210 (D the upper half-plane with |Re û| < π, ℓ = 0, û\* = u₀), so T_j = 𝔟_jΓ(j + ½)/(𝔟₀Γ(½)), and Lemma P243 (a) of v210 says (2/√5)^{1/2}Σa_jτ^j = (2π)^{−1/2}e^{τ/8}Σ𝔟_jΓ(j + ½)τ^j, that is Σa_jτ^j = e^{τ/8}Σϱ_j(φ)τ^j (the constant terms are 1); and a_j = c_j(φ) by Theorem 226 of v213. So X_j(y) := [τ^j](e^{τ/8}Σϱ_i(y)τ^i) − c_j(y), an element of 𝕂 (c_j ∈ ℚ[y₀, (1 + y₀/2)^{−1}] by Theorem 226), vanishes at y = φ. Its numerator is a polynomial with rational coefficients, so it vanishes at the conjugate −1/φ as well, and 1 + y/2 ≠ 0 there.

(c) By (b) at −1/φ, Corollary 76 of v213 (c_j(−y₀/(1 + y₀)) = (−1)^j c_j(y₀), and −φ/(1 + φ) = −1/φ), and (b) at φ: Σϱ_j(−1/φ)τ^j = e^{−τ/8}Σc_j(−1/φ)τ^j = e^{−τ/8}Σc_j(φ)(−τ)^j = e^{−τ/8}·e^{−τ/8}Σϱ_j(φ)(−τ)^j. ∎

*Check* (script, part B). The procedure of the proof, as a computation with power series in 40 digits: at y = e^{2πi/3} (the saddle of g_i) the series e^{τ/8}Σϱ_jτ^j begins 1 − (17√3/216)i·τ (to 10⁻³⁰; this is β₁) and |β₂| = 0.138921; at y = φ it gives the exact α_j of the engine of v214 for j ≤ 9 (2·10⁻³¹; α₁ = −√5/40, α₂ = 69/3200); (c) for j ≤ 9: 2·10⁻³¹.

*Remark.* (c) is the duality g_s(−τ) = g_{−s}(τ) of the formal series (v213, remark after Corollary 76) seen at the two saddles; the factor e^{−τ/4} is the quotient of the factors e^{τ/8} and e^{−τ/8} that g carries outside the integral. Without it the relation fails already at j = 1 (ϱ₁(−1/φ) = −0.0691, −ϱ₁(φ) = 0.1809).

---

## 2. The conjugate saddle

**Lemma P299 (proved (computer-assisted): part A of the script).**

(a) f̃ is analytic on a neighbourhood of the closed rectangle, |f̃′| ≤ 7.2 there, |f̃| > 2.0 on the boundary of G̃, and û^σ is the only zero of f̃ in G̃, a double zero with f̃″(û^σ) = 1 − 1/(2φ) = 0.69098.

(b) There is an analytic function 𝗌 on G̃ with 𝗌²/2 = f̃ and 𝗌(û^σ) = 0; it maps a subdomain of G̃ one-to-one onto the disc |𝗌|²/2 < 2.0, and its inverse u(𝗌) is analytic there with values in G̃.

(c) G̃ has the distance π − 2.45 = 0.6916 from 2πℤ, and π·0.6916 = 2.1727 > 2.0. So for |σ| ≤ R = 1.95 and 0 ≤ ϑ ≤ 1 the pairs (u(±(2ϑσ)^{1/2}), (1 − ϑ)σ) lie in a compact subset of Ω.

(d) The function 𝔟^σ of §1 for 𝚽 = Φ⁽⁻¹⁾, 𝐀 = A (continued on 𝕊), û\* = û^σ is analytic and bounded on |σ| ≤ 1.95. Hence |𝔟^σ_j| ≤ K_σ·1.95^{−j} for all j ≥ 0.

*Proof.* (a) The closed rectangle lies in 𝕊 (π − 2.45 > 0.69), where Li₂(e^{iû}) and log(1 − e^{iû}) are analytic. f̃(û^σ) = 0: for Im û < 0, Φ⁽⁻¹⁾ = −(û − π)²/4 − Li₂(e^{−iû})/2 − π²/12, and at û^σ: (û − π)² = −log²φ, e^{−iû} = −1/φ, Li₂(−1/φ) = −π²/15 + log²φ/2 (**classical**), so Φ⁽⁻¹⁾(û^σ) = −π²/20. f̃′ = (û − π) + (i/2)·log(1 − e^{iû}), which vanishes at û^σ (log(1 − z) = log(1 + φ) = 2·log φ and û^σ − π = −i·log φ), and f̃″ = 1 + y/2 = 1 − 1/(2φ). *The bound for f̃′.* |û − π| ≤ (2.45² + 3.2²)^{1/2} < 4.031. For û = ξ + iη in the closed rectangle with η ≥ 0: |1 − e^{iû}| ≤ 2, and |1 − e^{iû}|² = (1 − e^{−η})² + 4e^{−η}sin²(ξ/2) ≥ min_{η≥0} [(1 − e^{−η})² + 4·sin²(0.3458)·e^{−η}] ≥ 0.406 (ξ/2 ∈ [0.3458, π − 0.3458]); so |log(1 − e^{iû})| ≤ max(|ln 0.637|, ln 2) + π/2 < 2.264 (the real part of 1 − e^{iû} is positive). For η < 0: log(1 − e^{iû}) = i(û − π) + log(1 − e^{−iû}), and the last term is bounded in the same way (−û̄ + 2π is a point of the first kind). So |f̃′| ≤ 4.031 + (4.031 + 2.264)/2 < 7.2 (part A5). *The boundary.* Part A1 evaluates f̃ in ball arithmetic at 103 004 points of the boundary, consecutive points at most δ = 2·10⁻⁴ apart, the corners among them: the smallest |f̃| is 2.01045. Every boundary point is within δ/2 of a grid point along the boundary, so |f̃| ≥ 2.01045 − 7.2·10⁻⁴ > 2.0. *The zeros.* Between consecutive grid points f̃ moves by at most 7.2δ < 2 (the largest observed step is 0.00065), so the change of the argument along each piece is the principal argument of the quotient of the end values; their sum, in ball arithmetic, is 2·2π (winding number [2.000000000 ± 2·10⁻²¹], part A2). So f̃ has exactly two zeros in G̃ with multiplicity, and û^σ is a double zero.

(b) As Lemma P240 (b) of v210: f̃(û)/(û − û^σ)² has no zeros on the simply connected G̃, 𝗌 = (û − û^σ)(2f̃/(û − û^σ)²)^{1/2}; on the boundary |𝗌|²/2 > 2.0, 𝗌 has one simple zero, and by the argument principle every value with |𝗌|²/2 < 2.0 is taken exactly once.

(c) The points of 2πℤ nearest to G̃ are 0 and 2π, at the horizontal distance π − 2.45 from the vertical sides. For |σ| ≤ 1.95: |(2ϑσ)^{1/2}|²/2 ≤ 1.95 < 2.0, so u(±(2ϑσ)^{1/2}) lies in a compact subset of G̃, and |(1 − ϑ)σ| ≤ 1.95 < π·dist(G̃, 2πℤ).

(d) As Lemma P242 (a) of v210: by (c), E is analytic and bounded at the arguments that occur (Lemmas P238 (b), P239 (a) of v210), a(𝗌) is analytic on |𝗌|²/2 ≤ 1.95, ã and ẽ are even in 𝗌 and so analytic in r, and ϑ^{−1/2} is integrable. Cauchy's estimate on |σ| = 1.95 gives the bound for the coefficients. ∎

*Remark (why here and not at u₀).* The real saddle u₀ = i·0.4812 lies at the distance 0.48 from the branch point û = 0, and f(0) = A₀ − π²/12 = −π²/30: no region around u₀ that avoids û = 0 is mapped by f onto a disc of a radius above 0.329. The conjugate saddle lies in the middle of the strip, at the distance |π − i·log φ| = 3.18 from 0 and 2π, where |f̃| = |−A₀ + π²/2 − π²/12| = 3.62; Φ⁽⁻¹⁾ has no other critical point in 𝕊 (z² + z = 1 on the principal branch excludes z = 1/φ), and at the critical points û = i·log φ and 2π + i·log φ of Φ itself (z = 1/φ) |f̃| = 4.23.

---

## 3. The main series

**Theorem 240 (proved (computer-assisted), given Lemmas P298, P299, Lemmas P242 (a), P243 (a) of v210, and Theorem 226 and Corollary 76 of v213).**

(a) As formal series, Σ_j 𝔟^σ_j·Γ(j + ½)·τ^j/𝔟^σ₀ = e^{−τ/4}·Σ_j 𝔟_j·Γ(j + ½)·(−τ)^j/𝔟₀.

(b) There is K with |𝔟_j| ≤ K·1.95^{−j} for all j ≥ 0. So the function 𝔟 of Lemma P242 of v210 (analytic on |σ| ≤ 0.26 there) has an analytic continuation to the disc |σ| < 1.95, with |𝔟(σ)| ≤ K/(1 − |σ|/1.95) and |𝔟(σ) − Σ_{j<J} 𝔟_jσ^j| ≤ K·(|σ|/1.95)^J/(1 − |σ|/1.95).

(c) There is K′ with |α_j| ≤ K′·j!·1.95^{−j} for all j ≥ 0.

*Proof.* (a) Lemma P298 (a) for the setting of v210 (y\* = φ) and for the setting of Lemma P299 (d) (y\* = −1/φ) gives the two sides as Σϱ_j(−1/φ)τ^j and e^{−τ/4}Σϱ_j(φ)(−τ)^j; Lemma P298 (c).

(b) Compare the coefficients of τ^j in (a) multiplied by e^{τ/4}:

    (−1)^j·𝔟_jΓ(j + ½)/𝔟₀ = Σ_{k=0}^{j} (1/4)^k/k!·𝔟^σ_{j−k}Γ(j − k + ½)/𝔟^σ₀.

For 0 ≤ i ≤ j: Γ(i + ½) ≤ 2Γ(j + ½) (Γ(½) = 1.7725, Γ(3/2) = 0.8862 is the smallest value at half-integers, and Γ increases from there). With Lemma P299 (d): |𝔟_j| ≤ 2|𝔟₀/𝔟^σ₀|·K_σ·1.95^{−j}·Σ_k (1.95/4)^k/k! ≤ 2e^{0.49}|𝔟₀/𝔟^σ₀|K_σ·1.95^{−j}. The series Σ𝔟_jσ^j therefore converges on |σ| < 1.95 and continues 𝔟.

(c) By Lemma P243 (a) of v210, (2/√5)^{1/2}a_j = Σ_{i+m=j} c_i/(8^m m!) with c_i = (2π)^{−1/2}𝔟_iΓ(i + ½); so |a_j| ≤ C·K·2Γ(j + ½)·1.95^{−j}·e^{1.95/8}, and Γ(j + ½) ≤ 2·j!. a_j = α_j (Theorem 226 of v213). ∎

*Check* (script, parts B3, C). (a) for j ≤ 9 from the two saddles: 2·10⁻³¹. |α_j|·1.95^j/j! for j ≤ 80 from the exact α_j: largest value 1 (at j = 0), 1.2·10⁻²⁷ at j = 80. (|α_j|/j!)^{1/j} = 0.2058, 0.2244, 0.2321, 0.2364 at j = 20, 40, 60, 80, approaching 5/(2π²) = 0.2533 from below: the true rate is 2π²/5 = 3.948 (numerical, v48, v214), and 1.95 is half of it.

---

## 4. Consequences that are immediate

**Corollary 95 (the Bessel series converges; proved, given Theorem 240, Theorem 225 of v212 and the proof of Lemma P243 (b) of v210).** (a) (given Theorem 240 (c)) For every n ≥ 1 the series

    M(n) = (2/√5)^{1/2}·Σ_{j≥0} α_j·(A₀/n)^{(j+1)/2}·I_{j+1}(2√(A₀n))

of the note converges absolutely, and |M(n) − M_J(n)| ≤ C·(A₀/1.95)^J·e^{2√(A₀n)} for all J ≥ 0, n ≥ 1 (A₀/1.95 = 0.2531; M_J is the sum of the terms with j < J).

(b) (given (a) and Theorem 225 of v212) OE(n) = M(n) + (−1)ⁿ·W_{⌊√n/4⌋}(n) + O(e^{0.994√n}), with the full series M(n).

(c) (given Theorem 240 (b) and the proof of Lemma P243 (b) of v210) For 0 < t ≤ t₀, |σ| ≤ λ = √15 and every J ≥ 1:

    |g₁(τ) − (2/√5)^{1/2}·e^{A₀/τ}·Σ_{j<J} α_jτ^j| ≤ C·t^{−1/2}·e^{0.2445/t} + C·e^{A₀ϰ}·(e^{−ϰ/4} + J·max{Γ(j + ½)·(1.95ϰ)^{−j}: min(J, 0.225ϰ) ≤ j ≤ J}).

*Proof.* (a) For ν ≥ 0 and x > 0: I_ν(x) = (x/2)^ν/Γ(ν + 1)·Σ_k (x²/4)^k/(k!(ν + 1)_k) ≤ (x/2)^ν·I₀(x)/Γ(ν + 1) ≤ (x/2)^ν e^x/Γ(ν + 1) (**classical**). So the j-th term is at most |α_j|·(A₀/n)^{(j+1)/2}·(A₀n)^{(j+1)/2}·e^{2√(A₀n)}/(j + 1)! ≤ K′A₀·(A₀/1.95)^j·e^{2√(A₀n)}, and the sum over j ≥ J is a geometric series.

(b) In Theorem 225 of v212 the main series is cut after J(n) = ⌊0.5162√n⌋ terms. By (a) the rest is at most C·exp((2√A₀ − 0.5162·ln(1.95/A₀))·√n) = C·e^{0.696√n}.

(c) The proof of Lemma P243 (b) of v210 uses of ρ only that |𝔟_j| ≤ K_bρ^{−j} and σ₁ < ρ (the Taylor remainder on [0, σ₁], the sum Σ(σ₁/ρ)^j, and |c_i| ≤ K·i!·ρ^{−i}); with Theorem 240 (b) it holds for ρ = 1.95, σ₁ = ¼ as before (0.9σ₁ = 0.225). ∎

*Remarks.* 1. v210 (§0 item 6) noted that with the rate 0.26 the Bessel series is not shown to converge, which needs a rate above A₀ = 0.493. This is now proved. Whether the sum M(n) of the convergent series has a meaning beyond (b), for instance as the arc integral at q = 1 up to a smaller error, is the question of §5. 2. For the series W(n) at q = −1 the same would need a rate above |A₁| = V/2 = 0.5075; the certified rate is 0.48 (v222), the true one V = 1.015. So the convergence of W(n) is missed by 0.03 (**not proved**).

---

## 5. The sharp exponent in Conjecture 1: what is needed (derivation)

Carried out in v232 (Theorem 243 there), with items 2 and 4 below replaced by a shorter argument: the path of steepest descent is a graph over the real axis, so no lift and no tail has to be certified, and the gain is A₀ itself. What follows is the plan as it was written on 14 Dec; nothing in this section is itself a proof.

*The frame* is that of Theorem 231 of v218, with 𝒪 in the place of θ₄·𝒪: the circle of the radius t = √V/(4√n), nt = V/(16t), the limit V/8 = 0.12687 for the exponents (in units of 1/t), sectors of the width Λ at q = ±1 and λ at q = ±i, and the rest by Theorem 230 (a) of v217 (exponent V/16 + π²/180 = 0.11827). The sectors at q = −1 and at q = ±i are those of v218 without the factor θ₄ (the Bessel functions get the index of v211; the term of the fourth roots for OE(n) has the size n^{−3/4}e^{(√V/2)√n}).

*The sector at q = 1* is new (for θ₄·𝒪 the theta function removes it). On it |e^{A₀/τ}| = e^{A₀/(t(1+σ²))}, so at σ = 0 the series must be known up to the relative error e^{−(A₀ − V/16)/t}, A₀ − V/16 = 0.4301.
1. *Necessity of the coefficient bound.* With |α_j| ≤ K·j!·ρ^{−j} the best remainder of the cut series is e^{(A₀−ρ)/τ}, and the integral of e^{(A₀−ρ)/τ+nτ} over any contour is of the size e^{2√((A₀−ρ)n)}; this is below e^{(√V/2)√n} exactly if ρ > A₀ − V/16. So no choice of contour avoids ρ > 0.4301. Theorem 240 gives 1.95.
2. *The Laplace form with a larger gain.* Lemma P242 (b) of v210 has the gain e^{−σ₁ϰ} with σ₁ = ¼ and tails bounded by e^{0.2445/t}, for |σ| ≤ λ. Needed: the gain e^{−γ₀ϰ} with γ₀ > 0.4301 (say 0.45), that is the two arcs of steepest descent u(±𝗌) for 0 ≤ 𝗌²/2 ≤ 0.45, on which 𝔟 is the function of Theorem 240 (b) by analytic continuation; and tails on which H = (|Φ| + Re Φ)/2 ≤ 0.06 (Lemma P241 (a) of v210 then covers every σ). The continuation of the path of steepest descent itself has H = max(Φ, 0) ≤ A₀ − γ₀ = 0.0435; it reaches the real axis at Re û = ±π, so it has to be left before, along a horizontal line of small height y₃, where H tends to y₃²/2. Not yet certified.
3. *The cut.* With J = ⌊√n/2⌋ = ⌊κ/t⌋, κ = √V/8, and ρ = 1.95 the term j = J of the remainder has the exponent V/16 + A₀/m² + κ(ln(κm²/1.95) − 1), m² = 1 + σ²: 0.086 at σ = 0 and negative at σ = 3; the term e^{−γ₀ϰ} has V/16 + (A₀ − γ₀)/m² ≤ 0.107. With ρ = 0.26 or 0.329 no κ works at σ = 0. So one cut, the same as for W in v218, would do.
4. *Beyond σ = 3.* With item 2 the bound |g₁(τ)| ≤ C·t^{−C}·e^{max(A₀/(1+σ²), 0.06)/t} would hold for all |σ| ≤ Λ, in the place of the bound b(σ) of Lemma P267 of v217, which is above V/16 for |σ| < 8.3; A₀/10 = 0.049.

Expected statement: OE(n) = M_J(n) + (−1)ⁿW_J(n) + F₄^{OE}(n) + O(n^{−5/4}e^{(√V/2)√n}) with J = ⌊√n/2⌋ and an explicit term F₄^{OE} of the fourth roots of unity, hence Conjecture 1 with every c > √V/2 (and with c = √V/2).

---

## 6. Numerics

| quantity | value | where |
|---|---|---|
| f̃ on the boundary of G̃: points, smallest \|f̃\|, after the Lipschitz margin | 103 004, 2.01045, 2.00973 > 2.0 | part A1 |
| winding number of f̃ | [2.000000000 ± 2·10⁻²¹]; largest step 0.00065 | A2 |
| the saddle: \|f̃\|, \|f̃′\| at π − i·log φ; f̃″ | ≤ 10⁻²⁶; 0.6909830056 | A3 |
| π·dist(G̃, 2πℤ) | 2.17270 > 2.0 | A4 |
| the bound for \|f̃′\| | 7.1773 < 7.2 | A5 |
| the recipe at y = e^{2πi/3}: β₁, \|β₂\| | −0.136318813559i = −(17√3/216)i (10⁻³⁰); 0.13892104 | B1 |
| the recipe at y = φ against the exact α_j, j ≤ 9 | 2.0·10⁻³¹; α₁ = −√5/40, α₂ = 69/3200 | B2 |
| Theorem 240 (a), j ≤ 9 | 2.1·10⁻³¹ | B3 |
| ϱ_j(φ), j = 0, …, 5 | 1, −0.180902, 0.0363627, −0.0131763, 0.00898916, −0.00869676 | B |
| ϱ_j(−1/φ), j = 0, …, 5 | 1, −0.0690983, 0.0223873, 0.00713464, 0.00652308, 0.00678784 | B |
| max_{j≤80} \|α_j\|·1.95^j/j!; the value at j = 80 | 1 (at j = 0); 1.24·10⁻²⁷ | C1 |
| (\|α_j\|/j!)^{1/j} at j = 20, 40, 60, 80 | 0.20582, 0.22444, 0.23211, 0.23639 (limit 5/(2π²) = 0.2533) | C1 |
| the same test with the radius 0.26 of v210: \|α₈₀\|·0.26⁸⁰/80! | 1.2·10⁻⁹⁷ | C |

---

## 7. Remarks

1. **What is new and what is not.** That the second saddle carries the Galois conjugate series is in the note (found numerically in v50; the parity of the α_j is Corollary 76 of v213). New here: that the Borel function at the second saddle is *the same function* up to the explicit factor of Theorem 240 (a), so that analyticity proved at one saddle is analyticity at the other; and that the second saddle lies where the method of v210 has room. In the literature on the resurgence of state integrals (Garoufalidis–Gu–Mariño; Fantini–Wheeler, arXiv:2410.20973) relations between the series at different critical points are standard (from memory); whether this one, or its use for a bound on the coefficients, is stated there was not checked, no search was made for this addendum, and nothing here is a claim of priority.
2. **The size of the box.** G̃ was chosen so that the three constraints nearly meet: |f̃| on the vertical sides (2.0105), π times the distance from the branch points (2.1727), and the room below (2.25 on the lower side). The constraints π·(π − a) and |f̃| on the sides cross near a = 2.45. A method that does not need |s| < π·dist(û, 2πℤ) for E could go to about 3.6 (the value of |f̃| at the branch points), not to the rate 3.948.
3. **q = −1.** There y = e^{2πi/3} and the conjugate is e^{−2πi/3}: the saddle of g₋ᵢ, the mirror image, with the same geometry. Lemma P298 holds there too (part B1) but gives nothing new. The certified radius at q = −1 stays 0.48 (v222).
4. **The dual factor.** For Im û < 0 the function E is used here only as an analytic function on Ω; no integral with it over an unbounded ray occurs, so the dual factor of v218 plays no role in this addendum.
5. **Labels of the inputs.** Lemma P243 (a) of v210, Theorem 226 and Corollary 76 of v213 are proved and checked by the second instance (14 Dec 2026).

**What did not work.**

| what was tried | the test and its outcome | what it means |
|---|---|---|
| a larger rectangle around the real saddle u₀, to raise the radius 0.26 of v210 above 0.4301 | f(0) = −π²/30 exactly: \|f\| = 0.3290 at the branch point û = 0, which lies 0.48 below u₀; v210 has 0.2892 on its boundary | the inverse of the phase near u₀ cannot be certified on a disc above 0.329; the singularity at û = 0 is one of the split, not of 𝔟 (v214), but the method does not see that |
| another contour for the arc at q = 1 (a larger radius near q = 1) | the remainder e^{(A₀−ρ)/τ+nτ} has the saddle value 2√((A₀ − ρ)n) on every contour | the condition ρ > A₀ − V/16 is not an artefact of the circle |
| the plain reflection 𝔟^σ(σ) = 𝔟(−σ) at the conjugate saddle | ϱ₁(−1/φ) = −0.0691 against −ϱ₁(φ) = 0.1809 | the factor e^{τ/8} of g is not symmetric; with e^{−τ/4} the relation holds (part B3) |

**For the second instance.** (i) Lemma P298 (a): that E is the Borel transform of e^L − 1 near s = 0, the Beta integral, and that every ingredient is a power series in X = i(û − û\*) over ℚ[y\*, β^{−1}] (the sign bookkeeping of the c_k is not needed, only the field). (ii) Lemma P298 (b): the Galois step needs X_j ∈ ℚ(y) regular at both points; the only denominators are powers of 1 + y/2. (iii) Lemma P299: the continuation of Li₂ and of the logarithm below the real axis in `ft` and in A3; the Lipschitz bound; that the grid contains the corners. (iv) Theorem 240 (b): the inequality Γ(i + ½) ≤ 2Γ(j + ½). (v) Corollary 95 (c): that the proof of Lemma P243 (b) of v210 uses nothing else of ρ.

---

## 8. Open

1. The steps 2 to 4 of §5 and the adaptation of Theorem 231 of v218 to 𝒪: the theorem for OE(n) with the error O(n^{−5/4}e^{(√V/2)√n}) and the term of the fourth roots of unity.
2. The rate of the α_j above 1.95 (true: 2π²/5); the rate of the β_j above 0.48 (true: V), and with a rate above V/2 the convergence of W(n).
3. Whether M(n), now a convergent series, equals the arc integral at q = 1 up to an error far below e^{(√V/2)√n} (the numbers of v49 suggest much more).

## Scripts

`psi_star/v230/`: `conjugate.py` (23 seconds; python-flint, mpmath; needs `psi_star/v214/large_orders.py` for the exact α_j) with `run_log.txt` (11 checks, all passed) and `README.md`.
