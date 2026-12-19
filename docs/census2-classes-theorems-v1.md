# The double sums of the rank-2 census without saddle volume: four classes, reduced to the third- and fifth-order mock theta functions at the roots of unity where they grow (v1)

Consolidated from addenda v159–v163, v165–v172 and v175 of this repository (7 Dec 2026). §0 was written by Claude Fable 5.2 for this document; Parts 1 to 9 are the proofs, taken unchanged from the addenda in logical order. The file is generated: `psi_star/theorems/assemble_classes.py`.

**Status.** Every proof below was written by one AI model. No statement has been verified by a mathematician. A second model (Claude Opus) rechecked v159 to v171 with its own code and read the proofs; its notes stand at the top of those addenda ("Independent check"), and it found no gap. v172 (the end of Part 7) and v175 (Part 9) were rechecked in the same way. The census itself (`census2/`) is the work of the second model.

**What this document is.** The rank-2 census of this repository lists 4,843 double sums Σ s₁^m s₂^n q^{E(m,n)} F₁(m)F₂(n) with factors (−q)_m^{±1} and classifies them by their growth at roots of unity. For 916 of them a saddle-point count predicts the growth at the roots of odd order by a hyperbolic volume; 24 functions have no such volume. They form four classes of six. This document says what these 24 functions are near the roots of unity where they grow: sums over the fifth-order mock theta functions f₀, f₁ (two classes), 2φ/√5 times ψ₁ or ψ₀/q at q = 1 (a third class), and functions governed by the third-order function f through d1151 = θ₄·f + 4R (the fourth). The method is elementary: bounds for the single terms, and a count of residue classes around the largest term. No modular transformation is used.

---

## 0. Results and map

### 0.0 In brief

- **Odd order (Lemma P155, Theorem 156; proved).** A double sum with two factors 1/(−q; q) and a positive definite form is bounded on every radius of odd order N, and its radial limit is a finite sum f°(ζ) over the residues mod N.
- **The census (Observations M40, M41; numerical).** For 892 of the 916 functions of sign-twist type, log|f°(e^{2πi/N})| grows like Vol·N/2π with the largest saddle volume. The other 24 have no saddle volume and no growth: four complete classes.
- **Two classes are sums over the fifth-order family (Theorems 154, 155, 157; proved).** With Φ(e) = Σ q^{n²+en/2}/(−q)_n (f₀ = Φ(0), f₁ = Φ(2)): the class (1, −1, 2) is 2·Σ_j (−1)^{j−1}(−q)_{j−1}q^{j(1−k₀)}Φ(e + 2j) plus k₀ terms with a false theta function; for the class (1, 1, 2) the corresponding series diverges but is the expansion at every root of even order.
- **Even order N (Theorems 158, 160, 161; proved).** At q = ζe^{−t} the terms of the fifth-order family are of size e^{π²/(15N²t)} at most, terms in one residue class mod N do not cancel, and Φ(e) divided by the residue class 0 of f₀ tends to a finite sum Λ_e(ζ). The two classes have the expansion in the weights (−q)_{j−1} with a proved error, and each member tends to an explicit constant.
- **The limit of f₁/f₀ (Theorems 159, 162, 164; proved).** −φ at q = −1; in general −φ·ζ^{(N−2)/10}, −ζ^{−(N+1)/5}/φ, −ζ^{(N−1)/5}/φ, −φ·ζ^{−(N+2)/10} for N ≡ 2, 4, 6, 8 mod 10; for 5 | N one of f₀, f₁ drops to a lower order, f₁ for h ≡ ±1 and f₀ for h ≡ ±2 mod 5 (ζ = e(h/N)). The proof uses Schur's polynomial identities (Lemma P88 of v107); Schur's theorem on the Rogers–Ramanujan continued fraction at these roots is a by-product (Corollary 37).
- **The class with (−q)_m (Corollary 36, Theorem 163; proved).** It is Σ_m q^{m(m+d)/2}(−q)_m Φ(e + 2m). At q = −1 it tends to f₀ times 1, −φ, 1/φ; at q = 1 it is 2φ/√5 times ψ_d = Σ q^{m(m+d)/2}(−q)_m, with ψ_d of size e^{π²/(60t)}. At a root of odd order N it grows like e^{π²/(60N²t)}, with an explicit constant Ω_{d,e}(ζ) (Theorem 166).
- **The class of d1151 (Lemma P156, Corollary 32, Theorems 153, 165, Corollary 38; proved).** Its six members are combinations of d1151, d1243, f₀, f₁ and 1. At a root of even order the terms peak at q^m = q^n = 2^{−1/N} with the size e^{π²/(6N²t)}, and each member tends to an explicit constant; at q = −1 the proportions are 1, −1/2, 1/2, 0, −1/4, 1/4. Every member of weight d + e ≤ 0 is an explicit Laurent polynomial times d1151 plus fifth-order functions; so all constants are explicit multiples of the constant of d1151, which is never 0 and has a closed form in ℚ(ζ, 2^{1/N}) (Lemma P169, Theorems 172, 173; proved).
- **The exponents of the census.** In its normalisation (growth e^{4π²κ/(N²t)} at a root of order N): κ = 1/60 for the classes (1, 1, 2) and (1, −1, 2) at even order, κ = 1/240 for the class with (−q)_m at odd order, κ = 1/24 for the class of d1151 at even order. These are proved, with a leading term, for all 24 functions at q = −1 or q = 1. For d1243 at q = −1 the leading term cancels, and d1243/(t·d1151) → 1/4 (Theorem 174). d1151 has the exponent 1/24 at every root of even order (Theorem 173).

### 0.1 Setting and notation

|q| < 1, (−q)_n = (−q; q)_n. ζ = e(h/N) = e^{2πih/N} is a primitive N-th root of unity; "at ζ" means q = ζe^{−t}, t → 0⁺. φ = (1 + √5)/2.

**The sums.** f(q) = Σ_{m,n≥0} s₁^m s₂^n q^{(am²+2bmn+cn²+dm+en)/2} F₁(m)F₂(n) with s_i = ±1, a positive definite form, and F_i(n) = 1/(−q)_n or (−q)_n. A class is (a, b, c; s₁, s₂; F₁, F₂); its members differ in (d, e).

**The single sums.** Φ(e) = Σ_{n≥0} q^{n²+en/2}/(−q)_n for even e, with terms T_n(e); f₀ = Φ(0), f₁ = Φ(2) are Ramanujan's fifth-order functions, and Φ(e) + Φ(e + 2) = 2 + q^{1+e/2}Φ(e + 4). G(z) = Σ z^m q^{m(m−1)/2}/(−q)_m, σ_r = G(q^r), π_k = G(−q^k); σ = σ₁ is the function of Andrews, Dyson and Hickerson, π = π₁ = Σ q^{k(3k+1)/2}(1 − q^{2k+1}) a false theta function. ψ_d = Σ q^{m(m+d)/2}(−q)_m: ψ₁ = ψ₁(q), ψ₃ = ψ₀(q)/q (fifth order). f = Σ q^{n²}/(−q)_n² (third order).

**The four classes** (ids of `census2/cands2.json`):

| class | functions | members (d, e) |
| --- | --- | --- |
| B = (1, 1, 2; +, +; 1/(−q), 1/(−q)) | 𝔉_B(d, e) = Σ_n T_n(e)·σ_{r+n}, d = 2r − 1 | d259, d287, d316 = (1, 0), (1, 2), (1, 4); d346, d376, d404 = (3, 0), (3, 2), (3, 4) |
| A = (1, −1, 2; −, +; 1/(−q), 1/(−q)) | 𝔉_A(d, e) = Σ_n T_n(e)·π_{k₀−n}, d = 2k₀ − 1 | d61, d81, d101 = (1, 0), (1, 2), (1, 4); d124, d147, d170 = (3, 0), (3, 2), (3, 4) |
| C = (1, 1, 2; +, +; (−q), 1/(−q)) | 𝔉_C(d, e) = Σ_m q^{m(m+d)/2}(−q)_m·Φ(e + 2m) | d262, d290, d319 = (1, 0), (1, 2), (1, 4); d349, d379, d407 = (3, 0), (3, 2), (3, 4) |
| (2, −1, 2; +, +; 1/(−q), 1/(−q)) | 𝔉(d, e) = Σ q^{m²−mn+n²+(dm+en)/2}/((−q)_m(−q)_n) | d1151, d1176, d1201 = (0, 0), (0, 2), (0, 4); d1243 = (2, 2); d1268 = (2, 4); d1328 = (4, 4) |

**At a root of even order N = 2M.** ν(J) = the number of i ≤ J with i ≡ M mod N. E = Σ_b T_{Nb}(0), the part of f₀ with n ≡ 0 mod N. Λ_e(ζ) = Σ_{c<N} ζ^{c²+ec/2}x^{2c+e/2}/(−ζx; ζ)_c at x = φ^{−1/N}; λ_e = Λ_e for e ≥ 0, continued downwards by λ_e = ζ^{1+e/2}λ_{e+4} − λ_{e+2}. E₂ = the part of d1151 with m ≡ n ≡ 0 mod N, and Ξ_{d,e}(ζ) the double sum of Part 8 at x = 2^{−1/N}.

### 0.2 The results in logical order

Labels as in the addenda: **proved** means a complete argument is written in the part named; "given" names what it rests on.

**Roots of odd order (Part 1).**

- *Lemma P155 (v159; proved).* For odd N: (−ζ; ζ)_{Nk+r} = 2^k(−ζ; ζ)_r, the series of a sum with two factors 1/(−q) converges absolutely at ζ, to a finite sum f°(ζ) over the residues with the factors 1/(1 − s_i/2).
- *Theorem 156 (v165; proved, given P155).* For two factors 1/(−q) and a positive definite form, the terms of f(ρζ) are at most C·θ^{⌊m/N⌋+⌊n/N⌋} with θ < 1, uniformly in ρ; so f(ρζ) → f°(ζ). For a factor (−q)_m with the sign −1 and a factor 1/(−q)_n the radial limit is the regularised value (Theorem 179 of v177; Observation M39 of v159 had it numerically).

**The census (Part 2; numerical).** Observation M40 (v159): the volume rule for the quantum-type functions. Observation M41 (v160): of the 916 functions of sign-twist type, 892 grow at the largest saddle volume and 24 have no saddle volume; these are the four classes of §0.1.

**Exact formulas (Parts 3, 4, 7).**

- *Lemma P156 (v161; proved).* The contiguity relations 𝔉(d, e) + 𝔉(d + 2, e) = 2Φ_{c,s₂}(e) + s₁q^{(a+d)/2}𝔉(d + 2a, e + 2b) and its mirror.
- *Corollary 32 (v161; proved, given P156).* The six members of the class of d1151 in terms of d1151, d1243, f₀, f₁, 1. *Theorem 153 (v162; proved).* (1 − q)·d1243 = Θ·f + 4R with a cone sum Θ of false theta type. (d1151 = θ₄·f + 4R: `docs/d1151-identity.md`.)
- *Lemma P158, Theorems 154, 155 (v163; proved).* σ_r = (−1)^{r−1}(σ − 2Q_{r−1})/(q)_{r−1}; class B as an eta quotient times σ plus a remainder, class A as a Lambert-type series times π plus a remainder.
- *Lemma P159, Theorem 157 (v166; proved, given P158).* π_k = 2Σ_j (−1)^{j−1}(−q)_{j−1}q^{j(1−k)} for k ≤ 0, and class A as a convergent sum over Φ(e + 2j).
- *Corollary 36, first part (v169; proved).* 𝔉_C(d, e) = Σ_m q^{m(m+d)/2}(−q)_m Φ(e + 2m).

**q = −1 (Part 5).**

- *Lemma P160 (v166; proved).* G(z) = 1 + z·Σ(−q)^i(z; q)_i; the remainder of the expansion of G in the weights (−q)_{j−1} is O((−q)_J) on δ ≤ |z| ≤ 1; |T_n(e)| ≤ (4/t)e^{h(nt)/t} with h ≤ π²/60.
- *Theorem 158 (v166; proved, given P160, Theorem 157).* The expansions of both classes at q = −e^{−t} with the error O(t^{⌈J/2⌉−2}e^{π²/(60t)}), respectively t^{⌈J/2⌉−3}.
- *Lemma P161, Theorem 159 (v167; proved).* The two-sided bound for the terms of f₀; an odd term is 2.89 times its even neighbour at the maximum; f₁/f₀ → −φ, f₀ < 0, c·t^{1/2}e^{π²/(60t)} ≤ |f₀|.
- *Corollaries 33, 34 (v166, v167; proved, given these).* d259/f₀ = 2 − 2ρ + (4 − 6ρ)t + O(t²) with ρ = f₁/f₀; the twelve limits 𝔉/f₀ ∈ {±2, ±2φ, ±2φ², ±2/φ}; t·log|𝔉| → π²/60.

**Every root of even order (Part 6).**

- *Lemma P162, Theorems 160, 161, Corollary 35 (v168; proved).* The same at q = ζe^{−t}: the bounds, the expansion with the error O(t^{ν(J)−2}e^{π²/(15N²t)}), Φ(e)/E → λ_e, and the limits of 𝔉_B/E, 𝔉_A/E as sums of M terms.
- *Lemma P163, Theorem 162 (v169; proved, given Corollary 35).* (Λ₀, Λ₂) is an eigenvector, for 1/φ, of a matrix over ℤ[ζ] with determinant −1; for 5 ∤ N both are non-zero.
- *Lemma P164, Theorem 164, Corollary 37 (v170; proved, given Lemma P88 of v107).* The closed form of the limit of f₁/f₀, the case 5 | N, and Schur's theorem at the roots of even order.

**The fourth class (Part 7).** *Corollary 36 (v169; proved, given P162, Theorem 161):* the limits of 𝔉_C/E at the roots of even order. *Theorem 163 (v169; proved):* at q = e^{−t}, 𝔉_C(d, e)/ψ_d → 2φ/√5 and c·e^{π²/(60t)} ≤ ψ_d ≤ (C/t)e^{π²/(60t)}. *Lemma P166, Theorem 166 (v172; proved, given P155):* at a root ζ of odd order N, 𝔉_C(d, e) divided by the part of ψ_d with m ≡ 0 mod N tends to Ω_{d,e}(ζ) = Σ_{c<N} x^c ζ^{c(c+d)/2}(−ζx; ζ)_c·P_e(xζ^c), x = φ^{−1/N}, and that part is at least c·e^{π²/(60N²t)}.

**The class of d1151 at roots of even order (Part 8).** *Lemma P165, Theorem 165, Corollary 38 (v171; proved, given P162 (d)):* 𝔉(d, e)/E₂ → 2^{−(d+e)/(2N)}Ξ_{d,e}(ζ), |E₂| ≥ c·t²e^{π²/(6N²t)}; at q = −1 the proportions 1, −1/2, 1/2, 0, −1/4, 1/4.

**The class of d1151: identities and all constants (Part 9).** *Lemma P169, Theorem 172 (v175; proved, given P156):* 𝔉(−2k, 2k) + q^{1+k}𝔉(−2k − 4, 2k + 4) = 2Φ(−2k) + 2q^{1+k}Φ(2k + 4); for d + e = −2s ≤ 0, 𝔉(d, e) = (−1)^s T_s(−d/2; 1/q)·d1151 plus a combination of 1, f₀, f₁, with T_s(k; p) = Σ_l (−1)^l p^{l²}[s choose k − 2l]_p; and d1243 = q²(q³ − 1)(q² − 1)·𝔉(4, 6) − (1 + q³)·𝔉(2, 4) + single sums. *Theorem 173 (v175; proved, given Theorems 172, 165, 170 of v174):* Ξ_{0,0}(ζ) ≠ 0 at every root of even order; Ξ_{2i,2j}(ζ) = (−x)^s T_s(−i; 1/ζ)·Ξ_{0,0}(ζ) with s ≡ −(i + j) mod N; Ξ_{0,0}(ζ) = N²/(g·Σ_s (−x)^s H_s); the zeros for i + j ≡ 0 with i odd, and for 4 | N. *Theorem 174 (v175; proved, given Theorems 172, 165):* at q = −e^{−t}, d1243/(t·d1151) → 1/4 and t·log|d1243| → π²/24.

**Beyond the four classes.** *Theorems 167, 168, Observation M49 (v173; not reproduced in the parts below).* For every sign-twist sum of the census the exponent at a root of unity is at most the maximum of the termwise exponent, a number that depends on the class and the parity of the order; a sum with positive terms attains it at q = 1. In the census the bound is attained in 420 of 6,544 cells with a positive value, among them by 181 functions of the class "neither" whose exponent is a dilogarithm value and not rational. *Theorems 169 to 171, Corollary 39 (v174; not reproduced below):* that the bound is attained is proved, with constants, at q = 1 for all 228 functions concerned and at q = −1 for 93 of 96; Theorem 170 there is Theorem 165 for every form with even d, e and all signs, and Theorem 171 is Corollary 36 for every a, b ≥ −1, d and a sign on m. *Theorems 175 to 177 (v176; not reproduced below):* at q = 1 a sign on a variable with the factor (−q)_m turns the sum over that variable into the value 1/(1 + 2y^b) of a divergent geometric series, up to exponentially small terms; so all 916 functions of sign-twist type are settled at q = 1, and the radial limit 2/3 = f°(1) is proved for the 194 functions with (−q)_m, 1/(−q)_n and a sign. *Theorems 178 to 180 (v177; not reproduced below):* the same at every root of odd order, in the block index; the radial limit f°(ζ) for these 194 functions, so that Observation M39 of Part 2 is proved for every sign-twist function of the census that is bounded at the roots of odd order. *Theorems 181, 182 (v178; not reproduced below):* at the roots of even order, for two factors 1/(−q) with one odd quadratic coefficient, the same contour gives the sum over the alternating variable as minus its terms at negative indices; this is the expansion of Part 4 to Part 6 for the classes (1, ±1, 2) with another proof, and it gives the limits of 13 further classes (132 functions) with the exponent 1/60. *Theorems 183, 184 (v179; not reproduced below):* with both quadratic coefficients odd both variables alternate, and the contour in two variables gives f as the sum of its terms at negative indices in both variables, up to any power of t; so the 126 functions of this kind are bounded at every root of even order, with the radial limit f^♭(ζ) in ℤ[ζ] and an expansion in t to all orders, and the inequality that v178 had on a grid is proved by a finite computation. *Theorems 185 to 187 (v180; not reproduced below):* at a root of even order the weights (−q)_g vanish for g ≥ N/2, so a variable with the factor (−q) contributes finitely many terms up to any power of t; this settles the 616 functions with a factor (−q) there (472 bounded with an explicit limit, 144 a constant times E), and with v174, v178, v179 all 916 sign-twist functions at every root of even order. *Theorems 188, 189 (v181; not reproduced below):* at the roots of odd order a factor (−q) without a sign grows and a factor 1/(−q) gives a convergent geometric series over the blocks; f is Ω⁺(ζ) times the block sum E_β (222 functions; Part 7 below is the case of six of them), and for two factors (−q) without signs Ξ⁺(ζ) times a double block sum (six functions, exponent 1/120). With v165 and v177 all 916 are settled at every root of odd order, so at every root of unity. *Theorems 190, 191 (v182; not reproduced below):* the mirror h → −1 − h of a variable with 1/(−q) and an odd coefficient α ≥ 3 gives a sum with (−q) and the coefficient α − 1, and the two functions agree to all orders at every root of even order; 144 pairs of the census are mirrors, and the class of d1152 (two factors (−q), form (2, −1, 2), exponent 1/120 at odd order, no identity found) is the double mirror of six bounded functions with the form (3, −1, 3). *Lemma P177 and Observations M60 to M62 (v183; not reproduced below):* the saddles of all classes give elements of the Bloch group of 33 number fields; their volumes are integer multiples of |d|^{3/2}ζ_F(2)/(4π²)^{n−1} in the fields with one complex place, and 17 of them are volumes of manifolds of the SnapPy census up to a factor 1, 2 or 4 (among them the Weeks manifold, the Meyerhoff manifold and m007(3,1)); the non-rational exponents 0.0024569 and 0.0017469 are the real companions of the volumes of the first two. *Lemma P178 and Observations M63 to M66 (v184; not reproduced below):* for the 126 functions with two factors 1/(−q) the values at e(−h/p), p → ∞, are sums over saddles of X^β e^{λX} times a power series times a finite sum at e(p/2h), the value of a partner series with factors 1/(q; q²) or of its terminating mirror; the roots of even and of odd order have the same saddles and power series; the volume of the Weeks manifold is the rate of 32 of the functions (derivation and numerics, not proved). *Lemmas P179 to P181 and Observations M67 to M69 (v185; not reproduced below):* the two partner sums are the sums of one summand over the positive and the negative quadrant of ℤ², with one exponent and one constant for both parities; they are the radial limits of the partner series (verified for d3711), which grows at e(−1/N) with the volume of the regular ideal tetrahedron; the functions of the class of d437 have a further term of rate 0 and power N^{3/2}. *Lemma P182, Theorem 192 and Observations M70, M71 (v186; not reproduced below):* d437, d457, d477, d497 are Rogers' false theta function Σ q^{n(3n+1)/2}(1 − q^{2n+1}) with its m-th term weighted by the m-th partial sum of a divisor series, and that term of rate 0 is, at odd N and in the mean, four times the product of the radial limits of the two. *Lemma P183, Theorems 193, 194 and Observations M72 to M74 (v187; not reproduced below):* at every root of unity the four functions are a sum over the negative indices of that single sum, plus 4Ψ°V° exactly at odd order and plus the product Δ = ±4·(−ζ; ζ)_{M−1}·Σ_{i<M} (−ζ; ζ)_i at even order 2M; these two products are the terms of rate 0, with one saddle of volume 0 below them, and the coefficients of the leading series grow with them as amplitudes. *Observations M75 to M77 (v188; not reproduced below):* for d3711, with a leading saddle in two variables, the coefficients of the leading series grow with the two saddles of volume 0 as amplitude (2G to 2·10⁻⁶), the series of the edge term is determined by the leading series with the constant −1, and the terms of rate 0 are two golden-ratio saddles on the excluded lines, the saddles of volume 0 at odd N, and the real root of the Weeks cubic. *Theorems 195, 196 and Corollary 49 (v189; not reproduced below; they concern the odd-even partitions of v43 to v49, not the 126 functions):* the parity term of OE(n) with the constant Cl₂(π/3) is proved by the circle method, relative to the integral over the arc at q = 1. *Theorems 197, 198 and Corollary 50 (v190; not reproduced below):* the same to every fixed order, with the first 21 coefficients of the two series equal to those of the formal expansion of v45. *Theorems 199, 200, Lemma P197 and Corollary 51 (v191; not reproduced below):* the radial limits of the false theta function Ψ of v186 at every root of unity and of V_e at the roots of odd order, as finite sums; the term 4Ψ°V° of Theorem 193 is four times the product of the two limits. *Theorem 201 and Corollaries 52, 53 (v192; not reproduced below; odd-even partitions):* the coefficients of θ₄·𝒪 grow like e^{√(Cl₂(π/3)·n)} with an explicit oscillating expansion to every order, proved without an arc integral. *Theorems 202, 203 and Corollary 54 (v193; not reproduced below):* the false theta function Ψ of v186 as a sum of values of Dawson's function, and its values at all roots of unity as a short sum times (N/h)^{1/2} plus an analytic function; the constants of Observations M71, M72 for Ψ. *Theorem 204 (v194; not reproduced below):* identity (VII) of v8 for the duals of F₀\*, F₁\*. *Theorem 205 (v195; not reproduced below):* Observation M12 of v101, the double sum for σ\*, by a first-order recurrence on the lattice and a limit; Corollary 56 there is one linear relation between the two double sums of k = 1. *Theorem 206 (v196; not reproduced below):* the double sums of the rule as q-hypergeometric series with a variable x (Lemma P208); Observation M78 there is the rule for the second family F₂, F₄ of Bringmann, Lovejoy and Rolen. *Theorem 207 (v197; not reproduced below):* the lattice values of k = 1 at j ≥ 0 as series with Rogers–Szegő polynomials; given Theorem 103, P₁ and P₃ as single series (Corollary 58). *Theorem 208 (v198; not reproduced below):* given a constant-term formula for the lattice values of the second family (Observation M79 there, verified), the rule for F₂(k, ℓ), F₄(k, ℓ) gives the negative cone sums of (2k + 2, 2k + 1) for every k; the folding (Lemma P211) and the Euler transform between the two families (Lemma P210) are proved. *Theorem 209 (v199; not reproduced below):* the constant terms of v198 satisfy the recurrence of the lattice values; hence the rule gives the cone sums of (2k + 2, 2k + 1) for every k from those of (4, 3) (Corollary 60), and Observation M78 of v196 for every k follows from its case k = 1 (Corollary 61). *Theorems 210, 211 (v200; not reproduced below):* the constant terms and the lattice values of the second family have the same size κ − 2𝔇(Q²) at large κ, so they agree; this proves the case k = 1 (Corollary 62: Hecke-type formulas for σ(−Q) and σ\*(Q²) with the form 4Y² − 3X²) and with it Observation M78 for every k (Corollary 63). *Theorem 213 (v201; not reproduced below):* Theorem 103 of v96, the identity between the negative cone sums of the first family at k = 1 and the double sums, by the recurrence, the size at large κ and one vanishing sum (Kronecker's formula); the period relations are not used. *Theorem 214 (v202; not reproduced below):* for the second family every row of the cone sums is the rule of a tilted series B²_r, up to the polynomial γ̃_{r−ℓ}; the weights come from the lattice relation, and for r ≥ 2 the series diverge at q. *Lemma P223, Corollary 65 (v203; not reproduced below):* the weights in closed form, and their identification with the weights of the formal Bailey transform. *Lemma P225, Corollary 67 (v204; not reproduced below):* the cone sums of the second family are the two halves of the Maass forms of the paper for F₂ and F₄ (and of k(k − 1) more forms of the same kind), with the quadratic form doubled; no lattice point lies on an edge. *Theorem 215, Corollary 68 (v205; not reproduced below):* the homogeneous solutions of the lattice relation of the second family are 2(Q²; Q²)∞Q^κ(−1; Q)_κ(−Q^{κ+1}; Q²)∞, and their row sums are unary theta series. *Theorem 216, Corollary 69 (v206; not reproduced below):* in ℚ(√2) the rule applied to the series of Corson, Favero, Liesinger and Zubairy and to Lovejoy's series gives their known companions W₂ and L, through an identity with a parameter a that contains the double sum for σ\* at a = 0. *Theorem 217 (v207; not reproduced below):* the series at 1/q of Lovejoy's series of ℚ(√3) is the negative cone sum of the form 3n² − j², by Bailey's lemma with the Bailey pair of the seventh order mock theta function ℱ₀. *Theorem 218, Corollary 71 (v208; not reproduced below):* with one parameter of Bailey's lemma at infinity the three pairs of the seventh order functions give three series whose coefficients count the ideals of ℚ(√5). *Theorems 219, 220 (v209; not reproduced below):* the Maass forms of the second family of Bringmann, Lovejoy and Rolen are part of a vector for the full modular group with 6k(k + 1) components, and the two halves of each component have the same expansions at every rational point. *Theorem 221 (v210; not reproduced below):* for the odd-even partitions the arc integral at q = 1 of v189 equals the Bessel series of the note cut after ⌊0.5162√n⌋ terms, up to O(e^{0.994√n}). *Theorem 223 (v211; not reproduced below):* OE(n) is the sum of the two cut Bessel series of the note up to O(e^{c√n}) with c < √Cl₂. *Theorem 225 (v212; not reproduced below):* the same with the cuts ⌊0.5162√n⌋ and ⌊√n/4⌋ and c = 0.994. *Theorem 226 (v213; not reproduced below):* the coefficients of these expansions are those of the formal expansion of v45, for every order. *Observation M86 (v214; not reproduced below):* their large orders, each series against itself at −τ, with the constants 1/π and 1/(2π) (verified to the order 60; the rates 2π²/5 and Cl₂ are not proved). *Theorem 227 (v215; not reproduced below):* the expansion of 𝒪 at q = ±i to every order in a sector, with the exponents ±iCl₂/8 and the constants (3(2 ∓ √3))^{−1/4}. *Theorems 228, 229 (v216; not reproduced below):* the same at the roots of the orders 3 (exponent π²/180) and 6 (exponents ±iCl₂/18, one leading constant zero). *Theorem 230 (v217; not reproduced below):* on the circle |q| = e^{−t}, outside sectors at ±1 and ±i, |𝒪(q)| ≤ exp(π²/(180t) + …). *Theorem 231 (v218; not reproduced below):* the coefficients c(n) of θ₄·𝒪 equal the series at q = −1 cut after ⌊√n/2⌋ terms plus an explicit term F₄(n) of the fourth roots of unity, up to O(n^{−1}e^{(√Cl₂/2)√n}). *Theorem 232 (v219; not reproduced below):* with the series of the fourth roots cut after ⌊√n/8⌋ terms as well, the error is O(e^{0.4999√n}), exponentially below the terms of the fourth roots. *Theorem 233 (v220; not reproduced below):* −2p(n) = C_J(n) + O(e^{0.4999√n}) for the coefficients of Ramanujan's series P; with Ramanujan's identity this is Conjecture 2 of the note with the series cut. *Theorem 234 (v221; not reproduced below):* on the circle of the radius √V/(6√n), −2p(n) is the integral of θ₄·𝒪 over a short arc at q = −1 plus the term S₆(n) of the sixth roots of unity plus O(n^{−1}e^{√(Vn)/3}); that the arc gives C_J(n) at this level is open. *Theorem 235 (v222; not reproduced below):* |β_j| ≤ K·j!·0.48^{−j} for the coefficients of the series at q = −1 (the Borel transform is analytic on the disc of the radius 0.48). *Lemma P283 (v223; not reproduced below):* on the side where its exponential is small, |g_i(τ)| ≤ C·t^{−C}e^{0.0265/t}. *Observation M90 (v224; numerical):* the series 𝒪(1/q) = Σ(−1)^m q^{m(m+1)/2}/(q²;q²)_m is not a false theta function; its coefficients are (−1)ⁿ times the parity term of OE(n) with the sine for the cosine. *Theorem 236, Corollary 91 (v225; computer-assisted):* on the circle of the radius √V/(6√n) the arc at q = −1 gives the series C_J(n) cut at ⌊√n/2⌋ up to O(e^{0.988√(Vn)/3}), so −2p(n) = C_J(n) + S₆(n) + O(n^{−1}e^{√(Vn)/3}); the proof uses the Laplace form of g_i in the direction of τ for 0.35 ≤ σ ≤ 20 with the gain up to 0.3975 (Lemma P286) and two numbers of terms. *Observations M93, M94 (v226; numerical):* above the real axis K₊ = e₂G(i; q) + o₂G(−i; q) and K₋ = o₁G(i; q) + e₁G(−i; q) are the Borel sums of the two series at q = −1 (p = e^{−π²/τ}); hence 𝒪(−q) = ½(1 + i)𝒪(−p)𝔖₊ + ½(1 − i)A₃(p)𝔖₋, the state integrals of Proposition K are the Borel sums below the real axis, and the dual factor 𝒪(−p) of v48 sits on the leading exponential of each half-plane. *Theorem 237, Corollary 92 (v227; proved (computer-assisted), given Lemma P268 of v218):* for π/12 ≤ arg τ < π/2, |τ| ≤ ½, uniformly up to the imaginary axis, K₋ = −i·p·c₀∫𝔑 over the line û = 5π/3 + λe^{iφ}, |K₋| ≤ C·e^{−V sin φ/(2|τ|)}, K₋ = (2/√3)^{1/2}e^{−iV/(2τ)}(1 + O(|τ|)); hence G(−i; q) = −(o₁/e₁)(p)·G(i; q) + K₋/e₁(p) and 𝒪(−q) = ½(1 + i)(𝒪(−p)/e₁(p))·G(i; q) + ½(1 − i)K₋/e₁(p) with an exponentially small second term (Observation M93 as ratios). *Theorem 238, Corollary 93 (v228; proved (computer-assisted), given Theorem 237; Observation M95 numerical):* K₊ + i·K₋ = c₀∫𝔐 over the fixed line û = π/3 + λe^{iπ/12} (Borel ray in the direction π/12, Lemma P292; line of descent for π/12 ≤ arg τ ≤ π/2, Lemma P293), hence K₊ = (2/√3)^{1/2}e^{iV/(2τ)}(Σ_{j<J} β_jτ^j + O(|τ|^J)) uniformly up to the imaginary axis and 𝒪(−q) = ½(1 + i)·𝒪(−p)·(2/√3)^{1/2}e^{iV/(2τ)}(Σ_{j<J} β_jτ^j + O(|τ|^J)) + ½(1 − i)·A₃(p)·K₋: the dual factor law of v48 at q = −1; the two lateral Borel sums of the series are K₊ and K₊ + i·K₋ (M95). *Lemma P297, Theorem 239, Corollary 94 (v229; proved (computer-assisted)):* for arctan(5/2) ≤ arg τ < π/2, K₊ + i·K₋ = c₀e^{iV/(2τ)}[∫₀^{v₀} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ)dξ + O(|τ|e^{−0.39𝗄})] along the fixed ray v₀ = 0.39e^{i·arctan(5/2)}, 𝗄 = cos(arg τ − arctan(5/2))/|τ|, with the Borel function 𝔟_i of v211; hence remainders C·J²·Γ(J + ½)(|τ|/0.362)^J for K₊ and the dual factor law with the error e^{−0.362/|τ|} at J ≈ 0.35/|τ| terms, uniformly in p. *Lemmas P298, P299, Theorem 240, Corollary 95 (v230; proved (computer-assisted), checked by the second model):* the normalised saddle series is a rational function ϱ_j(y) of the saddle point, the same on every sheet; the conjugate saddle û = π − i·log φ (y = −1/φ) on the sheet −1 has a certified disc of radius 2.0 for the inverse of the phase; hence the Borel function of the main series at q = 1 is analytic on |σ| < 1.95, |α_j| ≤ K·j!·1.95^{−j}, and the Bessel series M(n) converges, with OE(n) = M(n) + (−1)ⁿW_{⌊√n/4⌋}(n) + O(e^{0.994√n}). *Lemmas P300–P302, Theorems 241, 242, Corollary 96, Observation M96 (v231; proved, checked by the second model; outside the classes: the z-family F(z; q) = Σ zⁿq^{n(n+1)/2}(−q; q)_n):* its radial growth at a root of unity ζ of any order for |z| = 1: at odd order m, F(z; ζe^{−t}) = (2π/(m²tβ))^{1/2}e^{V(X\*)/(m²t)}(𝔤·A + O(t)) + O(1) with the dilogarithm saddle of w² + w = z^{−m} and an explicit amplitude A, bounded when Re V(X\*) < 0; at even order the radial limit is the finite sum over n < m/2. *Lemmas P303, P304, P305, Theorem 243, Corollary 97 (v232; proved, checked by the second model):* at q = 1 the path of steepest descent of the phase is a graph over the real axis, so the Laplace form of v210 holds with the full gain A₀ in every direction |σ| ≤ Λ; with it and the rate 1.95 of v230, OE(n) = M_J(n) + (−1)ⁿW_J(n) + F₄(n) + O(n^{−5/4}e^{(√V/2)√n}) for J = ⌊√n/2⌋, with the explicit term F₄ of the fourth roots of unity: Conjecture 1 of the note with the sharp exponent √V/2. *Lemmas P306, P307, Theorem 244, Corollary 98 (v233; proved, given Theorems 16, 17 of the z-family document; not yet checked; outside the classes):* on the radius at a root of unity of odd order m, ψ₁ and ψ₀ are (π/(mt))^{1/2}e^{π²/(60m²t)} times an entry of the Rogers–Ramanujan representation plus O(1); ψ₁ is bounded exactly when 5 | m and h ≡ ±2 (mod 5), and there, and only there, the amplitude A of Theorem 241 at z = 1 vanishes. *Lemmas P308–P310, Theorem 245, Corollary 99, Observation M97 (v234; proved, the corollary given Lemma P88 of v107; not yet checked; outside the classes):* the amplitude A(h/m; z) is the first entry of a solution of the Rogers–Ramanujan recurrence at the root of unity ζ^{−1} that is periodic up to the factor 1/(1 + w); a 2 × 2 matrix of Schur polynomials gives a criterion for A = 0 and the product A(ζ)A(ζ^{−1}); at z = 1 this gives the size and the zeros of A by a finite argument. *Lemmas P311–P313, Observation M98, Theorem 246, Corollary 100 (v235, by Gemini Neon; the theorem is proved, given Observation M98, which is numerical; not yet rechecked; outside the classes):* the coefficients of ψ₀, ψ₁, f₀, f₁ modulo 4 through Hurwitz class numbers and the Bringmann–Lovejoy–Rolen series of k = 1. *Lemmas P314, P315, Theorems 247, 248, Corollary 101 (v236, by Gemini Neon; proved, given Lemmas P300–P302 of v231 resp. Theorem 16 of the z-family document; not yet rechecked; outside the classes):* the term O(1) of Theorem 241 is F_{[m]}(z; ζ)/(1 − 2z^m); the radial limits of F(z) on the bounded arcs and of the fifth-order functions at the zeros of the amplitude. *Lemma P316, Theorem 249, Observation M99 (v237, by Gemini Neon; proved, given v231, v233, v234; not yet rechecked; outside the classes):* at 5 | m, h ≡ ±1 the function F(ζ; ζe^{−t}) with fixed z = ζ grows like t^{1/2}e^{π²/(60m²t)} times a constant given by S_{m−1}′(1; ζ). *v238 (by Gemini Neon; not about the census classes, recorded here for the roots of unity):* for the universal mock theta function g₃(x, q) the finite expressions at a root of unity that occur in the literature are one rational function of x, the solution of the shift equation of g₃ (Theorem 250); this proves a corrected form of Conjecture 2.8 of Jang and Löbrich (Corollary 102) and gives the radial limit of g₃ minus a theta quotient in the range that their paper leaves open (Theorem 251). *v239 (by Gemini Neon):* a probe of the census series themselves (ψ₀, ψ₁, their sign twists, f₀, f₁, the series of Bringmann, Lovejoy and Rolen, 𝒪) for common cyclotomic factors in their q-Padé and Hermite–Padé approximants found none (Observation M100, verified for small orders); the first-order series σ\*, W₂, L next to them have such factors, and irrationality exponents follow for their values at 1/b (Theorems 252–254). *v240 (by Gemini Neon):* a second source of common factors, rationality of the series modulo a power of Φ_d, gives μ ≤ 3 for the third-order values ψ(±1/b), φ(±1/b), ν(±1/b) (Theorem 255); the fifth-order functions of the census are not reached by it.

**The 24 functions at a glance.**

| class | root | size | leading behaviour | source |
| --- | --- | --- | --- | --- |
| B: d259, d287, d316; d346, d376, d404 | q = −1 | e^{π²/(60t)} (κ = 1/60) | f₀ times 2φ², −2, 2φ; −2φ², 2, −2φ | Corollary 34 |
| A: d61, d81, d101; d124, d147, d170 | q = −1 | e^{π²/(60t)} | f₀ times −2φ, 2/φ, −2; 2φ, −2/φ, 2 | Corollary 34 |
| C: d262, d290, d319; d349, d379, d407 | q = −1 | e^{π²/(60t)} | f₀ times 1, −φ, 1/φ (both rows) | Corollary 36 |
| C | q = 1 | e^{π²/(60t)} (κ = 1/240) | 2φ/√5 times ψ₁ (first row) or ψ₀/q (second row) | Theorem 163 |
| d1151, d1176, d1201, d1243, d1268, d1328 | q = −1 | e^{π²/(24t)} (κ = 1/24) | d1151 times 1, −1/2, 1/2, t/4, −1/4, 1/4 | Corollary 38, Theorem 174 |
| A, B, C, class of d1151 | even order N | e^{π²/(15N²t)}, resp. e^{π²/(6N²t)} | explicit constants times E, resp. E₂ (class of d1151: in closed form, Theorem 173) | Corollaries 35, 36, Theorems 165, 173 |
| A, B, class of d1151 | odd order | bounded | the finite sum f°(ζ) | Theorem 156 |
| C | odd order N | e^{π²/(60N²t)} (κ = 1/240) | Ω_{d,e}(ζ) times the part of ψ_d with m ≡ 0 mod N | Theorem 166 |

### 0.3 What is used from outside

- The census data (`census2/`, second model): the list of functions, their coefficients and the measured exponents. Used for the ids and for comparison only; no proof depends on it.
- Lemma P88 of v107 (Schur's polynomial identities; proved in this repository by Pascal's rule), in Part 6 (v170).
- Classical facts, from memory and checked numerically where a number is involved: Li₂(1/φ) = π²/10 − log²φ, Li₂(−1/φ) = −π²/15 + ½log²φ, Li₂(½) = π²/12 − ½log²2; √5 is not in ℚ(ζ_N) for 5 ∤ N; a bilateral sum of ₁ψ₁ type (a remark in v166, not used in a proof).
- Schur's theorem as quoted by Bowman and Mc Laughlin (arXiv:math/0107043; read by the second model) is used for comparison only: Corollary 37 proves it at the roots of even order.

### 0.4 Where a reader should look first

1. Theorem 159 (v167 §2, Part 5): the window argument in its simplest form. Everything at the roots of even order (Theorems 161, 165, the limits) repeats it.
2. Lemma P160 (b) (v166 §3) and Lemma P162 (c) (v168 §1): the bound for the remainder of the divergent expansion of class B, by iterating a first-order q-difference equation N times.
3. Lemma P164 (c) and Theorem 164 (ii) (v170): the values of Schur's polynomials at ζ, and the argument that makes the matrix diagonal for 5 | N.
4. Theorem 156 (v165 §1): the block product bound at roots of odd order.
5. Theorem 172 (a), (b) and Theorem 173 (i) to (iii) (v175 §2, §3, Part 9): two contiguity relations and the symmetry give all members of weight ≤ 0 as multiples of d1151, and one character sum fixes the constant of d1151.

### 0.5 Open

- d1243 at q = −1: the error term in d1243/d1151 = t/4 + O(t²) (the limit is Theorem 174; the rate of convergence in Theorem 165 is missing).
- Whether the constants of Corollaries 35, 36 are non-zero for every even N (verified for N ≤ 20; a finite question for each N after Theorem 164), those of Theorem 165 for the five members other than d1151 (exact for N ≤ 120, Observation M51 of v175; for d1151 it is Theorem 173), and those of Theorem 166 for every odd N (verified for N ≤ 21).
- The size of f₁ or f₀ at a root of order divisible by 5 where it drops out; a closed form of Λ_e(ζ) (for Ξ_{d,e}(ζ) it is Theorem 173).
- The radial behaviour for a factor (−q) is settled at the roots of odd order: growth without a sign (Theorem 166 for the class C), the radial limit f°(ζ) with a sign (Theorem 179 of v177).
- The volume rule (Observation M40) itself is not proved.
- Literature: whether the series in (−q)_{j−1} for π_k, the expansions, and the limits are known (Lovejoy and Osburn on double sums; the fifth-order functions at roots of unity). Not searched beyond the entries of `docs/library.md`.

### 0.6 Concordance

| result | addendum | part here | checked by the second model |
| --- | --- | --- | --- |
| Lemma P155, Observations M39, M40 | v159 | 1, 2 | yes (`psi_star/v159/check_v159.py`) |
| Observation M41 | v160 | 2 | yes |
| Lemma P156, Corollary 32, Lemma P157 | v161 | 3 | yes |
| Theorem 153 | v162 | 3 | yes |
| Lemma P158, Theorems 154, 155 | v163 | 4 | yes |
| Theorem 156, Observation M43 | v165 | 1 | yes (`psi_star/v165/check_v165_168.py`) |
| Lemmas P159, P160, Theorems 157, 158, Corollary 33, Observation M44 | v166 | 4, 5 | yes |
| Lemma P161, Theorem 159, Corollary 34 | v167 | 5 | yes |
| Lemma P162, Theorems 160, 161, Corollary 35, Observation M45 | v168 | 6 | yes |
| Lemma P163, Theorems 162, 163, Corollary 36, Observation M46 | v169 | 6, 7 | yes (`psi_star/v169/check_v169.py`) |
| Lemma P164, Theorem 164, Corollary 37 | v170 | 6 | yes (`psi_star/v170/check_v170.py`) |
| Lemma P165, Theorem 165, Corollary 38, Observation M47 | v171 | 8 | yes (`psi_star/v171/check_v171.py`) |
| Lemma P166, Theorem 166, Observation M48 | v172 | 7 | yes (`psi_star/v172/check_v172.py`) |
| Lemma P169, Theorems 172, 173, 174, Corollary 40, Observation M51 | v175 | 9 | yes (`psi_star/v175/check_v175.py`) |

v164 (Observation M42: the first numerics near q = −1) is not reproduced; its statements are contained in Corollaries 33, 34.

---

## Formalised in Lean

Generated from `lean/lean-status.json` (written by the Lean instance; status from `#print axioms`) and the verdicts of `docs/lean-review.md` (the second instance's comparison of each Lean statement with the addendum). "In part" lists the parts that are formalised; "given …" repeats a proviso of the review: the formal statement then holds given that input, which is not formalised. The text below is the addenda's and is not changed.

None of the results in this document is formalised yet.


## Part 1. Roots of odd order: the value and the radial limit (Lemma P155, Theorem 156)

The sums of the census, their value at a root of odd order, and the proof that it is the radial limit for two factors 1/(−q).

*From `docs/addendum-v159.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 is not needed here. The sums of the rank-2 census (`census2/README.md`) are

    f(q) = Σ_{m,n≥0} s₁^m s₂^n q^{E(m,n)} F₁(m) F₂(n),   E(m, n) = (a·m² + 2b·mn + c·n² + d·m + e·n)/2,

with s₁, s₂ = ±1, a ≡ d and c ≡ e mod 2 (so E is an integer), and each factor F one of 1/(−q; q)_k and (−q; q)_k ("sign-twist type"; the census also has 1/(q; q)_k and a coupling factor, not treated here). The ids d429, d900, … are those of `census2/cands2.json`. D is the Bloch–Wigner dilogarithm, D(z) = Im Li₂(z) + arg(1 − z)·log|z|. ε = +1 for a factor 1/(−q), ε = −1 for a factor (−q).

*From `docs/addendum-v159.md`, §1; text unchanged.*

### [v159 §1] The value at a root of odd order

**Lemma P155 (proved).** Let N be odd, ζ a primitive N-th root of unity, and a ≡ d, c ≡ e mod 2.

(i) (−ζ; ζ)_{Nk+r} = 2^k·(−ζ; ζ)_r for k ≥ 0, 0 ≤ r < N, and (−ζ; ζ)_r ≠ 0.

(ii) ζ^{E(m+N,n)} = ζ^{E(m,n+N)} = ζ^{E(m,n)}, and s^{Nk+r} = s^k·s^r for s = ±1.

(iii) If F₁ = 1/(−q)_m and F₂ = 1/(−q)_n, the series f(ζ) converges absolutely and equals f°(ζ) of §0.

*Proof.* (i) Π_{j=0}^{N−1} (X − ζ^j) = X^N − 1; at X = −1 this gives Π_j (1 + ζ^j) = 1 − (−1)^N = 2. The factors 1 + ζ^j are periodic in j, and none vanishes, because −1 is not an N-th root of unity. (ii) E(m + N, n) − E(m, n) = N·(2am + aN + 2bn + d)/2, and aN + d is even. (iii) By (i), (ii) the term at (Nk + r, Nl + s) is (s₁/2)^k (s₂/2)^l times the term at (r, s). ∎

For a factor (−q)_m the term at Nk + r is (2s₁)^k times the term at r, and the series diverges at ζ. f°(ζ) takes Σ_k (2s)^k = 1/(1 − 2s), the value of the geometric series by continuation (1/3 for s = −1, −1 for s = 1).

The lemma is a statement about the series at the point ζ. It does not say that f(ρζ) → f°(ζ) for ρ → 1: the double series is not a power series in ρ, and Abel's theorem does not apply to it. That is Observation M39, and for two factors 1/(−q) Theorem 156 of v165.

*From `docs/addendum-v165.md`, notation; text unchanged.*

Notation of v159: f(q) = Σ_{m,n≥0} s₁^m s₂^n q^{E(m,n)}/((−q)_m(−q)_n), E(m, n) = (am² + 2bmn + cn² + dm + en)/2 an integer, the form positive definite; f°(ζ) of Lemma P155. Of v164: X = d259, f₀, f₁ the fifth-order mock theta functions, q = −e^{−t}; φ = (1 + √5)/2.

*From `docs/addendum-v165.md`, §1; text unchanged.*

### [v165 §1] The radial limit

**Theorem 156 (proved, given Lemma P155 of v159).** The statement of §0 item 1.

*Proof.* (0) Since the form is positive definite there are λ > 0 and C₀ ≥ 0 with E(m, n) ≥ λ(m² + n²) − C₀ for all m, n ≥ 0.

(1) For complex numbers a_i, b_i of modulus ≤ 1, |Π_{i<N}(1 + a_i) − Π_{i<N}(1 + b_i)| ≤ 2^{N−1}·Σ|a_i − b_i| (replace one factor at a time). For 0 ≤ w ≤ 1, Π_{i=1}^{N}(1 + wζ^i) = 1 + w^N, because Π_i (X − ζ^i) = X^N − 1 and N is odd.

(2) Let ρ₀ < 1, δ = 1 − ρ₀^N and η = N·2^{N−1}·δ. Let ρ₀ ≤ ρ < 1, q = ρζ, b ≥ 0 and B_b = Π_{i=1}^{N}(1 + q^{bN+i}). With w = ρ^{bN+1}: q^{bN+i} = ρ^{bN+i}ζ^i and 0 ≤ w − ρ^{bN+i} ≤ w(1 − ρ^{N−1}) ≤ δ. By (1), |B_b| ≥ 1 + x_b − η with x_b = ρ^{(bN+1)N}.

(3) Let c_N = min over 0 ≤ i < N and 0 ≤ w ≤ 1 of |1 + wζ^i|. It is positive, because ζ^i ≠ −1. For m = Nk + r, 0 ≤ r < N: |(−q; q)_m| ≥ c_N^N·Π_{b<k}(1 + x_b − η).

(4) Choose ρ₀ so that η ≤ 1/8 and 1 − η ≥ 2^{−λ/2}. The x_b decrease in b. Let k₁ be the number of b < k with x_b ≥ ½.
   - If k₁ ≥ k/2: Π_{b<k}(1 + x_b − η)^{−1} ≤ (3/2 − η)^{−k₁}(1 − η)^{−(k−k₁)} ≤ ((3/2 − η)(1 − η))^{−k/2} ≤ (64/77)^{k/2}.
   - If k₁ < k/2: then x_{b₀} < ½ for b₀ = ⌊k/2⌋. Since m ≥ kN and kN ≥ b₀N + 1, m² ≥ k·(b₀N + 1)N, so ρ^{λm²} ≤ x_{b₀}^{λk} < 2^{−λk}, and Π_{b<k}(1 + x_b − η)^{−1} ≤ (1 − η)^{−k} ≤ 2^{λk/2}.

   In both cases ρ^{λm²}/|(−q; q)_m| ≤ c_N^{−N}·θ^k with θ = max((64/77)^{1/2}, 2^{−λ/2}) < 1 and k = ⌊m/N⌋.

(5) So the term of f(ρζ) at (m, n) is at most ρ₀^{−C₀}·c_N^{−2N}·θ^{⌊m/N⌋+⌊n/N⌋} in absolute value, for every ρ in [ρ₀, 1). This bound is summable. Each term is continuous in ρ on [ρ₀, 1], since (−ζ; ζ)_m ≠ 0 (Lemma P155 (i)). By dominated convergence f(ρζ) tends to the sum of the terms at q = ζ, which is f°(ζ) by Lemma P155 (iii). ∎

*Remarks.* 1. The theorem does not use the census class. It says that every double sum of this type is bounded on every radius of odd order. The census agrees (`psi_star/v165/cells.py`, verified): it has 300 functions with two factors 1/(−q) and no coupling factor (quantum type 126, R type 158, neither 15, mock 1), all with a positive definite form, and each of their 1525 cells at a root of odd order (orders 1, 3, 5, 7) is Q, that is bounded. Their cells of type R, X and E, 252 in number, are all at roots of even order.

2. For a factor (−q)_m the terms grow like 2^{m/N} at ζ and the series diverges there; f° is the regularised value, and the argument does not apply. Observation M39 for that type (d900, orders 3, 5, 7) remains numerical.

3. The numerical side of the theorem is the table of v159 §2, where the four functions with two factors 1/(−q) agree with f°(ζ) to between 4·10⁻⁹ and 7·10⁻⁴ after extrapolation.

4. The coupling factor 1/(q)_{m+n} of the census is outside the theorem: it has poles at every root of unity.

5. The constants are far from sharp (η contains 2^{N−1}, so ρ₀ is very close to 1 for large N). The theorem gives the limit, not a rate; the corrections in 1 − ρ of v159 §2 are not controlled by it.

6. **What did not work:** nothing was tried that failed.

---

## Part 2. The census: the volume rule and the 24 exceptions (Observations M39 to M41; numerical)

Numerical findings that define the question. Nothing in the later parts depends on them.

*From `docs/addendum-v159.md`, §2–§4; text unchanged.*

### [v159 §2] The radial limit

**Observation M39 (verified here; proved, given Theorem 156 of v165 for two factors 1/(−q), which also shows that such a function is bounded on every radius of odd order, and Theorem 179 of v177 for a factor (−q)_m with the sign −1 and a factor 1/(−q)_n).** For a function of the census with factors 1/(−q), (−q) that is bounded on the radius at a root ζ of odd order, lim_{ρ→1} f(ρζ) = f°(ζ).

Checked (`rootval.py`): f(ρζ) by direct summation at 1 − ρ = 8, 4, 2, 1·10⁻⁴, three Richardson steps, against f°(ζ).

| function | factors | ζ = e(1/3) | e(1/5) | e(2/5) | e(1/7) |
| --- | --- | --- | --- | --- | --- |
| d1151 | 1/(−q), 1/(−q) | 3·10⁻⁷ | 1·10⁻⁵ | 1·10⁻⁵ | 1·10⁻⁴ |
| d429 | 1/(−q), 1/(−q) | 1·10⁻⁶ | 4·10⁻⁵ | 3·10⁻⁵ | 3·10⁻⁴ |
| d2613 | 1/(−q), 1/(−q) | 4·10⁻⁹ | 9·10⁻⁸ | 3·10⁻⁷ | 8·10⁻⁷ |
| d3711 | 1/(−q), 1/(−q) | 3·10⁻⁶ | 1·10⁻⁴ | 8·10⁻⁵ | 7·10⁻⁴ |
| d900 | (−q), 1/(−q) | 8·10⁻⁶ | 3·10⁻⁵ | 2·10⁻⁵ | 4·10⁻⁶ |

(relative differences; for d900 the steps are 8, 4, 4, 1 times larger and the sums are in ball arithmetic). The differences are of the size of the extrapolation error: the corrections in 1 − ρ have large coefficients (the fits of stage D of the census give slopes of several hundred). For d900 the agreement confirms the regularised factor 1/3.

d1151 is in the list although it is not of quantum type: its exponential terms are at the roots of even order, and at the roots of odd order it is bounded (`final-analysis.md`).

---

### [v159 §3] The saddle-point equations (heuristic)

With x = ζ^r, y = ζ^s and ζ = e^{2πi/N}, Euler–Maclaurin gives (−ζ; ζ)_r ≈ exp((N/2πi)·(−Li₂(−x) − π²/12)), and ζ^{a r²/2} = exp((N/2πi)·a·(log x)²/2). So the term of f°(ζ) is exp((N/2πi)·V(x, y)) up to factors of order 1, with

    V = (a·L_x² + 2b·L_xL_y + c·L_y²)/2 + πi·(L_x if s₁ = −1) + πi·(L_y if s₂ = −1) + ε₁Li₂(−x) + ε₂Li₂(−y),     L = log.

The linear terms d, e contribute x^{d/2}y^{e/2}, of order 1. ∂V/∂L_x = ∂V/∂L_y = 0 modulo 2πi is

    s₁·x^a·y^b = (1 + x)^{ε₁},        s₂·x^b·y^c = (1 + y)^{ε₂},

and at a solution Im V = ε₁D(−x) + ε₂D(−y) up to multiples of π·log|x|, π·log|y| from the branches. The sums over r and s are not sums over a period of a periodic function (Lemma P155 (i): the summand at r + N is ½ or 2 times that at r), so the edges r = 0 and s = 0 contribute too: there one index is at 0 and the other has the saddle of the equation in one variable, s₁x^a = (1 + x)^{ε₁} or s₂y^c = (1 + y)^{ε₂}, with the volume |D(−x)|. A saddle in two variables gives a prefactor N (N² terms, width N^{1/2} in each variable), one in one variable N^{1/2}.

This says which numbers can occur as rates. It does not say which saddles contribute. `saddles.py` solves the equations (resultant, then all roots) and lists the volumes.

Examples. d429 (a, b, c = 1, −1, 3): y = x/(1 + x) and 2x³ + 4x² + 4x + 1 = 0. d2613 (3, −1, 1; s₁ = −1): y = x/(1 − x) and x³ − x² − x − 1 = 0. Both cubics have the discriminant −44, and both give 1.588647. d900 ((−q)_m/(−q)_n; 2, −1, 1; s₁ = −1): in two variables x³ − x − 1 = 0 with |−D(−x) + D(−y)| = 0.471354 (and D(−x) = 0.942707); in one variable x²(1 + x) = −1, that is x³ + x² + 1 = 0 (discriminant −31), with |D(−x)| = 0.791583.

---

### [v159 §4] The volume rule

**Observation M40 (verified).** The statement of §0 item 3.

Checked (`survey.py`), for all 254 functions of quantum type with factors 1/(−q), (−q) and no coupling factor (126 with two factors 1/(−q), 128 with (−q)_m/(−q)_n):

- **All 254, N = 201, 401, 801,** fit of log|f°| by cN + β log N + γ. For 245 functions 2πc is within 3·10⁻³ of the largest volume of the list of §3 (median deviation 6·10⁻⁵): 191 at a saddle in two variables, 54 at one in one variable (22 in m, 32 in n). β is within 0.2 of 1, respectively ½, for 243 of the 245.
- **The other 9** belong to two classes with the same largest volume 1.328182. Their three-point fits give 2πc between 1.308 and 1.339 and erratic β. For d2236, log|f°| − Vol·N/2π − log N stays between −3.15 and −2.85 for N = 301, 307, …, 361 and oscillates slowly: two terms interfere. For the class (3, −1, 3; −, +) with two factors 1/(−q), v184 identifies them: saddles of the volumes 1.328182 and 1.256523, whose terms differ by the factor e^{−0.0114·N} only (Observation M66 (c) there); the class of d2236, (2, 1, 3; −, +; (−q), 1/(−q)), is its mirror class in the sense of v182 and has the same saddle volumes (Lemma P177 (iii) of v183).
- **In no case is the rate a smaller volume of the list,** and in no case is it 0. The lists have 1 to 8 volumes.
- **One member of each class, N = 201, 401, 801, 1601** (fit from the last three):

| class (a, b, c; s₁, s₂; F₁, F₂) | members | example | largest volume | saddle | 2πc (fit) | β |
| --- | --- | --- | --- | --- | --- | --- |
| 3, 1, 1; −, +; 1/(−q), 1/(−q) | 8 | d2829 | 0.791583 | m | 0.791597 | 0.496 |
| 2, −1, 1; −, +; (−q), 1/(−q) | 6 | d900 | 0.791583 | m | 0.791596 | 0.497 |
| 3, −1, 1; −, +; (−q), 1/(−q) | 8 | d2619 | 0.846406 | m | 0.846394 | 0.503 |
| 1, 1, 3; +, +; 1/(−q), 1/(−q) | 8 | d681 | 0.942707 | n | 0.942705 | 0.501 |
| 3, 2, 3; −, +; 1/(−q), 1/(−q) | 16 | d4526 | 0.942707 | n | 0.942699 | 0.502 |
| 1, −1, 3; −, +; 1/(−q), 1/(−q) | 8 | d437 | 0.942707 | n | 0.942726 | 0.495 |
| 3, −1, 3; −, +; 1/(−q), 1/(−q) | 16 | d3768 | 1.328182 | m, n | 1.328049 | 1.025 |
| 2, 1, 3; −, +; (−q), 1/(−q) | 12 | d2075 | 1.328182 | m, n | 1.328224 | 0.992 |
| 2, −1, 3; −, +; (−q), 1/(−q) | 12 | d1666 | 1.362985 | m, n | 1.362966 | 1.005 |
| 3, 1, 3; −, +; 1/(−q), 1/(−q) | 16 | d4211 | 1.362985 | m, n | 1.362978 | 1.002 |
| 3, −1, 3; +, +; 1/(−q), 1/(−q) | 10 | d3711 | 1.414061 | m, n | 1.414055 | 1.002 |
| 1, −1, 3; −, +; (−q), 1/(−q) | 8 | d443 | 1.459020 | m, n | 1.459022 | 1.000 |
| 3, 1, 3; −, +; (−q), 1/(−q) | 16 | d4217 | 1.481811 | m, n | 1.481807 | 1.001 |
| 1, 1, 3; −, +; (−q), 1/(−q) | 8 | d700 | 1.533904 | m, n | 1.533896 | 1.002 |
| 3, −1, 1; −, +; 1/(−q), 1/(−q) | 8 | d2613 | 1.588647 | m, n | 1.588646 | 1.000 |
| 1, −1, 3; +, +; 1/(−q), 1/(−q) | 8 | d429 | 1.588647 | m, n | 1.588646 | 1.000 |
| 2, 1, 1; −, +; (−q), 1/(−q) | 6 | d1060 | 1.588647 | m, n | 1.588639 | 1.002 |
| 3, 2, 3; +, +; 1/(−q), 1/(−q) | 10 | d4516 | 1.700343 | m, n | 1.700344 | 1.000 |
| 2, 2, 3; −, +; (−q), 1/(−q) | 12 | d2329 | 1.738087 | m, n | 1.738071 | 1.004 |
| 3, 2, 3; −, +; (−q), 1/(−q) | 16 | d4532 | 1.828721 | m, n | 1.828714 | 1.002 |
| 3, 1, 1; −, +; (−q), 1/(−q) | 8 | d2835 | 1.831931 | m, n | 1.831922 | 1.003 |
| 1, 1, 3; −, +; 1/(−q), 1/(−q) | 8 | d694 | 1.885415 | m, n | 1.885397 | 1.005 |
| 3, −1, 3; −, +; (−q), 1/(−q) | 16 | d3728 | 1.948712 | m, n | 1.948691 | 1.006 |
| 3, 1, 3; +, +; 1/(−q), 1/(−q) | 10 | d4201 | 1.962738 | m, n | 1.962728 | 1.003 |

  The differences are between 6·10⁻⁷ and 2·10⁻⁵, and 1.3·10⁻⁴ for the oscillating class.
- **The control d1151** (2, −1, 2; +, +; 1/(−q), 1/(−q)): `saddles.py` finds no solution with non-zero volume in two variables or in one. The fit gives c = −1·10⁻⁵ and β = 1.004: f°(e^{2πi/N}) grows like N.

*From `docs/addendum-v160.md`, notation; text unchanged.*

Notation of v159: the sums f, the value f°(ζ) at a root of odd order (Lemma P155), the saddle-point volumes of `psi_star/v159/saddles.py`, the fit log|f°(e^{2πi/N})| ≈ cN + β log N + γ at N = 201, 401, 801. The census classes (mock, modular, quantum type, R type, neither) and the cells are those of `census2/results/report2.md`.

*From `docs/addendum-v160.md`, §1–§2; text unchanged.*

### [v160 §1] All classes

**Observation M41 (verified).** The statement of §0 item 1.

Checked (`psi_star/v160/classes.py`): the tolerance for "the largest volume" is |2πc − Vol| < 0.03, for "no growth" |2πc| < 0.02.

| census class | factors F₁, F₂ | saddle volume | growth of f°(e^{2πi/N}) | functions |
| --- | --- | --- | --- | --- |
| quantum type | 1/(−q), 1/(−q) | yes | at the largest volume | 126 |
| quantum type | (−q), 1/(−q) | yes | at the largest volume | 128 |
| R type | 1/(−q), 1/(−q) | yes | at the largest volume | 141 |
| R type | 1/(−q), 1/(−q) | no | none | 17 |
| R type | (−q), 1/(−q) | yes | at the largest volume | 74 |
| R type | (−q), 1/(−q) | no | none | 6 |
| R type | 1/(−q), (−q) | yes | at the largest volume | 28 |
| R type | (−q), (−q) | yes | at the largest volume | 34 |
| neither | 1/(−q), 1/(−q) | yes | at the largest volume | 15 |
| neither | (−q), 1/(−q) | yes | at the largest volume | 14 |
| neither | 1/(−q), (−q) | yes | at the largest volume | 165, and d459 |
| neither | (−q), (−q) | yes | at the largest volume | 166 |
| mock | 1/(−q), 1/(−q) | no | none | 1 (d1151) |

d459 (1, −1, 3; −, +; 1/(−q), (−q)): the three-point fit gives 1.3625 against the largest volume 1.393402 with β = 3.8. For N = 301, 307, …, 361, log|f°| − Vol·N/2π − log N stays between −2.72 and −1.19 and oscillates (`zero.py`), as for the two classes of v159 §4.

The smallest fitted 2πc among the 892 functions with a saddle volume is 0.7915, so the two cases are far apart.

**What f° is in the other classes.** For a function that is unbounded on the radius at a root of odd order, f°(ζ) is not its radial limit. This is the case at q → 1 for the class "neither" (cell X there), and for two factors (−q), where the series diverges at ζ and f° is the regularised value. The observation is about f°. The radial statement (Observation M39 of v159) is claimed only where the census finds the function bounded on that radius; for the three classes of §2 with two factors 1/(−q) this is so at the roots of orders 1, 3, 5. For two factors 1/(−q) and a positive definite form the radial statement is proved at every root of odd order (Theorem 156 of v165).

---

### [v160 §2] The four classes without saddle volume

| class (a, b, c; s₁, s₂; F₁, F₂) | members (d, e) | census class | cells | exponent | β of the fits |
| --- | --- | --- | --- | --- | --- |
| 2, −1, 2; +, +; 1/(−q), 1/(−q) | d1151 (0, 0) | mock | QEQEQEQEEEEQQQEEEEE | 1/24 | 1.0 |
| | d1176 (0, 2), d1243 (2, 2), d1328 (4, 4) | R type | QRQRQQ | 1/24 | 1.6, 2.5, 4.5 |
| | d1201 (0, 4), d1268 (2, 4) | R type | QR | 1/24 | 2.5, 3.5 |
| 1, −1, 2; −, +; 1/(−q), 1/(−q) | d61, d81, d124, d147, d170 | R type | QRQQQ | 1/60 | 0.6 to 2.0 |
| | d101 (1, 4) | R type | QR | 1/60 | 0.9 |
| 1, 1, 2; +, +; 1/(−q), 1/(−q) | d259, d287, d316, d346, d376, d404 | R type | QRQQQ | 1/60 | 0.8 to 2.5 |
| 1, 1, 2; +, +; (−q), 1/(−q) | d262, d290, d319, d349, d379, d407 | R type | R | 1/240 | 0.5 to 2.5 |

- Every member of these four classes that is in the census is in the list: the property belongs to the class, as it must, since the saddle-point equations do not contain d, e.
- The cells are in the order of `report2.md` (sorted by h, then by the order m of the root e(h/m)); not every root was probed for every function. In the three classes with two factors 1/(−q), the cell is Q at every root of odd order that was probed (orders 1, 3, 5; also 7 for d1151) and R or E at every root of even order that was probed (−1, and order 4 for the class of d1151). So these functions are bounded at the roots of odd order, where f° has no exponential growth in N, and have their exponential terms at the roots of even order, where 1/(−q; q)_m has its poles. This is the pattern of d1151.
- The fourth class, with (−q)_m/(−q)_n, is different: its functions have the exponent 1/240 at q → 1 already (the only cell), so they are not bounded there and were not probed further.
- |c| ≤ 5·10⁻⁴ for 23 of the 24 and 2.9·10⁻³ for d376. The exponents β of the three-point fits are between 0.5 and 4.5 and are not reliable; for d1151 the four-point fit of v159 gives 1.004. The growth is a power of N.
- The census verdict R type means a rational exponent with a law that is not exact. In the class of d1151 the five other members have the same exponent 1/24 as d1151 and differ from it only in the linear terms.

**Not found:** none of the 24 series is a single fifth-order mock theta function (f₀, f₁, ψ₀, ψ₁, φ₀, φ₁, F₀, F₁ at q or −q) times ±q^k, k ≤ 3, plus a constant in {0, ±1, ±2} (30 coefficients; `zero.py`). The reduction test of `census2/` on these 24 is in v161: none is in the span.

---

## Part 3. Relations inside a class; the class of d1151 exactly (Lemmas P156, P157, Corollary 32, Theorem 153)

The contiguity relations hold for every class. For the class of d1151 they leave two functions, d1151 and d1243.

*From `docs/addendum-v161.md`, notation; text unchanged.*

Notation of v159 and v160. For a class (a, b, c; s₁, s₂) with two factors 1/(−q) and a positive definite form, write

    𝔉(d, e) = Σ_{m,n≥0} s₁^m s₂^n q^{(a·m² + 2b·mn + c·n² + d·m + e·n)/2}/((−q; q)_m (−q; q)_n)        (d ≡ a, e ≡ c mod 2),
    Φ_{c,s}(e) = Σ_{n≥0} sⁿ q^{(c·n² + e·n)/2}/(−q; q)_n.

These are Laurent series in q with integer coefficients. In the class (2, −1, 2; +, +) of d1151: D = 𝔉(0, 0) = d1151, X = 𝔉(2, 2) = d1243, Φ = Φ_{2,+}, and Φ(0) = f₀(q) = Σ q^{n²}/(−q)_n, Φ(2) = f₁(q) = Σ q^{n²+n}/(−q)_n are Ramanujan's fifth-order mock theta functions.

*From `docs/addendum-v161.md`, §2–§3; text unchanged.*

### [v161 §2] The relations

**Lemma P156 (proved).** The statement of §0 item 2, as identities of formal Laurent series, for a positive definite form and d ≡ a, e ≡ c mod 2.

*Proof.* (1 + q^m)/(−q)_m = 1/(−q)_{m−1} for m ≥ 1, and = 2 for m = 0. The left side of (R1) is the sum with the extra factor 1 + q^m. Its terms with m = 0 give 2·Φ_{c,s₂}(e). In the terms with m ≥ 1 put m → m + 1: the exponent at (m + 1, n) is that at (m, n) plus a·m + b·n + (a + d)/2, and s₁^{m+1} = s₁·s₁^m, which gives s₁q^{(a+d)/2}·𝔉(d + 2a, e + 2b). (R2) is the same in n. The relation for Φ is the same for a single sum, where the term n = 0 is 2. ∎

Verified exactly to q¹⁴⁸ (`family.py`, part 1): (R1) and (R2) at five points (d, e) of the class (2, −1, 2; +, +) and at three points each of the classes (1, −1, 2; −, +) and (1, 1, 2; +, +).

A relation of the same kind holds for a factor (−q)_m, from (−q)_m = (1 + q^m)·(−q)_{m−1}; it is not written or checked here.

---

### [v161 §3] The class of d1151

**Corollary 32 (proved, given Lemma P156).** The identities of §0 item 3.

*Proof.* Here a = c = 2, b = −1, so 𝔉(d, e) = 𝔉(e, d), and (R1) reads 𝔉(d, e) + 𝔉(d + 2, e) = 2Φ(e) + q^{1+d/2}·𝔉(d + 4, e − 2). The single sums: Φ(0) + Φ(2) = 2 + qΦ(4) and Φ(2) + Φ(4) = 2 + q²Φ(6).

- (R1) at (−2, 2): 𝔉(−2, 2) + 𝔉(0, 2) = 2f₁ + 𝔉(2, 0), and 𝔉(2, 0) = 𝔉(0, 2). So 𝔉(−2, 2) = 2f₁.
- (R1) at (−2, 0): 𝔉(−2, 0) + D = 2f₀ + 𝔉(2, −2) = 2f₀ + 2f₁.
- (R1) at (0, 2): 𝔉(0, 2) + X = 2f₁ + q·𝔉(4, 0). This is the line for d1201.
- (R2) at (4, −2): 𝔉(4, −2) + 𝔉(4, 0) = 2Φ(4) + X. (R1) at (0, 0): D + 𝔉(0, 2) = 2f₀ + q·𝔉(4, −2) = 2f₀ + 2qΦ(4) + qX − q𝔉(0, 4). With qΦ(4) = f₀ + f₁ − 2 and the line for d1201 this is the line for d1176.
- (R1) at (0, 4): 𝔉(0, 4) + 𝔉(2, 4) = 2Φ(4) + q·𝔉(4, 2), and 𝔉(4, 2) = 𝔉(2, 4). Times q, this is the line for d1268.
- (R1) at (2, 2): X + 𝔉(2, 4) = 2f₁ + q²𝔉(6, 0). (R2) at (6, 0): 𝔉(6, 0) + 𝔉(6, 2) = 2Φ(6) + q𝔉(4, 4). (R1) at (2, 4): 𝔉(2, 4) + 𝔉(4, 4) = 2Φ(4) + q²𝔉(6, 2). Eliminating 𝔉(6, 2) and 𝔉(6, 0), with q²Φ(6) = f₁ + Φ(4) − 2: the line for d1328. ∎

Verified exactly to q¹⁶⁰ (`family.py`, part 2), each line separately.

**(f) The compact form (ChatGPT; proved, given the lines above).** D = (1 + q)·X + 2q(1 − q)·𝔉(2, 4) − 4(f₁ − 1). *Proof.* By the line for d1268, q𝔉(0, 4) = 2(f₀ + f₁ − 2) − q(1 − q)𝔉(2, 4); by the line for d1201, 𝔉(0, 2) = 2f₁ + q𝔉(0, 4) − X; put both into (R1) at (0, 0) in the form D + 𝔉(0, 2) = 2f₀ + qX + q(1 − q)𝔉(2, 4). ∎ Verified to q¹⁶⁰.

**Lemma P157 (proved; argument of ChatGPT).** For a = c = 2, b = −1, s₁ = s₂ = 1, ε₁ = ε₂ = 1: (i) the solutions of x²/y = 1 + x, y²/x = 1 + y with xy ≠ 0 are x = (−1 ± i)/2, y = x̄, and D(−x) + D(−y) = 0; (ii) the solutions of x² = 1 + x are real, and D vanishes on the real line.

*Proof.* The product of the two equations is xy = (1 + x)(1 + y), that is x + y + 1 = 0. With y = −1 − x the first equation is x² = −(1 + x)², that is 2x² + 2x + 1 = 0, and then y = −1 − x = x̄. D(z̄) = −D(z), so D(−x) + D(−x̄) = 0. ∎

**Two generators (verified, a search).** D, X, f₀, f₁, 1 satisfy no relation with polynomial coefficients of degree ≤ 6 (rank 35 of 35 on 151 coefficients). The saddle-point equations of the class have two solutions with x ≠ 0 (2x² + 2x + 1 = 0), which fits a module of rank 2 over the single sums (interpretation).

*From `docs/addendum-v162.md`, notation; text unchanged.*

Notation: (−q)_n = (−q; q)_n. X = d1243 = Σ_{m,n≥0} q^{m²−mn+n²+m+n}/((−q)_m(−q)_n) (= 𝔉(2, 2) of v161). For d, j ≥ 0

    T_d(j) = Σ_{n≥0} q^{n²+(d+j)n}/((−q)_n (−q)_{n+d}),      S_d = T_d(0),   f = S₀,   g = T₀(1),   h = T₀(2).

f = Σ q^{n²}/(−q)_n² is Ramanujan's third-order mock theta function. P_d = Σ_{k=0}^{d−1} (−1)^k/(−q)_k, and S_d = (−1)^d·(f − 2P_d) (`docs/d1151-identity.md`, steps 2 and 3). t_j = j(j + 1)/2; ϑ_p = Σ_{j≥0} (−1)^j q^{t_j} (a partial theta function); ψ(q) = Σ_{j≥0} q^{t_j}.

*From `docs/addendum-v162.md`, §1; text unchanged.*

### [v162 §1] Proof

**The relations of the diagonal sums (proved).** For d, j ≥ 0:

    (A)  T_d(j + 1) + T_d(j) = 2/(−q)_d + q^{1+d+j}·T_{d+1}(j + 1),
    (B)  q^d·T_d(j + 1) + T_d(j) = T_{d−1}(j + 1)        (d ≥ 1),
    (U)  f + 2g + (1 − q)·h = 4.

*Proof.* (A): the left side is the sum with the extra factor 1 + qⁿ; (1 + qⁿ)/(−q)_n = 1/(−q)_{n−1} for n ≥ 1 and 2 for n = 0; then n → n + 1. (B): the left side is the sum with the extra factor 1 + q^{n+d}, and (1 + q^{n+d})/(−q)_{n+d} = 1/(−q)_{n+d−1}. (U): Σ q^{n²}(1 + qⁿ)²/(−q)_n² = 4 + Σ_{n≥1} q^{n²}/(−q)_{n−1}² = 4 + q·h. ∎

*Proof of the theorem.* (a) Put m = n + d: m² − mn + n² + m + n = n² + (d + 2)n + d² + d; the terms with m > n and with m < n are equal.

(b) By (B) with j = 0, T_{d−1}(1) = S_d + q^d·T_d(1). Iterating, T_d(1) = Σ_{i=d+1}^{I} q^{e(i)}S_i + q^{e(I+1)}T_I(1) with e(i) = (d + 1) + … + (i − 1) = (i − d − 1)(i + d)/2, and e(I + 1) → ∞. For d = 0 and S_i = (−1)^i(f − 2P_i): Σ_{i≥1} (−1)^i q^{i(i−1)/2} = −ϑ_p.

(c) By (B) with j = 1 at d and (A) with j = 1 at d − 1: T_{d−1}(2) = q^dT_d(2) + T_d(1) and T_{d−1}(2) + T_{d−1}(1) = 2/(−q)_{d−1} + q^{d+1}T_d(2). The difference is q^d(1 − q)·T_d(2) = 2/(−q)_{d−1} − T_{d−1}(1) − T_d(1) for d ≥ 1. With (a) and (1 − q)h = 4 − f − 2g from (U) this is (c).

(d) By (b), T_d(1) = a_d·f − 2b_d with a_d = Σ_{i>d} (−1)^i q^{(i−d−1)(i+d)/2}. So the coefficient of f in (c) is −1 − 2a₀ − 2Σ_{d≥1} q^{d²}(a_{d−1} + a_d), and the rest is 4(1 + b₀ + Σ_{d≥1} q^{d²}(1/(−q)_{d−1} + b_{d−1} + b_d)). Now q^{d²}a_d = Σ_{i>d} (−1)^i q^{t_{i−1}+t_{d−1}} and q^{d²}a_{d−1} = Σ_{i≥d} (−1)^i q^{t_{i−1}+t_d}. With j = i − 1 the three contributions are 2Σ_{j≥0} (−1)^j q^{t_j} (from a₀; this is d = 0 with j ≥ 0), 2Σ_{d'≥0} Σ_{j>d'} (−1)^j q^{t_j+t_{d'}} (from q^{d²}a_d, d' = d − 1) and 2Σ_{d≥1} Σ_{j≥d−1} (−1)^j q^{t_j+t_d}; the first and the third together are 2Σ_{d≥0} Σ_{j≥d−1, j≥0}. ∎

Verified exactly to q²⁰⁰ (`psi_star/v162/d1243.py`): (A), (B), (U), S_d = (−1)^d(f − 2P_d) for d ≤ 8, and (a) to (d) each separately.

---

## Part 4. The classes (1, 1, 2) and (1, −1, 2) as single sums (Lemmas P158, P159, Theorems 154, 155, 157)

v163 writes both classes with the functions σ and π and remainders; v166 replaces this, for the class (1, −1, 2), by a convergent sum over the shifted fifth-order functions.

*From `docs/addendum-v163.md`, notation; text unchanged.*

Notation of v161: 𝔉(d, e) of a class, Φ_{c,s}(e), Lemma P156. Here

    class B = (1, 1, 2; +, +):    𝔉_B(d, e) = Σ_{m,n≥0} q^{(m²+2mn+2n²+dm+en)/2}/((−q)_m(−q)_n)                 (d odd, e even),
    class A = (1, −1, 2; −, +):   𝔉_A(d, e) = Σ_{m,n≥0} (−1)^m q^{(m²−2mn+2n²+dm+en)/2}/((−q)_m(−q)_n),

    σ = Σ_{m≥0} q^{m(m+1)/2}/(−q)_m = 1 + q − q² + 2q³ − 2q⁴ + q⁵ + q⁷ − 2q⁸ + …,        π = Σ_{m≥0} (−1)^m q^{m(m+1)/2}/(−q)_m,
    Q_j = Σ_{k=0}^{j−1} (−1)^k (q; q)_k.

σ is, from memory, the function σ(q) of Andrews, Dyson and Hickerson, whose coefficients are those of a Maass form (Cohen). The census functions are d259, d287, d316 = 𝔉_B(1, e) and d346, d376, d404 = 𝔉_B(3, e), e = 0, 2, 4; d61, d81, d101 = 𝔉_A(1, e) and d124, d147, d170 = 𝔉_A(3, e).

*From `docs/addendum-v163.md`, §1–§3; text unchanged.*

### [v163 §1] The single sums

**Lemma P158.** The statements of §0 item 1.

*Proof.* (i) The relation for single sums of Lemma P156 with c = 1, s = +1, e = 2r − 1 is σ_r + σ_{r+1} = 2 + q^r·σ_{r+1}, that is (1 − q^r)·σ_{r+1} = 2 − σ_r. Put τ_r = (q)_{r−1}·σ_r. Then τ_{r+1} = 2(q)_{r−1} − τ_r and τ₁ = σ, and (−1)^{r−1}(σ − 2Q_{r−1}) satisfies the same recurrence, because Q_r = Q_{r−1} + (−1)^{r−1}(q)_{r−1}.

(ii) The same relation with s = −1, e = 2k − 3: π_{k−1} + π_k = 2 − q^{k−1}·π_k. It holds for every integer k as an identity of Laurent series, since the proof of Lemma P156 is formal.

(iii) Classical (Rogers; from memory). Verified to q²⁰⁰. ∎

By (i), σ − 2Q_r = (−1)^r·(q)_r·σ_{r+1}, and σ_{r+1} = 1 + O(q^{r+1}). So the partial sums of Σ (−1)^k(q)_k approach σ/2 ∓ (q)∞/2 alternately: σ is twice the mean of the two limits, Q_r + Q_{r+1} → σ. Since (q)_k − (q)_{k+1} = q^{k+1}(q)_k, the sum Σ_{k≤K} (−1)^k q^{k+1}(q)_k is Q_{K+1} + Q_{K+2} − 1, so this is the formula σ = 1 + Σ_{n≥0} (−1)^n q^{n+1}(q)_n of Andrews, Dyson and Hickerson (from memory; verified to q²⁰⁰), which here follows from (i).

---

### [v163 §2] Class B

**Theorem 154.** The statements of §0 item 2.

*Proof.* Sum over m first: the exponent is (m² + (d + 2n)m)/2 + n² + en/2, so the sum over m is Φ_{1,+}(d + 2n) = σ_{r+n}. With Lemma P158 (i) this is the first formula. For r = 1, (−q)_n(q)_n = (q²; q²)_n, and Σ_n (−1)^n q^{n²+en/2}/(q²; q²)_n = (q^{1+e/2}; q²)∞ by Euler's formula Σ zⁿq^{n²−n}/(q²; q²)_n = (−z; q²)∞ with z = −q^{1+e/2}. The term n = 0 of the second sum vanishes, Q₀ = 0. ∎

Verified exactly to q²⁰⁰ (`psi_star/v163/classes_ab.py`, part 2): the first formula for the six census members, the second for e = 0, 2, 4.

---

### [v163 §3] Class A

**Theorem 155.** The statements of §0 item 3.

*Proof.* Sum over m first: the exponent is (m² + (d − 2n)m)/2 + n² + en/2, so the sum over m is Φ_{1,−}(d − 2n) = π_{r−n} for d = 2r − 1. For r = 1 write π_{1−n} = α_n·π + ρ_n. By Lemma P158 (ii), α_{n+1} = −(1 + q^{−n})·α_n and ρ_{n+1} = 2 − (1 + q^{−n})·ρ_n, with α₀ = 1, ρ₀ = 0. So α_n = (−1)^n·2·q^{−n(n−1)/2}·(−q)_{n−1} for n ≥ 1, and ρ̃_n = q^{n(n−1)/2}ρ_n is a polynomial with the recurrence stated. Then q^{n²+en/2}·α_n/(−q)_n = 2(−1)^n q^{n(n+1+e)/2}/(1 + q^n), which gives C_e, and q^{n²+en/2}·ρ_n/(−q)_n = q^{n(n+1+e)/2}·ρ̃_n/(−q)_n.

C₀: the terms with n and −n of Σ_{n∈ℤ} (−1)^n q^{n(n+1)/2}/(1 + q^n) are equal and the term n = 0 is ½, so C₀ = ½ + Σ_{n∈ℤ} (−1)^n q^{n(n+1)/2}/(1 + q^n), and the bilateral sum is (q)∞²/(2(−q)∞²) = θ₄²/2 (classical; from memory, the case z = −1 of Σ (−1)^n q^{n(n+1)/2}/(1 − zq^n) = (q)∞²/((z)∞(q/z)∞)). ∎

Verified exactly to q²⁰⁰ (part 3): the formula for e = 0, 2, 4, and C₀ = (1 + θ₄²)/2.

For e = 2, 4 the series C_e is a Lambert-type series with another power of q in the numerator; it was not identified.

*From `docs/addendum-v166.md`, notation; text unchanged.*

Notation of v161 and v163. Φ(e) = Φ_{2,+}(e) = Σ_{n≥0} q^{n²+en/2}/(−q)_n for even e, so f₀ = Φ(0), f₁ = Φ(2) are the fifth-order mock theta functions and Φ(e) + Φ(e + 2) = 2 + q^{1+e/2}·Φ(e + 4) (Lemma P156). T_n(e) = q^{n²+en/2}/(−q)_n. G(z) = Σ_{m≥0} z^m q^{m(m−1)/2}/(−q)_m and H(z) = G(−z); σ_r = G(q^r), π_k = H(q^k), σ = σ₁, π = π₁. The two classes are 𝔉_B(d, e) = Σ q^{(m²+2mn+2n²+dm+en)/2}/((−q)_m(−q)_n) = Σ_n T_n(e)·σ_{r+n} with d = 2r − 1, and 𝔉_A(d, e) = Σ (−1)^m q^{(m²−2mn+2n²+dm+en)/2}/((−q)_m(−q)_n) = Σ_n T_n(e)·π_{k₀−n} with d = 2k₀ − 1. In the census: d259, d287, d316 = 𝔉_B(1, e) and d346, d376, d404 = 𝔉_B(3, e); d61, d81, d101 = 𝔉_A(1, e) and d124, d147, d170 = 𝔉_A(3, e), for e = 0, 2, 4. φ = (1 + √5)/2. Near q = −1: q = −e^{−t}, t > 0.

*From `docs/addendum-v166.md`, §1–§2; text unchanged.*

### [v166 §1] The series in (−q; q)_{j−1}

**Lemma P159 (proved, given Lemma P158 (ii) of v163).** The statements of §0 item 1.

*Proof.* (i) G(z) + G(zq) = Σ z^m q^{m(m−1)/2}(1 + q^m)/(−q)_m = 2 + Σ_{m≥1} z^m q^{m(m−1)/2}/(−q)_{m−1} = 2 + z·G(zq). For P = P^{(J)}: P(zq) = −2Σ_{j≤J}(−q)_{j−1}z^{−j}, so P(z) + (1 − z)P(zq) = −2Σ_{j=1}^{J}(−q)_{j−1}(1 + q^j)z^{−j} + 2Σ_{j=1}^{J}(−q)_{j−1}z^{1−j} = −2Σ_{j=1}^{J}(−q)_j z^{−j} + 2Σ_{j=0}^{J−1}(−q)_j z^{−j} = 2 − 2(−q)_J z^{−J}.

(ii) By Lemma P158 (ii), π_k = 2 − (1 + q^k)π_{k+1} for all integers k, so π = 2Σ_{n<N}(−1)^n(−q)_n + (−1)^N(−q)_N·π_{N+1} for every N. On the other side q^{n+1}(−q)_n = (−q)_{n+1} − (−q)_n gives 1 − Σ_{n<N}(−1)^n q^{n+1}(−q)_n = 2Σ_{n<N}(−1)^n(−q)_n + (−1)^N(−q)_N. The difference is (−1)^N(−q)_N(π_{N+1} − 1), and π_{N+1} − 1 = O(q^{N+1}). This is the first claim. Let Λ_k be the right side of the second claim; it converges for k ≤ 0 since |q^{1−k}| < 1. With y = q^{1−k}: (1 + 1/y)·Λ_k + Λ_{k−1} = 2Σ_{j≥1}(−1)^{j−1}(−q)_{j−1}(1 + q^j)y^j + 2Σ_{j≥1}(−1)^{j−1}(−q)_{j−1}y^{j−1} = 2Σ_{j≥1}(−1)^{j−1}(−q)_j y^j + 2Σ_{j≥0}(−1)^j(−q)_j y^j = 2, which is Λ_{k−1} = 2 − (1 + q^{k−1})Λ_k, the recurrence of π_k. And Λ₀ = 2Σ_{n≥0}(−1)^n q^{n+1}(−q)_n = 2 − 2π = π₀. So Λ_k = π_k for all k ≤ 0.

(iii) Call the two sides a_r and b_r. Both depend only on r mod 2M. In a_r the terms with i ≥ 2M vanish, because (ζ^r; ζ)_i then contains the factor 1 − ζ⁰. (1 − ζ^r)(ζ^{r+1}; ζ)_i = (ζ^r; ζ)_{i+1} gives (1 − ζ^r)·a_{r+1} + a_r = (1 − ζ^r) + 1 + ζ^r = 2 (the sums cancel except for the term i = 0 of a_r). By (i) with z = ζ^r and J = M, (1 − ζ^r)·b_{r+1} + b_r = 2 − 2(−ζ; ζ)_M ζ^{−Mr} = 2, since (−ζ; ζ)_M contains 1 + ζ^M = 0. A solution of this recurrence with period 2M is unique: s₀ = 2 from r = 0, and s_{r+1} = (2 − s_r)/(1 − ζ^r) for 1 ≤ r < 2M makes s_{2M} an affine function of s₁ with slope ±Π 1/(1 − ζ^r) ≠ 0, so s_{2M} = 2 fixes s₁. ∎

*Remarks.* 1. P^{(∞)}(z) = −2Σ_{j≥1}(−q)_{j−1}(q/z)^j is the solution of the equation of G as a series in 1/z. It converges for |z| > |q| and there G(z) − P^{(∞)}(z) is not zero: it is (−z; q)∞(−q/z; q)∞(q; q)∞/((−q; q)∞(q/z; q)∞), by the bilateral sum Σ_{n∈ℤ} (−1)^n q^{n(n−1)/2} z^n/(b; q)_n = (z, q/z, q; q)∞/((b, b/z; q)∞) (**classical**: a limit of Ramanujan's ₁ψ₁ sum; checked numerically at three points for b = −q). The difference vanishes at z = −q^k, k ≤ 0, which is (ii). At z = q^r, r ≥ 1, the series diverges: these are the points that the class (1, 1, 2) needs.

2. (ii) and (iii) are of the type of σ = 1 + Σ (−1)^n q^{n+1}(q)_n (Andrews, Dyson, Hickerson; v163). Whether they are in the literature was not searched.

---

### [v166 §2] The class (1, −1, 2)

**Theorem 157 (proved, given Lemma P159).** The statement of §0 item 2.

*Proof.* The double series converges absolutely. The sum over m is π_{k₀−n} (v163, proof of Theorem 155). For n ≥ k₀ the index is ≤ 0, and Lemma P159 (ii) gives π_{k₀−n} = 2Σ_j (−1)^{j−1}(−q)_{j−1}q^{j(1−k₀)}q^{jn}. The double sum over n ≥ max(k₀, 0) and j ≥ 1 converges absolutely, since |(−q)_{j−1}| is bounded and 1 − k₀ + n ≥ 1. Summing over n first gives Σ_{n≥k₀} T_n(e)q^{jn} = Φ^{≥k₀}(e + 2j). ∎

*Remarks.* 1. Checked as Laurent series below q²⁰⁰ against the double sums for d = −3, −1, 1, 3 and e = 0, 2, 4, and for the six census members against the census coefficients.

2. Theorem 155 of v163 writes 𝔉_A(1, e) = C_e·π + (remainder) with a Lambert-type series C_e. There π_{1−n} was split as α_n·π + ρ_n, and both parts grow like q^{−n²/2}. Lemma P159 (ii) is the statement that they cancel to a series in q^n. So the class is a sum over the shifted fifth-order family, plus k₀ terms with π.

3. Φ(e + 2j) = α·f₀ + β·f₁ + γ with Laurent polynomials α, β, γ in q, by Lemma P156. Their degrees grow like j²/4, so the sum over j cannot be split into three convergent series.

---

## Part 5. q = −1: the expansion, f₁/f₀ → −φ, and the twelve constants (Lemmas P160, P161, Theorems 158, 159, Corollaries 33, 34)

The simplest case of the method. Part 6 repeats it at every root of even order.

*From `docs/addendum-v166.md`, §3–§4; text unchanged.*

### [v166 §3] Bounds at q = −e^{−t}

**Lemma P160 (proved).** Let q = −e^{−t} with 0 < t ≤ 1.

(a) For all complex z, G(z) = 1 + z·Σ_{i≥0} (−q)^i (z; q)_i. For real z with |z| ≤ 1, |G(z)| ≤ 9/t.

(b) Let J ≥ 0 and 0 < δ ≤ 1. There are C₁, C₂, c, t₀ > 0 such that for 0 < t ≤ t₀ and real z with δ ≤ |z| ≤ 1: |τ^{(J)}(z)| ≤ C₁·|(−q; q)_J| + C₂·t^{−1}e^{−c/t}, where τ^{(J)} = G − P^{(J)}. And |(−q; q)_J| ≤ 2^J·J!·t^{⌈J/2⌉}.

(c) For e ≥ 0 and n ≥ 0: |T_n(e)| ≤ (4/t)·exp(h(nt)/t) with h(u) = −u² + (π²/6 − Li₂(e^{−2u}))/4. h ≤ π²/60, with equality at e^{−2u} = 1/φ, and h(u) ≤ π²/24 − u².

*Proof.* (a) Let G̃ be the right side; it is entire in z. (1 − z)·G̃(zq) = (1 − z) + zq·Σ(−q)^i(z; q)_{i+1} = (1 − z) − z·Σ_{i≥1}(−q)^i(z; q)_i, so G̃(z) + (1 − z)G̃(zq) = 2. D = G − G̃ is entire with D(z) = −(1 − z)D(zq) and D(0) = 0, so D(z) = (−1)^n(z; q)_n·D(zq^n) → 0. For the bound: (−q)^i = e^{−it}, and two consecutive factors of (z; q)_i are (1 − w)(1 + we^{−t}) = 1 − w(1 − e^{−t}) − w²e^{−t} with w = ze^{−2pt}, which lies in [−t, 1 + t]. So |(z; q)_i| ≤ 2e^{it/2} and |G(z)| ≤ 1 + 2/(1 − e^{−t/2}) ≤ 9/t.

(b) By Lemma P159 (i), τ = τ^{(J)} satisfies τ(z) + (1 − z)τ(zq) = s(z) with s(z) = 2(−q)_J z^{−J}. Applied twice: τ(z) = s₂(z) + (z; q)₂·τ(zq²), with s₂(z) = s(z) − (1 − z)s(zq) and zq² = ze^{−2t}. Let δ′ = δ/2 and t ≤ min(δ′²/4, 1/4). For real w with δ′ ≤ |w| ≤ 1: (w; q)₂ = 1 − w²e^{−t} − w(1 − e^{−t}) lies between −t and 1 − (3/4)δ′² + t, so |(w; q)₂| ≤ θ = 1 − δ′²/2; and |s₂(w)| ≤ 6e^{J/4}δ′^{−J}·|(−q)_J|. Let P = ⌊log 2/(2t)⌋ and z_p = ze^{−2pt}, so |z_p| ≥ δ′ for p ≤ P. Then

    |τ(z)| ≤ Σ_{p<P} θ^p·|s₂(z_p)| + θ^P·|τ(z_P)| ≤ (12e^{J/4}/δ′^{J+2})·|(−q)_J| + θ^P·(9/t + J·2^{J+1}δ′^{−J}),

where |τ(z_P)| ≤ |G| + |P^{(J)}| was bounded by (a) and |(−q)_{j−1}| ≤ 2^{j−1}. θ^P ≤ e^{1/2}·e^{−δ′² log 2/(4t)}. For the last claim, (−q)_J = Π_{i≤J}(1 + (−1)^i e^{−it}) has ⌈J/2⌉ factors 1 − e^{−it} ≤ it and ⌊J/2⌋ factors ≤ 2.

(c) |q^{en/2}| ≤ 1. With f(s) = −log(1 − e^{−s}) and g(s) = log(1 + e^{−s}), both decreasing: log(1/|(−q)_n|) = Σ_{j odd ≤ n} f(jt) − Σ_{j even ≤ n} g(jt). Σ_{j odd} f(jt) ≤ f(t) + (1/2t)∫₀^{nt} f, with f(t) ≤ log(2/t); Σ_{j even} g(jt) ≥ (1/2t)∫_{2t}^{nt} g ≥ (1/2t)∫₀^{nt} g − log 2. And f − g = −log(1 − e^{−2s}), ∫₀^u −log(1 − e^{−2s})ds = (π²/6 − Li₂(e^{−2u}))/2. So log|T_n| ≤ log(4/t) + h(nt)/t. h′(u) = −2u − ½log(1 − e^{−2u}) is decreasing and vanishes where y = e^{−2u} solves y² = 1 − y, y = 1/φ. With Li₂(1/φ) = π²/10 − log²φ (**classical**): h = −log²φ/4 + (π²/6 − π²/10 + log²φ)/4 = π²/60. The last bound is Li₂ ≥ 0. ∎

*Remark.* The terms T_n(0) of f₀ alternate in sign at q = −e^{−t}, but the series has no exponential cancellation: an odd term is larger than its even neighbour by the factor x²/(1 − x), x = e^{−nt}, which is 2.89 at the maximum. Measured: t·log Σ|T_n| = 0.1810 and t·log|f₀| = 0.1774 at t = 0.005, against π²/60 = 0.1645. This is why bounds on the terms are enough in §4.

---

### [v166 §4] The expansion near q = −1

**Theorem 158 (proved, given Lemma P160 and Theorem 157).** The statement of §0 item 4. Precisely: for r ≥ 1, even e ≥ 0 and J ≥ 0 there are C, t₀ with

    |𝔉_B(2r − 1, e) + 2·Σ_{j=1}^{J} (−q)_{j−1} q^{j(1−r)} Φ(e − 2j)| ≤ C·t^{⌈J/2⌉−2}·e^{π²/(60t)}        (q = −e^{−t}, 0 < t ≤ t₀),

and for odd d = 2k₀ − 1, even e ≥ 0 and J ≥ 0

    |𝔉_A(d, e) − Σ_{0≤n<k₀} T_n(e)π_{k₀−n} − 2·Σ_{j=1}^{J} (−1)^{j−1}(−q)_{j−1} q^{j(1−k₀)} Φ^{≥k₀}(e + 2j)| ≤ C·t^{⌈J/2⌉−3}·e^{π²/(60t)}.

*Proof.* Class B. Σ_n T_n(e)·q^{−jn} = Φ(e − 2j), so the left side is |Σ_n T_n(e)·τ^{(J)}(q^{r+n})|. Let A = J + 3, δ = e^{−A} and t ≤ 1/r. For (r + n)t ≤ A the point q^{r+n} is real with δ ≤ |q^{r+n}| ≤ 1. These are at most A/t terms, each at most (4/t)e^{π²/(60t)}·(C₁2^J J!·t^{⌈J/2⌉} + C₂t^{−1}e^{−c/t}) by Lemma P160 (b), (c). For (r + n)t > A put u = nt > J + 2. Then |τ^{(J)}(q^{r+n})| ≤ 9/t + J·2^{J+1}e^{J}e^{Ju} and |T_n| ≤ (4/t)e^{(π²/24 − u²)/t}; since −u² + Ju ≤ −2u and π²/24 − u ≤ −1.5, the term is at most (4/t)(9/t + J·2^{J+1}e^J)·e^{−1.5/t}·e^{−n}. The sum of both parts is the bound.

Class A. By Theorem 157 the left side is |Σ_{n≥max(k₀,0)} T_n(e)·ω(q^{k₀−n})| with ω(q^k) = 2Σ_{j>J}(−1)^{j−1}(−q)_{j−1}q^{j(1−k)} for k ≤ 0. For i > J the factors 1 + q^i come in pairs (1 − e^{−it})(1 + e^{−(i+1)t}) < 1 with at most one factor ≤ 2 in front, so |(−q)_{j−1}| ≤ 2|(−q)_J| and |ω| ≤ 4|(−q)_J|/(1 − e^{−t}) ≤ (8/t)·2^J J!·t^{⌈J/2⌉}. And Σ_n |T_n(e)| ≤ (13/t²)·e^{π²/(60t)} by Lemma P160 (c): the terms with nt ≤ 2 are at most 3/t in number, the others are at most (4/t)e^{−1.5/t}e^{−n}. ∎

**Corollary 33 (proved, given Theorem 158 and the hypothesis (H), which is Theorem 159 of v167).** (H): there are a, c > 0 with |f₀(−e^{−t})| ≥ c·t^a·e^{π²/(60t)} for small t, and ρ = f₁/f₀ is bounded there. Then

    d259/f₀ = 2 − 2ρ + (4 − 6ρ)·t + O(t²).

*Proof.* Take J with ⌈J/2⌉ − 2 − a ≥ 2. Φ(−2) = 2 + f₁ − f₀, Φ(−4) = (1 + 1/q)f₀ − f₁, Φ(−6) = 2 + q^{−2}Φ(−2) − Φ(−4) (Lemma P156), and every Φ(−2j) is a combination of f₀, f₁, 1 with coefficients bounded near q = −1, so |Φ(−2j)| ≤ C|f₀| under (H). The terms j ≥ 4 have (−q)_{j−1} = O(t²). The term j = 1 is 2f₀ − 2f₁ − 4. With 1 + q = t + O(t²), 1 + 1/q = −t + O(t²), (1 + q)(1 + q²) = 2t + O(t²): the term j = 2 is 2t·f₁ + O(t²)f₀ and the term j = 3 is −4t·(2f₁ − f₀) + O(t²)f₀ + O(t). ∎

(H) holds: Theorem 159 of v167 proves |f₀| ≥ c·t^{1/2}e^{π²/(60t)} and ρ → −φ from the series of f₀ and f₁. So the corollary gives d259/f₀ → 2 + 2φ = 3 + √5 (Observation M42 (d) of v164) and the coefficient 4 + 6φ = 13.708 of t (Observation M43 of v165); both are in Corollary 34 of v167. Check of the corollary as it stands: (d259/f₀ − 2 + 2ρ − (4 − 6ρ)t)/t² = 207, 154, 139, 134 at t = 0.02, 0.01, 0.005, 0.0025.

Numerics (`shifted.py`, part 3; (function − first J terms)/f₀):

| function | t | J = 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| d259 = 𝔉_B(1, 0) | 0.005 | 7.2·10⁻² | 8.8·10⁻² | 3.6·10⁻³ | 4.4·10⁻³ | 3.0·10⁻⁴ | 3.6·10⁻⁴ | 3.5·10⁻⁵ | 4.2·10⁻⁵ |
| | 0.0025 | 3.5·10⁻² | 4.3·10⁻² | 8.6·10⁻⁴ | 1.1·10⁻³ | 3.5·10⁻⁵ | 4.3·10⁻⁵ | 2.0·10⁻⁶ | 2.5·10⁻⁶ |
| d287 = 𝔉_B(1, 2) | 0.0025 | −3.1·10⁻³ | −1.6·10⁻² | −7.5·10⁻⁵ | −3.9·10⁻⁴ | −3.0·10⁻⁶ | −1.6·10⁻⁵ | −1.7·10⁻⁷ | −8.8·10⁻⁷ |
| d346 = 𝔉_B(3, 0) | 0.0025 | −5.2·10⁻² | −4.4·10⁻² | −1.3·10⁻³ | −1.1·10⁻³ | −5.3·10⁻⁵ | −4.5·10⁻⁵ | −3.0·10⁻⁶ | −2.6·10⁻⁶ |
| d61 = 𝔉_A(1, 0) | 0.0025 | −1.3·10⁻² | −1.0·10⁻² | −1.2·10⁻⁴ | −9.4·10⁻⁵ | −1.9·10⁻⁶ | −1.5·10⁻⁶ | −4.1·10⁻⁸ | −3.2·10⁻⁸ |

The orders in t between t = 0.005 and 0.0025 are 1, 1, 2, 2, 3, 3, 4, 4 within 0.2 for all four. The bounds of Lemma P160 were checked at t = 0.02, 0.01, 0.005: max |T_n| is 0.0027 to 0.011 times (4/t)e^{π²/(60t)}, t·|G(z)| ≤ 0.11, and |τ^{(J)}(z)|/|(−q)_J| stays bounded for |z| ≥ 0.5, J ≤ 6 (largest value 1.3·10³, at z = −0.5, J = 5, t = 0.01; 882 at t = 0.005).

*Remarks.* 1. The bounds lose two or three powers of t against what the numbers show. Since the statement holds for every J, the error after J terms is in fact of the size of the next term: O(t^{⌈J/2⌉})·(|f₀| + |f₁| + 1) plus O(t^K·e^{π²/(60t)}) for every K.

2. **Interpretation.** Near q = −1 a member of either class is A(q)·f₀ + B(q)·f₁ + C(q), where A, B, C are series Σ_j (−q)_{j−1}·(Laurent polynomial). Such a series has a value at every root of unity of even order, where it terminates, and an expansion in powers of t around it, but for the class (1, 1, 2) no value inside the disc. This is what the census records as "R type": the exponent 1/60 of f₀ and f₁, and power-series corrections to an exact law. It also fits the count of v163: no relation with polynomial coefficients of degree ≤ 8.

3. In the class (1, −1, 2) the same expansion comes from a convergent series, in the class (1, 1, 2) from a divergent one. The difference is the direction of the shift: π_{k₀−n} runs to k → −∞, where the series in 1/z converges, and σ_{r+n} to r → +∞, where it does not.

*From `docs/addendum-v167.md`, notation; text unchanged.*

Notation of v166: Φ(e) = Σ_n T_n(e), T_n(e) = q^{n²+en/2}/(−q)_n, f₀ = Φ(0), f₁ = Φ(2); 𝔉_B(2r − 1, e), 𝔉_A(2k₀ − 1, e); q = −e^{−t}, 0 < t ≤ 1; h(u) = −u² + (π²/6 − Li₂(e^{−2u}))/4; φ = (1 + √5)/2. Here also a_n = |T_n(0)|, x_n = e^{−nt}, u* = (log φ)/2, x* = e^{−u*} = φ^{−1/2} = 0.78615, R(y) = y²/(1 − y), R* = R(x*) = 2.89005.

*From `docs/addendum-v167.md`, §1–§3; text unchanged.*

### [v167 §1] The terms of f₀ at q = −1

**Lemma P161 (proved).** The statements of §0 item 1; in (e), 0 < ε ≤ ½.

*Proof.* (a) (−q)_n = Π_{j≤n}(1 + (−1)^j e^{−jt}) > 0, and q^{n²+en/2} = (−1)^{n²+en/2}e^{−(n²+en/2)t} with n² ≡ n mod 2.

(b) The upper bound is Lemma P160 (c) of v166. For the lower bound, with f(s) = −log(1 − e^{−s}) and g(s) = log(1 + e^{−s}) as there: Σ_{j odd ≤ n} f(jt) ≥ (1/2t)∫_t^{nt} f, and ∫₀^t f ≤ ∫₀^t −log(s/2)ds = t·log(2e/t); Σ_{j even ≤ n} g(jt) ≤ (1/2t)∫₀^{nt} g. So log(1/(−q)_n) ≥ (1/2t)∫₀^{nt}(f − g) − ½·log(2e/t).

(c) a_{2p+1}/a_{2p} = e^{−(4p+1)t}/(1 − e^{−(2p+1)t}).

(d) h′(u) = −2u − ½·log(1 − e^{−2u}), h″(u) = −2 − e^{−2u}/(1 − e^{−2u}), and h′(u*) = 0, h(u*) = π²/60 (v166).

(e) By (b) and (d), a_n ≤ (4/t)·e^{π²/(60t)}·e^{−(nt−u*)²/t}. The k-th n on either side has |nt − u*| ≥ ε + kt, so e^{−(nt−u*)²/t} ≤ e^{−ε²/t}·e^{−2εk}, and 2/(1 − e^{−2ε}) ≤ 2/ε. ∎

---

### [v167 §2] f₀ and f₁

**Theorem 159 (proved, given Lemma P161 and Lemma P160 (c) of v166).** The statement of §0 item 2.

*Proof.* Let 0 < η < (R* − 1)/2. Choose ε in (0, u*/2) with e^ε ≤ 1 + η and |e^s·R(x*e^{s′}) − R*| ≤ η for |s|, |s′| ≤ ε. Let t ≤ ε/4 and 𝒫 = {p ≥ 0 : |2pt − u*| ≤ ε − t}; for p in 𝒫 both n = 2p and n = 2p + 1 have |nt − u*| ≤ ε. Put E = Σ_{p∈𝒫} a_{2p} and O = Σ_{p∈𝒫} a_{2p+1}. By Lemma P161 (c), |O − R*·E| ≤ η·E.

Every n outside these pairs has |nt − u*| > ε − 2t ≥ ε/2. So, by (a) and (e),

    f₀ = E − O + ρ₀,        f₁ = Σ_{p∈𝒫}(a_{2p}x_{2p} + a_{2p+1}x_{2p+1}) + ρ₁,        |ρ₀|, |ρ₁| ≤ S = (16/(εt))·e^{(π²/60 − ε²/4)/t},

and the sum in f₁ lies between x*e^{−ε}(E + O) and x*e^{ε}(E + O). There is p* with |2p*t − u*| ≤ t, and p* is in 𝒫. With K = 1 + x*/(2(1 − x*)), h(u) ≥ π²/60 − K(u − u*)² for |u − u*| ≤ u*/2, so by (b) E ≥ a_{2p*} ≥ (t/2e)^{1/2}e^{−K}·e^{π²/(60t)}. Hence S/E ≤ C·t^{−3/2}e^{−ε²/(4t)} → 0.

So f₀/E lies in [1 − R* − η − S/E, 1 − R* + η + S/E] and f₁/E in [x*e^{−ε}(1 + R* − η), x*e^{ε}(1 + R* + η) + S/E]. Since R* − 1 − η > (R* − 1)/2, f₀/E ≤ −(R* − 1)/4 for small t; with the bound for E this is the lower bound in (ii), and the upper bound is Σ|T_n(0)| ≤ (13/t²)e^{π²/(60t)} from the proof of Theorem 158. All limit points of f₁/f₀ lie between the extreme quotients of the two intervals, and for η → 0 these tend to x*(1 + R*)/(1 − R*) = x*(1 − x* + x*²)/(1 − x* − x*²). With x*² = φ − 1 this is x*(φ − x*)/(2 − φ − x*), and x*(φ − x*) + φ(2 − φ − x*) = −x*² + 2φ − φ² = 0. So the limit is −φ. ∎

*Remarks.* 1. The mechanism: at q = −1 the terms of f₀ alternate, but an odd term is R* = 2.89 times its even neighbour at the maximum, which sits at e^{−2nt} = 1/φ. f₀ is (1 − R*) times the sum of the even terms, f₁ is x*(1 + R*) times it.

2. The true size is |f₀| ∼ 0.93·t^{−1/2}e^{π²/(60t)} (v164; here |f₀|·t^{1/2}e^{−π²/(60t)} = 0.932, 0.932, 0.932 at the three values of t). The bounds of (ii) lose a power of t on each side; a sharp constant needs the second-order term of log a_n, which was not done.

3. The asymptotics of f₀, f₁ at roots of unity should be classical, through the mock theta conjectures (**classical**, from memory; not looked up). The proof here uses only the series.

---

### [v167 §3] The twelve functions

**Corollary 34 (proved, given Theorems 157, 158 of v166 and Theorem 159).** The statement of §0 item 3.

*Proof.* Φ(e) + Φ(e + 2) = 2 + q^{1+e/2}Φ(e + 4) (Lemma P156) and Theorem 159 give, since 1/f₀ → 0, λ(e + 4) = (−1)^{1+e/2}(λ(e) + λ(e + 2)) and, read downwards, λ(e) = (−1)^{1+e/2}λ(e + 4) − λ(e + 2). From λ(0) = 1, λ(2) = −φ: λ(4) = −(1 − φ) = 1/φ, λ(6) = −φ + 1/φ = −1, λ(−2) = λ(2) − λ(0) = −φ². In particular Φ(e)/f₀ is bounded near q = −1 for every even e.

(i) Theorem 159 is the hypothesis (H) of Corollary 33 of v166, with a = ½. So d259/f₀ = 2 − 2ρ + (4 − 6ρ)t + O(t²) with ρ = f₁/f₀ → −φ.

(ii) Take J = 9 in Theorem 158. The errors are O(t^{3}e^{π²/(60t)}) and O(t^{2}e^{π²/(60t)}), which is O(t^{3/2})·|f₀| by Theorem 159 (ii). The terms with 2 ≤ j ≤ 9 contain (−q)_{j−1} = O(t) and a function Φ(e ∓ 2j), or Φ(e + 2j) minus k₀ terms T_n with |T_n| ≤ (2/t)^n; divided by f₀ they are O(t). The first sum in the formula for 𝔉_A has k₀ terms, each at most (2/t)^n·(9/t) by Lemma P160 (a) of v166; divided by f₀ it tends to 0. What is left is the term j = 1: −2q^{1−r}Φ(e − 2) for 𝔉_B and 2q^{1−k₀}Φ(e + 2), up to k₀ terms T_n, for 𝔉_A.

(iii) The limits in (ii) are not 0 for the twelve functions, and t·log|f₀| → π²/60 by Theorem 159 (ii). ∎

Numerics (`limits.py`; 𝔉/f₀):

| function | t = 0.01 | 0.005 | 0.0025 | extrapolated | limit |
| --- | --- | --- | --- | --- | --- |
| d259 = 𝔉_B(1, 0) | 5.39523 | 5.31138 | 5.27280 | 5.23646 | 2φ² = 5.23607 |
| d287 = 𝔉_B(1, 2) | −2.01252 | −2.00622 | −2.00310 | −2.00000 | −2 |
| d316 = 𝔉_B(1, 4) | 3.33548 | 3.28353 | 3.25931 | 3.23627 | 2φ = 3.23607 |
| d346 = 𝔉_B(3, 0) | −5.52649 | −5.37312 | −5.30284 | −5.23683 | −2φ² |
| d376 = 𝔉_B(3, 2) | 2.15268 | 2.07207 | 2.03512 | 2.00039 | 2 |
| d404 = 𝔉_B(3, 4) | −3.41671 | −3.32173 | −3.27789 | −3.23648 | −2φ |
| d61 = 𝔉_A(1, 0) | −3.29704 | −3.26600 | −3.25090 | −3.23608 | −2φ |
| d81 = 𝔉_A(1, 2) | 1.29232 | 1.26364 | 1.24972 | 1.23608 | 2/φ = 1.23607 |
| d101 = 𝔉_A(1, 4) | −2.06215 | −2.03052 | −2.01513 | −2.00001 | −2 |
| d124 = 𝔉_A(3, 0) | 3.30469 | 3.26983 | 3.25281 | 3.23608 | 2φ |
| d147 = 𝔉_A(3, 2) | −1.26305 | −1.24943 | −1.24272 | −1.23607 | −2/φ |
| d170 = 𝔉_A(3, 4) | 2.06670 | 2.03284 | 2.01630 | 2.00001 | 2 |

(extrapolation: two Richardson steps, assuming an expansion in powers of t).

*Remarks.* 1. The constants are those of the term j = 1. The next terms give the corrections in t, as in Corollary 33 of v166 for d259.

2. **What did not work:** nothing was tried that failed. A first comparison with a linear extrapolation gave differences up to 3.5·10⁻³ (d346); with the second step they are below 8·10⁻⁴.

---

## Part 6. Every root of even order: the expansion, the limits Λ_e(ζ), the monodromy, and Schur's polynomials (Lemmas P162 to P164, Theorems 160 to 162, 164, Corollaries 35, 37)

v168: the bounds and the limits. v169 §1–§2: the limits form an eigenvector of a matrix over ℤ[ζ]. v170: the closed form, from Lemma P88 of v107.

*From `docs/addendum-v168.md`, notation; text unchanged.*

Notation of v166, v167: Φ(e) = Σ_n T_n(e), T_n(e) = q^{n²+en/2}/(−q)_n; G, σ_r = G(q^r), π_k = G(−q^k); P^{(J)}(z) = −2Σ_{j≤J}(−q)_{j−1}q^j z^{−j}, τ^{(J)} = G − P^{(J)}; 𝔉_B(2r − 1, e) = Σ_n T_n(e)σ_{r+n}, 𝔉_A(2k₀ − 1, e) = Σ_n T_n(e)π_{k₀−n}. Here ζ is a primitive root of unity of even order N = 2M, q = ζ·e^{−t} with 0 < t ≤ t₀, and

- 𝓡 = {z : z^N ∈ [0, 1]} (N segments from 0 to the N-th roots of unity); q^k and −q^k lie in 𝓡 for k ≥ 0;
- ν(J) = the number of 1 ≤ i ≤ J with i ≡ M mod N (the factors 1 + q^i of (−q)_J that are small);
- h_N(u) = −u² + (π²/6 − Li₂(e^{−Nu}))/N², u_N = (log φ)/N, x_N = e^{−u_N} = φ^{−1/N};
- E = Σ_{b≥0} T_{Nb}(0), the part of f₀ with n ≡ 0 mod N;
- Λ_e(ζ) = Σ_{c=0}^{N−1} ζ^{c²+ec/2}·x_N^{2c+e/2}/(−ζx_N; ζ)_c for even e ≥ 0.

For N = 2 these are h, u*, x* of v167, E is the sum of the even terms, Λ₀ = 1 − R* and Λ₂ = x*(1 + R*).

*From `docs/addendum-v168.md`, §1–§5; text unchanged.*

### [v168 §1] Bounds at q = ζe^{−t}

**Lemma P162 (proved).** Let Nt ≤ 1 and K = 2^{N−1}N².

(a) For z in 𝓡 and i ≥ 0: |(z; q)_i| ≤ C₀ = 2^N·e^{2K/N}. Hence |G(z)| ≤ (1 + 2C₀)/t for z in 𝓡.

(b) |(−q)_J| ≤ 2^J·(Jt)^{ν(J)}, and |(−q)_j| ≤ C₀·|(−q)_J| for j ≥ J.

(c) Let J ≥ 0 and 0 < δ ≤ 1. There are C₁, C₂, c, t₀ > 0 with |τ^{(J)}(z)| ≤ C₁·|(−q)_J| + C₂·t^{−1}e^{−c/t} for 0 < t ≤ t₀ and z in 𝓡 with |z| ≥ δ.

(d) There is C_N with |log|(−q)_n| − (1/(Nt))·∫₀^{nt} log(1 − e^{−Ns})ds| ≤ C_N + log(1/t) for all n and t ≤ ½. So e^{−C_N}·t·e^{h_N(nt)/t} ≤ |T_n(0)| ≤ (e^{C_N}/t)·e^{h_N(nt)/t}, and |T_n(e)| ≤ |T_n(0)| for e ≥ 0. h_N″ ≤ −2, h_N′(u_N) = 0, h_N(u_N) = π²/(15N²), h_N(u) ≤ π²/(6N²) − u².

*Proof.* (a) Π_{l<N}(1 − zζ^l) = 1 − z^N. As in step (1) of Theorem 156 of v165, |(z; q)_N − (1 − z^N)| ≤ 2^{N−1}·Σ_{l<N}|z|(1 − e^{−lt}) ≤ K·t·|z| for |z| ≤ 1. For z in 𝓡 the points zq^{bN} = ze^{−bNt} are in 𝓡, so |1 − (zq^{bN})^N| ≤ 1 and |(z; q)_{bN}| ≤ Π_{b′<b}(1 + Kt·e^{−b′Nt}) ≤ exp(Kt/(1 − e^{−Nt})) ≤ e^{2K/N}. Fewer than N factors of modulus ≤ 2 remain. The formula G(z) = 1 + z·Σ_i (−q)^i(z; q)_i (Lemma P160 (a) of v166; its proof uses only |q| < 1) and |(−q)^i| = e^{−it} give the bound for G.

(b) For i ≡ M mod N, |1 + q^i| = 1 − e^{−it} ≤ Jt. And (−q)_j/(−q)_J = (−q^{J+1}; q)_{j−J} with −q^{J+1} in 𝓡.

(c) τ = τ^{(J)} satisfies τ(z) + (1 − z)τ(zq) = s(z), s(z) = 2(−q)_J z^{−J} (Lemma P159 (i)). Applied N times: τ(z) = Σ_{l<N} (−1)^l (z; q)_l·s(zq^l) + (z; q)_N·τ(zq^N), and zq^N = ze^{−Nt}. Let δ′ = δ/2 and t ≤ δ′^N/(2K). For w in 𝓡 with δ′ ≤ |w| ≤ 1: |(w; q)_N| ≤ 1 − |w|^N + Kt ≤ θ = 1 − δ′^N/2, and the sum over l is at most 2N·C₀e^{J}δ′^{−J}·|(−q)_J|. With P = ⌊log 2/(Nt)⌋ steps, |ze^{−pNt}| ≥ δ′ for p ≤ P, and

    |τ(z)| ≤ (4N·C₀e^{J}/δ′^{J+N})·|(−q)_J| + θ^P·((1 + 2C₀)/t + J·2^J δ′^{−J}),        θ^P ≤ e·exp(−δ′^N log 2/(2Nt)).

(d) Let F_c(s) = log|1 + ζ^c e^{−s}|, so log|(−q)_n| = Σ_c Σ_{j≤n, j≡c} F_c(jt). For c ≢ M, F_c is bounded on [0, ∞) and of bounded variation, |F_c′| ≤ e^{−s}/m with m = min over c ≢ M and 0 ≤ w ≤ 1 of |1 + ζ^c w| > 0. Comparing F_c(jt) with its mean over [jt, (j + N)t] gives |Σ_{j≡c, j≤n} F_c(jt) − (1/(Nt))∫₀^{nt} F_c| ≤ Var F_c + 2·sup|F_c|. For c = M, −F_M(s) = −log(1 − e^{−s}) is positive and decreasing, and as in Lemma P161 (b) the sum over j ≡ M differs from (1/(Nt))∫₀^{nt} by at most log(2/t) + 1. And Σ_c F_c(s) = log|Π_c (1 + ζ^c e^{−s})| = log(1 − e^{−Ns}). −(1/N)∫₀^u log(1 − e^{−Ns})ds = (π²/6 − Li₂(e^{−Nu}))/N². h_N′(u) = −2u − (1/N)log(1 − e^{−Nu}) vanishes where y = e^{−Nu} solves y² = 1 − y, and with Li₂(1/φ) = π²/10 − log²φ: h_N(u_N) = −log²φ/N² + (π²/15 + log²φ)/N². ∎

---

### [v168 §2] The expansion

**Theorem 160 (proved, given Lemma P162 and Theorem 157 of v166).** The statement of §0 item 2.

*Proof.* The proof of Theorem 158 of v166, with Lemma P162 in place of Lemma P160. Class B: the left side is |Σ_n T_n(e)·τ^{(J)}(q^{r+n})|, and q^{r+n} is in 𝓡. With A = J + 3 and δ = e^{−A}: the at most A/t terms with (r + n)t ≤ A are each at most (e^{C_N}/t)e^{π²/(15N²t)}·(C₁2^J J^{ν(J)}t^{ν(J)} + C₂t^{−1}e^{−c/t}); for the others, u = nt > J + 2, |τ^{(J)}| ≤ (1 + 2C₀)/t + J·2^J e^J e^{Ju} and |T_n| ≤ (e^{C_N}/t)e^{(π²/(6N²) − u²)/t}, which is summable as there. Class A: |ω(q^k)| ≤ 2·Σ_{j>J} |(−q)_{j−1}|e^{−jt} ≤ (4C₀/t)·|(−q)_J| by (b), and Σ_n |T_n(e)| ≤ (C/t²)·e^{π²/(15N²t)} by (d). ∎

---

### [v168 §3] The fifth-order family at ζ

**Theorem 161 (proved, given Lemma P162).** The statement of §0 item 3.

*Proof.* Let 0 < ε₀ < u_N/2. For b ≥ 0 put y = e^{−Nbt} = q^{Nb}.

*The ratios inside a block.* T_{Nb+c}(e)/T_{Nb}(0) = y^{2c+e/2}·q^{c²+ec/2}/Π_{j=1}^{c}(1 + yq^j) = A_{c,e}(y, t). For x_Ne^{−ε₀} ≤ y ≤ x_Ne^{ε₀} and 0 ≤ t ≤ t₁ the factors 1 + yζ^je^{−jt} are bounded away from 0 (for j ≡ M because y < 1), so A_{c,e} is continuous there, and Σ_{c<N} A_{c,e}(x_N, 0) = Λ_e(ζ).

*The ratio of blocks.* T_{N(b+1)}(0)/T_{Nb}(0) = e^{−(2b+1)N²t}/D with D = Π_{j=1}^{N}(1 + yζ^je^{−jt}). At t = 0, D = 1 − y^N ≥ d = 1 − e^{Nε₀}/φ > 0, and |D − (1 − y^N)| ≤ Kt. So |arg(T_{N(b+1)}(0)/T_{Nb}(0))| ≤ 2Kt/d for small t.

*The window.* Let η > 0. Choose ε ≤ ε₀ with |Σ_c A_{c,e}(y, t) − Λ_e| ≤ η for |log(y/x_N)| ≤ ε, t ≤ ε, and with κ = 5Kε/(Nd) ≤ 1. Let t ≤ ε/(4N) and 𝒫 = {b : |Nbt − u_N| ≤ ε − Nt}. The set 𝒫 has at most 2ε/(Nt) + 1 elements, so the arguments of the numbers T_{Nb}(0), b in 𝒫, lie in an arc of length κ, and E_w = Σ_{b∈𝒫} T_{Nb}(0) satisfies |E_w| ≥ cos κ·Σ_{b∈𝒫}|T_{Nb}(0)|. Hence

    |Σ_{b∈𝒫} Σ_{c<N} T_{Nb+c}(e) − Λ_e·E_w| ≤ η·Σ_{b∈𝒫}|T_{Nb}(0)| ≤ (η/cos κ)·|E_w|.

*Outside.* Every n = Nb + c with b outside 𝒫 has |nt − u_N| > ε/2. By Lemma P162 (d), as in Lemma P161 (e), these terms add up to at most S = (4e^{C_N}/(εt))·e^{(π²/(15N²) − ε²/4)/t} in absolute value, for every e ≥ 0. There is b* in 𝒫 with |Nb*t − u_N| ≤ Nt, so |E_w| ≥ cos κ·|T_{Nb*}(0)| ≥ c′·t·e^{π²/(15N²t)}, and S/|E_w| → 0.

So E/E_w → 1, which is (i) together with Σ_n |T_n(e)| ≤ (C/t²)e^{π²/(15N²t)}; and limsup |Φ(e)/E − Λ_e| ≤ η/cos κ for every η, which is (ii). (iii) follows from Φ(e) = 2 + q^{1+e/2}Φ(e + 4) − Φ(e + 2) (Lemma P156) and 1/E → 0. ∎

*Remarks.* 1. At a fixed residue of n mod N the terms of f₀ have a slowly turning phase, and the N residues contribute in the fixed proportions A_{c,0}(x_N, 0). There is no cancellation inside a residue class; between the classes there is, and Λ_e(ζ) measures what is left.

2. For 5 | N one of Λ₀, Λ₂ is 0 (Observation M45), and that function is exponentially smaller than E: at ζ = e(1/10), |f₁/E| = 1.3·10⁻², 3·10⁻⁴ and below 5·10⁻⁵ at t = 0.002, 0.001, 0.0005. The theorem does not give its size then.

3. The values Λ₂/Λ₀ are, up to roots of unity, φ or 1/φ. This is the behaviour of the Rogers–Ramanujan continued fraction at roots of unity (**classical**, from memory), as one expects from the mock theta conjectures. Here it comes out of the series alone.

---

### [v168 §4] The two classes at ζ

**Corollary 35 (proved, given Theorems 160, 161).** The statement of §0 item 4.

*Proof.* Take J = 5N, so ν(J) = 5. By Theorem 160 and Theorem 161 (i) the errors are O(t)·|E|. A term with M < j ≤ J has (−q)_{j−1} = O(t) by Lemma P162 (b), and Φ(e ∓ 2j)/E is bounded by Theorem 161 (iii). For j ≤ M: (−q)_{j−1} → (−ζ; ζ)_{j−1}, q^{j(1−r)} → ζ^{j(1−r)}, Φ(e ∓ 2j)/E → λ_{e∓2j}. In class A the sum of Theorem 157 has Φ^{≥k₀} in place of Φ, which differs by k₀ terms T_n with |T_n| ≤ 1/|(−q)_n| ≤ (C/t)^n, and there are k₀ more terms T_n(e)π_{k₀−n} with |π_k| ≤ (1 + 2C₀)/t (Lemma P162 (a); −q^k is in 𝓡); divided by E these tend to 0. The statement on t·log|𝔉| follows from Theorem 161 (i) and |𝔉| ≤ C|E| + (error). The identity of the Λ_e is Theorem 161 (ii) in Lemma P156. ∎

At ζ = −1 the limits are those of Corollary 34 of v167 times Λ₀ = 1 − R* (checked).

Numerics at ζ = i (`evenroots.py`, part 4; 𝔉/E):

| function | t = 0.002 | 0.001 | 0.0005 | extrapolated | constant |
| --- | --- | --- | --- | --- | --- |
| d259 | −14.856 − 0.451i | −14.607 − 0.441i | −14.490 − 0.436i | −14.3783 − 0.4315i | −14.3776 − 0.4315i |
| d287 | 5.428 + 3.581i | 5.409 + 3.570i | 5.399 + 3.564i | 5.3899 + 3.5589i | 5.3899 + 3.5589i |
| d346 | 18.708 − 14.272i | 18.446 − 14.049i | 18.322 − 13.944i | 18.2039 − 13.8449i | 18.2032 − 13.8442i |
| d61 | −14.890 + 8.541i | −14.766 + 8.497i | −14.704 + 8.476i | −14.6443 + 8.4543i | −14.6443 + 8.4543i |
| d147 | −17.871 − 8.250i | −17.705 − 8.185i | −17.624 − 8.154i | −17.5439 − 8.1228i | −17.5439 − 8.1228i |

All twelve are in `run_log.txt`; the largest relative difference after extrapolation is 7·10⁻⁵ at ζ = i, 1·10⁻⁴ at e(1/6) and 6·10⁻⁴ at e(3/8) (t = 0.001, 0.0005, 0.00025 for the last two).

---

### [v168 §5] The finite sums

**Observation M45 (verified here; proved in part: (a) by Theorem 162 of v169 and Theorem 164 of v170, see §0).** The statement of §0 item 5.

| ζ | Λ₀ | Λ₂ | Λ₂/Λ₀ |
| --- | --- | --- | --- |
| −1 | −1.8901 | 3.0582 | −φ |
| i | 4.4429 + 0.1333i | −0.0824 + 2.7459i | i/φ |
| e(1/6) | −2.0773 + 5.0883i | 3.3653 − 0.4605i | −0.30902 − 0.53523i = e(−1/3)/φ |
| e(1/8) | 1.6615 − 3.5738i | 2.1879 + 5.9899i | −1.14412 + 1.14412i = e(3/8)·φ |
| e(1/10) | 3.7160 + 7.5401i | 0 | 0 |
| e(3/10) | 0 | 6.3822 − 5.4707i | |
| e(1/12) | −4.7329 − 1.0622i | 5.7727 + 5.3173i | −1.40126 − 0.80902i = e(−5/12)·φ |

Theorem 161 numerically, Φ(e)/E at t = 0.0005 against Λ_e for e = 0, 2, 4: at ζ = i, 4.4428 + 0.1337i, −0.0827 + 2.7461i, 2.8812 − 4.3623i against 4.4429 + 0.1333i, −0.0824 + 2.7459i, 2.8792 − 4.3605i; the differences fall linearly in t. At the five roots tested the smaller of the two differences to Λ_e (the value at t = 0.0005, and the value after one extrapolation step) is between 3·10⁻⁷ and 4·10⁻⁴ of the largest Λ_e; at t = 0.0005 without extrapolation it is up to 5·10⁻⁴ at ζ = i (e = 4). Lemma P162 (d): log|T_n(0)| − h_N(nt)/t lies between −0.40·log(1/t) and 0.44·log(1/t) for all n at these roots (t = 0.002, 0.001, 0.0005).

The smallest modulus among the twelve constants of Corollary 35, over the primitive roots of order N: 2.34, 6.46, 13.2, 20.8, 13.8, 17.6, 20.1, 7.55, 20.9, 8.90 for N = 2, 4, …, 20.

*From `docs/addendum-v169.md`, notation; text unchanged.*

Notation of v166 to v168: Φ(e) = Σ_n T_n(e), T_n(e) = q^{n²+en/2}/(−q)_n, f₀ = Φ(0), f₁ = Φ(2); ζ a primitive root of unity of even order N = 2M, written ζ = e(h/N); Λ_e(ζ) = Σ_{c<N} ζ^{c²+ec/2}x^{2c+e/2}/(−ζx; ζ)_c with x = φ^{−1/N}; E = Σ_b T_{Nb}(0); ν(J); φ = (1 + √5)/2. Here also

- λ_k = Λ_{2k}(ζ) for k ≥ 0; the step matrices S_k = [[0, 1], [ζ^{−(k+1)}, ζ^{−(k+1)}]] and the monodromy 𝑴(ζ) = S_{N−1}⋯S₁S₀, a matrix over ℤ[ζ];
- the fourth class 𝔉_C(d, e) = Σ_{m,n≥0} q^{(m²+2mn+2n²+dm+en)/2}·(−q)_m/(−q)_n, d odd, e even; in the census d262, d290, d319 = 𝔉_C(1, e) and d349, d379, d407 = 𝔉_C(3, e) for e = 0, 2, 4;
- ψ_d = Σ_{m≥0} q^{m(m+d)/2}(−q)_m; ψ₁ is the fifth-order mock theta function ψ₁(q), and ψ₃ = ψ₀(q)/q.

*From `docs/addendum-v169.md`, §1–§2; text unchanged.*

### [v169 §1] The monodromy

**Lemma P163 (proved, given Corollary 35 of v168).** The statements of §0 item 1.

*Proof.* (a) In the sum for Λ_{e+2N} the exponent of ζ grows by Nc and that of x by N, and x^N = 1/φ.

(b) By Corollary 35, λ_k + λ_{k+1} = ζ^{1+k}λ_{k+2} for k ≥ 0, that is (λ_{k+1}, λ_{k+2})ᵀ = S_k(λ_k, λ_{k+1})ᵀ. So (λ_N, λ_{N+1})ᵀ = 𝑴·(λ₀, λ₁)ᵀ, and by (a) this is v/φ. If v = 0 then λ_k = 0 for all k ≥ 0. But λ_k = x^k·Σ_{c<N} ζ^{kc}·w_c with w_c = ζ^{c²}x^{2c}/(−ζx; ζ)_c, and the vanishing of these sums for k = 0, …, N − 1 forces w_c = 0 for all c, while w₀ = 1.

(c) det S_k = −ζ^{−(k+1)}, so det 𝑴 = (−1)^N ζ^{−N(N+1)/2} = (ζ^M)^{−(N+1)} = −1. ∎

**Theorem 162 (proved, given Lemma P163 and Theorem 161 of v168).** The statement of §0 item 2.

*Proof.* (i) √5 is not in ℚ(ζ) when 5 ∤ N (**classical**: 5 is unramified in ℚ(ζ_N) and ramified in ℚ(√5)). If Λ₂ = 0, then Λ₀ ≠ 0 and the first row of 𝑴v = v/φ gives 𝑴₁₁ = 1/φ, a number of ℚ(ζ). If Λ₀ = 0, the second row gives 𝑴₂₂ = 1/φ. The rest is Theorem 161: f₀/E → Λ₀ and f₁/E → Λ₂ with |E| ≥ c·t·e^{π²/(15N²t)}.

(ii) The first row of 𝑴v = v/φ; 𝑴₁₂ ≠ 0 since otherwise 𝑴₁₁ = 1/φ.

(iii) Extend λ_k to all integers by the recurrence. Then λ_{k+N} = λ_k/φ for all k, since both sides solve the recurrence, whose coefficients have period N, and agree at k = 0, 1. Put c_j = (−1)^{j−1}ζ^{j(j−1)/2}·λ_{1−j}. From λ_{−1−j} = ζ^{−j}λ_{1−j} − λ_{−j}:

    c_{j+2} = (−1)^{j+1}ζ^{(j+1)(j+2)/2}·(ζ^{−j}λ_{1−j} − λ_{−j}) = ζ^{j+1}·(c_j + c_{j+1}),

which is the recurrence for the root ζ̄ = ζ^{−1}. And c_{j+N} = (−1)^N ζ^{jN+N(N−1)/2}·φ·c_j = −φ·c_j, since ζ^{N(N−1)/2} = (ζ^M)^{N−1} = −1. So (c₀, c₁) = (−Λ₂(ζ), Λ₀(ζ)) is an eigenvector of 𝑴(ζ̄) for the eigenvalue −φ. The eigenvector of 𝑴(ζ̄) for 1/φ is (Λ₀(ζ̄), Λ₂(ζ̄)), the complex conjugate of v, with the ratio ρ(ζ)‾ = (1/φ − 𝑴₁₁(ζ̄))/𝑴₁₂(ζ̄). Applying σ, which fixes the entries of 𝑴(ζ̄), gives the ratio of the eigenvector for −φ: σ(ρ(ζ)‾) = c₁/c₀ = −1/ρ(ζ). ∎

*Remark.* (iii) is consistent with ρ = φ^s·(root of unity) only for odd s. It does not give |ρ|; that is Observation M46.

---

### [v169 §2] The pattern

**Observation M46 (verified here by exact computation; proved, given Theorem 164 of v170, which is this statement).** The statement of §0 item 3.

`psi_star/v169/schur_c.py`, part 1, computes 𝑴(ζ) in ℚ(ζ_N) (polynomials modulo the cyclotomic polynomial, python-flint) for N = 2, 4, …, 40 and all h prime to N, 173 roots:

- det 𝑴 = −1 and trace 𝑴 = −1 (as proved);
- for 5 ∤ N (137 roots): 𝑴₁₂ ≠ 0, 𝑴₂₁ ≠ 0; (1/φ − 𝑴₁₁)·(1/φ − 𝑴₁₁)‾ = φ^{−2(N/5)}·𝑴₁₂·𝑴₁₂‾ exactly, which is |ρ| = φ^{−(N/5)}; the relation (iii) exactly; and in floats ρ·φ^{(N/5)} = e(a) with N·a an integer (to 4·10⁻¹⁵);
- for 5 | N (36 roots): 𝑴 has entries in ℚ(ζ), is triangular, and its diagonal entries are roots of X² + X − 1; the entry 1/φ stands in the first place and 𝑴₂₁ = 0 for h ≡ ±1 mod 5 (so Λ₂ = 0), in the second place with 𝑴₁₂ = 0 for h ≡ ±2 mod 5 (so Λ₀ = 0).

| ζ | (N/5) | ρ(ζ) = Λ₂/Λ₀ |
| --- | --- | --- |
| −1 | −1 | φ·e(1/2) = −φ |
| i | 1 | e(1/4)/φ |
| e(1/6) | 1 | e(−1/3)/φ |
| e(1/8), e(3/8) | −1 | φ·e(3/8), φ·e(1/8) |
| e(1/12), e(5/12) | −1 | φ·e(−5/12), φ·e(−1/12) |
| e(1/14), e(3/14), e(5/14) | 1 | e(2/7)/φ, e(−1/7)/φ, e(3/7)/φ |

*Remarks.* 1. The ratios r_k = λ_{k+1}/λ_k satisfy 1 + r_k = ζ^{1+k}·r_k·r_{k+1}, the recurrence of the tails of the Rogers–Ramanujan continued fraction at q = ζ. Schur (1917) evaluated that continued fraction at roots of unity: it converges exactly for 5 ∤ N, to a root of unity times φ^{±1} with the sign given by (N/5) (**classical**, from memory; not looked up, and the exact form of his statement was not compared). (a) and (b) are what one expects from it. A proof from the series is in v170: Schur's polynomial identities (Lemma P88 of v107) give the matrix of the continued fraction at ζ, and Theorem 164 there has ρ(ζ) in closed form; Schur's theorem at the roots of even order follows (Corollary 37 of v170).

2. With Theorem 161 of v168, (b) says: at a root of order divisible by 5, f₁ drops to a lower order for h ≡ ±1 mod 5, and f₀ for h ≡ ±2 mod 5 (exact for N ≤ 40).

*From `docs/addendum-v170.md`, notation; text unchanged.*

Notation of v168, v169: ζ = e(h/N) a primitive root of unity of even order N; Λ_e(ζ); λ_k = Λ_{2k}(ζ), which satisfy λ_k + λ_{k+1} = ζ^{1+k}λ_{k+2} and λ_{k+N} = λ_k/φ; ρ(ζ) = Λ₂/Λ₀, the limit of f₁/f₀ at q = ζe^{−t} when Λ₀ ≠ 0; φ = (1 + √5)/2; (N/5) the Legendre symbol. Of v107 (Lemma P88, with Q = ζ): D_κ and e_κ are the solutions of y_{κ+2} = y_{κ+1} + ζ^κ y_κ with D₀ = 0, D₁ = 1, e₀ = 1, e₁ = 0. Here also

- A_k = [[1, ζ^{k+1}], [1, 0]], S_n = A₀A₁⋯A_{n−1}, T(ζ) = S_N; a matrix acts on a number w by w ↦ (aw + b)/(cw + d);
- K(ζ) = 1 + ζ/(1 + ζ²/(1 + ζ³/(1 + ⋯))), with the approximants f_n = 1 + ζ/(1 + ⋯ + ζ^n/1) = S_n(1).

*From `docs/addendum-v170.md`, §1–§3; text unchanged.*

### [v170 §1] The matrix of the continued fraction

**Lemma P164 (proved, given Corollary 35 of v168, Lemma P163 and the proof of Theorem 162 (iii) of v169, and Lemma P88 of v107).** The statements of §0 item 1.

*Proof.* (a) S₀ is the unit matrix, which is the formula for n = 0. S_{n+1} = S_n·A_n has the first column (D_{n+1} + ζ^n D_n, e_{n+1} + ζ^n e_n)ᵀ = (D_{n+2}, e_{n+2})ᵀ and the second column ζ^{n+1}(D_{n+1}, e_{n+1})ᵀ. det A_k = −ζ^{k+1}, so det T = (−1)^N ζ^{N(N+1)/2} = −1, as in Lemma P163 (c).

(b) For a solution (λ_k) of the recurrence put p_k = (−λ_k, λ_{k+1})ᵀ. Then A_k·p_{k+1} = (−λ_{k+1} + ζ^{k+1}λ_{k+2}, −λ_{k+1})ᵀ = (λ_k, −λ_{k+1})ᵀ = −p_k. So T·p_N = (−1)^N p₀ = p₀. For λ_k = Λ_{2k}(ζ), p_N = p₀/φ (Lemma P163 (a)), which gives T·p₀ = φ·p₀ with p₀ = (−Λ₀, Λ₂)ᵀ ≠ 0. In the proof of Theorem 162 (iii) the numbers c_j = (−1)^{j−1}ζ^{j(j−1)/2}λ_{1−j} solve the recurrence for ζ̄ with c_{j+N} = −φ·c_j, c₀ = −Λ₂(ζ), c₁ = Λ₀(ζ); that argument does not use 5 ∤ N. For them p₀ = (Λ₂(ζ), Λ₀(ζ))ᵀ and p_N = −φ·p₀, so T(ζ̄)·p₀ = −p₀/φ. The eigenvalues of T are φ and, by the determinant, −1/φ; the trace is φ − 1/φ = 1.

(c) (Q)_N = [N; c]·(Q)_c·(Q)_{N−c}, and at Q = ζ the left side is 0 while (ζ)_c(ζ)_{N−c} ≠ 0 for 0 < c < N. So [N; c] is 0 at ζ for 0 < c < N, and 1 for c = 0, N. By Lemma P88 with κ = N + 1,

    D_{N+1} = Σ_n (−1)^n ζ^{n(5n+1)/2}·[N; ⌊(N − 5n)/2⌋],        e_{N+1} = Σ_n (−1)^n ζ^{n(5n−3)/2}·[N; ⌊(N − 5n)/2⌋ + 1].

In D_{N+1} the lower index is 0 for 5n = N or N − 1, and N for 5n = −N or −N − 1. In e_{N+1} it is 0 for 5n = N + 1 or N + 2, and N for 5n = −(N − 1) or −(N − 2). Recall ζ^{N/2} = −1 and that N is even.

- N ≡ 2 mod 10: no term in D_{N+1}. In e_{N+1}, n = −(N − 2)/5 is even and n(5n − 3)/2 = (−n/2)(N + 1) ≡ −n/2 mod N: e_{N+1} = ζ^{(N−2)/10}.
- N ≡ 8 mod 10: no term in D_{N+1}. In e_{N+1}, n = (N + 2)/5 is even and n(5n − 3)/2 = (n/2)(N − 1) ≡ −n/2: e_{N+1} = ζ^{−(N+2)/10}.
- N ≡ 6 mod 10: in D_{N+1}, n = (N − 1)/5 is odd and n(5n + 1)/2 = nN/2: D_{N+1} = −(−1)^n = 1. In e_{N+1}, the index is −n with this n, and (−n)(−5n − 3)/2 = n(N + 2)/2: e_{N+1} = −ζ^{nN/2}ζ^n = ζ^{(N−1)/5}.
- N ≡ 4 mod 10: in D_{N+1}, the index is −n with n = (N + 1)/5 odd, and (−n)(−5n + 1)/2 = nN/2: D_{N+1} = 1. In e_{N+1}, n(5n − 3)/2 = n(N − 2)/2: e_{N+1} = −ζ^{nN/2}ζ^{−n} = ζ^{−(N+1)/5}.
- N ≡ 0 mod 10: no term in e_{N+1}. In D_{N+1}, n = ±N/5 is even, and n(5n + 1)/2 = (N/10)(N + 1) and (N/10)(N − 1): D_{N+1} = ζ^{N/10} + ζ^{−N/10}. ∎

---

### [v170 §2] The limits

**Theorem 164 (proved, given Lemma P164).** The statement of §0 item 2.

*Proof.* (i) The second row of T·p₀ = φ·p₀ is −e_{N+1}Λ₀ + e_NΛ₂ = φΛ₂, that is e_{N+1}·Λ₀ = −(φ − e_N)Λ₂ = −(D_{N+1} + 1/φ)·Λ₂. For 5 ∤ N, e_{N+1} is a root of unity and D_{N+1} + 1/φ is 1/φ or 1 + 1/φ = φ. The four values follow, and −1 = ζ^{N/2}. (This proves Λ₀Λ₂ ≠ 0 for 5 ∤ N again, without the field argument of Theorem 162.)

(ii) Now e_{N+1} = 0 and δ = D_{N+1} = ζ^{N/10} + ζ^{−N/10} = 2cos(2πh/10). h is odd and prime to 5, so δ = 2cos(π/5) = φ for h ≡ ±1 mod 10 and δ = 2cos(3π/5) = −1/φ for h ≡ ±3 mod 10; for odd h these are h ≡ ±1 and h ≡ ±2 mod 5. T(ζ) = [[δ, D_N], [0, 1 − δ]], and ζ̄ belongs to the same case as ζ.

*δ = φ.* The second row of T(ζ)p₀ = φp₀ is (1 − φ)Λ₂ = φΛ₂, so Λ₂(ζ) = 0 and Λ₀(ζ) ≠ 0. The first row of T(ζ̄)·(Λ₂(ζ), Λ₀(ζ))ᵀ = −(1/φ)(Λ₂(ζ), Λ₀(ζ))ᵀ is then D_N(ζ̄)·Λ₀(ζ) = 0. So D_N(ζ̄) = 0, for every ζ of this case, hence D_N(ζ) = 0.

*δ = −1/φ.* The second row of T(ζ̄)·(Λ₂(ζ), Λ₀(ζ))ᵀ = −(1/φ)(…) is φ·Λ₀(ζ) = −Λ₀(ζ)/φ, so Λ₀(ζ) = 0 and Λ₂(ζ) ≠ 0. The first row of T(ζ)p₀ = φp₀ is then D_N(ζ)·Λ₂(ζ) = 0, so D_N(ζ) = 0. ∎

*Remarks.* 1. Examples: ρ(−1) = −φ; ρ(i) = −i^{−1}/φ = i/φ; ρ(e(1/6)) = −e(1/6)/φ = e(−1/3)/φ; ρ(e(1/8)) = −φ·e(−1/8) = φ·e(3/8); ρ(e(1/12)) = −φ·e(1/12) = φ·e(−5/12). These are the values of the table of v169 §2.

2. The matrices of v169 and of this addendum are related by T = J·𝑴^{−1}·J with J = diag(−1, 1). So 𝑴(ζ) is diagonal too for 5 | N; v169 had found it triangular by exact computation.

3. What enters: Schur's polynomial identities (Lemma P88 of v107, proved there by Pascal's rule), the fact that a q-binomial with upper index N vanishes at a primitive N-th root of unity, and the reversal of the recurrence (v169). No Gauss sum is needed, because the trace and the determinant of T are known from the eigenvector (Λ₀, Λ₂); D_N, which is a sum of about 2N/5 terms, is never computed.

---

### [v170 §3] The continued fraction

**Corollary 37 (proved, given Theorem 164).** The statement of §0 item 3.

*Proof.* f_n = S_n(1) = (D_{n+1} + ζ^n D_n)/(e_{n+1} + ζ^n e_n) = D_{n+2}/e_{n+2}, a point of ℚ(ζ) ∪ {∞}. A_{k+N} = A_k, so S_{nN+j} = T^n·S_j and f_{nN+j} = T^n(f_j).

(i) T has the fixed points u⁺ = (D_{N+1} + 1/φ)/e_{N+1} (eigenvalue φ; it is −Λ₀/Λ₂ = −1/ρ by Lemma P164 (b)) and u⁻ = (D_{N+1} − φ)/e_{N+1} (eigenvalue −1/φ). For every w ≠ u⁻, T^n(w) → u⁺. For 5 ∤ N, √5 is not in ℚ(ζ) (v169), and D_{N+1} is 0 or 1 and e_{N+1} a root of unity, so u⁻ is not in ℚ(ζ) ∪ {∞}. Hence f_j ≠ u⁻ for all j, and f_{nN+j} → u⁺ for every j.

(ii) T(w) = (δ/(1 − δ))·w, and δ/(1 − δ) is −φ² or −φ^{−2}. For δ = φ: f₀ = 1, so f_{nN} = (−φ²)^n → ∞, while f_{N−2} = D_N/e_N = 0 (e_N = 1 − φ ≠ 0), so f_{nN+N−2} = 0 for all n. For δ = −1/φ: f_{nN} → 0, while f_{N−1} = D_{N+1}/e_{N+1} = ∞, so f_{nN+N−1} = ∞ for all n.

The comparison with Schur's formula: for N ≡ 6 mod 10, λ = 1, σ = 1 and the formula gives φ·ζ^{(1−N)/5}, which is the value above; for N ≡ 4, λ = 1, σ = 4, and (1 − 4N)/5 = (N + 1)/5 − N; for N ≡ 2, λ = −1, σ = 2, and −ζ^{(1+2N)/5} = ζ^{N/2+(1+2N)/5} = ζ^{−(N−2)/10}·ζ^N; for N ≡ 8, λ = −1, σ = 3, and −ζ^{(1+3N)/5} = ζ^{(N+2)/10}·ζ^N. ∎

*Remarks.* 1. The second instance found the link ρ(ζ) = −1/K(ζ) and Schur's formula (check note of v169). Given Schur's theorem, that link proves Observation M46 (a). Here the direction is the other one: Theorem 164 is proved from the identities of v107, and Schur's theorem at the roots of even order follows, including the divergence for 5 | N and the part (b) of the observation, which Schur's theorem does not give.

2. The roots of odd order are not covered: the vector (Λ₀, Λ₂), which fixes the trace of T here, comes from the mock theta functions at roots of even order.

3. For 5 | N the approximants do not converge, but all of them except one in each period tend to the attracting fixed point, ∞ or 0. This fits the convergence "in the general sense" that Bowman and Mc Laughlin prove there (**literature (excerpt)**, read by the second instance; not compared in detail).

4. **What did not work:** a display of the divergence in floats. After 40 periods the approximant that sits exactly on the repelling fixed point has drifted away by rounding (the errors grow by φ² per period), so the script showed N − 1 approximants at the attracting point and one in between. The divergence is tested exactly instead (f_{N−2} = 0 or f_{N−1} = ∞ in ℚ(ζ_N)).

---

## Part 7. The class with (−q)_m: roots of even order, q = 1, and roots of odd order (Corollary 36, Theorems 163, 166)

For v169: notation of Part 6. v172 repeats the argument of Theorem 163 at every root of odd order.

*From `docs/addendum-v169.md`, §3–§4; text unchanged.*

### [v169 §3] The fourth class at roots of even order

**Corollary 36 (proved, given Lemma P162 and Theorem 161 of v168).** The statement of §0 item 4.

*Proof.* The double series converges absolutely, and the sum over n is Σ_n q^{n²+(e/2+m)n}/(−q)_n = Φ(e + 2m). At q = ζe^{−t}: |q^{m(m+d)/2}| = e^{−m(m+d)t/2}, whose sum over m is at most C·t^{−1/2}; |(−q)_m| ≤ C₀·|(−q)_J| ≤ C·t^{ν(J)} for m ≥ J (Lemma P162 (b)); and |Φ(e + 2m)| ≤ Σ_n |T_n(0)| ≤ (C/t²)·e^{π²/(15N²t)} (Lemma P162 (d)). This is the error bound. For the limit take J = 5N: the tail divided by E is O(t^{3/2}) by Theorem 161 (i); the terms with M ≤ m < J have (−q)_m = O(t) and Φ(e + 2m)/E bounded; for m < M, q^{m(m+d)/2}(−q)_m·Φ(e + 2m)/E → ζ^{m(m+d)/2}(−ζ; ζ)_m·Λ_{e+2m}. At ζ = −1 only m = 0 is left, and Λ_e/Λ₀ = λ(e) of Corollary 34 of v167. ∎

Numerics (`schur_c.py`, part 3; 𝔉_C/E, with Φ(e) from its recurrence downwards, checked against the series):

| function | ζ = −1: t = 0.004 | 0.002 | 0.001 | extrapolated | constant | divided by Λ₀ |
| --- | --- | --- | --- | --- | --- | --- |
| d262 = 𝔉_C(1, 0) | −1.8926 | −1.8913 | −1.8907 | −1.8901 | −1.8901 | 1 |
| d290 = 𝔉_C(1, 2) | 3.0499 | 3.0540 | 3.0561 | 3.0582 | 3.0582 | −φ |
| d319 = 𝔉_C(1, 4) | −1.1768 | −1.1725 | −1.1703 | −1.1681 | −1.1681 | 1/φ |
| d349 = 𝔉_C(3, 0) | −1.8687 | −1.8792 | −1.8846 | −1.8901 | −1.8901 | 1 |
| d379 = 𝔉_C(3, 2) | 3.0409 | 3.0494 | 3.0537 | 3.0582 | 3.0582 | −φ |
| d407 = 𝔉_C(3, 4) | −1.1620 | −1.1650 | −1.1665 | −1.1681 | −1.1681 | 1/φ |

At ζ = i and ζ = e(1/6) (t down to 0.0005 and 0.00025) the six functions agree with their constants to 6·10⁻⁶ and 8·10⁻⁶ (relative, after two Richardson steps). The six constants are not 0 at any primitive root of even order N ≤ 20 (smallest modulus 1.17, at ζ = −1).

*Remark.* The census did not probe these six functions at q = −1. There they grow like e^{π²/(60t)}, as at q = 1 (§4); in the normalisation of the census this is the exponent 1/60 at q = −1 and 1/240 at q = 1. Theorem 171 of v174 is this corollary for every a, every b ≥ −1, every d and a sign on m; it covers the seven classes (a, b, 2; −, +; (−q), 1/(−q)) of the census (66 functions), with the same limits 1, −φ, 1/φ at q = −1.

---

### [v169 §4] The fourth class at q = 1

**Theorem 163 (proved).** The statement of §0 item 5.

*Proof.* Let q = e^{−t}; all terms are positive. Put b_m = q^{m(m+d)/2}(−q)_m, g(s) = log(1 + e^{−s}), k(u) = −u²/2 + ∫₀^u g, u₁ = log φ.

*The terms of ψ_d.* log(−q)_m = Σ_{j=1}^{m} g(jt) lies between (1/t)∫₀^{mt} g − log 2 and (1/t)∫₀^{mt} g, because g is decreasing and ∫₀^t g ≤ t·log 2. So ½·e^{k(mt)/t − dmt/2} ≤ b_m ≤ e^{k(mt)/t − dmt/2}. k′(u) = −u + log(1 + e^{−u}) vanishes where y = e^{−u} solves y² + y = 1, at u₁; k″ = −1 − e^{−u}/(1 + e^{−u}) ≤ −1; and ∫₀^u g = Li₂(−e^{−u}) + π²/12, so with Li₂(−1/φ) = −π²/15 + ½·log²φ (**classical**; checked numerically) k(u₁) = π²/60. Hence b_m ≤ e^{π²/(60t)}·e^{−(mt−u₁)²/(2t)}, the terms with |mt − u₁| > ε add up to at most (4/ε)·e^{(π²/60 − ε²/2)/t}, and a term with |mt − u₁| ≤ t is at least c·e^{π²/(60t)}. This gives the bounds for ψ_d.

*The inner sums.* Φ(e + 2m) = Σ_n c_n(t)·y^n with y = e^{−mt} and c_n(t) = q^{n²+en/2}/(−q)_n. Here 0 < c_n(t) ≤ 1, c_n(t) → 2^{−n} as t → 0, c_n(t) ≤ a^{−n} for n ≤ 1/t with a = 1 + 1/e, and c_n(t) ≤ e^{−n} for n > 1/t. So Φ(e + 2m) ≤ 5 for all m, and for y ≤ y₀ < 1 the sum tends to 1/(1 − y/2) uniformly in y (cut at n₀: the two tails are at most 2y₀^{n₀}/(1 − y₀), and the first n₀ terms converge).

*Together.* Let ε < u₁ and y₀ = e^ε/φ. For |mt − u₁| ≤ ε, Φ(e + 2m) is within η of 1/(1 − y/2) with |log(yφ)| ≤ ε; the other m contribute at most 5·(4/ε)·e^{(π²/60 − ε²/2)/t} to 𝔉_C = Σ_m b_m·Φ(e + 2m), which is exponentially smaller than ψ_d. So all limit points of 𝔉_C/ψ_d lie within η + O(ε) of 1/(1 − 1/(2φ)) = 2φ/(2φ − 1) = 2φ/√5. ∎

Numerics (`schur_c.py`, part 4):

| t | t·log ψ₁ | t·log ψ₃ | 𝔉_C(1, 0)/ψ₁ | 𝔉_C(1, 2)/ψ₁ | 𝔉_C(1, 4)/ψ₁ | 𝔉_C(3, 0)/ψ₃ | 𝔉_C(3, 2)/ψ₃ | 𝔉_C(3, 4)/ψ₃ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0.02 | 0.2119 | 0.2026 | 1.44659 | 1.43403 | 1.42192 | 1.45593 | 1.44303 | 1.43060 |
| 0.01 | 0.1916 | 0.1869 | 1.44691 | 1.44053 | 1.43428 | 1.45159 | 1.44513 | 1.43878 |
| 0.005 | 0.1798 | 0.1774 | 1.44706 | 1.44385 | 1.44067 | 1.44940 | 1.44617 | 1.44297 |
| 0.0025 | 0.1730 | 0.1718 | 1.44714 | 1.44553 | 1.44392 | 1.44831 | 1.44669 | 1.44508 |
| extrapolated | π²/60 = 0.1645 | | 1.44721 | 1.44720 | 1.44717 | 1.44721 | 1.44721 | 1.44720 |

log b_m − (k(mt)/t − dmt/2) lies in [−0.34, 0] for all m (the bound is [−log 2, 0]).

*Remarks.* 1. The corrections are linear in t (the table): this is the "inexact law" by which the census put the class under "R type" at q = 1.

2. At q = 1 the growth comes from the sum over m (the weights (−q)_m, largest where q^m = 1/φ), and the fifth-order sum over n is a bounded factor. At q = −1 it is the other way round: the weights (−q)_m are small and the sum over n is f₀ or f₁.

3. **What did not work:** nothing was tried that failed in the mathematics. In the script, the first version evaluated the exact matrices at the wrong embedding (ζ_N ↦ e(h/N) for elements that already contain ζ = ζ_N^h); the check of the eigenvector failed and showed it. The exact tests do not depend on the embedding. For 5 | N the first version tested 𝑴₁₁ = 1/φ in ℚ(ζ_N)[s]/(s² − 5), which is not a field there; it is now done in ℚ(ζ_N) with X² + X − 1 and a numerical choice of the root.

*From `docs/addendum-v172.md`, notation; text unchanged.*

Notation of v169: 𝔉_C(d, e) = Σ_{m,n≥0} q^{(m²+2mn+2n²+dm+en)/2}·(−q)_m/(−q)_n = Σ_m b_m·Φ(e + 2m) with b_m = q^{m(m+d)/2}(−q)_m, d ≥ 1 odd, e ≥ 0 even; Φ(e) = Σ_n T_n(e), T_n(e) = q^{n²+en/2}/(−q)_n; ψ_d = Σ_m b_m; φ = (1 + √5)/2. Here ζ = e(h/N) is a primitive root of unity of odd order N ≥ 1, q = ζe^{−t} with 0 < t ≤ 1/N, and

- k_N(u) = −u²/2 + (Li₂(−e^{−Nu}) + π²/12)/N², u₁ = (log φ)/N, x = e^{−u₁} = φ^{−1/N};
- E_C = Σ_{b≥0} b_{Nb}, the part of ψ_d with m ≡ 0 mod N;
- P_e(w) = Σ_{n≥0} ζ^{n²+en/2}w^n/(−ζ; ζ)_n for |w| < 2^{1/N};
- Ω_{d,e}(ζ) = Σ_{c=0}^{N−1} x^c·ζ^{c(c+d)/2}·(−ζx; ζ)_c·P_e(xζ^c).

*From `docs/addendum-v172.md`, §1–§3; text unchanged.*

### [v172 §1] Bounds at a root of odd order

**Lemma P166 (proved, given Lemma P155 (i) of v159).** The statements of §0 item 1.

*Proof.* (a) As in Lemma P162 (d) of v168, with F_c(s) = log|1 + ζ^c e^{−s}|. For odd N no ζ^c is −1, so every F_c is bounded and of bounded variation on [0, ∞), and the sum over j ≡ c differs from (1/(Nt))∫₀^{mt} F_c by at most Var F_c + 2·sup|F_c|. Σ_c F_c(s) = log|Π_c (1 + ζ^c e^{−s})| = log(1 + e^{−Ns}), since Π_{c<N}(1 + wζ^c) = 1 + w^N for odd N.

(b) |q^{m(m+d)/2}| = e^{−(mt)²/(2t) − dmt/2} and (1/N)∫₀^u log(1 + e^{−Ns})ds = (Li₂(−e^{−Nu}) + π²/12)/N². k_N′(u) = −u + (1/N)·log(1 + e^{−Nu}) vanishes where y = e^{−Nu} solves y² + y = 1; k_N″ = −1 − e^{−Nu}/(1 + e^{−Nu}); and with Li₂(−1/φ) = −π²/15 + ½·log²φ (**classical**; checked in v169): k_N(u₁) = −log²φ/(2N²) + (π²/12 − π²/15 + ½·log²φ)/N² = π²/(60N²).

(c) |T_n(e)| ≤ 1/|(−q)_n| ≤ e^{C_N}·exp(−(1/(Nt))∫₀^{nt} log(1 + e^{−Ns})ds) by (a). For nt ≤ 1/N the integrand is at least log(1 + 1/e), which gives e^{C_N}(1 + 1/e)^{−n/N}. For nt > 1/N, |T_n(e)| ≤ e^{C_N}·e^{−n²t} ≤ e^{C_N}·e^{−n/N}. The limit is termwise.

(d) (−ζ; ζ)_{Nk+r} = 2^k(−ζ; ζ)_r (Lemma P155 (i)), ζ^{(n+N)²+e(n+N)/2} = ζ^{n²+en/2} for even e, so the series is a geometric series in w^N/2 over the residues r. At w = xζ^c: w^N = x^N = 1/φ and 1/(1 − 1/(2φ)) = 2φ/√5. ∎

---

### [v172 §2] The limit

**Theorem 166 (proved, given Lemma P166).** The statement of §0 item 2.

*Proof.* The argument of Theorem 161 of v168 with the inner sums of Theorem 163 of v169. Let 0 < ε₀ < u₁/2, and for b ≥ 0 put y = e^{−Nbt} = q^{Nb}.

*The inner sums.* Φ(e + 2m) = Σ_n T_n(e)·(q^m)^n, and for m = Nb + c, q^m = y·q^c. By Lemma P166 (c) the series Σ_n T_n(e)w^n converges to P_e(w) uniformly for |w| ≤ 1 as t → 0, and is bounded by C/(1 − θ₀) there. So Φ(e + 2(Nb + c)) − P_e(yζ^c) → 0 uniformly in b, and |Φ(e + 2m)| ≤ C′ for all m.

*Inside a block.* b_{Nb+c}/b_{Nb} = y^c·q^{c(c+d)/2}·(−yq; q)_c, continuous in (y, t), with the value x^c ζ^{c(c+d)/2}(−ζx; ζ)_c at (x, 0).

*From block to block.* b_{N(b+1)}/b_{Nb} = q^{N(2Nb+N+d)/2}·Π_{j=1}^{N}(1 + yq^j) = e^{−N(2Nb+N+d)t/2}·(1 + y^N + O(t)); the exponent of q is N times an integer because N and d are odd. So the argument of this ratio is O(t).

*The window.* Let η > 0. Choose ε ≤ ε₀ such that for |log(y/x)| ≤ ε and t ≤ ε the sum Σ_{c<N} (b_{Nb+c}/b_{Nb})·Φ(e + 2(Nb + c)) is within η of Ω_{d,e}(ζ), and such that the arguments of the b_{Nb} with b in 𝒫 = {b : |Nbt − u₁| ≤ ε − Nt} lie in an arc of length κ ≤ 1. With E_w = Σ_{b∈𝒫} b_{Nb}: |E_w| ≥ cos κ·Σ_{b∈𝒫}|b_{Nb}|, and the part of 𝔉_C in these blocks differs from Ω_{d,e}·E_w by at most (η/cos κ)·|E_w|.

*Outside.* By Lemma P166 (b), |b_m| ≤ e^{C_N}·e^{π²/(60N²t)}·e^{−(mt−u₁)²/(2t)}, so the terms with |mt − u₁| > ε/2 add up to at most C′·e^{C_N}·(8/ε)·e^{(π²/(60N²) − ε²/8)/t}, and |E_w| ≥ cos κ·|b_{Nb*}| ≥ c·e^{π²/(60N²t)} for the b* with |Nb*t − u₁| ≤ Nt. Hence E_C/E_w → 1 and limsup |𝔉_C(d, e)/E_C − Ω_{d,e}| ≤ η/cos κ for every η. The upper bound for |𝔉_C| is C′·Σ_m |b_m|. ∎

*Remarks.* 1. Unlike at the roots of even order, the bounds have no factor t^{±1}: for odd N no factor of (−q)_m is small.

2. For a function with the factor (−q)_m and s₁ = +1, Lemma P155 of v159 gives the regularised value with the factor 1/(1 − 2) at a root of odd order, and v160 had noted that such a function is unbounded on the radius there. Theorem 166 gives the growth.

3. At q = 1 the sum over n is a bounded factor 2φ/√5. At a root of odd order it is P_e(xζ^c), which depends on the residue c of m, and Ω_{d,e} mixes the residues of m and of n.

---

### [v172 §3] Numerics

**Observation M48 (verified).** The statement of §0 item 3.

`psi_star/v172/classc_odd.py`, part 2, at ζ = e(1/3) (𝔉_C/E_C):

| function | t = 0.002 | 0.001 | 0.0005 | extrapolated | Ω_{d,e} |
| --- | --- | --- | --- | --- | --- |
| d262 = 𝔉_C(1, 0) | 1.51706 + 0.86290i | 1.51686 + 0.86238i | 1.51676 + 0.86212i | 1.51665 + 0.86187i | 1.51666 + 0.86186i |
| d290 = 𝔉_C(1, 2) | 1.22281 + 2.93438i | 1.23260 + 2.95727i | 1.23758 + 2.96891i | 1.24261 + 2.98069i | 1.24262 + 2.98071i |
| d319 = 𝔉_C(1, 4) | 0.90401 − 3.31156i | 0.90729 − 3.33941i | 0.90897 − 3.35358i | 0.91066 − 3.36791i | 0.91067 − 3.36792i |
| d349 = 𝔉_C(3, 0) | 0.34418 + 0.82173i | 0.34427 + 0.82390i | 0.34433 + 0.82498i | 0.34438 + 0.82607i | 0.34438 + 0.82607i |
| d379 = 𝔉_C(3, 2) | 0.86664 − 3.19400i | 0.86579 − 3.19639i | 0.86536 − 3.19758i | 0.86492 − 3.19875i | 0.86493 − 3.19877i |
| d407 = 𝔉_C(3, 4) | 3.02524 − 3.16746i | 3.04098 − 3.19033i | 3.04900 − 3.20197i | 3.05712 − 3.21375i | 3.05713 − 3.21376i |

Largest relative difference after two Richardson steps: 8·10⁻⁷ at ζ = 1 (t = 0.01, 0.005, 0.0025), 5·10⁻⁶ at e(1/3), 6·10⁻⁷ at e(2/5) (t = 0.0005, 0.00025, 0.000125), 9·10⁻⁷ at e(1/7) (t = 0.00025, 0.000125, 0.0000625). Lemma P166 (b): log|b_m| − (k_N(mt)/t − dmt/2) lies in [−0.28, 0], [−0.52, 0], [−0.64, 0.07], [−1.21, 0.61] at these four roots.

The smallest modulus of Ω_{d,e}(ζ) over the primitive roots of order N (part 1):

| N | d262 | d290 | d319 | d349 | d379 | d407 |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 1.447 | 1.447 | 1.447 | 1.447 | 1.447 | 1.447 |
| 3 | 1.744 | 3.229 | 3.489 | 0.895 | 3.314 | 4.436 |
| 5 | 2.100 | 5.497 | 7.881 | 3.740 | 3.740 | 5.773 |
| 7 | 1.270 | 8.158 | 13.07 | 4.462 | 2.201 | 7.505 |
| 9 to 21 | 0.903 to 6.73 | 11.6 to 38.8 | 19.2 to 75.7 | 2.09 to 10.5 | 3.48 to 10.1 | 12.4 to 41.6 |

*Remarks.* 1. **What did not work:** nothing in the mathematics. A first run at ζ = e(2/5) and e(1/7) with t ≥ 0.0005 and 0.00025 left differences of 1.6·10⁻³ and 1.3·10⁻³ after extrapolation (E_C is only of size e^{16} there); with t four times smaller they are below 10⁻⁶. The sums cost O(1/t) operations, because Φ(e) comes from its recurrence.

2. The four classes at all roots of unity:

   | class | even order N | odd order N |
   | --- | --- | --- |
   | (1, 1, 2) and (1, −1, 2), two factors 1/(−q) | e^{π²/(15N²t)}, κ = 1/60 (v166 to v168, v170) | bounded (Theorem 156 of v165) |
   | (1, 1, 2) with (−q)_m | e^{π²/(15N²t)}, κ = 1/60 (Corollary 36 of v169) | e^{π²/(60N²t)}, κ = 1/240 (Theorem 166) |
   | class of d1151 | e^{π²/(6N²t)}, κ = 1/24 (Theorem 165 of v171) | bounded (Theorem 156 of v165) |

   Each entry with growth holds where an explicit constant is not 0; the constants are not 0 for N ≤ 20 or 21 with the one exception d1243 at q = −1, where the next term is proved (Theorem 174 of v175) (Observations M45, M47, M48; proved for the classes (1, 1, 2), (1, −1, 2) at q = −1 and for the class with (−q)_m at q = ±1).

---

## Part 8. The class of d1151 at the roots of even order (Lemma P165, Theorem 165, Corollary 38, Observation M47)

The window argument of Parts 5 and 6 in two variables.

*From `docs/addendum-v171.md`, notation; text unchanged.*

Notation. 𝔉(d, e) = Σ_{m,n≥0} q^{m²−mn+n²+(dm+en)/2}/((−q)_m(−q)_n) for even d, e (the class (2, −1, 2) of v161). In the census: d1151 = 𝔉(0, 0), d1176 = 𝔉(0, 2), d1201 = 𝔉(0, 4), d1243 = 𝔉(2, 2), d1268 = 𝔉(2, 4), d1328 = 𝔉(4, 4). ζ = e(h/N) is a primitive root of unity of even order N = 2M and q = ζe^{−t}, 0 < t ≤ t₀. Further

- τ_{m,n} = q^{m²−mn+n²}/((−q)_m(−q)_n), the terms of d1151; E₂ = Σ_{b₁,b₂≥0} τ_{Nb₁,Nb₂}, the part of d1151 with m ≡ n ≡ 0 mod N;
- g_N(u) = (π²/6 − Li₂(e^{−Nu}))/N², H_N(u, v) = −(u² − uv + v²) + g_N(u) + g_N(v), u° = (log 2)/N, x° = e^{−u°} = 2^{−1/N};
- Ξ_{d,e}(ζ) = Σ_{c₁,c₂=0}^{N−1} ζ^{c₁²−c₁c₂+c₂²+(dc₁+ec₂)/2}·x°^{c₁+c₂}/((−ζx°; ζ)_{c₁}(−ζx°; ζ)_{c₂}).

*From `docs/addendum-v171.md`, §1–§4; text unchanged.*

### [v171 §1] The terms

**Lemma P165 (proved, given Lemma P162 (d) of v168).** The statements of §0 item 1; in (c), 0 < ε ≤ 1.

*Proof.* (a) |q^{m²−mn+n²}| = e^{−(m²−mn+n²)t}, and by Lemma P162 (d), log(1/|(−q)_n|) = g_N(nt)/t up to an error of at most C_N + log(1/t).

(b) g_N′(u) = −(1/N)·log(1 − e^{−Nu}) and g_N″ ≤ 0. The quadratic part has the Hessian [[−2, 1], [1, −2]] with eigenvalues −1 and −3, so the Hessian of H_N is at most −1 everywhere. ∂H_N/∂u = −2u + v + g_N′(u) vanishes at u = v = u°, where e^{−Nu} = ½: −u° + (log 2)/N = 0. The value is −u°² + 2g_N(u°) = −log²2/N² + 2(π²/6 − Li₂(½))/N² = π²/(6N²), with Li₂(½) = π²/12 − ½·log²2 (**classical**; checked numerically).

(c) By (a) and (b) the terms are at most (e^{2C_N}/t²)·e^{π²/(6N²t)}·e^{−(mt−u°)²/(2t)}·e^{−(nt−u°)²/(2t)}. Σ_{|mt−u°|>ε} e^{−(mt−u°)²/(2t)} ≤ (4/ε)·e^{−ε²/(2t)} and Σ_n e^{−(nt−u°)²/(2t)} ≤ C/t. ∎

---

### [v171 §2] The limits

**Theorem 165 (proved, given Lemma P165).** The statement of §0 item 2.

*Proof.* The argument of Theorem 161 of v168 in two variables. Let 0 < ε₀ < u°/2. For b₁, b₂ ≥ 0 put y_i = e^{−Nb_it} = q^{Nb_i}.

*Inside a block.* For 0 ≤ c₁, c₂ < N the term of 𝔉(d, e) at (Nb₁ + c₁, Nb₂ + c₂), divided by τ_{Nb₁,Nb₂}, is

    B_c(y₁, y₂, t) = y₁^{2c₁−c₂+d/2}·y₂^{2c₂−c₁+e/2}·q^{c₁²−c₁c₂+c₂²+(dc₁+ec₂)/2}/((−y₁q; q)_{c₁}(−y₂q; q)_{c₂}),

continuous for |log(y_i/x°)| ≤ ε₀ and 0 ≤ t ≤ t₁ (the factors 1 + y_iζ^je^{−jt} are bounded away from 0, for j ≡ M because y_i < 1). Σ_c B_c(x°, x°, 0) = x°^{(d+e)/2}·Ξ_{d,e}(ζ).

*From block to block.* τ_{N(b₁+1),Nb₂}/τ_{Nb₁,Nb₂} = e^{−N²(2b₁+1−b₂)t}/Π_{j=1}^{N}(1 + y₁ζ^je^{−jt}), and the product is 1 − y₁^N + O(t) with 1 − y₁^N ≥ 1 − e^{Nε₀}/2 > 0. So the argument of this ratio is O(t), uniformly; the same holds in the second index.

*The window.* Let η > 0. Choose ε ≤ ε₀ such that |Σ_c B_c(y₁, y₂, t) − x°^{(d+e)/2}Ξ_{d,e}| ≤ η for |log(y_i/x°)| ≤ ε, t ≤ ε, and such that the arguments of the τ_{Nb₁,Nb₂} with b₁, b₂ in 𝒫 = {b : |Nbt − u°| ≤ ε − Nt} lie in an arc of length κ ≤ 1 (possible: any two such blocks are joined by at most 4ε/(Nt) steps). With E_w = Σ_{b₁,b₂∈𝒫} τ_{Nb₁,Nb₂}: |E_w| ≥ cos κ·Σ|τ_{Nb₁,Nb₂}|, and the part of 𝔉(d, e) in these blocks differs from x°^{(d+e)/2}Ξ_{d,e}·E_w by at most (η/cos κ)·|E_w|.

*Outside.* The other terms have |mt − u°| > ε/2 or |nt − u°| > ε/2 (for t ≤ ε/(4N)), and |q^{(dm+en)/2}| ≤ 1; by Lemma P165 (c) they add up to at most (C/(εt³))·e^{(π²/(6N²) − ε²/8)/t}. One block of 𝒫² has |Nb_it − u°| ≤ Nt, so |E_w| ≥ c·t²·e^{π²/(6N²t)} by Lemma P165 (a), (b). Hence E₂/E_w → 1 and limsup |𝔉(d, e)/E₂ − x°^{(d+e)/2}Ξ_{d,e}| ≤ η/cos κ for every η. The upper bound for |𝔉(d, e)| is the sum of the bounds of Lemma P165. ∎

---

### [v171 §3] Consequences

**Corollary 38 (proved, given Theorem 165).** The statement of §0 item 3.

*Proof.* (i) From the two bounds of Theorem 165 and the non-zero limit. (ii) For N = 2: x° = 2^{−1/2}, (−ζx°; ζ)₁ = 1 − x°, and x°/(1 − x°) = 1 + √2 = r. The four terms (c₁, c₂) = (0, 0), (1, 0), (0, 1), (1, 1) are 1, −ε_d r, −ε_e r, −ε_dε_e r². With r² = 2r + 1: ε_d = ε_e = 1 gives −4r; opposite signs give 1 + r² = 2 + 2r; ε_d = ε_e = −1 gives 1 + 2r − r² = 0. The factors 2^{−(d+e)/4} are 1, 2^{−1/2}, ½, ½, 2^{−3/2}, ¼, and (2 + 2r)/(4r) = 2^{−1/2}. ∎

Numerics (`psi_star/v171/d1151_class.py`, part 2; 𝔉(d, e)/E₂ at q = −e^{−t}):

| function | t = 0.01 | 0.005 | 0.0025 | extrapolated | constant |
| --- | --- | --- | --- | --- | --- |
| d1151 | −9.63618 | −9.64653 | −9.65170 | −9.65685 | −4r = −9.65685 |
| d1176 | 4.84230 | 4.83536 | 4.83189 | 4.82843 | 2r = 4.82843 |
| d1201 | −4.86639 | −4.84741 | −4.83792 | −4.82843 | −2r |
| d1243 | −0.02433 | −0.01212 | −0.00605 | 0.00000 | 0 |
| d1268 | 2.44536 | 2.42977 | 2.42198 | 2.41421 | r = 2.41421 |
| d1328 | −2.46969 | −2.44188 | −2.42803 | −2.41421 | −r |

At ζ = i and ζ = e(1/6) (t = 0.002, 0.001, 0.0005) the six functions agree with 2^{−(d+e)/(2N)}Ξ_{d,e}(ζ) to 3·10⁻⁷ and 9·10⁻⁶ after two Richardson steps (constants of modulus 10 to 56). The bound of Lemma P165 (a): log|τ_{m,n}| − H_N(mt, nt)/t lies between −0.43·log(1/t) and 0.78·log(1/t) (the bound is ±2(C_N + log(1/t))).

*Remarks.* 1. The limits at q = −1 agree with the exact relations of Corollary 32 of v161, given d1243/d1151 → 0: 2𝔉(0, 2) = −d1151 + (smaller), q·𝔉(0, 4) = 𝔉(0, 2) + (smaller), (1 − q)q·𝔉(2, 4) = −q·𝔉(0, 4) + (smaller), (1 − q³)·𝔉(4, 4) = −2𝔉(2, 4) + (smaller) give −1/2, 1/2, −1/4, 1/4. At q = i, where d1243 is of the same size as d1151, the six constants satisfy the same four relations with the smaller terms dropped (from the numbers −6.284 − 19.857i, 6.284 + 19.857i, 6.786 − 13.070i, 6.786 − 13.070i, −9.928 + 3.142i, 9.928 − 3.142i: 2·d1176 = −d1151 − (1 − i)·d1243, i·d1201 = d1176 + d1243, (1 + i)·d1268 = −i·d1201, (1 + i)·d1328 = −d1243 − 2·d1268, each to the printed digits).

2. The maximum sits where q^m and q^n have the modulus 2^{−1/N}, against φ^{−1/N} for the classes built on the fifth-order functions. The number 1 + √2 plays the part of φ.

3. d1151 = θ₄·f + 4R with the third-order function f (`docs/d1151-identity.md`). The single sum f = Σ q^{n²}/(−q)_n² has its largest terms at the same place, e^{−2nt} = ½ at q = −1, with the same exponent π²/24.

---

### [v171 §4] d1243 at q = −1

**Observation M47 (verified here; proved in part: Theorems 173, 174 of v175).** The statement of §0 item 4.

d1243/d1151 = 0.002525, 0.001256, 0.000627 at t = 0.01, 0.005, 0.0025; divided by t: 0.2525, 0.2513, 0.2506; the order in t between consecutive values is 1.007 and 1.004. So d1243 ≈ (t/4)·d1151 at q = −1, and the exponent of d1243 is 1/24 there too, with one more power of t; this is the census cell (d1243 at e(1/2): exponent 1/24). It is not proved: the theorem gives the limit of the ratio, here 0, and not the next term.

The smallest moduli of 2^{−(d+e)/(2N)}Ξ_{d,e}(ζ) over the primitive roots of order N (`d1151_class.py`, part 1):

| N | d1151 | d1176 | d1201 | d1243 | d1268 | d1328 |
| --- | --- | --- | --- | --- | --- | --- |
| 2 | 9.66 | 4.83 | 4.83 | 0 | 2.41 | 2.41 |
| 4 | 20.8 | 20.8 | 14.7 | 14.7 | 10.4 | 10.4 |
| 6 | 32.1 | 42.5 | 42.5 | 55.6 | 42.5 | 32.1 |
| 8 | 43.4 | 61.3 | 40.7 | 52.5 | 22.0 | 35.5 |
| 10 | 54.7 | 69.8 | 66.3 | 99.2 | 41.0 | 32.2 |
| 12 to 20 | 66.0 to 111 | 64.7 to 216 | 31.2 to 115 | 90.4 to 240 | 15.9 to 70.1 | 73.6 to 92.6 |

The census has 20 cells of these six functions at roots of even order (d1151 at twelve roots of order 2 to 14), all with the exponent 1/24.

*Remarks.* 1. **What did not work.**

   | what was tried | test and outcome | what it means |
   | --- | --- | --- |
   | The guess that d1243/d1151 is of order √t at q = −1 (from (1 − q)·d1243 = Θ·f + 4R against d1151 = θ₄·f + 4R, with θ₄(−e^{−t}) of order t^{−1/2} and Θ taken as bounded) | The measured order is 1.00, and the ratio is t/4 | Θ·f + 4R is smaller than the guess; Θ and R at q = −1 were not examined |
   | The exact relations of Corollary 32 of v161 as a source for d1243/d1151 | They are five relations among the six functions and f₀, f₁; d1151 and d1243 stay free | The factor t/4 needs the next term of the expansion in the window, or the asymptotics of Θ and R |

2. The cancellation is special to q = −1: Ξ_{2,2}(ζ) ≠ 0 at the other roots tested.

---

## Part 9. The class of d1151: the identities on the half-plane d + e ≤ 0, all constants in closed form, and d1243 at q = −1 (Lemma P169, Theorems 172, 173, 174, Corollary 40, Observation M51)

No new estimate: the contiguity relations of Part 3, the limits of Part 8, and one character sum.

*From `docs/addendum-v175.md`, notation; text unchanged.*

Notation of v171: 𝔉(d, e) = Σ_{m,n≥0} q^{m²−mn+n²+(dm+en)/2}/((−q)_m(−q)_n) for even integers d, e of either sign, 𝔉(d, e) = 𝔉(e, d); d1151 = 𝔉(0, 0), d1243 = 𝔉(2, 2). Φ(e) = Σ_n q^{n²+en/2}/(−q)_n, f₀ = Φ(0), f₁ = Φ(2). ζ is a primitive root of unity of even order N, q = ζe^{−t}, x = 2^{−1/N}, E₂ = Σ_{b₁,b₂} of the terms of d1151 at (Nb₁, Nb₂), and

    Ξ_{d,e}(ζ) = Σ_{c₁,c₂<N} ζ^{c₁²−c₁c₂+c₂²+(dc₁+ec₂)/2}·v_{c₁}v_{c₂},    v_c = x^c/(−ζx; ζ)_c,

so that 𝔉(d, e)/E₂ → x^{(d+e)/2}·Ξ_{d,e}(ζ) (Theorem 165 of v171 for d, e ≥ 0, Theorem 170 of v174 for all even d, e). Ξ_{d,e}(ζ) depends on (d, e) mod 2N. Further

- the weight of 𝔉(d, e) is (d + e)/2;
- 𝒮 is the set of combinations of 1, f₀, f₁ with Laurent polynomials in q with integer coefficients as coefficients; every Φ(e) is in 𝒮 (Lemma P156 of v161);
- [s choose a]_p is the Gaussian binomial coefficient (0 unless 0 ≤ a ≤ s), H_s(p) = Σ_a [s choose a]_p, and

      T_s(k; p) = Σ_{l∈ℤ} (−1)^l·p^{l²}·[s choose k − 2l]_p        (s ≥ 0, k an integer).

*From `docs/addendum-v175.md`, §1–§5; text unchanged.*

### [v175 §1] The polynomials T_s

**Lemma P169 (proved).** The statements of §0 item 1.

*Proof.* (a) For s = 0 only k = 2l contributes. Substituting l → l − 1 in T_{s−1}(k − 2) gives T_{s−1}(k − 2) = −Σ_l (−1)^l p^{l²−2l+1}·[s − 1 choose k − 2l]_p, so

    T_{s−1}(k − 1) − p^{k−1}T_{s−1}(k − 2) = Σ_l (−1)^l p^{l²}·([s − 1 choose k − 2l − 1]_p + p^{k−2l}·[s − 1 choose k − 2l]_p) = T_s(k),

by [s choose a]_p = [s − 1 choose a − 1]_p + p^a·[s − 1 choose a]_p (**classical**). The symmetry is l → −l with [s choose a]_p = [s choose s − a]_p.

(b) Substitute l → l + N/2 in T_s(k + N): the factor is (−1)^{N/2}·p^{lN}·p^{N²/4} = 1, since p^{N/2} = −1 and so p^{N²/4} = (−1)^{N/2}. The same computation shows that (−1)^l p^{l²} has the period N/2 in l. In Σ_{k=0}^{N−1} T_s(k) put a = k − 2l: for each a in {0, …, s} the l with 0 ≤ a + 2l ≤ N − 1 are N/2 consecutive integers, and their sum of (−1)^l p^{l²} is g(p).

(c) For a primitive N-th root p: [N − 1 choose a]_p = Π_{r=1}^{a} (1 − p^{−r})/(1 − p^r) = (−1)^a p^{−a(a+1)/2}. With k = N/2 and a = k − 2l the term of T_{N−1}(k) is (−1)^k p^{−k(k+1)/2}·(−1)^l p^{−l²+(2k+1)l}, and p^{(2k+1)l} = p^{(N+1)l} = p^l. The l that occur are those with 0 ≤ N/2 − 2l ≤ N − 1, that is l = −N/4 + 1, …, N/4. This set is mapped to itself by l → 1 − l, which keeps −l² + l and changes the sign (−1)^l. So the sum is 0. T_{N−1}(N/2 − 1) = T_{N−1}(N/2) by the symmetry of (a). ∎

*Remark.* H_s(p) = Σ_a [s choose a]_p is the Rogers–Szegő polynomial at 1, and Σ_k T_s(k)z^k = H_s(z; p)·Σ_l (−1)^l p^{l²}z^{2l}: a theta series in p = 1/q times a Rogers–Szegő polynomial (as formal series in z).

---

### [v175 §2] The identities

For this class Lemma P156 of v161 reads, as identities of formal Laurent series and for all even d, e:

    (R1)   𝔉(d, e) + 𝔉(d + 2, e) = 2Φ(e) + q^{1+d/2}·𝔉(d + 4, e − 2),        Φ(e) + Φ(e + 2) = 2 + q^{1+e/2}·Φ(e + 4).

By the second relation, read upwards and downwards, every Φ(e) is in 𝒮.

**Theorem 172 (proved, given Lemma P156 of v161 and Lemma P169).** The statements of §0 item 2.

*Proof.* (a) (R1) at (−2k − 4, 2k + 4), multiplied by q^{1+k}, and (R1) at (2k, −2k) with the symmetry:

    q^{1+k}𝔉(−2k − 4, 2k + 4) + q^{1+k}𝔉(−2k − 2, 2k + 4) = 2q^{1+k}Φ(2k + 4) + 𝔉(−2k, 2k + 2),
    𝔉(−2k, 2k) + 𝔉(−2k, 2k + 2) = 2Φ(−2k) + q^{1+k}𝔉(−2k − 2, 2k + 4).

The sum of the two lines is (a).

(b) Write ≡ for equality up to an element of 𝒮 and Z_k = 𝔉(−2k, 2k) = Z_{−k}. (a) with k = −1 is 2Z₁ = 4Φ(2). (a) in general is Z_{k+2} ≡ −q^{−1−k}Z_k. So Z_k ≡ 0 for odd k, and Z_{2l} ≡ (−1)^l q^{−(1+3+⋯+(2l−1))}Z₀ = (−1)^l q^{−l²}Z₀. This is (b) for s = 0, by Lemma P169 (a) with p = 1/q. For s ≥ 1, (R1) at (2i, 2j) gives 𝔉(2i, 2j) ≡ q^{1+i}𝔉(2i + 4, 2j − 2) − 𝔉(2i + 2, 2j), where both terms on the right have the weight −(s − 1). By induction, with k = −i and q^{1+i} = p^{k−1}:

    𝔉(2i, 2j) ≡ (−1)^{s−1}·(p^{k−1}T_{s−1}(k − 2) − T_{s−1}(k − 1))·𝔉(0, 0) = (−1)^s T_s(k)·𝔉(0, 0).

All coefficients that occur are Laurent polynomials in q. The two examples: Z₁ = 2Φ(2), and (a) with k = 1 gives q²Z₃ = 2Φ(−2) + 2q²Φ(6) − Z₁ with Φ(−2) = 2 + f₁ − f₀.

(c) (R1) at (2i, 2i + 4) is 𝔉(2i, 2i + 4) + 𝔉(2i + 2, 2i + 4) = 2Φ(2i + 4) + q^{1+i}𝔉(2i + 4, 2i + 2), and the last function is 𝔉(2i + 2, 2i + 4). For the second identity use (R1) at (2, 2), (0, 6), (2, 4) and the symmetry:

    𝔉(2, 2) + 𝔉(2, 4) = 2Φ(2) + q²𝔉(0, 6),     𝔉(0, 6) + 𝔉(2, 6) = 2Φ(6) + q𝔉(4, 4),     𝔉(2, 4) + 𝔉(4, 4) = 2Φ(4) + q²𝔉(2, 6).

Eliminating 𝔉(4, 4) and then 𝔉(0, 6): 𝔉(2, 2) = q²(q³ − 1)·𝔉(2, 6) − (1 + q³)·𝔉(2, 4) + 2Φ(2) + 2q³Φ(4) + 2q²Φ(6). With 𝔉(2, 6) = (q² − 1)·𝔉(4, 6) + 2Φ(6) (the first identity, i = 1) this is the claim. ∎

`psi_star/v175/constants.py`, part 1, checks (a) for k = −4, …, 3, the two identities of (c) (the first for i = −3, …, 3), and (b) for the 45 pairs with |i|, |j| ≤ 4 as Laurent series below q²⁸ at least; for (b) it replays the proof, carries the element of 𝒮 along, and compares with the series. Examples of the polynomial in (b): 𝔉(−2, 0): −1; 𝔉(−2, −2): 1 + q^{−1}; 𝔉(−6, −2): 1 − q^{−4}; 𝔉(−4, −4): 1 − q^{−1} + 2q^{−2} + q^{−3} + q^{−4}.

*Remarks.* 1. Corollary 32 of v161 has the cases 𝔉(−2, 2) = 2f₁ and 𝔉(−2, 0) = 2f₀ + 2f₁ − d1151, and expresses the six members of the census by d1151 and d1243. New here are the relation (a) along the line d + e = 0, the closed form (b) on the half-plane d + e ≤ 0, where d1243 does not occur, and the identity of (c) for d1243.

2. (a) and (b) say that the double sum over the quadrant, on the half-plane of weights ≤ 0, behaves like a theta series: along d + e = 0 the factor from one member to the next is −q^{−1−k}, as for the terms of Σ (−1)^l q^{−l²}z^{2l}.

---

### [v175 §3] The constants at the roots of even order

**Theorem 173 (proved, given Theorem 172, Theorem 170 of v174 and Theorem 161 (i) of v168).** The statements of §0 item 3.

*Proof.* (ii) Let j′ = −s − i, so j′ ≡ j mod N and i + j′ = −s. By Theorem 172 (b), 𝔉(2i, 2j′) = (−1)^s T_s(−i; 1/q)·𝔉(0, 0) + σ with σ in 𝒮. Divide by E₂ and let t → 0 at q = ζe^{−t}. On the left the limit is x^{−s}·Ξ_{2i,2j′}(ζ) = x^{−s}·Ξ_{2i,2j}(ζ) (Theorem 170 of v174). On the right T_s(−i; 1/q) → T_s(−i; ζ̄), 𝔉(0, 0)/E₂ → Ξ_{0,0}(ζ), and σ/E₂ → 0: the coefficients of σ are bounded, |f₀|, |f₁| ≤ (C/t²)·e^{π²/(15N²t)} (Theorem 161 (i) of v168), and |E₂| ≥ c·t²·e^{π²/(6N²t)}. By Lemma P169 (b) the right side depends on i mod N only.

(i), (iii) The map (i, j) → (s, k) = (−(i + j), −i) is a bijection of (ℤ/N)². By the orthogonality of the characters of (ℤ/N)², and v₀ = 1,

    Σ_{(i,j) mod N} Ξ_{2i,2j}(ζ) = Σ_{c₁,c₂<N} ζ^{c₁²−c₁c₂+c₂²}v_{c₁}v_{c₂}·Σ_i ζ^{ic₁}·Σ_j ζ^{jc₂} = N².

By (ii) and Lemma P169 (b) the left side is Ξ_{0,0}(ζ)·Σ_s (−x)^s Σ_k T_s(k; ζ̄) = Ξ_{0,0}(ζ)·g(ζ̄)·Σ_s (−x)^s H_s(ζ̄). So Ξ_{0,0}(ζ) ≠ 0, with the value (iii), and the exponent follows from Theorem 165 of v171. For N = 2: g = 1, H₀ = 1, H₁ = 2, x = 2^{−1/2}, so Ξ_{0,0}(−1) = 4/(1 − √2).

(iv) By (i) and (ii). For s = 0, T₀(k) = 0 exactly for odd k (Lemma P169 (a)), and k = −i. For 4 | N and s = N − 1, that is i + j ≡ 1: Lemma P169 (c) with k = −i ≡ N/2, or k ≡ N/2 − 1, that is i ≡ N/2 + 1.

(v) (−1)^{c₁} = ζ^{Nc₁/2}, so the sign changes the exponent (dc₁)/2 of ζ into ((d + N)c₁)/2. ∎

Examples. At ζ = −1 (N = 2, x = 2^{−1/2}, r = 1 + √2): T₀(0) = 1, T₀(1) = 0, T₁(0) = T₁(1) = 1, so Ξ_{d,e}(−1)/Ξ_{0,0}(−1) is 1 for d ≡ e ≡ 0 mod 4, 0 for d ≡ e ≡ 2 mod 4, and −x = −1/√2 for d ≢ e mod 4. These are the values −4r, 0, 2 + 2r of Corollary 38 of v171, now from the identities. At ζ = i: Ξ_{0,0}(i) = 16/((1 + i)(1 − 2x + (3 − i)x² − (2 − 2i)x³)) with x = 2^{−1/4}, which is −6.2838 − 19.8568i.

*Remarks.* 1. **What decides a constant.** The relations of §2 hold for every q; at a root of unity they give the ratios of the constants, and the one sum Σ Ξ = N², which comes from the explicit form of Ξ (Theorem 165), fixes the scale. Without Theorem 165 the identities alone give only: if 𝔉(0, 0)/E has a limit for some normalisation E that dominates f₀ and f₁, so do all members of weight ≤ 0, with these ratios.

2. **The same value from two representatives.** For s ≥ N the theorem's proof gives Ξ_{2i,2j} = (−x)^s T_s(−i; ζ̄)Ξ_{0,0} as well, so T_{s+N}(k; ζ̄) = 2·T_s(k; ζ̄) must hold. It does (checked numerically for N ≤ 16; it also follows from the q-Lucas theorem [s + N choose a]_p = [s choose a]_p + [s choose a − N]_p for 0 ≤ s < N, **classical**, from memory).

3. **(iv) and the census.** The first family of zeros is the line d + e ≡ 0 mod 2N with d ≡ 2 mod 4: these classes contain the members 𝔉(−2k, 2k), k odd, which are combinations of fifth-order functions. The second family (4 | N) comes from a cancellation in a quadratic Gauss sum over half a period. Whether T_s(k; ζ̄) has further zeros is a question about sums of roots of unity; none for N ≤ 120 (Observation M51).

---

### [v175 §4] d1243 at q = −1

**Theorem 174 (proved, given Theorem 172 (c), Theorem 165 of v171 and Theorem 161 (i) of v168).** The statements of §0 item 4.

*Proof.* At q = −e^{−t}: q²(q³ − 1)(q² − 1) = e^{−2t}(1 + e^{−3t})(1 − e^{−2t}) = 4t + O(t²) and 1 + q³ = 1 − e^{−3t} = 3t + O(t²). By Theorem 165, 𝔉(4, 6)/E₂ → 2^{−5/2}·Ξ_{4,6}(−1) and 𝔉(2, 4)/E₂ → 2^{−3/2}·Ξ_{2,4}(−1), and both Ξ are 2 + 2r = 2√2·r with r = 1 + √2 (Corollary 38 of v171, the case ε_d ≠ ε_e). So the limits are r/2 and r. The three single sums in Theorem 172 (c) are at most (C/t²)·e^{π²/(60t)}, and |E₂| ≥ c·t²·e^{π²/(24t)}. Hence

    d1243/(t·E₂) → 4·(r/2) − 3·r = −r.

d1151/E₂ → Ξ_{0,0}(−1) = −4r gives the second limit, and t·log|E₂| → π²/24 (Theorem 165) the third. ∎

Numerics (`constants.py`, part 4; ball arithmetic; the identity of Theorem 172 (c) holds at these q with a relative defect below 10⁻⁹³, the working precision):

| t | d1243/(t·E₂) | 𝔉(4, 6)/E₂ | 𝔉(2, 4)/E₂ | d1243/(t·d1151) | t·log\|d1243\| |
| --- | --- | --- | --- | --- | --- |
| 0.01 | −2.43330 | 1.25346 | 2.44536 | 0.25252 | 0.4089 |
| 0.005 | −2.42373 | 1.23012 | 2.42977 | 0.25125 | 0.4100 |
| 0.0025 | −2.41897 | 1.21857 | 2.42198 | 0.25063 | 0.4106 |
| extrapolated (linear) | −2.41420 | 1.20703 | 2.41420 | 0.25000 | |
| limit | −(1 + √2) = −2.41421 | r/2 = 1.20711 | r = 2.41421 | 1/4 | π²/24 = 0.4112 |

*Remarks.* 1. The proof gives the limit of d1243/(t·d1151), not the error term O(t²) of Observation M47 (a); that would need the rate of convergence in Theorem 165.

2. Why the next term could be found: the identity has two coefficients that vanish at q = −1, each in front of a member whose constant is not 0. The line 𝔉(2i, 2i + 4) = (q^{1+i} − 1)·𝔉(2i + 2, 2i + 4) + 2Φ(2i + 4) is the source of such coefficients; it comes from the symmetry of the class.

---

### [v175 §5] Consequences and checks

**Corollary 40 (proved, given Theorems 173, 174 and the results named in the proof).** The statements of §0 item 5.

*Proof.* (i) For 23 functions this is the closing statement of §0 of v171 (Corollaries 34, 36 to 38 and Theorem 163 of v167 to v171); d1243 is Theorem 174. (ii) Theorem 173 (iv), with (v) for the sign twist. (iii) Theorem 172 (b): for odd k, 𝔉(−2k, 2k) is in 𝒮, and |f₀|, |f₁| ≤ (C/t²)·e^{π²/(15N²t)}; d1243 is Theorem 174, and (2, 2) ≡ (−2, 2) mod 4. ∎

**Observation M51 (verified).** The statement of §0 item 6.

`constants.py`, parts 2, 3 and 5.

(a) In ℤ[x]/(cyclotomic polynomial of N), for the 60 even N ≤ 120: all T_s(k; ζ̄) with 0 ≤ s, k < N; 1,890 of them are 0, exactly those of Theorem 173 (iv). It is enough to take one primitive root for each N, since the vanishing is invariant under the Galois group. For the members with d, e in {0, 2, 4} and N ≤ 120:

| class | zeros of the constant |
| --- | --- |
| class of d1151, six members | d1243 at N = 2 |
| sign twist, nine members | d1187 (0, 2) and d1315 (4, 2) at N = 2; d1254 (2, 2) and d1279 (2, 4) at N = 4; d1315 at N = 6 |

So d1176, d1201, d1268, d1328 have the exponent 1/24 at every root of even order N ≤ 120 (d1151 at every even order, d1243 at these orders except N = 2, where Theorem 174 applies).

(b) Linear algebra modulo the prime 2⁶¹ − 1 at q = 3, on the box |d|, |e| ≤ 14, with the single sums set to 0: modulo 𝔉(0, 0) and 𝔉(0, 2) no member stays free except the two corners of the box, which lie in no relation; modulo 𝔉(0, 0) alone one more stays free. For the sign twist the same holds with the three members 𝔉⁻(0, 0), 𝔉⁻(0, 2), 𝔉⁻(2, 0). This counts what the relations leave free; it is not a proof that the members named are independent.

(c) Theorem 173 (ii), (iii) in floating point at the 31 primitive roots of even order N ≤ 16: largest relative defect 5·10⁻¹² and 2·10⁻¹³; Σ Ξ = N² to 3·10⁻¹⁰. |Ξ_{0,0}(e(1/N))| = 9.657, 20.827, 32.090, 43.377, 54.674, 65.977 for N = 2, 4, …, 12.

---
