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

**Beyond the four classes.** *Theorems 167, 168, Observation M49 (v173; not reproduced in the parts below).* For every sign-twist sum of the census the exponent at a root of unity is at most the maximum of the termwise exponent, a number that depends on the class and the parity of the order; a sum with positive terms attains it at q = 1. In the census the bound is attained in 420 of 6,544 cells with a positive value, among them by 181 functions of the class "neither" whose exponent is a dilogarithm value and not rational. *Theorems 169 to 171, Corollary 39 (v174; not reproduced below):* that the bound is attained is proved, with constants, at q = 1 for all 228 functions concerned and at q = −1 for 93 of 96; Theorem 170 there is Theorem 165 for every form with even d, e and all signs, and Theorem 171 is Corollary 36 for every a, b ≥ −1, d and a sign on m. *Theorems 175 to 177 (v176; not reproduced below):* at q = 1 a sign on a variable with the factor (−q)_m turns the sum over that variable into the value 1/(1 + 2y^b) of a divergent geometric series, up to exponentially small terms; so all 916 functions of sign-twist type are settled at q = 1, and the radial limit 2/3 = f°(1) is proved for the 194 functions with (−q)_m, 1/(−q)_n and a sign. *Theorems 178 to 180 (v177; not reproduced below):* the same at every root of odd order, in the block index; the radial limit f°(ζ) for these 194 functions, so that Observation M39 of Part 2 is proved for every sign-twist function of the census that is bounded at the roots of odd order. *Theorems 181, 182 (v178; not reproduced below):* at the roots of even order, for two factors 1/(−q) with one odd quadratic coefficient, the same contour gives the sum over the alternating variable as minus its terms at negative indices; this is the expansion of Part 4 to Part 6 for the classes (1, ±1, 2) with another proof, and it gives the limits of 13 further classes (132 functions) with the exponent 1/60. *Theorems 183, 184 (v179; not reproduced below):* with both quadratic coefficients odd both variables alternate, and the contour in two variables gives f as the sum of its terms at negative indices in both variables, up to any power of t; so the 126 functions of this kind are bounded at every root of even order, with the radial limit f^♭(ζ) in ℤ[ζ] and an expansion in t to all orders, and the inequality that v178 had on a grid is proved by a finite computation. *Theorems 185 to 187 (v180; not reproduced below):* at a root of even order the weights (−q)_g vanish for g ≥ N/2, so a variable with the factor (−q) contributes finitely many terms up to any power of t; this settles the 616 functions with a factor (−q) there (472 bounded with an explicit limit, 144 a constant times E), and with v174, v178, v179 all 916 sign-twist functions at every root of even order. *Theorems 188, 189 (v181; not reproduced below):* at the roots of odd order a factor (−q) without a sign grows and a factor 1/(−q) gives a convergent geometric series over the blocks; f is Ω⁺(ζ) times the block sum E_β (222 functions; Part 7 below is the case of six of them), and for two factors (−q) without signs Ξ⁺(ζ) times a double block sum (six functions, exponent 1/120). With v165 and v177 all 916 are settled at every root of odd order, so at every root of unity. *Theorems 190, 191 (v182; not reproduced below):* the mirror h → −1 − h of a variable with 1/(−q) and an odd coefficient α ≥ 3 gives a sum with (−q) and the coefficient α − 1, and the two functions agree to all orders at every root of even order; 144 pairs of the census are mirrors, and the class of d1152 (two factors (−q), form (2, −1, 2), exponent 1/120 at odd order, no identity found) is the double mirror of six bounded functions with the form (3, −1, 3). *Lemma P177 and Observations M60 to M62 (v183; not reproduced below):* the saddles of all classes give elements of the Bloch group of 33 number fields; their volumes are integer multiples of |d|^{3/2}ζ_F(2)/(4π²)^{n−1} in the fields with one complex place, and 17 of them are volumes of manifolds of the SnapPy census up to a factor 1, 2 or 4 (among them the Weeks manifold, the Meyerhoff manifold and m007(3,1)); the non-rational exponents 0.0024569 and 0.0017469 are the real companions of the volumes of the first two. *Lemma P178 and Observations M63 to M66 (v184; not reproduced below):* for the 126 functions with two factors 1/(−q) the values at e(−h/p), p → ∞, are sums over saddles of X^β e^{λX} times a power series times a finite sum at e(p/2h), the value of a partner series with factors 1/(q; q²) or of its terminating mirror; the roots of even and of odd order have the same saddles and power series; the volume of the Weeks manifold is the rate of 32 of the functions (derivation and numerics, not proved). *Lemmas P179 to P181 and Observations M67 to M69 (v185; not reproduced below):* the two partner sums are the sums of one summand over the positive and the negative quadrant of ℤ², with one exponent and one constant for both parities; they are the radial limits of the partner series (verified for d3711), which grows at e(−1/N) with the volume of the regular ideal tetrahedron; the functions of the class of d437 have a further term of rate 0 and power N^{3/2}. *Lemma P182, Theorem 192 and Observations M70, M71 (v186; not reproduced below):* d437, d457, d477, d497 are Rogers' false theta function Σ q^{n(3n+1)/2}(1 − q^{2n+1}) with its m-th term weighted by the m-th partial sum of a divisor series, and that term of rate 0 is, at odd N and in the mean, four times the product of the radial limits of the two. *Lemma P183, Theorems 193, 194 and Observations M72 to M74 (v187; not reproduced below):* at every root of unity the four functions are a sum over the negative indices of that single sum, plus 4Ψ°V° exactly at odd order and plus the product Δ = ±4·(−ζ; ζ)_{M−1}·Σ_{i<M} (−ζ; ζ)_i at even order 2M; these two products are the terms of rate 0, with one saddle of volume 0 below them, and the coefficients of the leading series grow with them as amplitudes. *Observations M75 to M77 (v188; not reproduced below):* for d3711, with a leading saddle in two variables, the coefficients of the leading series grow with the two saddles of volume 0 as amplitude (2G to 2·10⁻⁶), the series of the edge term is determined by the leading series with the constant −1, and the terms of rate 0 are two golden-ratio saddles on the excluded lines, the saddles of volume 0 at odd N, and the real root of the Weeks cubic. *Theorems 195, 196 and Corollary 49 (v189; not reproduced below; they concern the odd-even partitions of v43 to v49, not the 126 functions):* the parity term of OE(n) with the constant Cl₂(π/3) is proved by the circle method, relative to the integral over the arc at q = 1. *Theorems 197, 198 and Corollary 50 (v190; not reproduced below):* the same to every fixed order, with the first 21 coefficients of the two series equal to those of the formal expansion of v45. *Theorems 199, 200, Lemma P197 and Corollary 51 (v191; not reproduced below):* the radial limits of the false theta function Ψ of v186 at every root of unity and of V_e at the roots of odd order, as finite sums; the term 4Ψ°V° of Theorem 193 is four times the product of the two limits. *Theorem 201 and Corollaries 52, 53 (v192; not reproduced below; odd-even partitions):* the coefficients of θ₄·𝒪 grow like e^{√(Cl₂(π/3)·n)} with an explicit oscillating expansion to every order, proved without an arc integral. *Theorems 202, 203 and Corollary 54 (v193; not reproduced below):* the false theta function Ψ of v186 as a sum of values of Dawson's function, and its values at all roots of unity as a short sum times (N/h)^{1/2} plus an analytic function; the constants of Observations M71, M72 for Ψ. *Theorem 204 (v194; not reproduced below):* identity (VII) of v8 for the duals of F₀\*, F₁\*. *Theorem 205 (v195; not reproduced below):* Observation M12 of v101, the double sum for σ\*, by a first-order recurrence on the lattice and a limit; Corollary 56 there is one linear relation between the two double sums of k = 1. *Theorem 206 (v196; not reproduced below):* the double sums of the rule as q-hypergeometric series with a variable x (Lemma P208); Observation M78 there is the rule for the second family F₂, F₄ of Bringmann, Lovejoy and Rolen. *Theorem 207 (v197; not reproduced below):* the lattice values of k = 1 at j ≥ 0 as series with Rogers–Szegő polynomials; given Theorem 103, P₁ and P₃ as single series (Corollary 58). *Theorem 208 (v198; not reproduced below):* given a constant-term formula for the lattice values of the second family (Observation M79 there, verified), the rule for F₂(k, ℓ), F₄(k, ℓ) gives the negative cone sums of (2k + 2, 2k + 1) for every k; the folding (Lemma P211) and the Euler transform between the two families (Lemma P210) are proved. *Theorem 209 (v199; not reproduced below):* the constant terms of v198 satisfy the recurrence of the lattice values; hence the rule gives the cone sums of (2k + 2, 2k + 1) for every k from those of (4, 3) (Corollary 60), and Observation M78 of v196 for every k follows from its case k = 1 (Corollary 61). *Theorems 210, 211 (v200; not reproduced below):* the constant terms and the lattice values of the second family have the same size κ − 2𝔇(Q²) at large κ, so they agree; this proves the case k = 1 (Corollary 62: Hecke-type formulas for σ(−Q) and σ\*(Q²) with the form 4Y² − 3X²) and with it Observation M78 for every k (Corollary 63). *Theorem 213 (v201; not reproduced below):* Theorem 103 of v96, the identity between the negative cone sums of the first family at k = 1 and the double sums, by the recurrence, the size at large κ and one vanishing sum (Kronecker's formula); the period relations are not used. *Theorem 214 (v202; not reproduced below):* for the second family every row of the cone sums is the rule of a tilted series B²_r, up to the polynomial γ̃_{r−ℓ}; the weights come from the lattice relation, and for r ≥ 2 the series diverge at q. *Lemma P223, Corollary 65 (v203; not reproduced below):* the weights in closed form, and their identification with the weights of the formal Bailey transform. *Lemma P225, Corollary 67 (v204; not reproduced below):* the cone sums of the second family are the two halves of the Maass forms of the paper for F₂ and F₄ (and of k(k − 1) more forms of the same kind), with the quadratic form doubled; no lattice point lies on an edge. *Theorem 215, Corollary 68 (v205; not reproduced below):* the homogeneous solutions of the lattice relation of the second family are 2(Q²; Q²)∞Q^κ(−1; Q)_κ(−Q^{κ+1}; Q²)∞, and their row sums are unary theta series. *Theorem 216, Corollary 69 (v206; not reproduced below):* in ℚ(√2) the rule applied to the series of Corson, Favero, Liesinger and Zubairy and to Lovejoy's series gives their known companions W₂ and L, through an identity with a parameter a that contains the double sum for σ\* at a = 0.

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
