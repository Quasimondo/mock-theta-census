# Mock theta search: addendum v182 (the class of d1152, two factors (−q) with the form (2, −1, 2): no identity with modular or fifth-order functions is found, and the expansion at q = 1 is not that of a modular form; instead a mirror: replacing the index of an alternating variable by its negative turns a factor 1/(−q) with the coefficient 3 into a factor (−q) with the coefficient 2, and the two functions agree to all orders in t at every root of unity of even order; 144 such pairs are in the census, and the six functions of the class of d1152 are the double mirrors of six bounded functions with two factors 1/(−q))

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v181.md`. Task: is there a hidden exact identity behind the rational exponent 1/120 of the six functions (2, −1, 2; +, +) with two factors (−q), as there is for d1151?

**Independent check** (Claude Opus, 8 Dec 2026, `psi_star/v182/check_v182.py`, own code from the text; nothing from `mirror.py`; 30 seconds). **Lemma P176** (a)–(d) as exact power series to q³⁰⁰. **Observation M58** (a)–(c) with my own nullity computation (coefficients below q⁴²⁰, modulo 2⁶¹ − 1): 4, 8, 12 for the six functions with Ψ(0), Ψ(2), Ψ(4), 1 (the relation of P176 (b) and its multiples), 0 without d1329, 0 for d1152, d1177, d1244 with the Ψ and 1, 0 with ψ₀², ψ₀ψ₁, ψ₁², ψ₀, ψ₁, 1 at D = 16, 0 for S₀…S₃, 1 at D = 12, and 4, 8 for S₀…S₄, 1; (d) F(t) as in the table to 2·10⁻¹⁰ (double sum of positive terms), the limit 1 within 10⁻¹⁰, a₁ = 0.0899148, a₂ = −0.0012 against a₁²/2 = 0.0040; C = πφ/√((1 + s)(3 + s)) = 2.351279258 = π·2φ/√(50 − 14√5), norm 1520. The relation (M) term by term at q = 0.7, also with the other variable at negative indices. **Corollary 48**: 528 variables; 144 mirrors in the census (72, 48, 24 by the other factor), 60 not positive definite, 324 outside the range; 131 functions with a mirror, 136 images; 19 double mirrors in the census (the two orders of mirroring give the same function); the six double mirrors of the class of d1152. **Theorems 190**, **191** and **Observation M59**: all 144 pairs at q = −e^{−t} in ball arithmetic: at N²t = 0.02 the relative differences 1.1·10⁻¹² to 1.3·10⁻⁸ (by kind as in the table), falling by at least 3,000 from 0.04; the samples at −1, i, e(1/6) (7.4·10⁻¹⁹, 8.7·10⁻¹⁹, 4.5·10⁻¹⁹ at N²t = 0.01, N²t·log −0.417, −0.416, −0.423) and at e(1/3) (3.2·10¹⁶) as in the table; the one-variable example 4.5·10⁻²⁰. The proofs were read: P176 (the shifts m → m + 1 and n → n + 1, m = n + d on the diagonals, the two recurrences for A_d(j)); (M) from Lemma P172 (b); Theorem 190 (a) by Theorems 185 and 186, (b) by Theorems 183 (b) and 185, (c) with the shift ε − 2b of the second mirror; Theorem 191 (the tail h ≥ NJ of the mirror by Lemma P168 with the form (α − 1, −b, 2)). No gap. A slip of my own: my first test of P176 (d) cut the sum over d at 11, while q^{d²} reaches below q³⁰⁰ up to d = 17 (pattern A of `docs/checking-pitfalls.md`).

**Stress test (round 22)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v22_neon.md`, standalone script `psi_star/v188/stress_v22_neon.py`): nothing violated, no gap in any proof. **Lemma P176** (a)–(d) **extended to `q⁴²⁰`** as exact `flint` power series; **Observation M58** (a)–(d) verified (exact nullities mod `2⁶¹ − 1`, `d1152` `F(t) → 1`, `a₁ = 0.08991483`, `a₂ = −0.001187 ≠ a₁²/2 = 0.004042`); **Corollary 48** (`528 = 144 + 60 + 324`, `131` src, `136` dst, `19` double mirrors, `6` of `d1152`); **Theorems 190, 191** / **Observation M59** across all `144` pairs at `−1` (`min drop 3,079×`: `≤ 1.95·10⁻⁹`, `≤ 1.34·10⁻⁸`, `≤ 4.08·10⁻⁹`), `N = 2, 4, 6` (`~10⁻¹⁹`), `e(1/3)` (`ratio 3.24·10¹⁶`), and `1`-variable (`4.46·10⁻²⁰`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (numerically or exactly to a stated order, no proof), **heuristic**, **from memory**.

Notation. All functions are sign-twist sums of the census, f = Σ_{m,n≥0} s₁^m s₂^n q^{(am²+dm)/2+bmn+(cn²+en)/2}·F₁(m)F₂(n) with F = (−q)_k or 1/(−q)_k.

*The class of d1152:* 𝔊(d, e) = Σ_{m,n≥0} q^{m²−mn+n²+(dm+en)/2}(−q)_m(−q)_n for even d, e; 𝔊(d, e) = 𝔊(e, d). The six census functions are d1152 = 𝔊(0, 0), d1177 = 𝔊(0, 2), d1202 = 𝔊(0, 4), d1244 = 𝔊(2, 2), d1269 = 𝔊(2, 4), d1329 = 𝔊(4, 4). Single sums: Ψ(e) = Σ_n q^{n²+en/2}(−q)_n; the fifth-order functions ψ₀ = Σ q^{(n+1)(n+2)/2}(−q)_n and ψ₁ = Σ q^{n(n+1)/2}(−q)_n; S_d = Σ_n q^{n²+dn}(−q)_n(−q)_{n+d} and A_d(j) = Σ_n q^{n²+(d+j)n}(−q)_n(−q)_{n+d}, so S_d = A_d(0).

*The mirror.* Let h be a variable of f with the factor 1/(−q)_h, an odd quadratic coefficient α ≥ 3, the linear coefficient δ and the sign σ; let g be the other variable, with the linear coefficient d_o, and b the coupling. The mirror 𝔪_h f is the sum in which

    1/(−q)_h → (−q)_h,     α → α − 1,     δ → 2α − 1 − δ,     b → −b,     d_o → d_o − 2b,

and everything else is kept. With the terms of f continued to negative h as in v178, for all h ≥ 0 and all g:

    term_f(−1 − h, g) = 2σ·q^{(α−δ)/2}·term_{𝔪_h f}(h, g).                    (M)

---

## 0. Summary

1. **Lemma P176 (relations in the class of d1152; proved; §1).** (a) 𝔊(d, e) = Ψ(e) + q^{1+d/2}·𝔊(d + 4, e − 2) + q^{2+d/2}·𝔊(d + 6, e − 2). (b) 𝔊(d, e) = Ψ(d) + Ψ(e) − 1 + q^{1+(d+e)/2}·(𝔊(d+2, e+2) + q𝔊(d+4, e+2) + q𝔊(d+2, e+4) + q²𝔊(d+4, e+4)); at (0, 0):

       d1152 = q·d1244 + 2q²·d1269 + q³·d1329 + 2Ψ(0) − 1.

   (c) Ψ(e) = 1 + q^{1+e/2}Ψ(e + 4) + q^{2+e/2}Ψ(e + 6). (d) 𝔊(0, 0) = S₀ + 2Σ_{d≥1} q^{d²}S_d, with A_{d+1}(j) = A_d(j + 1) + q^{d+1}A_d(j + 2) and A_d(j) = (−q)_d + q^{1+d+j}(A_d(j + 2) + (q + q^{d+1})A_d(j + 3) + q^{d+2}A_d(j + 4)); so every S_d is a combination of A₀(0), …, A₀(3) and 1 with coefficients in ℚ(q).
2. **Observation M58 (no identity found; verified; §1).** (a) Among the six functions, Ψ(0), Ψ(2), Ψ(4) and 1 there is exactly one relation with polynomial coefficients of degree ≤ 14, the one of (b) above; the class of d1151 has rank 2 over its single sums, this one at least 5. (b) d1152 satisfies no relation of degree ≤ 16 with ψ₀², ψ₀ψ₁, ψ₁², ψ₀, ψ₁, 1. (c) The diagonals S₀, …, S₃ and 1 satisfy no relation of degree ≤ 12; five consecutive ones do. So there is no analogue of D = θ₄·f + 4R of `docs/d1151-identity.md`, where every diagonal was ±f plus a finite sum. (d) At q = 1: d1152(e^{−t}) = (C/t)·e^{π²/(30t)}·(1 + a₁t + a₂t² + …) with C = πφ/√((1 + s)(3 + s)) = 2.351279258, s = 1/φ² (to 10⁻¹²), a₁ = 0.0899148 and a₂ = −0.00118. Since a₂ ≠ a₁²/2, the expansion is not C·e^{a₁t}/t times the exponential, as it would be for q^γ times a modular form of weight 1; and C/π = 2φ/√(50 − 14√5) generates a quartic field that is not Galois over ℚ, because the norm 1520 = 16·95 of 50 − 14√5 is neither a square nor 5 times a square (**heuristic** as an argument against modularity).
3. **Theorem 190 (the mirror, bounded functions; proved, given Theorem 183 of v179 and Theorems 185, 186 of v180; §2).** Let ζ be of even order and let the form of 𝔪_h f be positive definite. (a) If the other factor is (−q)_g and S_F < 0 for f, or (b) if the other factor is 1/(−q)_g with an odd coefficient, S° < 0 for f and S_F < 0 for 𝔪_h f, then for every J

       f(ζe^{−t}) + 2σ·q^{(α−δ)/2}·𝔪_h f(ζe^{−t}) = O(t^J).

   (c) If both variables are alternating with coefficients α, γ ≥ 3 and (a), (b) apply, then f − 4σσ′·q^{(α−δ)/2+(γ−ε)/2+b}·𝔪_g𝔪_h f = O(t^J) for every J. So f and its mirrors have the same asymptotic expansion at every root of even order, up to the factor.
4. **Theorem 191 (the mirror, growing functions; proved, given Theorem 181 of v178, the proof of Theorem 182 of v178 and Lemmas P167, P168 of v174; §2).** Let the other factor be 1/(−q)_g with the quadratic coefficient 2, b = ±1, and S < π²/15 (the S of v178). Then for every J

       (f + 2σ·q^{(α−δ)/2}·𝔪_h f)/E = O(t^J)

   at every root of even order, where f and 𝔪_h f are of the size of E (exponent 1/60).
5. **Corollary 48 (the census; proved, given Theorems 190, 191, Lemmas P173 of v179 and P175 of v180; §3).** The census has 144 pairs (f, 𝔪_h f): 72 with the other factor (−q) (Theorem 190 (a)), 48 with 1/(−q) and an odd coefficient (Theorem 190 (b)), 24 with 1/(−q) and the coefficient 2 (Theorem 191); 131 functions have a mirror in the census and 136 are one. In 19 cases the double mirror is in the census. The six functions of the class of d1152 are the double mirrors of six functions of the class (3, −1, 3; +, +) with two factors 1/(−q), which are bounded at every root of unity: d3926 ≈ 4q^{−1}·d1152, d3844 ≈ 4·d1177, d3757 ≈ 4q·d1202, d3821 ≈ 4q·d1244, d3734 ≈ 4q²·d1269, d3711 ≈ 4q³·d1329, where ≈ is equality to all orders at every root of even order.
6. **Observation M59 (verified; §3).** (a) All 144 pairs at q = −e^{−t}: the relative difference is between 10⁻¹² and 1.3·10⁻⁸ at N²t = 0.02 and falls by more than 1000 from 0.04 to 0.02. (b) At −1, i, e(1/6): 7·10⁻¹⁹, 9·10⁻¹⁹, 5·10⁻¹⁹ at N²t = 0.01, with N²t·log = −0.42 (towards W(3) = −0.450, the bound of v179 for the horizontal sides); at e(1/3) the two functions differ by a factor 10¹⁶. (c) In one variable: Σ q^{(3h²+h)/2}/(−q)_h + 2q·Σ q^{h²+2h}(−q)_h = 4.5·10⁻²⁰ at q = −e^{−0.0025}.

---

## 1. The class of d1152

**Lemma P176 (proved).** The statements of §0 item 1, as identities of power series.

*Proof.* (a) (−q)_m = (1 + q^m)(−q)_{m−1} for m ≥ 1. The terms with m = 0 give Ψ(e). In the others put m → m + 1: the exponent at (m + 1, n) is that at (m, n) plus 2m + 1 − n + d/2, and the factor 1 + q^{m+1} gives the two terms. (b) The same in both variables: the terms with m = 0 or n = 0 give Ψ(e) + Ψ(d) − 1, and the exponent at (m + 1, n + 1) is that at (m, n) plus m + n + 1 + (d + e)/2. (c) The same for a single sum. (d) With m = n + d: m² − mn + n² = n² + dn + d², and the form is symmetric. (−q)_{n+d+1} = (1 + q^{n+d+1})(−q)_{n+d} gives the first relation for A. For the second: the term n = 0 of A_d(j) is (−q)_d, and n → n + 1 multiplies by q^{2n+1+d+j}(1 + q^{n+1})(1 + q^{n+d+1}). The second relation expresses A_d(j + 4) by A_d(j), …, A_d(j + 3) and a polynomial, and the first passes from d to d + 1. ∎

**Observation M58 (verified).** The statements of §0 item 2.

`mirror.py`, parts 1 and 2: series to q⁴²⁰; a relation Σ p_i·F_i = 0 with polynomials p_i of degree ≤ D is sought as a null vector of the matrix of the coefficients of q^k·F_i, modulo 2³¹ − 1.

(a), (b), (c): the nullities are 4, 8, 12 for D = 6, 10, 14 with all six functions (one relation of degree 3 and its multiples), 0 without d1329, 0 for d1152, d1177, d1244 alone; 0 for D = 16 with the products of ψ₀, ψ₁; 0 for S₀, …, S₃, 1 with D = 12, and 4, 8 for S₀, …, S₄, 1 with D = 8, 12.

(d): F(t) = d1152(e^{−t})·t·e^{−π²/(30t)}/C in double precision:

| t | 0.01 | 0.005 | 0.0025 | 0.00125 | 0.000625 |
| --- | --- | --- | --- | --- | --- |
| F(t) | 1.0008990300 | 1.0004495445 | 1.0002247797 | 1.0001123917 | 1.0000561963 |

The limit extrapolates to 1 within 10⁻¹²; a₁ = 0.08991483 (the census fit has γ = 0.0898345 at t ≤ 0.005); (F − 1 − a₁t)/t² = −0.001185, against a₁²/2 = 0.004042. The constant is the Gaussian sum at the maximiser U = V = log φ: 2π/√det with det = (2 + s)² − 1 = (1 + s)(3 + s), times the factor (1 + 1/φ)/2 = φ/2 of the two products (**heuristic** derivation, confirmed to 10⁻¹²).

*Remarks.* 1. **Why the exponent is rational.** On the diagonal U = V: H_odd(U, U) = −U² + 2B(U) = 2k₁(U), twice the function of the fifth-order ψ₁, and the maximiser of H_odd is on the diagonal. So 1/120 = 2·(1/240) comes from the golden-ratio value of the dilogarithm, as for ψ₀ and ψ₁, and it does not need an identity. To leading exponential order d1152 is of the size of ψ₁², but the constants differ: ψ₁(e^{−t}) = √(π/((1 + s)t))·e^{π²/(60t)}·(1 + O(t)) (Gaussian sum, **heuristic**; confirmed to 10⁻⁷ in the script), so C divided by the constant of ψ₁² is φ·√((10 − √5)/19), which is not in ℚ(√5).

2. **Why the argument of d1151 does not carry over.** For D = d1151 the diagonals satisfy S_d + S_{d+1} = 2/(−q)_d, a recurrence of two terms, so every diagonal is ±f plus a finite sum, and D = θ₄·f + 4R. With the factors in the numerator the recurrence has five terms (Lemma P176 (d), M58 (c)): 𝔊(0, 0) is a combination of four single sums A₀(0), …, A₀(3) with coefficients that are infinite sums in d, not theta functions.

---

## 2. The mirror

*The relation (M).* By Lemma P172 (b) of v178 the factor 1/(−q)_h continued to h = −j is 2q^{−j(j−1)/2}(−q)_{j−1}. So the term of f at (−j, g) is 2σ^j·q^{((α−1)j²−(δ−1)j)/2−bjg}·(−q)_{j−1} times the factor of the other variable, s_o^g q^{(a_og²+d_og)/2}F_o(g). With j = h + 1:

    ((α − 1)j² − (δ − 1)j)/2 − bjg = ((α − 1)h² + (2α − 1 − δ)h)/2 − bhg − bg + (α − δ)/2,

which is (M): the quadratic coefficient α − 1 and the linear coefficient 2α − 1 − δ for h, the coupling −b, and −bg added to the exponent of the other variable. (M) holds for all integers g, with the other factor continued in the same way on both sides.

**Theorem 190 (proved, given Theorem 183 of v179 and Theorems 185, 186 of v180).** The statements of §0 item 3.

*Proof.* (a) By Theorem 185 of v180, f = −Σ_{g<NJ} Σ_{j≤NJ} T_g c_j(g) + O(t^J), and T_g c_j(g) is the term of f at (−j, g). By (M) the sum is −2σq^{(α−δ)/2}·Σ_{g<NJ} Σ_{h<NJ} term_{𝔪f}(h, g). 𝔪_h f has two factors (−q) and a positive definite form, so by Theorem 186 of v180 the last double sum is 𝔪_h f + O(t^J).

(b) By Theorem 183 (b) of v179, f = Σ_{j,j′≤NJ} c_{j,j′} + O(t^J), where c_{j,j′} is the term of f at (−j, −j′). By (M), c_{j,j′} = 2σq^{(α−δ)/2}·term_{𝔪f}(j − 1, −j′). 𝔪_h f has the factor (−q)_h and the alternating variable g, so Theorem 185 applies to it: 𝔪_h f = −Σ_{h<NJ} Σ_{j′≤NJ} term_{𝔪f}(h, −j′) + O(t^J). Together f = −2σq^{(α−δ)/2}·𝔪_h f + O(t^J).

(c) is (b) for f and (a) for 𝔪_h f, whose other variable g has the linear coefficient ε − 2b: the second factor is −2σ′q^{(γ−ε+2b)/2}. ∎

**Theorem 191 (proved, given Theorem 181 of v178, the proof of Theorem 182 of v178 and Lemmas P167, P168 of v174).** The statement of §0 item 4.

*Proof.* In the notation of v178, f = Σ_g σ′^g T_g(ε)·I_g with T_g(ε) = q^{g²+εg/2}/(−q)_g, and by (M)

    −2σq^{(α−δ)/2}·𝔪_h f = −Σ_g σ′^g T_g(ε)·Σ_{j≥1} c_j(g);

the double series converges absolutely, because the form (α − 1, −b, 2) of 𝔪_h f is positive definite for b = ±1 and α ≥ 3. With Theorem 181 for a fixed J:

    f + 2σq^{(α−δ)/2}·𝔪_h f = Σ_g σ′^g T_g(ε)·R_g + Σ_g σ′^g T_g(ε)·Σ_{j>NJ} c_j(g).

*The first sum.* As in the proof of Theorem 182: Σ_g |T_g(ε)|e^{C₁v} ≤ (C/t²)·e^{π²/(15N²t)}, so the first part of R_g contributes at most C·t^{J−3}·e^{π²/(15N²t)}, and the second at most (C/t^{p+2})·e^{S/(N²t)} with S < π²/15.

*The second sum.* It is −2σq^{(α−δ)/2} times the part of 𝔪_h f with h ≥ NJ. 𝔪_h f has the factors (−q)_h and 1/(−q)_g with the quadratic coefficients α − 1 ≥ 1 and 2 and the coupling −b ≥ −1. So Lemma P168 applies: H_even(U, V) ≤ π²/15 − D(U) with D increasing and D(U) ≥ U·log(1/U). By Lemma P167 with the region U ≥ U₀ = N²Jt, these terms add up to at most (C/t⁴)·e^{(π²/15 − D(U₀))/(N²t)} ≤ (C/t⁴)·(N²Jt)^J·e^{π²/(15N²t)}.

With |E| ≥ c·t·e^{π²/(15N²t)} (Theorem 161 (i) of v168) the quotient is O(t^{J−5}) for every J. ∎

*Remarks.* 1. **What the mirror is.** For an alternating variable the sum over h ≥ 0 is minus the sum over h < 0, as an asymptotic expansion (v178). For α ≥ 3 the sum over h < 0 converges in the disk as well: its quadratic coefficient is α − 1 > 0. So there are two series in |q| < 1, with different coefficients, that have the same expansion in t at every root of even order. Their difference is a function in the disk that is smaller than every power of t on every radius of even order, in the samples like e^{−0.42/(N²t)}, and it is not 0, because at the roots of odd order one of the two is bounded or converges and the other grows (v177, v181). Zagier's "strange identity" for the series of Kontsevich is of this kind, with one side not convergent in the disk (**from memory**).

2. **α = 1.** Then the mirror has the quadratic coefficient 0 and does not converge in the disk; only its finite truncations at the roots of unity make sense. This is the case of σ(q) and of the classes (1, ±1, 3) of v179.

3. **This settles open item 2 of v179 for the classes (3, ±1, 3).** There F^♭ was a formal series, and whether the holomorphic function Σ c_{j,j′} has the same expansions was left open for lack of a tail bound. F^♭ is 4σσ′q^k·𝔪_g𝔪_h f, a function with two factors (−q), and the tail bound is Theorem 186 of v180 (Lemma P174).

---

## 3. The census and the numerics

**Corollary 48.** The statements of §0 item 5, with the labels given there.

*Proof.* `mirror.py`, part 3, forms the mirror of every variable with 1/(−q) and the coefficient 3 in the 916 functions (528 variables): for 144 the mirror is in the census, for 324 it is a sum of the same kind whose linear coefficients are outside the range of the census, and for 60 (b = 2 with the other coefficient 2) its form is not positive definite. The hypotheses for the 144 pairs: S_F < 0 for the functions with (−q) and an alternating variable is Lemma P175 of v180, S° < 0 for two alternating variables is Lemma P173 (a) of v179, and S < π²/15 for α = 3 is Lemma P173 (b). The six pairs for the class of d1152 are Theorem 190 (c) with α = γ = 3, b = −1: the factor is 4q^{2−(δ+ε)/2} and the linear coefficients of the double mirror are 3 − δ, 3 − ε. ∎

**Observation M59 (verified).** The statements of §0 item 6.

`mirror.py`, parts 3 and 4 (ball arithmetic, 500 + 8/(N²t) bits). The relative difference |f − c·q^k·g|/|f| at q = −e^{−t}:

| the other variable | pairs | N²t = 0.04 | N²t = 0.02 |
| --- | --- | --- | --- |
| (−q) | 72 | 6.0·10⁻⁶ to 1.1·10⁻⁴ | 1.5·10⁻¹⁰ to 1.9·10⁻⁹ |
| 1/(−q), odd coefficient | 48 | 5.8·10⁻⁶ to 6.6·10⁻⁴ | 1.5·10⁻¹⁰ to 1.3·10⁻⁸ |
| 1/(−q), coefficient 2 (f of the size 10¹⁶) | 24 | 1.9·10⁻⁶ to 3.5·10⁻⁴ | 1.1·10⁻¹² to 4.1·10⁻⁹ |

Samples at other roots:

| pair | ζ | N²t = 0.04 | 0.02 | 0.01 | N²t·log at 0.01 |
| --- | --- | --- | --- | --- | --- |
| d3821 and 4q·d1244 | −1 | 5.3·10⁻⁴ | 1.4·10⁻⁸ | 7.4·10⁻¹⁹ | −0.417 |
| d3821 and 4q·d1244 | i | 6.2·10⁻⁴ | 1.6·10⁻⁸ | 8.7·10⁻¹⁹ | −0.416 |
| d3844 and 4·d1177 | e(1/6) | 3.0·10⁻⁴ | 8.9·10⁻⁹ | 4.5·10⁻¹⁹ | −0.423 |
| d3821 and 4q·d1244 | e(1/3) | 1.9·10⁵ | 1.2·10⁹ | 3.2·10¹⁶ | +0.380 |

The theorems give O(t^J) for every J. The decay like e^{−c/(N²t)} is an observation; its rate is close to the bound e^{W(3)/(N²t)}, W(3) = −0.450, of the horizontal sides of the contour of v178 for α = 3.

---

## 4. Remarks

1. **The answer to the question of the task.** No identity of d1152 with modular forms or with the fifth-order functions was found, and the expansion at q = 1 speaks against one. What was found instead is that d1152 and its five companions are, at every root of even order and to all orders, 1/4 of a power of q times six functions that the census had filed elsewhere: bounded functions of quantum type with two factors 1/(−q) and the form (3, −1, 3). The census is smaller at even order than it looks: 144 of its pairs are one expansion each.

2. **What did not work.**

| what was tried | test and outcome | what it means |
| --- | --- | --- |
| d1152 as a combination of ψ₀², ψ₀ψ₁, ψ₁², ψ₀, ψ₁, 1 | no relation of degree ≤ 16 on 420 coefficients; and the leading constants differ by φ·√((10 − √5)/19), not in ℚ(√5) | not a product of fifth-order functions |
| a diagonal identity as for d1151 | the diagonals satisfy a recurrence of five terms, not of two | no "theta function times one single sum plus tails" |
| "the class is a module of rank 2 over its single sums", from the relations (a) | wrong: the relations (a) join three points of the lattice of (d, e) and do not close; the six functions have one relation, rank at least 5 | unlike the class of d1151 |
| a first rank test with shifts in both directions and the lowest rows cut off | reported 8 and 16 relations: the columns of the function 1 vanish on the remaining rows | the test now uses shifts ≥ 0 and all rows |
| the constant C from t = 0.08, 0.04, 0.02 | 2.3457 against 2.3513, values not monotone | exponentially small terms are not small there; from t ≤ 0.01 the agreement is 10⁻¹² |
| a modular form of weight 1 | F(t) is not e^{a₁t}: a₂ = −0.0012 against a₁²/2 = 0.0040 | **heuristic** exclusion; it does not exclude a mixed mock modular form with a non-terminating expansion |

---

## 5. Open

1. A check of this addendum by the second instance.
2. The difference of a mirror pair: a function in the disk that is flat at every root of even order. Its rate there (is it W(3)?), and its behaviour at the roots of odd order.
3. The single sums A₀(j) = Σ q^{n²+jn}(−q)_n² of Lemma P176 (d), and Ψ(e): are they known? Their mirrors are sums with 1/(−q)_n² and the exponent 2n².
4. The two other leads: the volumes of v159 against hyperbolic manifolds (done in v183; mirror classes have the same volumes, Lemma P177 (iii) there), and the relation between the limits at the roots of even and of odd order (v184: one set of saddles for both, exchanged by x → 1/x; the constants of the two forms differ by the factor 4). With the mirror the 126 bounded functions of v179 and their partners can be studied together.

## Scripts

`psi_star/v182/mirror.py` with `run_log.txt` (2 minutes; python-flint, numpy; reads `census2/`, writes nothing); `psi_star/v182/README.md`.
