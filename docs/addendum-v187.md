# Mock theta search: addendum v187 (the factor 4 is exact: at every root of unity the four functions (1, −1, 3; −, +; d = 1) are a sum over the negative indices of the single sum of v186, plus 4Ψ°V° at odd order and plus an explicit product Δ at even order; Observation M70 of v186 is proved; the terms of rate 0 of v185 are these two products and one saddle of volume 0; and the growth of the coefficients of the leading series reproduces them)

Session of 8 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v186.md`. Task: why is the term of rate 0 of d437 four times the product Ψ°V° (Observation M71 of v186, where the factor 4 was found in the mean and had a heuristic derivation only)?

**Independent check** (Claude Opus, 8 Dec 2026, `psi_star/v187/check_v187.py`, own code; nothing from `roots.py` or `partner.py`; the reference for φ is my own double sum of Theorems 156 and 184 in `psi_star/v184/check_v184.py`; 49 seconds). **Lemma P183**: (a) by the recurrences at q = 0.3 + 0.2i (i ≤ 8, e = −5, …, 5); (b) at four roots each of order 5, 7, 9, 15, 41 for −2N ≤ m < N, with (−ζ;ζ)_{N−1} = 1 and V_e° + V_{−e}° = 1; (c) for N = 4, …, 100. **Theorem 193**: the three forms against the double sum for d437, d457, d477, d497 at 35 roots (every root of order 1, 3, 5, 7, 9, 15, four of order 41 and 99), largest relative difference below 10⁻³⁸; the formula for α_n at three roots. **Theorem 194**: against the double sum at 37 roots of order 2 to 100, below 10⁻³⁸, Δ_{−e} = −Δ_e, the formula for κ_k at three roots, and |Δ/φ| = 0.108, 3.73·10⁻⁵, 2.31·10⁻¹¹, 4.34·10⁻²⁴. **Observation M72**: the table of §4 to every printed digit (N = 40 to 6402); the radial limit of Ψ at the seven roots of even order (Richardson in t, eight steps) agrees with 2Σ(−1)ⁱ(−ζ;ζ)ᵢ to 6.7·10⁻²⁰; the mean of (−1)^{(e+1)/2}Δ_e/(2NΨ(ζ)) is 0.999911 − 0.000419i. **Observation M73**: my own fit of the leading series (26 coefficients, odd N = 1001, …, 3501, values by Theorem 193 at 130 digits): residual 3.6·10⁻⁵⁷, c₀ equal to the constant of the edge term of v184 to 10⁻⁴², the same at even N, c₁/c₀ = 1.9755528 − 1.8451091i; cut at the smallest term (below 0.0011·N^{1/2}); the frequency analysis in both windows reproduces A₀, A₁₁, A₉, |A₃|, A₈ of both tables for the four functions to the printed digits, |T/(4Ψ°V°)| between 0.815 and 1.29 and |T/Δ| between 0.958 and 1.04. **Observation M74**: 2πiX₁/τ₁ and 2πiX₂/τ₂ from c_k, c_{k+1} reproduce the first two columns of the table of §6. The proofs of Lemma P183 and Theorems 193, 194 were read. No gap. This settles the caveat of my check of v186: the single quotients there depended on a smooth fit with too few coefficients; with 26 coefficients from N ≥ 1001 and the cut at the smallest term the remainders are as stated. Slips of my own (in `docs/checking-pitfalls.md`): a call of my double sum reset the working precision of python-flint to 53 bits, so the forms were first compared at 10⁻¹⁴; an unscaled least-squares fit in N^{−k} was singular at 170 digits.

**Stress test (round 22)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v22_neon.md`, standalone script `psi_star/v188/stress_v22_neon.py`): nothing violated, no gap in any proof. **Lemma P183** **extended**: (a) `i ≤ 12, e = −7..7` (`4.4·10⁻⁶¹`), (b) odd roots (`2.0·10⁻⁵⁵`), (c) **even `N = 2..150`** (`2.1·10⁻⁵⁸`); **Theorems 193 and 194** verified across `35` odd and `41` even roots (`0.00` relative error, `|Δ/φ| ∈ [0.108, 4.34·10⁻²⁴]`); **Observation M72** verified (`Δ₋₁` table `N = 40..6402`, `7` even roots `Ψ` radial limit `6.7·10⁻²⁰`, mean `Δ/(2N Ψ) = 0.999911 − 0.000419i`); **Observation M73** verified (26-coeff fit `res 3.6·10⁻⁵⁷`, `c₀` err `4.5·10⁻⁴³`, `max |r|/√N`: odd `1.87 < 2`, even `4.56 < 5`); **Observation M74** verified (`k = 18`: `2πi X₁/τ₁ = [0.9979, 0.9975, 0.9974, 0.9973]`, `2πi X₂/τ₂ = [−0.996, −0.996, −1.043, −1.138]`).

Labels: **proved**, **proved, given …**, **verified** (numerically, no proof), **derivation**, **interpretation**, **from memory**.

Notation of v186. (−q)_m = (−q; q)_m, a_m = (−1)^m q^{m(m+1)/2}/(−q)_m, c_n(e) = (−1)^n q^{n² + (e+1)n/2}/(1 + q^n) for odd e, V_e^{(m)} = 1 + 2·Σ_{n=1}^{m} c_n(e), and f_e = Σ_{m≥0} a_m V_e^{(m)} for e = −1, 1, 3, 5 (d437, d457, d477, d497; Theorem 192 of v186). Ψ = Σ_{m≥0} a_m is Rogers' false theta function. φ(ζ) is the radial limit of f_e at a root of unity ζ; it is the finite double sum of Theorem 156 of v165 (order N odd) or of Theorem 184 of v179 (N even), written out in the notation of v184. At a primitive root ζ of odd order N,

    Ψ°(ζ) = (2/3)·Σ_{0≤m<N} a_m(ζ),        V_e°(ζ) = 1 + Σ_{r=1}^{N} c_r(e)(ζ)

as in v186. For N = 2M even, P(i) = (−ζ; ζ)_i. e(x) = e^{2πix}, w = e^{iπ/4}. "Rate 0" means: no exponential growth in N.

---

## 0. Summary

1. **Lemma P183 (the single sum on all integers; proved; §1).** Continue a_m and V_e^{(m)} to all integers m by the recurrences a_m = −a_{m−1}·q^m/(1 + q^m) and V_e^{(m)} − V_e^{(m−1)} = 2c_m(e). Then for i ≥ 0

       a_{−1−i} = −2·(−1)^i·(−q)_i,        V_e^{(−1−i)} = 1 − V_{−e}^{(i)}.

   At a primitive root ζ of odd order N: a_{m+N} = −a_m/2 and V_e^{(m+N)} − V_e° = −(V_e^{(m)} − V_e°) for all integers m, (−ζ; ζ)_{N−1} = 1 and V_e° + V_{−e}° = 1. At a primitive root of even order N = 2M: a_m = 0 for m < −M, and |(−ζ; ζ)_{M−1}|² = M; for ζ = e(−1/N), (−ζ; ζ)_{M−1} = M^{1/2}·e(−(M−1)/8).
2. **Theorem 193 (the roots of odd order; proved, given Theorem 156 of v165; §2).** For a primitive root ζ of odd order N

       φ(ζ) = 2·Σ_{0≤m<N} a_m V_e^{(m)} − 2Ψ°V_e° = Σ_{−N≤m<0} a_m V_e^{(m)} + 4Ψ°V_e°,

   all at q = ζ. The first form is the formula of Observation M70 of v186, which is proved by this. The sum in the second form is 2·Σ_{0≤i<N} (−1)^i (−ζ; ζ)_i·(V_{−e}^{(i)} − 1).
3. **Theorem 194 (the roots of even order; proved, given Theorem 184 of v179; §3).** For a primitive root ζ of even order N = 2M

       φ(ζ) = −Σ_{−M≤m<0} a_m V_e^{(m)} + Δ_e,        Δ_e = 4·(−1)^{M+(e−1)/2}·(−ζ; ζ)_{M−1}·Σ_{0≤i<M} (−ζ; ζ)_i,

   and Δ_{−e} = −Δ_e. The sum is the sum over all negative indices, because a_m(ζ) = 0 below −M.
4. **The answer.** The factor 4 is exact. The sum over the N indices below 0 carries the growing term, and what Theorem 193 adds to it is 4Ψ°V_e° exactly: 4 = 6 − 2, where −2 is the coefficient in the formula of v186 and 6Ψ°V_e° is the difference between twice the sum over 0 ≤ m < N and the sum over −N ≤ m < 0 (§2). At even order the place of 4Ψ°V_e° is taken by Δ_e, a product of two finite sums of the products (−ζ; ζ)_i.
5. **Observation M72 (the size of Δ, and the false theta function at even order; verified here; proved in part: the value of Ψ is Theorem 199 of v191, its size Corollary 54 of v193; the statements about Δ at even order are Corollary 144 of v277; §4).** At ζ = e(−1/N), N = 2M:

       Δ₋₁ = −2w·N^{3/2}·e^{iπN/3}·(1 + o(1))

   (to 0.0004 at N = 6400; within 0.12 from N = 40 on). This is the constant Z = −2e^{iπ/4} of Observation M69 of v185 at even N. The radial limit of Ψ at a root of even order is Ψ(ζ) = 2·Σ_{i<M} (−1)^i (−ζ; ζ)_i (a derivation here, to 10⁻¹⁹ at seven roots; proved in v191, Theorem 199), and Δ_e = (−1)^{(e+1)/2}·2N·Ψ(ζ)·(1 + O(N^{−1/2})) at e(−1/N). At odd N, 4Ψ°V_e° = −(−1)^{(e+1)/2}·2N·Ψ°·(1 + O(N^{−1/2})). So in both cases the term is ±2N times the value of the false theta function at the same root.
6. **Observation M73 (all terms of rate 0 down to the order N; verified; §5).** Let G_e(N) = N^{1/2}e^{λ₁N}·Σ_k c_k N^{−k} be the leading term with its power series, cut at its smallest term (λ₁ = 0.1500365 + 4.3928584i, the Weeks rate; the same coefficients at even and odd N). At ζ = e(−1/N), for the four functions,

       φ = G_e(N) + T₁ + e^{iπe/4}·N·e^{35πiN/24} + r,        T₁ = 4V_e°·(Ψ° − 2/3) for N odd,   T₁ = Δ_e for N even,

   with |r| < 2N^{1/2} for odd N = 145, …, 239 and |r| < 5N^{1/2} for even N = 144, …, 238. The term with N is that of the saddle (x₁, x₂) = ((−1 − i)/2, i) of volume 0, with the exponent 35πi/24; at odd N it is 3/2 times what the formula of v184 gives for this saddle, at even N that formula gives 0, and the second saddle of volume 0, ((−1 + i)/2, −i), does not appear at all. So T/(4Ψ°V_e°) = 1 + O(N^{−1/2}) at odd N, with the two corrections −(8/3)V_e° and e^{iπe/4}·N·e^{35πiN/24}: the scatter between 0.66 and 1.56 of v186.
7. **Observation M74 (the series knows the terms of rate 0; verified; §6).** The coefficients of G grow like

       2πi·c_k ≈ τ₁·Γ(k+1)/A₁^{k+1} − τ₂·Γ(k+½)/A₂^{k+½},        A₁ = λ₁ − 4πi/3,   A₂ = λ₁ − 35πi/24

   (|A₁| = 0.2533, |A₂| = 0.2410), where τ₁N^{3/2}e^{4πiN/3} is the leading form of Δ_e, τ₁ = −(−1)^{(e+1)/2}·2w, and τ₂Ne^{35πiN/24} is the term of the saddle, τ₂ = e^{iπe/4}: the first constant to 1 percent, the second to between 3 and 30 percent (k = 10, …, 19, four functions). The exponents of the two terms of rate 0 are the two singularities nearest to λ₁. The amplitude of the first is that of the term at even N; at odd N the term is one third of it.

---

## 1. The single sum on all integers

**Lemma P183 (proved).** The statements of §0 item 1.

*Proof.* (a) For m ≥ 1 the two recurrences hold by the definitions. Downwards, a_{m−1} = −a_m(1 + q^m)/q^m gives a_{−1} = −2a₀ = −2 and a_{−1−i} = −a_{−i}(1 + q^{−i})q^{i} = −a_{−i}(1 + q^i), hence a_{−1−i} = −2(−1)^i(−q)_i. The term c_n(e) is defined for every integer n, with c₀ = 1/2 and c_{−k}(e) = (−1)^k q^{k² − (e+1)k/2}/(1 + q^{−k}) = (−1)^k q^{k² + (1−e)k/2}/(1 + q^k) = c_k(−e). So V_e^{(−1)} = 1 − 2c₀ = 0 and V_e^{(−1−i)} = −2·Σ_{k=1}^{i} c_k(−e) = 1 − V_{−e}^{(i)}.

(b) Let ζ be primitive of odd order N. No 1 + ζ^m vanishes, so both sequences are defined on all integers. The product of −ζ^m/(1 + ζ^m) over N consecutive m is (−1)^N ζ^{N(N+1)/2}/Π_{k=0}^{N−1}(1 + ζ^k) = −1/2, because Π_k (x − ζ^k) = x^N − 1 gives Π_k (1 + ζ^k) = 2. So a_{m+N} = −a_m/2, and (−ζ; ζ)_{N−1} = 2/(1 + ζ⁰) = 1. The exponent of c_{n+N} differs from that of c_n by 2nN + N² + (e+1)N/2, a multiple of N, so c_{n+N} = −c_n. Then V^{(m+N)} + V^{(m)} has the difference 2c_{m+N} + 2c_m = 0 from m − 1 to m: it is constant, equal to V^{(N)} + V^{(0)} = 2V_e°. At m = −1 − N: V_e^{(−1−N)} = 2V_e° − V_e^{(−1)} = 2V_e°, and by (a) V_e^{(−1−N)} = 1 − V_{−e}^{(N)} = 2 − 2V_{−e}°. So V_e° + V_{−e}° = 1.

(c) Let N = 2M. Then (−ζ; ζ)_i contains the factor 1 + ζ^M = 0 for i ≥ M, so a_{−1−i}(ζ) = 0 for i ≥ M. The factors 1 + ζ^k and 1 + ζ^{N−k} are complex conjugates, so |(−ζ; ζ)_{M−1}|² = Π_{k≠0,M} (1 + ζ^k), and Π_{k≠0,M} (x − ζ^k) = (x^N − 1)/(x² − 1) = 1 + x² + … + x^{N−2} is M at x = −1. For ζ = e(−1/N): 1 + ζ^k = ζ^{k/2}·2cos(πk/N) with a positive cosine for k < M, so the product is M^{1/2}·e(−M(M−1)/(4N)) = M^{1/2}e(−(M−1)/8). ∎

*Remarks.* (1) V_e° + V_{−e}° = 1 is the reason why V₋₁° ≈ −N/2 and V₁° ≈ +N/2 in v186. (2) The reflection m → N − 1 − m at odd order is the shift by N combined with (a): a_{N−1−i} = (−1)^i(−ζ; ζ)_i and V_e^{(N−1−i)} = 2V_e° − 1 + V_{−e}^{(i)}. (3) The passage to negative indices is the mirror of v182 in the variable m (there 1/(−q)_m with the coefficient 3 becomes (−q)_m with the coefficient 2; here the coefficient 1 becomes 0, and the series Σ (−1)^i(−q)_i(V_{−e}^{(i)} − 1) does not converge in the disc). The partner e ↔ −e pairs d437 with d457; −3 and −5 are not in the census.

*Check* (script, part 1): (a) at q = 0.3 + 0.2i for i ≤ 8 and e = −5, …, 5; (b) for N = 5, 7, 9, 15, 41, several roots, −2N ≤ m ≤ N; (c) for N = 4, …, 100.

---

## 2. The roots of odd order

**Theorem 193 (proved, given Theorem 156 of v165).** The statement of §0 item 2.

*Proof.* Let ζ be primitive of odd order N and A_N(z) = Σ_{r<N} (−z)^r ζ^{r(r+1)/2}/(−ζ; ζ)_r, so that A_N(1) = Σ_{m<N} a_m = (3/2)Ψ°. Multiplying the r-th term by 1 + ζ^r and shifting r, as in the proof of Lemma P181 of v185 but with the last term kept: A_N(z) + A_N(zζ) = 2 − zζ·(A_N(zζ) − (zζ)^{N−1}), where (−ζ; ζ)_{N−1} = 1 and ζ^{N(N−1)/2} = 1 were used. So

    A_N(z) = 2 + z^N − (1 + zζ)·A_N(zζ),        and at z = ζ^{−n}:   α_n = 3 − (1 + ζ^{1−n})·α_{n−1},   α_n = A_N(ζ^{−n}).

Put ρ_n = Ψ° − Σ_{m<n} a_m. Then α_n = 3·(−1)^n ζ^{−n(n−1)/2}(−ζ; ζ)_{n−1}·ρ_n for 1 ≤ n ≤ N − 1: for n = 1 both sides are 3 − 2α₀ = 3 − 3Ψ°, and the step is that of Lemma P182 of v186 with 3 in place of 2 (the product of the factor in front with a_{n−1} is −3).

In Theorem 156, the functions have s₁ = −1, s₂ = 1, g = 4/3 and the exponent (r² + r)/2 − rs + (3s² + es)/2, so the sum over r at fixed s is α_s, and

    φ = (4/3)·[α₀ + 3·Σ_{s=1}^{N−1} c_s(e)·ρ_s] = 2Ψ° + 4·Σ_{s=1}^{N−1} c_s(e)·ρ_s,

because (3s² + es)/2 − s(s−1)/2 = s² + (e+1)s/2 and (−ζ; ζ)_{s−1}/(−ζ; ζ)_s = 1/(1 + ζ^s). Now Σ_{s=1}^{N−1} c_s = V_e° − 1/2 (the term c_N is −1/2), and Σ_{s=1}^{N−1} c_s·Σ_{m<s} a_m = Σ_{m<N} a_m·(V^{(N−1)} − V^{(m)})/2 = (3/2)Ψ°V_e° − ½·Σ_{m<N} a_m V_e^{(m)}, since V^{(N−1)} = 2V_e°. Together: φ = 2Ψ° + 4Ψ°(V_e° − ½) − 6Ψ°V_e° + 2·Σ_{m<N} a_m V_e^{(m)}, the first form.

For the second form, Lemma P183 (b) gives a_{m−N} = −2a_m and V^{(m−N)} = 2V_e° − V^{(m)}, so

    Σ_{−N≤m<0} a_m V_e^{(m)} = Σ_{0≤m<N} (−2a_m)(2V_e° − V_e^{(m)}) = −6Ψ°V_e° + 2·Σ_{0≤m<N} a_m V_e^{(m)},

and φ = (Σ_{−N≤m<0} a_m V_e^{(m)} + 6Ψ°V_e°) − 2Ψ°V_e°. By Lemma P183 (a) the term with m = −1 − i is 2(−1)^i(−ζ; ζ)_i(V_{−e}^{(i)} − 1). ∎

*Check* (script, part 2): the three expressions against φ for the four functions at 96 roots (N = 1, 3, 5, 7, 9, 15, 41, 99), largest relative difference 10⁻³⁸; the formula for α_n at three roots.

**Remarks.** (1) *Three exact forms.* With B = Σ_{0≤m<N} a_m(V_e^{(m)} − V_e°): φ = 2B + Ψ°V_e° = 2·Σ_{0≤m<N} a_mV_e^{(m)} − 2Ψ°V_e° = Σ_{−N≤m<0} a_mV_e^{(m)} + 4Ψ°V_e°. The coefficient of Ψ°V_e° depends on the finite sum that it stands next to. The 4 belongs to the sum over the negative period, and Observation M73 says that this sum is the growing term up to terms of the order N. Its terms are the large products (−ζ; ζ)_i times partial sums V_{−e}^{(i)} − 1 that start at 0; in the sum over 0 ≤ m < N the same large products (at m = N − 1 − i) are multiplied by 2V_e° − 1 + V_{−e}^{(i)}, and the part with 2V_e° is the 6Ψ°V_e°. The heuristic of v186 said this; it is now an identity. (2) *As a regularised sum* (interpretation). In the negative direction a_m(V^{(m)} − V°) is multiplied by 2 from period to period and a_m by −2. With 1 + 2 + 4 + … = −1 and 1 − 2 + 4 − … = 1/3, the sum over all m < 0 is −Σ_{−N≤m<0} a_mV^{(m)} − 4Ψ°V°: at odd order φ is minus the regularised sum over the negative indices, and at even order (Theorem 194), where that sum is finite, φ is minus the sum plus Δ.

---

## 3. The roots of even order

**Theorem 194 (proved, given Theorem 184 of v179).** The statement of §0 item 3.

*Proof.* Let ζ be primitive of order N = 2M, P(i) = (−ζ; ζ)_i and K(z) = Σ_{i<M} (−z)^i P(i). With P(i) = (1 + ζ^i)P(i−1) and a shift of i,

    K(z) = 1 − z·[K(z) − (−z)^{M−1}P(M−1)] − zζ·[K(zζ) − (−zζ)^{M−1}P(M−1)],     so     (1 + z)·K(z) = 1 − zζ·K(zζ) − (−z)^M(1 + ζ^M)P(M−1) = 1 − zζ·K(zζ),

because ζ^M = −1. Put κ_k = K(ζ^{−k}) and R_k = Σ_{k≤i<M} (−1)^i P(i). Then κ_k = (−1)^k ζ^k R_k/P(k) for 0 ≤ k ≤ M − 1: it holds at k = 0, and (1 + ζ^{−k})κ_k = 1 − ζ^{1−k}κ_{k−1} = 1 + (−1)^k R_{k−1}/P(k−1) = (−1)^k R_k/P(k−1), and P(k−1)(1 + ζ^{−k}) = ζ^{−k}P(k). At k = M the relation reads 0 = 0, and κ_M = K(−1) = Σ_{i<M} P(i) directly.

In Theorem 184 the functions have the exponent Q♭(j, j′) = −jj′ + j′² − (e−1)j′/2 and the sign (−1)^j, so φ = 4·Σ_{j′=1}^{M} ζ^{j′² − (e−1)j′/2}P(j′−1)·I(j′) with I(j′) = Σ_{j=1}^{M} (−1)^j ζ^{−jj′}P(j−1) = −ζ^{−j′}κ_{j′}. For j′ < M this is −(−1)^{j′}R_{j′}/P(j′), and the term is −4c_{j′}(−e)R_{j′}, because P(j′−1)/P(j′) = 1/(1 + ζ^{j′}); for j′ = M it is I(M) = κ_M. So

    φ = −4·Σ_{k=1}^{M−1} c_k(−e)·R_k + 4·ζ^{M² − (e−1)M/2}·P(M−1)·Σ_{i<M} P(i).

Here 4·Σ_{k=1}^{M−1} c_k(−e)R_k = 4·Σ_{i<M} (−1)^i P(i)·Σ_{k=1}^{i} c_k(−e) = 2·Σ_{i<M} (−1)^i P(i)(V_{−e}^{(i)} − 1) = Σ_{−M≤m<0} a_m V_e^{(m)} by Lemma P183 (a), and ζ^{M²−(e−1)M/2} = (−1)^{M+(e−1)/2}. (e − 1)/2 and (−e − 1)/2 differ by the odd number e, so Δ_{−e} = −Δ_e. ∎

*Check* (script, part 3): against φ for the four functions at 84 roots (N = 2, 4, 6, 8, 10, 12, 20, 34, 100), largest relative difference 7·10⁻⁴⁰; the formula for κ_k at three roots. For d437 at e(−1/N): |Δ/φ| = 0.108, 3.7·10⁻⁵, 2.3·10⁻¹¹, 4.3·10⁻²⁴ at N = 40, 100, 200, 400.

**Remark.** Δ_e is the term j′ = M of the even form, the place where 1 + ζ^{j′} = 0. In the single sum it is the limit of the product of c_M, which has a pole there, with the tail R_M, which is empty. In v182 a function and its mirror agree to all orders at the roots of even order (Theorems 190, 191 there, for mirrors that converge in the disc); here the mirror does not converge in the disc, it ends at the roots of even order, and the relation holds with the right side Δ_e in place of 0 (**interpretation**: the two statements were not derived from one another).

---

## 4. The size of Δ

**Observation M72 (verified here; proved in part: the value of Ψ is Theorem 199 of v191, its size Corollary 54 of v193; the statements about Δ at even order are Corollary 144 of v277).** The statements of §0 item 5.

**Note (26 Dec 2026; from the Lean session, entered by Claude Fable 5.2): the clause at even order is now proved in Lean, with an exact formula, and Cohen's σ at e(−1/N) comes out of it.** At ζ = e(−1/N) with N = 2M even, let B = Σ_{i<M}(−1)^i(−ζ;ζ)_i (so Ψ(ζ) = 2B, Theorem 199 of v191), A = Σ_{i<M}(−ζ;ζ)_i and R = Σ_{k<M}∏_{j≤k}(−ζ^j/(1+ζ^j)). Then, exactly, Δ_e = (−1)^{(e+1)/2}·2N·(Ψ(ζ) − R) for odd e (`MockTheta.N77.n77_c9_Delta_eq`, `lean/MockTheta/N77C9Delta.lean`; from an identity for alternating sums of Pochhammer symbols at roots of unity, `QSeries.Identities.RootPochAlt.alt_sum_eq`, with Lemma P183 (c)), and R = 2/3 + O(N^{−1/2}) (`n77_c9_R_bound`). With the size of Ψ (Corollary 54 of v193) this gives the clause of Observation M72 at even N (`n77_c9_Delta_m1`, `n77_c9_Delta_rel`), and as a by-product A = (N/√2)·e(−N/48) + O(1), which in Cohen's function is **σ(e(−1/N)) = −√2·N·e(−N/48) + O(1) for even N** (`n77_c9_sigma_size`, `lean/MockTheta/N77C9M72.lean`; the reduction of the unsigned sum to σ, Σ_{i<M}(−ζ;ζ)_i = −σ(ζ)/2 at a primitive root ζ of even order 2M, is `QSeries.Identities.RootPochSum`; this identity is **Cohen's Remark 4.6**, H. Cohen, *q-identities for Maass waveforms*, Invent. Math. 91 (1988) 409–422, p. 421, stated there with the proof 'left to the reader' — L15, read by the research session from the page image; proofs of it are in print (S9, research session): J. Lovejoy, *Quantum q-series identities*, Hardy–Ramanujan J. 44 (2021), (1.13) with Proposition 1.1 (this one read from the text layer only), and J. Dousse, J. Lovejoy, *Bailey pairs and quantum q-series identities. I*, arXiv:2509.21230, (1.2) with Proposition 3.2 (page images)). Observation M72 is thereby proved in Lean except for its tables and numerical checks (`n77_c9_obsM72`). **Status of this note:** these statements are taken from the headers and the statements of the Lean files; the exact formula for Δ_e and the asymptotic of σ are not written out in an addendum and have not been read by the check instance. **In the literature** (reading request L15, research session, from the page images of Cohen, of Andrews–Dyson–Hickerson and of D. Zagier, *Quantum modular forms*, Clay Math. Proc. 11 (2010) 659–675): σ at roots of unity is defined as here, by the terminating second series; the asymptotic is **not printed** in these three papers. Cohen writes after his (20), p. 421, that he does not know whether the radial limit can be computed explicitly and believes that it can from the continued fraction of a/c; Zagier gives the values at denominators ≤ 4, the expansion at q = e^{−t}, and the transformation law of f(x) = q^{1/24}σ(q) of weight 1 on Γ₀(2) (his Proposition, (11)), with which a main term of the size of the denominator is consistent, but no main term with the phase e(∓N/48). So the statement above answers Cohen's question in the case a/c = −1/N, N even; An early printed source for σ itself, besides Cohen and Andrews–Dyson–Hickerson (L16, 27 Dec; research session, page images): Andrews, *Ramanujan's 'lost' notebook V. Euler's partition identity*, Adv. Math. 61 (1986) 156–164, whose function R(q) is σ and whose (1.6)_R is Cohen's second series. **Later work** (search request S9, research session, 26 Dec: forward citations of Cohen, Zagier, Bruggeman's *Quantum Maass forms*, Li–Ngo–Rhoades and Andrews–Dyson–Hickerson, 624 candidates, by abstracts; two candidates then read from page images): no size, asymptotic or evaluation of σ at e(±1/N) was found, and no answer to Cohen's question. The closest result is Dousse–Lovejoy, Proposition 3.2, (3.5): for q a primitive root of even order n, Σ_{k<n}(−q;q)_k = ¼·Σ_{k=−n}^{n−1} sgn(k)·Σ_{j=−k}^{k}(−1)^{k+j}q^{−k²+j(3j+1)/2} (with their convention Σ_{j=a}^{b} = −Σ_{j=b+1}^{a−1} for a > b), an exact formula for our A as a truncated indefinite theta sum; they give no asymptotic. Bettin–Drappeau (arXiv:1903.00457, limit laws for quantum modular forms) treats weight 0 on SL₂(ℤ) only and does not cover σ. So the asymptotic is 'not found in print', within the limits of an abstract search. **A proof on paper is now in `docs/addendum-v277.md`** (26 Dec; Theorem 309 and Corollary 144), by a third route: Cohen's sum is split at its middle, and it gives the expansion to all orders, σ(e(−1/N)) = −√2·N·e(−N/48 + 1/(24N)) + σ̂(2πi/N) with σ̂(t) = 2 − 2t + 5t² − …, so the O(1) above is 2 − (√2πi/12)·e(−N/48) + O(1/N). Numerically (research session, `psi_star/literature/check_cohen_roots.py`): |σ(e(−1/N)) + √2·N·e(−N/48)| lies between 1.29 and 2.33 for N = 8, 16, …, 1024.

`roots.py`, part 4, at ζ = e(−1/N) (−2w = −1.41421 − 1.41421i, −w/2 = −0.35355 − 0.35355i, −w/√2 = −0.5 − 0.5i):

| N | Δ₋₁·e^{−iπN/3}/N^{3/2} | (−1)^{M−1}e(−(M−1)/8)·e^{−iπN/3}·Σ_{i<M} P(i)/N | Σ_{i<M} (−1)^i P(i)·e^{−iπN/3}/N^{1/2} |
| --- | --- | --- | --- |
| 40 | −1.34225 − 1.45004i | −0.47456 − 0.51267i | −0.3784 − 0.3107i |
| 100 | −1.40159 − 1.39129i | −0.49554 − 0.49190i | −0.3695 − 0.3257i |
| 400 | −1.42008 − 1.41320i | −0.50208 − 0.49964i | −0.3617 − 0.3394i |
| 1600 | −1.41569 − 1.41398i | −0.50052 − 0.49992i | −0.3577 − 0.3464i |
| 6400 | −1.41458 − 1.41416i | −0.50013 − 0.49998i | −0.3556 − 0.3500i |
| 6402 | −1.41460 − 1.41427i | −0.50014 − 0.50002i | −0.3494 − 0.3536i |

So Σ_{i<M} (−ζ; ζ)_i, a sum of terms as large as e^{0.16N}, is of the size N/√2, and the alternating sum is of the size N^{1/2}/2.

*The false theta function at even order (a derivation here; proved in v191, Theorem 199).* By Lemma P181 of v185, Ψ = 1 − Σ_{j≥0} (−1)^j q^{j+1}(−q)_j in the disc. At a root of even order the terms with j ≥ M vanish, and the rest is 1 − ζK(ζ) = 2K(1) by the relation for K in §3. That the radial limit may be taken term by term is not proved here; it is Lemma P195 and Theorem 199 of v191. *Check*: the limit of Ψ(ζe^{−t}), extrapolated from t = 0.02/N², halved seven times, against 2·Σ_{i<M} (−1)^i P(i) at e(1/2), e(1/4), e(3/4), e(1/6), e(3/8), e(3/10), e(5/12): differences below 7·10⁻²⁰. With Theorem 193 (Ψ° = (2/3)·Σ_{i<N} (−1)^i(−ζ; ζ)_i by the reflection) both parities say: the value of Ψ at a root of unity is minus the (regularised) sum of a_m over the negative indices. Identities of this kind, a series that converges in the disc and a sum of products that ends at the roots, are known for other theta-like series (**from memory**: Zagier's strange identity for Σ (q; q)_n); whether this one for Σ (−1)^i(−q; q)_i is in the literature was not looked up.

*Δ against Ψ.* Part 5 of the script, N = 192, …, 238 even: the mean of Δ_e/(2NΨ(ζ)) is (−1)^{(e+1)/2}·(0.99991 − 0.00042i), with an oscillating part 0.045·e(N/3) that decays like N^{−1/2}. With Ψ(ζ) ≈ −w·N^{1/2}e^{iπN/3} at even N and Ψ° ≈ −(w/3)·N^{1/2}e^{iπN/3} at odd N (v186), and V_e° ≈ (−1)^{(e−1)/2}·N/2: the term is (−1)^{N+(e+1)/2}·2N·Ψ(ζ) to leading order, −2wN^{3/2}e^{iπN/3} at even N and (2/3)wN^{3/2}e^{iπN/3} at odd N for d437. These are the two constants of Observation M69 of v185, and their quotient −3 is the quotient of the two values of Ψ times the sign.

---

## 5. The terms of rate 0 down to the order N

**Observation M73 (verified).** The statements of §0 item 6.

*The leading term.* φ/(N^{1/2}e^{λ₁N}) at N = 1001, 1051, …, 3501 (odd; computed by Theorem 193 with 120 digits) is fitted by Σ_{k<26} c_k N^{−k}; the residual is 3·10⁻⁵⁷, c₀ agrees with the constant of the edge term of v184 to 30 digits, c₁/c₀ = 1.975553 − 1.845109i for d437, and the formula of v184 gives the same c₀ at even and odd N. G_e(N) is the sum of the terms k < k*, with k* the index of the smallest term among the first 24; that term is the error estimate, below 0.0011·N^{1/2} for N = 97, …, 239. A fit with 5 coefficients on N = 241, …, 441, as in v185 and v186, is not accurate enough to see the terms of the order N.

*The analysis.* T = φ − G_e. For 24 consecutive N of one parity, the values are written as Σ_{j<24} A_j·e(jN/48); for one parity the frequencies j and j + 24 cannot be told apart. N odd, window N = 193, …, 239, for (T − 4Ψ°V_e°)/N:

| | A₀ | −(8/3)V_e°/N (mean) | A₁₁ | (3/2)·(term of v184 for ρ = (0, 1))/(N e(11N/48)) | largest other A_j, except A₃, A₈ | max of the modulus of r/N^{1/2} |
| --- | --- | --- | --- | --- | --- | --- |
| d437 | 1.319 + 0.024i | 4/3 | −0.7031 + 0.7066i | −0.7071 + 0.7071i | 0.004 | 0.94 |
| d457 | −1.353 + 0.023i | −4/3 | −0.7113 − 0.7078i | −0.7071 − 0.7071i | 0.005 | 0.96 |
| d477 | 1.307 + 0.040i | 4/3 | 0.7236 − 0.7060i | 0.7071 − 0.7071i | 0.006 | 1.38 |
| d497 | −1.368 + 0.041i | −4/3 | 0.6895 + 0.7502i | 0.7071 + 0.7071i | 0.009 | 1.87 |

A₃, of the modulus 0.13, comes from the part of V_e° with e(N/16) and is removed with −(8/3)V_e°; A₈ = 0.024 + 0.025i is of the order N^{−1/2}: the remainder r contains (w/2)·N^{1/2}e^{iπN/3} (to 0.06), which is −3/2 times the leading part of Ψ°. For odd N, e(11N/48) = −e^{35πiN/24}, so A₁₁ = −e^{iπe/4}. The quotient T/(4Ψ°V_e°) has moduli between 0.81 and 1.29 in this window and between 0.74 and 1.45 at N = 97, …, 143.

N even, window N = 192, …, 238, for (T − Δ_e)/N:

| | A₁₁ | e^{iπe/4} | A₀ | A₉ | largest other A_j, except A₈ | max of the modulus of r/N^{1/2} | moduli of T/Δ_e |
| --- | --- | --- | --- | --- | --- | --- | --- |
| d437 | 0.7015 − 0.7050i | 0.7071 − 0.7071i | 0.020 − 0.021i | −0.140 − 0.132i | 0.003 | 3.79 | 0.96 to 1.04 |
| d457 | 0.7132 + 0.7072i | 0.7071 + 0.7071i | 0.025 − 0.027i | 0.140 + 0.133i | 0.005 | 3.81 | 0.96 to 1.04 |
| d477 | −0.7245 + 0.7075i | −0.7071 + 0.7071i | 0.032 − 0.037i | −0.140 − 0.132i | 0.006 | 4.23 | 0.96 to 1.04 |
| d497 | −0.6879 − 0.7501i | −0.7071 − 0.7071i | 0.042 − 0.047i | 0.142 + 0.133i | 0.008 | 4.56 | 0.96 to 1.04 |

A₉ decays like N^{−1/2} (0.26, 0.22, 0.19 in the three windows): a term of about 2.8·N^{1/2}·e(9N/48) at even N, which is in r.

*What the terms are.* (1) 4Ψ°V_e° and Δ_e: exact, Theorems 193 and 194. (2) −(8/3)V_e° at odd N (**derivation**): the end m = −N of the negative period. There a_{−N+j} = −2a_j decays like 2^{−j} and V^{(−N+j)} = 2V_e° − V^{(j)}, so this end of the sum contributes −4V_e°·Σ_j a_j ≈ −4V_e°·(2/3). With (1): T₁ = 4V_e°(Ψ° − 2/3), four times V_e° times the part of Ψ° that oscillates. At even N the sum ends at m = −M with a_m = 0 and has no such term (A₀ is of the order N^{−1/2}). (3) e^{iπe/4}·N·e^{35πiN/24}: found by the analysis, the same at both parities. The class has two saddles of volume 0 (v185): (x₁, x₂) = ((−1 + i)/2, −i) with the exponent 11πi/24 and ρ = (1, 0), at the indices (5N/8, N/4), and ((−1 − i)/2, i) with 35πi/24 and ρ = (0, 1), at (3N/8, 3N/4). The formula of Observation M63 of v184 gives terms of the modulus (2/3)·N for both at odd N (for d437: (−0.4714 − 0.4714i)·N·e(11N/48) for the first and (−0.4714 + 0.4714i)·N·e(11N/48) for the second), and 0 for both at even N and h = 1. What is observed is 3/2 times the second at odd N, the same quantity at even N, and nothing of the first. The factor e^{iπe/4} is x₂^{e/2} with x₂ = i; it is the constant G of the saddle, so the saddle stands with the weight 1 in units of G, as the two golden saddles of d3711 in v188.

---

## 6. The growth of the coefficients

**Observation M74 (verified).** The statement of §0 item 7.

A term e^{−AN}N^{β} next to a series Σ c_k N^{−k} corresponds to a singularity of its Borel transform at A and to a growth c_k ∝ Γ(k + β)/A^{k+β}. Relative to G = N^{1/2}e^{λ₁N}·Σ c_kN^{−k}, the term N^{3/2}e^{4πiN/3} has A₁ = λ₁ − 4πi/3 = 0.15004 + 0.20407i and β = 1, and N·e^{35πiN/24} has A₂ = λ₁ − 35πi/24 = 0.15004 − 0.18863i and β = ½. (N is an integer, so exponents count modulo 2πi; for even N, e^{iπN/3} = e^{4πiN/3}, for odd N it is the negative.) The two unknowns X₁, X₂ in c_k = X₁Γ(k+1)/A₁^{k+1} + X₂Γ(k+½)/A₂^{k+½} (principal value of the square root) are solved from c_k and c_{k+1}:

| | 2πiX₁/τ₁ at k = 10, 12, 14, 16, 18 | 2πiX₂/τ₂ at k = 10, 12, 14, 16, 18 | with corrections 1/k, least squares over k = 8, …, 19 |
| --- | --- | --- | --- |
| d437 | 0.9967, 0.9952, 0.9960, 0.9973, 0.9979 | −0.988, −0.989, −0.979, −0.988, −0.996 | 1.014, −1.118 |
| d457 | 0.9956, 0.9951, 0.9964, 0.9972, 0.9975 | −0.993, −1.004, −1.004, −1.000, −0.996 | 1.010, −1.016 |
| d477 | 0.9945, 0.9956, 0.9964, 0.9972, 0.9974 | −1.092, −1.063, −1.061, −1.054, −1.043 | 1.009, −0.916 |
| d497 | 0.9960, 0.9950, 0.9967, 0.9972, 0.9973 | −1.240, −1.204, −1.168, −1.145, −1.138 | 1.014, −1.032 |

(real parts; the imaginary parts are below 0.006 in the first column and below 0.11 in the others), with τ₁ = −(−1)^{(e+1)/2}·2w and τ₂ = e^{iπe/4}. So the series of the growing term determines the two terms of rate 0: their exponents (the two nearest singularities, at the distances 0.2410 and 0.2533; the quotient c_{k+1}/((k+1)c_k) has the mean modulus 4.1 = 1/0.241 and oscillates with a period of about 3 in k, the interference of the two), their powers of N, and their constants up to a factor: 1 for Δ_e at even N, 1/3 for 4Ψ°V_e° at odd N, and −1 for the saddle at both parities (the sign depends on the branch of the square root). In v188 (§5) these are restated with the coefficient of the neighbour at the nearer of its two exponents, λ′ and λ′ + iπ: 3/2 for the product and −1 for the saddle, and −1 again in the two cases of d3711. This is the pattern of resurgence (**interpretation**; **from memory**: the coefficients of a divergent series at one saddle grow with the neighbouring saddles as amplitudes, with integers as Stokes constants). Here one of the two neighbours is not a saddle of the list of v184 but the product of a false theta value and a divisor sum.

---

## 7. Remarks, what did not work, open questions

1. **For the earlier addenda.** Observation M70 of v186 is a theorem now, with the theorem of v165 for the finite sum as its only input. The constants of Observation M69 of v185, Z = (2/3)w and −2w, are the leading forms of 4Ψ°V₋₁° and Δ₋₁. The statement of v186 that the term is 4Ψ°V° "in the mean" becomes: exactly 4Ψ°V° next to the sum over the negative period, and next to the leading series with the corrections of Observation M73. Nothing in v184 to v186 changes, except that the formula of Observation M63 of v184 is seen not to describe the saddles of volume 0 of this class (§5).
2. **The size.** All of this concerns terms below the leading one by e^{−0.15N}. They are visible because the theorems give φ and the finite sums exactly, and the series of G to its smallest term.
3. **What did not work.**

   | what was tried | test and outcome | what it means |
   | --- | --- | --- |
   | Splitting the sum of v186 at the middle index h = (N−1)/2, with separate terms for m ≤ h, for the index h (a_h = (−1)^h e(−(N²−1)/(16N)), of modulus 1) and for m > h | the identity is exact, but (T − 4Ψ°V°)/N has no part with the frequency 9/48 of a_h (below 0.004) | the middle index is not the source of a term; the split by periods (Theorem 193) is the right one |
   | The two saddles of volume 0 with the formula of v184 and the weight 1 | their sum is −(2√2/3)·N·e(11N/48) at odd N and 0 at even N; observed for d437: (−0.703 + 0.707i)·N·e(11N/48) at odd N and (0.70 − 0.71i)·N·e(11N/48) at even N | only one of the two appears, with the weight 3/2 at odd N |
   | The smooth part of φ/leading from 5 coefficients fitted on N = 241, …, 441 | the remainder of the sum over the mirrored half, divided by N, has moduli between 0.25 and 4.1 with no pattern for N ≤ 113 and is meaningless from N = 201 on | the coefficients grow like k!·4.1^k; 26 coefficients from N ≥ 1001 and the cut at the smallest term are needed |
   | Δ_e as 4N times the alternating sum, exactly | Δ₋₁/(N·Σ (−1)^i P(i)) = 4.00 + 0.55i, 4.22 − 0.22i, 3.56 − 0.02i at N = 40, 42, 44 | only the leading order; the exact Δ_e has the sum without signs |
   | The model c_k = X₁Γ(k−1)/A₁^{k−1} + X₂Γ(k−½)/A₂^{k−½} | X₁ grows like k² | the powers are Γ(k+1) and Γ(k+½): the terms are larger than G by N and N^{1/2}, not smaller |

4. **Open.** (a) A check by the second instance. (b) A proof of the radial limit of Ψ at even order (the term-by-term limit of §4), and a look into the literature for this identity and for Theorem 192 (sums of tails). (c) The asymptotic formulas for Ψ°, V_e°, Σ_{i<M} P(i) and Δ_e (expected from Gauss sums; not derived). (d) Why the saddle ((−1 − i)/2, i) appears with the weight 3/2 at odd N and the other one not; a contour argument, still missing since v184, would have to give this, and the terms 4Ψ°V_e° and Δ_e, which are not saddles. (e) Observation M74 with more coefficients and with the next corrections (the method of v188, fast values and a joint fit, applies); whether the series of the terms of rate 0 are in turn seen in c_k. The same test for a function with a leading saddle in two variables is in v188: for d3711 the amplitudes are 2G_σ to 2·10⁻⁶ and −1 times the whole leading series to 2·10⁻⁵. (f) The terms of the order N^{1/2}. (g) The roots e(−h/N) with h > 1. (h) The other twelve functions with a = 1 and s₁ = −1 (v186 §1, remark), and d681, which has a term of rate 0 without a sign.

## Scripts

`psi_star/v187/roots.py` with `run_log.txt` (33 checks, about one minute); `psi_star/v187/README.md`. The script uses `psi_star/v184/partner.py`.
