# Mock theta search: addendum v186 (the classical objects inside d437: the four functions (1, −1, 3; −, +; d = 1) are Rogers' false theta function with its m-th term weighted by the m-th partial sum of a divisor series; there is no mock theta function in them; at the roots of odd order the false theta function is of the size N^{1/2} and the divisor series of the size N, and the term of rate 0 of v185 is four times their product)

Session of 8 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v185.md`. Task: is the sum V₀ of Lerch type in the decomposition of d437 (Lemma P181 of v185) a known mock or modular object?

**Independent check** (Claude Opus, 8 Dec 2026, `psi_star/v186/check_v186.py`, own code from the text; nothing from `falsetheta.py` or `partner.py`, uses my `../v184/check_v184.py`; 64 seconds). **Lemma P182** for n = 1 to 8 as exact Laurent series; **Theorem 192** for d437, d457, d477, d497 to q¹⁵⁹; Ψ = Σa_m = Σq^{n(3n+1)/2}(1 − q^{2n+1}) = q^{−1/24}Σψ(k)q^{k²/24} to q¹⁵⁹; both formulas for V₋₁ to q¹⁵⁹, its first coefficients, the rule at odd N, and the count of sums of consecutive integers (M < 80). **Observation M70**: a_{m+N} = −a_m/2 and c_{n+N} = −c_n; the closed form against 40 periods of the series (N = 7, 15) and against φ of the four functions at N = 7, 15, 41, 99 and h = 1, 2 (3.7·10⁻⁴⁰); the two formulas for Ψ° to 10⁻³³; the radial limits at e(−1/7), extrapolated to 9·10⁻⁷ and 3.2·10⁻⁵. **Observation M71**: the table of Ψ°, V₋₁°, V₁° to its last digits, and |Ψ° + (1/3)e^{iπ/4}N^{1/2}e^{iπN/3} − 2/3| ≤ 3.6·10⁻³ at N = 801 to 1605. The proofs were read (Lemma P182 by induction, Theorem 192, §2 (b), the algebra of M70). No gap. One difference of detail in M71: with my own smooth fit (as in v185) the quotients T/(4Ψ°V°) have the means 1.033 + 0.013i (d437) and 1.025 + 0.042i (d457), against 1.006 + 0.026i and 0.995 + 0.049i, and the single values differ from the table by up to 0.4 at N = 105, 113; they move by 0.1 between fits with 6 and 8 coefficients, and fits with 12 or more coefficients over 200 ≤ N ≤ 800 give nonsense at N ≈ 100 (the series is asymptotic). So the scatter of the single values at the upper end of the table is partly from the fit and not only from further terms of rate 0; "4Ψ°V° in the mean" holds within 0.035.

**Stress test (round 22)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v22_neon.md`, standalone script `psi_star/v188/stress_v22_neon.py`): nothing violated, no gap in any proof. **Lemma P182** **extended to `n = 1..12` below `q²⁰⁰`** and **Theorem 192** **extended to `q³⁰⁰`** (all `4` functions, `Ψ`, `V₋₁`, consecutive-integer sums `M < 150`); **Observation M70** verified (`φ` match `0.00`, two `Ψ°` formulas `1.11·10⁻⁵²`, 40-period sum, `e(−1/7)` extrapolations `9.3·10⁻⁷ / 3.2·10⁻⁵`); **Observation M71** **extended to `N = 3201..3205`** (`|Ψ° − asymp| ≤ 3.52·10⁻³` for `N ≤ 1605`, `≤ 1.65·10⁻³` for `N = 3201..3205`; mean `T/(4 Ψ° V°) = 1.033 + 0.013i` for `d437`, `1.025 + 0.042i` for `d457`).

Labels: **proved**, **verified** (numerically, no proof), **derivation**, **classical**, **from memory**, **interpretation**, **heuristic**.

Notation. (−q)_m = (−q; q)_m. A(z) = Σ_{m≥0} (−z)^m q^{m(m+1)/2}/(−q)_m as in Lemma P181 of v185, and a_m = (−1)^m q^{m(m+1)/2}/(−q)_m is its term at z = 1. The four functions are f_e = Σ (−1)^m q^{(m²+m)/2 − mn + (3n²+en)/2}/((−q)_m(−q)_n) for e = −1, 1, 3, 5: d437, d457, d477, d497, the members with d = 1 of the class (1, −1, 3; −, +). For e odd,

    V_e^{(m)}(q) = 1 + 2·Σ_{n=1}^{m} (−1)^n q^{n² + (e+1)n/2}/(1 + q^n),        V_e = lim_{m→∞} V_e^{(m)},

and V₀ of v185 is V₋₁. φ(h/N) is the radial limit of v184. e(x) = e^{2πix}.

---

## 0. Summary

1. **Lemma P182 (a tail of the false theta series; proved; §1).** For n ≥ 1 and |q| < 1: A(q^{−n}) = 2·(−1)^n·q^{−n(n−1)/2}·(−q)_{n−1}·Σ_{m≥n} a_m.
2. **Theorem 192 (a single sum; proved; §1).** f_e = Σ_{m≥0} a_m·V_e^{(m)}: the series Σ a_m with its m-th term multiplied by the m-th partial sum of V_e.
3. **The two ingredients (§2).** (a) Σ_{m≥0} a_m = Ψ(q) := Σ_{n≥0} q^{n(3n+1)/2}(1 − q^{2n+1}) = q^{−1/24}·Σ_{k≥1} ψ(k)q^{k²/24}, with ψ the odd character modulo 6 (ψ(1) = 1, ψ(5) = −1): Rogers' false theta function with the pentagonal exponents (**classical, from memory** here; verified to q^159; it is a special case of the Rogers–Fine identity, written out as Lemma P200 of v193). It is Euler's series for (q)_∞ with the signs changed so that they alternate. (b) **(proved)** V₋₁ = 1 + 2·Σ_{N≥1} q^N·Σ_{n | N, n ≤ √N} (−1)^{N/n}, a signed count of the divisors below the square root, and V₋₁ = (1 + θ₄)/2 + 2L(q²) − L(q) + 2·Σ_{n≥1} (−1)^{n+1} q^{n(n+1)}/(1 − q^{2n}) with L = Σ d(N)q^N and θ₄ = Σ_{n∈ℤ} (−1)^n q^{n²}; the coefficient of Q^M in the last sum (Q = q²) counts the ways to write M as a sum of consecutive positive integers, odd length minus even length.
4. **The answer.** V₀ is not a mock theta function and not a modular form. It is a Lambert series of divisor type, cut in half by the condition n ≤ √N. What the four functions contain is a false theta function, not a mock theta function. The shape of Theorem 192, a theta-like series weighted by partial sums of a divisor series, is that of the "sums of tails" identities (**from memory**: Zagier's strange identity; Andrews, Jiménez-Urroz and Ono), in which also a false theta function of weight ½ and the divisor function meet; no identification with one of those identities was made.
5. **Observation M70 (the values at the roots of odd order; proved in part: the algebra proved here, the equality with φ proved in v187, Theorem 193, given Theorem 156 of v165; §3).** For N odd and ζ a primitive N-th root of unity, the series of Theorem 192 converges at q = ζ, and its sum is

       −2·Ψ°(ζ)·V_e°(ζ) + 2·Σ_{m<N} a_m(ζ)·V_e^{(m)}(ζ),        Ψ°(ζ) = (2/3)·Σ_{m<N} a_m(ζ),     V_e°(ζ) = 1 + Σ_{r=1}^{N} (−1)^r ζ^{r² + (e+1)r/2}/(1 + ζ^r).

   It equals φ (Theorem 193 of v187; here checked for the four functions, N = 7, 15, 41, 99, to 10⁻³⁸). Ψ°(ζ) and V_e°(ζ) are the radial limits of Ψ and V_e (a derivation here, checked at e(−1/7); proved in v191, Theorem 200 and Lemma P197 there).
6. **Observation M71 (sizes, and the term of rate 0; verified here; proved in part: the size of Ψ° is Corollary 54 of v193; §4).** At ζ = e(−1/N), N odd:

       Ψ°(ζ) = −(1/3)·e^{iπ/4}·N^{1/2}·e^{iπN/3} + 2/3 + o(1),        V₋₁°(ζ) ≈ −N/2,        V₁°(ζ) ≈ +N/2

   (the first to 4·10⁻³ at N = 801, …, 1605; the second and third within 0.03·N there, with corrections that decay slowly). The term of rate 0 of d437 and d457 (Observation M69 of v185: T = Z·N^{3/2}e^{iπN/3}, Z = ±(2/3)e^{iπ/4} at odd N) is, in the mean over N = 41, 49, …, 113, equal to 4·Ψ°(ζ)·V_e°(ζ): the quotients have the means 1.006 + 0.026i and 0.995 + 0.049i, single values between 0.66 and 1.56. This gives the constant: 4·(−1/3)·(∓1/2) = ±2/3; the power 3/2 is ½ + 1; the phase e^{iπN/3} is that of Ψ°; and the opposite signs of d437 and d457 are those of V₋₁° and V₁°. The factor 4 has a heuristic derivation here (§4); it is exact next to the sum over the negative indices (Theorem 193 of v187), and v187 gives the corrections of the relative order N^{−1/2} that make the single quotients scatter (Observation M73 there).

---

## 1. The single sum

**Lemma P182 (proved).** The statement of §0 item 1.

*Proof.* Let R_n = Σ_{m≥n} a_m, so that R_n = R_{n−1} − a_{n−1}. By the relation A(z) = 2 − (1 + zq)·A(zq) (proof of Lemma P181 of v185), A(q^{−1}) = 2 − 2A(1) = 2(1 − R₀) = −2R₁, because a₀ = 1; this is the case n = 1. If the statement holds for n − 1, then

    A(q^{−n}) = 2 − (1 + q^{1−n})·A(q^{1−n}) = 2 + 2(−1)^n q^{1−n}(1 + q^{n−1})·q^{−(n−1)(n−2)/2}(−q)_{n−2}·R_{n−1} = 2 + 2(−1)^n q^{−n(n−1)/2}(−q)_{n−1}·R_{n−1},

and 2(−1)^n q^{−n(n−1)/2}(−q)_{n−1}·a_{n−1} = −2. So A(q^{−n}) = 2(−1)^n q^{−n(n−1)/2}(−q)_{n−1}·(R_{n−1} − a_{n−1}). ∎

**Theorem 192 (proved).** The statement of §0 item 2.

*Proof.* The sum over m in f_e is A(q^{−n}): f_e = Σ_{n≥0} q^{(3n²+en)/2}/(−q)_n·A(q^{−n}). The term n = 0 is A(1) = R₀. For n ≥ 1, by Lemma P182 and (−q)_{n−1}/(−q)_n = 1/(1 + q^n), the term is 2(−1)^n q^{n² + (e+1)n/2}/(1 + q^n)·R_n, since (3n² + en)/2 − n(n−1)/2 = n² + (e+1)n/2. The double series Σ_{n≥1} Σ_{m≥n} converges absolutely for |q| < 1, and summing over n first gives Σ_m a_m·(V_e^{(m)} − 1). ∎

*Check* (script, part 1): Lemma P182 for n ≤ 8 and Theorem 192 for the four functions, as power series to q^159.

**Remark (the other functions with this ingredient).** The four functions with d = 3 of the class have A(q^{1−n}) as the inner sum, and the eight functions of the class (1, 1, 3; −, +) have A(q^{(d−1)/2+n}); by the same relation these are combinations of Ψ, of the R_n and of rational functions (for example A(q) = (2 − Ψ)/(1 + q)). The formulas were not written out.

---

## 2. The two ingredients

(a) Ψ = 1 − q + q² − q⁵ + q⁷ − q¹² + q¹⁵ − q²² + …. The exponents are the pentagonal numbers n(3n ± 1)/2, as in (q)_∞ = 1 − q − q² + q⁵ + q⁷ − q¹² − q¹⁵ + …, with alternating signs. With k = 6n + 1: n(3n+1)/2 = (k² − 1)/24, and the sign depends on |k| modulo 6 only. A function Σ ψ(k)q^{k²/24} with an odd character ψ is a false theta function in the sense of Rogers. In v185, U = 1 − Ψ.

(b) Expanding 1/(1 + q^n) = Σ_{k≥0} (−1)^k q^{nk} and putting m = n + k: V₋₁ = 1 + 2·Σ_{n≥1} Σ_{m≥n} (−1)^m q^{nm}, which is the first formula. For the second, split D = Σ_{n,m≥1} (−1)^m q^{nm} = 2L(q²) − L(q) into the parts n < m, n = m, n > m: D = D₁ + (θ₄ − 1)/2 + D₂ with D₁ = Σ_{n<m} (−1)^m q^{nm} and D₂ = Σ_{n<m} (−1)^n q^{nm}. Then V₋₁ = θ₄ + 2D₁ = (1 + θ₄)/2 + D + (D₁ − D₂), and D₁ − D₂ = 2·Σ_{n<m, n odd, m even} q^{nm} − 2·Σ_{n<m, n even, m odd} q^{nm} = 2·Σ_{n≥1} (−1)^{n+1} q^{n(n+1)}/(1 − q^{2n}). In Σ_n (−1)^{n+1} Q^{n(n+1)/2}/(1 − Q^n) the term Q^{n(n+1)/2 + nk} stands for the sum of the n consecutive integers k + 1, …, k + n. ∎

The first coefficients: V₋₁ = 1 − 2q + 2q² − 2q³ + 4q⁴ − 2q⁵ − 2q⁷ + 4q⁸ − 4q⁹ − 2q¹¹ + 6q¹² − …. For N odd the coefficient is −(d(N) + 1) if N is a square and −d(N) otherwise.

**Interpretation.** Both ingredients are "one-sided": Ψ is the theta series Σ_{k ≡ 1 mod 6} q^{(k²−1)/24} of weight ½ with the sign of k inserted, and V₋₁ is the sum over n ≥ 1 of a series whose sum over all n ≠ 0 is θ₄/2 − ½ (the terms n and −n add up to (−1)^n q^{n²}). Functions of this kind are not modular, but have values at the roots of unity that behave like those of a form of weight ½ and of weight 1 (§4).

---

## 3. The values at the roots of odd order

**Observation M70 (proved in part: the algebra proved here, the equality with φ proved in v187, Theorem 193).** The statement of §0 item 5.

*The algebra.* Let N be odd and q = ζ. Then (−ζ)_{m+N} = 2(−ζ)_m and (−1)^{m+N}ζ^{(m+N)(m+N+1)/2} = −(−1)^m ζ^{m(m+1)/2}, so a_{m+N} = −a_m/2. The term c_n = (−1)^n ζ^{n² + (e+1)n/2}/(1 + ζ^n) of V_e satisfies c_{n+N} = −c_n, so with S = Σ_{n=1}^{N} c_n: V_e^{(m+N)} − 1 = 2S − (V_e^{(m)} − 1), that is V_e^{(m+N)} − V° = −(V_e^{(m)} − V°) with V° = 1 + S. The series Σ_m a_m V_e^{(m)} therefore converges absolutely at ζ, and with m = m₀ + kN its sum is Σ_{m₀<N} a_{m₀}·[V°·Σ_k (−½)^k + (V_e^{(m₀)} − V°)·Σ_k (½)^k] = Σ_{m₀<N} a_{m₀}·[2V_e^{(m₀)} − (4/3)V°]. ∎

*The radial limits (a derivation here; that the limits are (2/3)·Σ_{m<N} a_m(ζ) and V_e°(ζ) is proved in v191, for Ψ by another argument).* For a sequence c(n) of period N′ and mean 0, Σ_{n≥1} c(n)e^{−tn²} → Σ_{r=1}^{N′} c(r)(½ − r/N′) as t → 0 (Euler–Maclaurin). For V_e the period is 2N, the mean is 0, and the sum is −(1/2N)·Σ_{r≤2N} r·c_r = ½·Σ_{r≤N} c_r; the factor e^{−tn} in the denominator changes nothing in the limit, because the sequence that it brings in has the mean 0 as well. For Ψ = Σ_{n≥0} q^{(3/2)(n+1/6)² − 1/24} − Σ_{n≥1} q^{(3/2)(n−1/6)² − 1/24} the two sums have the same mean and their divergent parts cancel; the limit is Σ_{r=0}^{N−1} ζ^{r(3r+1)/2}(½ − (r + 1/6)/N) − Σ_{r=1}^{N} ζ^{r(3r−1)/2}(½ − (r − 1/6)/N). *Checks* (script, part 2): this expression equals (2/3)·Σ_{m<N} a_m(ζ) to 10⁻³³ (N = 7, 15, 41, 99), an identity between two finite sums that is not proved here; at ζ = e(−1/7) the direct sums at t = 0.001, 0.00025, 0.0000625 tend to the two formulas linearly in t (extrapolated to 10⁻⁶ and 3·10⁻⁵).

That the sum of the series at ζ is the radial limit φ of f_e is verified here (largest relative difference 2·10⁻³⁹) and proved in v187: Theorem 193 derives the formula from the finite sum of Theorem 156 of v165.

---

## 4. Sizes, and the term of rate 0

**Observation M71 (verified here; proved in part: the size of Ψ° is Corollary 54 of v193).** The statement of §0 item 6.

`falsetheta.py`, part 3 (w = e^{−iπN/3}; −(1/3)e^{iπ/4} = −0.2357 − 0.2357i):

| N | Ψ°·w/N^{1/2} | V₋₁°/N | V₁°/N | Ψ° + (1/3)e^{iπ/4}N^{1/2}e^{iπN/3} − 2/3 |
| --- | --- | --- | --- | --- |
| 41 | −0.1837 − 0.1462i | −0.534 − 0.101i | 0.558 + 0.101i | |
| 201 | −0.2824 − 0.2362i | −0.517 − 0.046i | 0.522 + 0.046i | |
| 801 | −0.2592 − 0.2358i | −0.490 + 0.023i | 0.491 − 0.023i | −0.0022 + 0.0028i |
| 803 | −0.2239 − 0.2154i | −0.509 + 0.023i | 0.510 − 0.023i | −0.0008 − 0.0024i |
| 805 | −0.2239 − 0.2561i | −0.522 + 0.010i | 0.524 − 0.010i | 0.0030 + 0.0014i |
| 1601 | −0.2273 − 0.2213i | −0.493 + 0.016i | 0.494 − 0.016i | −0.0006 − 0.0018i |
| 1603 | −0.2273 − 0.2502i | −0.506 + 0.016i | 0.507 − 0.016i | 0.0021 + 0.0009i |
| 1605 | −0.2523 − 0.2357i | −0.516 + 0.007i | 0.517 − 0.007i | −0.0015 + 0.0018i |

The quotient T/(4Ψ°V_e°), with T = φ(−1/N) − leading term·(its power series) as in v185, at N = 41, 49, …, 113:

| | 41 | 49 | 57 | 65 | 73 | 81 | 89 | 97 | 105 | 113 | mean |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| d437 | 1.56 − 0.14i | 0.81 − 0.02i | 0.88 − 0.01i | 1.19 + 0.29i | 0.93 − 0.34i | 0.73 + 0.26i | 1.27 − 0.15i | 0.95 − 0.09i | 1.00 + 0.12i | 0.74 + 0.32i | 1.006 + 0.026i |
| d457 | 1.10 + 0.10i | 1.07 − 0.15i | 0.66 + 0.06i | 1.51 + 0.26i | 0.77 − 0.19i | 0.92 + 0.21i | 1.03 − 0.03i | 1.15 − 0.17i | 0.79 + 0.20i | 0.95 + 0.19i | 0.995 + 0.049i |

The scatter of the single values is of the relative order N^{−1/2}: further terms of rate 0 with the power N.

**The factor 4 (heuristic here; an identity in v187).** In the formula of Observation M70, V_e^{(m)}(ζ) is small compared with N for m < N/2 and close to 2V° for N/2 < m < N: the terms c_n with n near N/2, where 1 + ζ^n is small, carry the sum, and V_e^{(N)} = 2V° − 1 exactly. Σ_{m<N} a_m = (3/2)Ψ° is of the order N^{1/2}, although the single terms with m > N/2 are exponentially large. If the part of the sum with m > N/2 carries all of it, 2·Σ_{m<N} a_m V_e^{(m)} has the part 2·(3/2)Ψ°·2V° = 6Ψ°V° of rate 0, and with −2Ψ°V° the total is 4Ψ°V°. The same sum contains the leading term of the Weeks rate, through the differences V_e^{(m)} − 2V°. Theorem 193 of v187 makes this exact: for m = N − 1 − i, V_e^{(m)} = 2V° − 1 + V_{−e}^{(i)}, and φ is the sum over the negative period plus 4Ψ°V°.

**Remarks.** (1) The weight count: a false theta function of weight ½ has values of the size N^{1/2} at e(−1/N), a divisor series of weight 1 values of the size N, and the product has the power 3/2 of Observation M69 of v185, which no single saddle and no edge term gives. (2) The phase e^{iπN/3} = e(N/6) is the one that the transformation of a theta series with a character modulo 6 gives (**from memory**; not derived here), and it is the exponent iπ/3 of the saddle x = −1/2 found in v185: the two descriptions are the same object. (3) The even N are not treated here: V_e has the term with 1 + ζ^{N/2} = 0 and no radial limit; v185 found Z = ∓2e^{iπ/4} there, −3 times the value at odd N. v187 treats them: the value is minus the sum over the negative indices plus an explicit product Δ (Theorem 194), Ψ has the radial limit 2·Σ_{i<N/2} (−1)^i(−ζ; ζ)_i, and Δ is ±2N times it to leading order.

---

## 5. What did not work, and open questions

| what was tried | test and outcome | what it means |
| --- | --- | --- |
| The term of rate 0 as the product −U°V₀° of the decomposition of v185 (U = 1 − Ψ) | the quotient T/(−U°V₀°) has moduli between 2.4 and 4.9 (d437) and 2.7 and 5.1 (d457) at N = 41, …, 113 | the right product is 4Ψ°V°: the factor 4, and Ψ° in place of Ψ° − 1 |
| The decomposition d437 = E − U·V₀ at a root of unity | the part of A(q^{−n}) with j ≥ n is, at ζ, a partial sum of U that depends on n | the product form does not survive at the roots; the single sum of Theorem 192 does |
| V₋₁ as a combination of θ₄ and the Lambert series L(q), L(q²) | the difference is 2·Σ (−1)^{n+1} q^{n(n+1)}/(1 − q^{2n}), not zero | V₋₁ is a half Lambert series; the condition n ≤ √N cannot be removed |
| An extrapolation of the radial limit of V₋₁ at e(−1/7) from t = 0.001, 0.00025 | 5·10⁻⁴ from the formula | a third value t = 0.0000625 gives 3·10⁻⁵ |

Open. (a) A check by the second instance. (b) A proof of the identity of the two formulas for Ψ°(ζ) (that the sum of the series of Theorem 192 at ζ is the radial limit: Theorem 193 of v187). (c) The terms of rate 0: the factor 4, the even N and the terms of the order N are in v187 (Theorems 193, 194, Observation M73); the terms of the order N^{1/2} are open. (d) The asymptotic formulas Ψ° = −(1/3)e^{iπ/4}N^{1/2}e^{iπN/3} + 2/3 + … and V₋₁° ≈ −N/2 from the theory of false theta functions and of Lambert series (expected to be classical; not looked up). (e) The other twelve functions with a = 1, s₁ = −1 (remark of §1), and whether the term of rate 0 of d681 (v185), which has no sign, has an analogous description. (f) A comparison of Theorem 192 with the sums-of-tails identities of the literature.

## Scripts

`psi_star/v186/falsetheta.py` with `run_log.txt`; `psi_star/v186/README.md`. The script uses `psi_star/v184/partner.py`.
