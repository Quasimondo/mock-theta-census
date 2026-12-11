# Mock theta search: addendum v188 (the growth of the coefficients for d3711, whose leading term is a pair of saddles in two variables: the leading series has one neighbour, the pair of saddles of volume 0, with the amplitude 2G to 2·10⁻⁶; the series of the edge term is the leading series over again, with the constant −1; the leading series does not see the edge term; and the terms of rate 0 are four, two of them saddles at golden-ratio points on the excluded lines, one of which is the expansion at q = 1 of the double mirror of v182)

Session of 8 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v187.md`. Task: the test of Observation M74 of v187 (the coefficients of the leading series grow with the other terms as amplitudes) for a function whose leading term is a saddle in two variables, d3711 (open item (e) there).

**Independent check** (Claude Opus, 8 Dec 2026, `psi_star/v188/check_v188.py`, own code; nothing from `fastphi.py`, `data.py` or `growth.py`; 4.8 minutes). The values: my own evaluation by one DFT (python-flint `acb.dft`, both forms) agrees with my direct double sum to 3·10⁻⁶⁸; the 242 values N = 1200, …, 4801 at 200 digits in 167 seconds, and `values_d3711_large.json` agrees with them to 4·10⁻²⁰⁵. The joint fit (70 c_k with 56 or 32 d_j, normal equations in ball arithmetic at 8000 bits): residuals 9.5·10⁻¹⁵⁷ and 6.0·10⁻¹⁴³; c₀ = 2G to 10⁻⁶¹, c₁/c₀ = −0.601105030803 + 0.03201758517156i, d₀ = the edge constant of v184 to 10⁻⁴⁸, d₁/d₀ = 1.53309887386 − 1.08742610511i. **Observation M75**: the two saddles of volume 0 have one exponent, 2G_σ = 1.1504903370i, A = 0.22505481 − 0.32925839i; c_{k+1}A/c_k − k as in the table; the amplitude 1.0000024 − 0.0000028i with u₁ = −0.0011 + 0.4453i (three corrections) and 1.0000015 − 0.0000006i with u₁ = −0.0004 + 0.4452i (four), residuals 1.2·10⁻⁷ and 2.0·10⁻⁸. **Observation M76**: A_E, d_{j+1}A_E/d_j − j, and the whole table of §3 (I = 1, 2, 4, 8) to the printed digits. **Observation M77**: x = −1/φ and x = φ are saddles with the exponents 71πi/60 and −iπ/60 exactly, the two values of Li₂, G(−1/φ) = 1.879162832i and G(φ) = −0.2183905161i in the closed forms (eigenvalues 1 + s, 3 + s with s = φ^{−2}), C = 2.351279258 and 2πiG(φ) = 4C/φ⁴; the real root y of the Weeks cubic with θ = −0.01543736734 and D = 1.66073·e^{−iπ/4}; T₃ from my own values with both series cut at their smallest terms (|T₃|/N between 0.314 and 4.47), and the nine-term fits in the six windows reproduce every printed column of the table, with the quotient −0.0256 + 0.449i, −0.0285 + 0.445i, −0.0252 + 0.432i at odd N. The identification of the term with G(φ) with the double mirror of v182 at q = 1 (interpretation) and the pattern of §5 were read, not tested. No gap. Slips of my own (in `docs/checking-pitfalls.md`): my module of v184 binds 2πi at import, at 60 digits, so the saddle data at 260 digits were wrong beyond the 60th digit (fit residual 10⁻⁹⁹, d₀ off by 0.05) until it was rebound at the working precision; mpmath's `qr_solve` stopped with a division by zero on a complex 9-column system (cause not traced; normal equations instead).

**Stress test (round 22)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v22_neon.md`, standalone script `psi_star/v188/stress_v22_neon.py`): nothing violated, no gap. Own certified `python-flint` Arb DFT (`0.00` vs direct `O(N²)`) recomputed all `242` values of `d3711` (`N = 1200..4801` at 215 dps in `198.7 s`, `max rel err 3.99·10⁻²⁰⁵` vs JSON); 8,000-bit Arb joint fit (`res56 = 9.54·10⁻¹⁵⁷`, `res32 = 6.05·10⁻¹⁴³`) confirmed `c₀ = 2G` to **`9.7·10⁻¹¹⁵`** and `d₀` to **`9.9·10⁻⁴⁹`**; **Observation M75** (`amp = 1.0000015 − 0.0000006i`, `u₁ = −0.0004 + 0.4452i`, `res = 2.0·10⁻⁸`); **Observation M76** (`I = 1, 2, 4, 8; j = 10..22`, quotient `−1.000011 − 0.000008i`); **Observation M77** (golden saddles `2πi G(φ) = 4C/φ⁴`, real Weeks root, `|T₃|/N ∈ [0.314, 4.47]`, all `6` windows, odd `u₁ = [0.449, 0.445, 0.432]i`).

Labels: **verified** (numerically, no proof), **derivation**, **classical**, **interpretation**, **from memory**. Nothing in this addendum is proved.

Notation of v184. d3711 = Σ q^{(3m²−m)/2 − mn + (3n²−n)/2}/((−q)_m(−q)_n), the member d = e = −1 of the class (3, −1, 3; +, +). F(N) is its radial limit at e(−1/N), the φ(−1/N) of v184, a finite double sum; the letter φ is the golden ratio (1 + √5)/2 here, and s = φ^{−2}. For a saddle (x₁, x₂), G is the constant of Observation M63 of v184, G = x₁^{d/2}x₂^{e/2}·2/(√(1+x₁)√(1+x₂)√μ₁√μ₂). The exponents (v184):

    λ = 0.2250548050 + 7.7442288380i      two saddles with ρ = (1, 1), volume 1.414061: the leading term, N·e^{λN}
    λ₂ = 0.1500365367 + 4.3928584293i      the edge term of the Weeks rate, N^{1/2}·e^{λ₂N}
    λ_σ = 4.9318945723i                    two saddles of volume 0, (x₁, x₂) = (−0.28492 ± 1.11514i, −0.28492 ∓ 1.11514i), ρ = (1, 0) and (0, 1), G_σ = 0.5752451685i

N is an integer, so e^{λN} does not change when 2πi is added to λ, and it changes by (−1)^N when iπ is added. e(x) = e^{2πix}.

---

## 0. Summary

1. **The data (§1).** The inner sum of the finite double sum depends on the outer index only through ζ^{−rs}, so all inner sums are one discrete Fourier transform. This gives F(N) at N = 4801 with 200 digits in about two seconds. One linear fit of 242 values, N = 1200, …, 4801 of both parities, gives both power series at once,

       F(N) = N·e^{λN}·Σ_k c_k N^{−k} + N^{1/2}·e^{λ₂N}·Σ_j d_j N^{−j} + (terms of rate 0),

   with the residual 10⁻¹⁵⁶: about 50 coefficients c_k and 22 coefficients d_j, the same at even and odd N. c₀ = 2G and d₀ agree with the constants of v184 to 25 and 15 digits.
2. **Observation M75 (the leading series and the saddles of volume 0; verified; §2).** With A = λ − λ_σ − iπ = 0.2250548 − 0.3292584i (|A| = 0.39882):

       2πi·c_k = 2G_σ·Γ(k)/A^k·(1 + u₁A/(k−1) + u₂A²/((k−1)(k−2)) + …),        u₁ = 0.445i,

   the amplitude to 2·10⁻⁶ (k = 24, …, 49), and c_{k+1}A/c_k − k → 0 (0.004 at k = 50). No other singularity is seen: not the edge term, which would be nearer (0.2228), and none at the distances 0.4298 and 0.4501 of the terms with the opposite real parts.
3. **Observation M76 (the edge series is the leading series over again; verified; §3).** With A_E = λ₂ − λ + iπ = −0.0750183 − 0.2097778i (|A_E| = 0.22279):

       2πi·d_j = −Σ_{i≥0} c_i·Γ(j + ½ − i)/A_E^{j+½−i}

   (principal value of the square root): the quotient of the two sides is −1 to 2·10⁻⁵ at j = 22 with four terms of the sum, and −1.0023 − 0.0058i with one term. So the relation runs one way: the edge series knows the whole leading series, and the leading series does not know the edge.
4. **Observation M77 (the terms of rate 0; verified; §4).** For N = 90, …, 230, T₃ = F − (leading term) − (edge term), both series cut at their smallest term, is

       T₃ = G(−1/φ)·N·e^{71πiN/60} + G(φ)·N·e^{−iπN/60} + (1 − (−1)^N)·2G_σ·N·e^{λ_σN} − (−1)^N·D·N^{1/2}·e^{iθN} + O(1),

   with G(−1/φ) = 2iφ³/√((φ²+1)(φ²+3)) = 1.879163i, G(φ) = −2i/(φ³√((1+s)(3+s))) = −0.218391i, θ = −0.0154374 and D = 1.6607·e^{−iπ/4}; the fitted coefficients are 1.8792i, −0.218i, 2.3012i at odd N (4G_σ = 2.30098i) and 0.0000 at even N, and ±(1.2 − 1.1i); the residual is below 0.25, against |T₃| up to 4.5·N. The first two are the saddles x₁ = x₂ = −1/φ and x₁ = x₂ = φ, on the lines arg x = −π and arg x = 0 that the list of v184 excludes; the fourth is the real root y = 1.32472 of the Weeks cubic y³ = y + 1 in one variable. And 2πi·G(φ) = 4C/φ⁴ with the constant C of d1152 at q = 1 (v182): this term is the expansion at q = 1 of the double mirror 4q³·d1329 of d3711, at t = 2πi/N (**interpretation**).
5. **What it says (§5; interpretation).** In the four cases now known (two in v187, two here) the coefficients of a series grow with a neighbouring term as amplitude. For the three neighbours that are saddles or series of saddles the constant is −1 times the coefficient of the neighbour at the nearer of its two exponents; for the product 4Ψ°V° of v187 it is 3/2. The first correction of the term of the saddles of volume 0 that the growth predicts, 1 + 0.445i/N, is the one that is measured in T₃ at odd N, 1 + (−0.03 + 0.449i)/N.

---

## 1. The data and the two series

*The values.* For N odd, F = g·Σ_r s₁^r ζ^{(ar²+dr)/2}/(−ζ; ζ)_r·Σ_s u_s ζ^{brs} with u_s = s₂^s ζ^{(cs²+es)/2}/(−ζ; ζ)_s, and the inner sums for all r are the transform of the vector u; the same holds for the even form with a vector of length N that is zero outside 1 ≤ j′ ≤ N/2. `fastphi.py` does this in ball arithmetic with 0.48·N + 3.4·(digits) + 150 bits (the terms are as large as e^{0.32N}, the sum is of the size e^{0.225N}); against the direct double sum of v184 the largest relative difference is 4·10⁻⁵⁷ (three functions, four roots). `data.py` writes the 242 values N = 1200, 1201, 1230, 1231, …, 4800, 4801 with 200 digits (2.5 minutes).

*The fit.* F/(N·e^{λN}) = Σ_{k<70} c_k N^{−k} + e^{(λ₂−λ)N}N^{−1/2}·Σ_{j<J} d_j N^{−j} is linear in the unknowns; it is solved by QR at 1000 digits. With J = 56 the residual is 9.5·10⁻¹⁵⁷ and the c_k are smooth up to k ≈ 52; with J = 32 the residual is 6·10⁻¹⁴³ and the d_j are smooth up to j ≈ 22 (the quotients of §2 and §3 show it). The c_k of the first fit and the d_j of the second are used. The edge term is e^{−0.075N}N^{−1/2} times the leading one, 10⁻⁴¹ at N = 1200 and 10⁻¹⁵⁸ at N = 4800; the terms of rate 0 are below 10⁻¹¹⁷.

    c₀ = −1.2045395927661805 + 1.1000701133624432i = 2G (25 digits),        c₁/c₀ = −0.6011050308030 + 0.0320175851716i (v184: −0.601105031 + 0.032017586i),
    d₀ = 1.1956642739137916 + 0.7978559267090095i = the constant of the edge term of v184 (15 digits),        d₁/d₀ = 1.53309887386 − 1.08742610511i.

Both parities are fitted by the same coefficients: the two series do not depend on the parity of N.

---

## 2. The leading series

**Observation M75 (verified).** The statement of §0 item 2.

`growth.py`, part 2.

| k | 12 | 20 | 28 | 36 | 44 | 50 |
| --- | --- | --- | --- | --- | --- | --- |
| c_{k+1}A/c_k − k | −0.0137 − 0.0095i | −0.0083 − 0.0063i | −0.0057 − 0.0043i | −0.0044 − 0.0032i | −0.0035 − 0.0026i | −0.0032 − 0.0023i |

For c_k ∝ Γ(k + β)/A^{k+β} this quotient tends to β: β = 0, a term with the same power N as the leading one, and A is the difference of the exponents to within the 1/k that remains. The amplitude, from c_kA^k/Γ(k) = X·(1 + u₁A/(k−1) + …) by least squares:

| corrections | k | 2πiX/(2G_σ) | u₁ | residual, relative to X |
| --- | --- | --- | --- | --- |
| 3 | 20, …, 49 | 1.0000024 − 0.0000028i | −0.0011 + 0.4453i | 1.2·10⁻⁷ |
| 4 | 24, …, 49 | 1.0000015 − 0.0000006i | −0.0004 + 0.4452i | 2.0·10⁻⁸ |

2G_σ = 1.1504903370i is the sum of the constants G of the two saddles of volume 0, as c₀ = 2G is the sum for the two leading saddles.

*The exponent.* The singularity is at λ − (λ_σ + iπ), not at λ − λ_σ = 0.225 + 2.812i. In the even form of v184 the two exponents are λ − 2πi and λ_σ − iπ (Lemma P179 of v185: the shift is an odd multiple of iπ exactly when ρ₁ + ρ₂ is odd), and their difference is A. The same holds for A_E of §3 (the edge has λ₂ − iπ in the even form) and for the saddle of d437 in v187 (λ₁ − iπ and 11πi/24 there): in the three cases with saddles the singularity is at the difference of the exponents of the even form.

*Other candidates* (distances from λ modulo 2πi): the edge term at λ₂ + iπ, 0.2228; the term with the exponent −Re λ₂ + i·Im λ₂ + iπ, 0.4298; the saddles with the exponent −Re λ + i·Im λ, 0.4501. A singularity at the distance D with the relative amplitude ε adds about ε·(|A|/D)^k to the quotient that is fitted; (|A|/D)^{49} = 2.5·10¹², 0.026, 0.0027 for the three. The residual 2·10⁻⁸ excludes the first altogether (ε below 10⁻¹⁹) and leaves ε below about 10⁻⁶ for the other two, unless the four corrections absorb them.

---

## 3. The edge series

**Observation M76 (verified).** The statement of §0 item 3.

`growth.py`, part 3. d_{j+1}A_E/d_j − j = 0.55 + 0.00i, 0.51 − 0.03i, 0.50 + 0.00i, 0.49 − 0.01i at j = 12, 16, 18, 20: it tends to ½, as it must if the neighbour is larger by N^{1/2}. The quotient 2πi·d_j/Σ_{i<I} c_iΓ(j+½−i)/A_E^{j+½−i}:

| I | j = 10 | 13 | 16 | 19 | 22 |
| --- | --- | --- | --- | --- | --- |
| 1 | −1.0108 − 0.0160i | −1.0051 − 0.0120i | −1.0032 − 0.0090i | −1.0025 − 0.0071i | −1.0023 − 0.0058i |
| 2 | −1.0054 − 0.0029i | −1.0010 − 0.0021i | −0.9998 − 0.0010i | −0.9997 − 0.0004i | −0.99990 − 0.00007i |
| 4 | −1.0059 − 0.0025i | −1.0013 − 0.0019i | −1.00005 − 0.00086i | −0.99985 − 0.00029i | −1.000012 − 0.000008i |
| 8 | −1.0059 − 0.0025i | −1.0013 − 0.0019i | −1.00004 − 0.00086i | −0.99985 − 0.00029i | −1.000011 − 0.000008i |

The corrections 1/j of the growth of the d_j are the coefficients c₁, c₂, … of the leading series: nothing is fitted in this table.

*One way.* A_E = −(λ − λ₂ − iπ): the same pair of exponents as the first candidate of §2, which the leading series does not see. This is the behaviour of an integral with an end point (**from memory**: the series at the end point of a contour has the saddles as singularities of its Borel transform, and the series at a saddle does not have the end point). The edge term is the term of the edge of the square of indices, where one index stays bounded.

---

## 4. The terms of rate 0

**Observation M77 (verified).** The statement of §0 item 4.

`growth.py`, part 4. T₃(N) for N = 90, …, 230 from exact values with 80 digits; the leading series is cut at its smallest term among the first 50 (that term is below 10⁻⁶ in absolute value) and the edge series among the first 21 (below 0.28). |T₃|/N is between 0.31 and 4.5.

*How the terms were found.* T₃/(N·e^{λ_σN}) is not constant. The sums Σ_N T₃(N)e^{−iϑN}/N over one parity (window 90, …, 230) have peaks at ϑ = 1.7903 modulo π with the height 2.3008 for odd N only (λ_σ modulo iπ, and 4|G_σ| = 2.3010), at ϑ = 0.5759 = 11π/60 modulo π with the height 1.8792 for both parities, and near ϑ = 0. The second is a saddle on the line arg x = −π, the low frequencies are a saddle on the line arg x = 0 and an edge term.

*The four terms.*

(a) x₁ = x₂ = −1/φ, with ℓ = −log φ − iπ and m = n = −1: the saddle equations 2ℓ − Log(1 + x) = 2πim hold because 1 + x = φ^{−2}, and with Li₂(1/φ) = π²/10 − log²φ (**classical**) the exponent is 71πi/60. H has the eigenvalues φ² + 1 and φ² + 3, and G = 2iφ³/√((φ²+1)(φ²+3)).

(b) x₁ = x₂ = φ, with ℓ = log φ and m = n = 0: 1 + x = φ², Li₂(−φ) = −π²/10 − log²φ (**classical**), the exponent is −iπ/60, H has the eigenvalues 1 + s and 3 + s, and G = −2i/(φ³√((1+s)(3+s))). Now C = πφ/√((1+s)(3+s)) = 2.351279258 is the constant of d1152 = 𝔊(0, 0) at q = 1 in v182, d1152(e^{−t}) ≈ (C/t)e^{π²/(30t)}, and

       2πi·G(φ) = 4C/φ⁴ = 1.372188082,        G(φ)·N·e^{−iπN/60} = (4C/φ⁴)·(1/t)·e^{π²/(30t)} at t = 2πi/N.

   d3711 agrees with 4q³·d1329 = 4q³·𝔊(4, 4) to all orders at the roots of even order (Corollary 48 of v182), and the constant of 𝔊(d, e) at q = 1 is C·φ^{−(d+e)/2} by the derivation of v182 (**derivation**; it is consistent with Lemma P176 (b) there, φ^{−2} + 2φ^{−3} + φ^{−4} = 1). So this term is the expansion of the double mirror at q = 1, followed along the unit circle to q = e(−1/N) = e^{−2πi/N} (**interpretation**). The term (a) is the same times e(3N/5)·G(−1/φ)/G(φ).

(c) The two saddles of volume 0: 4G_σ·N·e^{λ_σN} at odd N and nothing at even N, which is what the formula of Observation M63 of v184 gives at both parities (2G_σ for each saddle at odd N; an empty sum at even N and h = 1). Written with two exponents: 2G_σ·N·e^{λ_σN} − 2G_σ·N·e^{(λ_σ+iπ)N}.

(d) The real root y = 1.3247179572 of y³ = y + 1, as a saddle of the sum in one variable with ℓ = log y and n = 0: the exponent is iθ with θ = (3ℓ²/2 + Li₂(−y) + π²/12)/(2π) = −0.0154373673, the power is N^{1/2}, and D = 2·y^{−1/2}√2/(√(1+y)·√(iH₁)·(1 − 1/(2y))) with H₁ = 3 − y/(1+y), which is half of what the edge formula of v184 gives for the two edges at odd N. The sign is that of −(−1)^N.

*The fit.* T₃ is fitted by nine terms, the four above each with its next power of N, and a constant; three windows for each parity.

| | N·e^{71πiN/60} | N·e^{−iπN/60} | N·e^{λ_σN} | e^{λ_σN} | N^{1/2}·e^{iθN} | largest residual |
| --- | --- | --- | --- | --- | --- | --- |
| expected | 1.879163i | −0.218391i | 2.300981i (odd), 0 (even) | | ±(1.1743 − 1.1743i) | |
| even, 90 … 200 | 0.0000 + 1.8792i | 0.0012 − 0.2192i | 0.0000 | −0.003 + 0.003i | −1.072 + 1.238i | 0.035 |
| even, 100 … 220 | −0.0001 + 1.8792i | 0.0017 − 0.2181i | 0.0001i | −0.002 − 0.013i | −1.084 + 1.266i | 0.109 |
| even, 120 … 230 | −0.0002 + 1.8792i | 0.0026 − 0.2161i | −0.0001 + 0.0002i | 0.022 − 0.027i | −1.060 + 1.332i | 0.207 |
| odd, 91 … 199 | 1.8791i | 0.0010 − 0.2186i | 0.0001 + 2.3012i | −1.034 − 0.059i | 1.243 − 1.143i | 0.033 |
| odd, 101 … 219 | 1.8792i | 0.0006 − 0.2173i | 2.3012i | −1.024 − 0.066i | 1.207 − 1.120i | 0.100 |
| odd, 121 … 229 | −0.0001 + 1.8793i | −0.0020 − 0.2157i | −0.0002 + 2.3012i | −0.995 − 0.058i | 1.118 − 1.070i | 0.192 |

The other fitted terms: e^{71πiN/60} with 0.71 (both parities), a constant 4.2 − 0.7i, and e^{−iπN/60} and N^{−1/2}e^{iθN} with coefficients that change with the window. At odd N the quotient of the columns e^{λ_σN} and N·e^{λ_σN} is −0.026 + 0.449i, −0.029 + 0.445i, −0.025 + 0.432i: the first correction of the term (c), against u₁ = −0.0004 + 0.4452i from the growth of the c_k in §2.

---

## 5. The pattern

**Interpretation.** A constant that depends on the parity of N is a pair of exponents: K·(1 ± (−1)^N)·e^{μN} = K·e^{μN} ± K·e^{(μ+iπ)N}. The growth of the coefficients sees the one of the two that is nearer.

| series | neighbour | its coefficient at the nearer exponent | 2πi × amplitude of the growth | quotient |
| --- | --- | --- | --- | --- |
| leading (edge) series of d437 (v187) | the saddle ((−1 − i)/2, i) of volume 0 | τ₂ = e^{iπe/4} (both parities) | −τ₂ | −1 (to 3 … 30 percent) |
| leading (edge) series of d437 (v187) | the product 4Ψ°V° (odd N), Δ (even N) | (2/3)τ₁ (τ₁ at even, τ₁/3 at odd N) | τ₁ | 3/2 (to 1 percent) |
| leading series of d3711 | the two saddles of volume 0 | −2G_σ (4G_σ at odd, 0 at even N) | 2G_σ | −1 (to 2·10⁻⁶) |
| edge series of d3711 | the leading series, every coefficient | c_i | −c_i | −1 (to 2·10⁻⁵) |

For half-integer powers the sign depends on the branch of A^{1/2} (principal value here). In v187 the amplitudes were compared with the terms at even and at odd N; the table restates them. The weights in units of G with which the saddles stand in the values: 1 for the two golden saddles of d3711 and for the saddle of d437, at both parities; 2 at odd and 0 at even N for each saddle of volume 0 of d3711; 0 for the second saddle of volume 0 of d437.

**Remarks.** (1) The leading series of d3711 is a series at a saddle of positive volume with algebraic coefficients in the trace field of the manifold of v183 (v184); its growth is governed by a saddle of volume 0 whose x are in another field. (2) Nothing here uses the contour that is still missing since v184; the growth of the coefficients is a second, independent way to find which terms belong together. (3) All four terms of rate 0 lie on or between the lines that the list of saddles of v184 leaves out, or have the volume 0. They do not affect v184: they are below the leading term by e^{−0.225N}.

---

## 6. What did not work, and open questions

| what was tried | test and outcome | what it means |
| --- | --- | --- |
| The leading series alone, 44 coefficients from N = 2401, 2511, …, 9001 | residual 10⁻¹⁰³, below the size 10⁻⁸⁰ of the edge term; c_{k+1}A/c_k − k smooth only up to k = 26 | the high coefficients absorb the edge term; both series must be fitted together |
| The joint fit at N = 800, 805, …, 2000 | residual 4·10⁻⁸⁹; c_k smooth to k ≈ 16, d_j to j ≈ 6 | there the terms of rate 0 are the noise (10⁻⁷⁸ at N = 800) |
| 56 coefficients d_j (with 70 c_k) | d_j smooth only to j ≈ 12; with 32 to j ≈ 22 | the edge term is visible in few of the values; fewer unknowns are better conditioned |
| A = λ − λ_σ (the exponents of the odd form) | |A| = 2.82 against the observed 0.399 | the shift by iπ; exponents count modulo iπ for one parity |
| T₃ as the term of the saddles of volume 0 alone | T₃/(N·e^{λ_σN}) has moduli between 1.2 and 3.9 | several terms; found by their frequencies |
| The low frequencies as N^{1/2}, 1 and N without a phase | residual 30; with N·e^{−iπN/60}: 5; with N^{1/2}e^{iθN} in addition: 0.2 | the saddle x = φ and the real root of the cubic |
| 5 to 8 corrections in the fit of the amplitude | 2πiX/(2G_σ) = 0.999, 0.988, 0.978 with residuals 2·10⁻⁷ | ill-conditioned; 3 or 4 corrections are used |

Open. (a) A check by the second instance. (b) Why −1, why 3/2 for the product of v187, and why the exponents of the even form: a derivation from the sums (the copies of a saddle in the periods of the indices differ by iπ in the exponent when the coefficients a, c are odd). (c) Why the saddles with the exponent −Re λ + i·Im λ (distance 0.4501) are not seen; the next singularities of both series; whether the golden saddles (distances 0.91 and 1.5) are neighbours. (d) The terms of rate 0 from the series alone, without the exact values at small N (hyperasymptotics). (e) The weights: 1, 2, 0 and the half for the real edge; with (b) this would be the rule for the contributing saddles that v184 left open. (f) The golden terms: a proof that (b) of §4 is the expansion of the double mirror; what the factor e(3N/5) in (a) means (a fifth root of unity). (g) The same for one of the 86 functions with a leading saddle of another volume, and for d437 with the fast values (more coefficients, both of its series).

## Scripts

`psi_star/v188/fastphi.py`, `data.py` (writes `values_d3711_large.json`, log `data_log.txt`) and `growth.py` with `run_log.txt` (16 checks, about 2.5 minutes); `psi_star/v188/README.md`. The scripts use `psi_star/v184/partner.py`.
