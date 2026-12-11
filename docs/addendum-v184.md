# Mock theta search: addendum v184 (the limit values of the 126 functions with two factors 1/(−q) at e(−h/p) for p → ∞: every saddle of the finite sum gives a term X^β e^{λX} times a power series in 1/X times a finite sum at the root of unity e(p/2h), with X = p/h; these finite sums are the values of a partner series with factors 1/(q; q²) at the roots where it converges, and of its terminating mirror at the roots of odd order; the roots of even and of odd order have the same saddles and the same power series; the volume of the Weeks manifold is the growth rate of 32 functions and the second rate of d3711)

Session of 7 and 8 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v183.md`. Task: are the limit values at the roots of even order (Theorem 184 of v179) and at the roots of odd order (Theorem 156 of v165) one object? The test is that of quantum modularity: the values at −1/X against the values at X.

**Independent check** (Claude Opus, 8 Dec 2026, `psi_star/v184/check_v184.py`, own code from the text; nothing from `partner.py` or `values.py`; 3.7 minutes; python-flint, mpmath, PARI). **Lemma P178**: the saddles of both forms of the 12 classes from resultants (PARI), polished by Newton to 60 digits: 48 off the real axis (20 of positive, 8 of zero, 20 of negative volume), the volumes, ρ and the edge volumes of the table of §1 to six digits; (i) x → 1/x is a bijection onto the saddles of the even form with ρ → 1 − ρ, (ii) the same H, (iii) G² = 16G♭² for every (d, e) of each class, (iv) in the form of Lemma P179 of v185 (λ − λ♭ = −πiK, G = 4(−1)^{ρ₁+ρ₂}G♭) for all 48; the twelve integers 2, 3, 1, 3, 1, 2, 2, 3, 5, 4, 6, 2, odd exactly in the classes with a sign −1. **Observation M63** and **Observation M64**, implemented from §2 and §3: the exact values φ(−h/p) from my own finite sums (both forms, ball arithmetic; 30 values of `values_d3711.json` agree to 3·10⁻⁴⁰, so the file was not needed); C(X) from the formula equals the closed forms of §4.1 for h = 2, 3, 4 to 10⁻⁴⁰, C(N) = 1, C(X + 2) = C(X); the series Ω_σ at η (70 periods) is 4W for h = 2, 3. **Observation M65**: λ, λ₂ and 2π·Re λ₂ = 0.94270736277692772092; c₀ = 2G and d₀ = 1.195664274 + 0.797855927i from the formula, the same from the even form; my own fits over 150 ≤ N ≤ 600 reproduce every printed digit of the two fit lines of the table; the fitted C for h = 2 (3.0·10⁻⁸) and h = 3 (6.7·10⁻⁵). **Observation M66**: the ten functions of §4.2 (R and the spreads as in the table), all 504 values of §4.3 (both columns of the table, two entries by one unit of the last digit), and d694: 2.9999657; the constants at even and odd N for the 12 saddles with ρ = (1, 1) are in the ratio (2 − s₁)(2 − s₂) to 10⁻³⁵. The proofs of (i) to (iii) and the derivation of §2 were read. No gap. Two differences of detail: the fitted c₀ differ from 2G by 7.0·10⁻¹³ in modulus (5.9·10⁻¹³ in the larger component), against "5·10⁻¹³"; and c₁/c₀ of the two parities differ by 1.0·10⁻¹⁰, exactly the stated bound. An aside: the series f(ζe^{−t}) approaches the odd form slowly (at N = 5, 7 the distance falls by 2.5, 3.2, 3.7 per factor 4 in t from t = 0.004 on). Slips of my own (in `docs/checking-pitfalls.md`): the sign of λ − λ♭ = −πiK dropped in an assert; saddles of volume 0 with Re λ ≈ 10⁻⁶² counted as positive; a Richardson extrapolation in t outside the linear regime; a tolerance again at the printed digit.

**Stress test (round 22)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v22_neon.md`, standalone script `psi_star/v188/stress_v22_neon.py`): nothing violated, no gap in any proof. **Lemma P178** independently recomputed all `48` saddles (`20+ / 8 zero / 20−`: `H` err `8.7·10⁻⁸¹`, `G² = 16 G♭²` err `2.7·10⁻⁷⁶`, `K` err `1.1·10⁻⁷⁵`, all `12` `ρ = (1, 1)` integers exact); **Observations M63–M65** verified (`P(r) ≤ 0.828/X`, `C(X)` closed forms `2.3·10⁻⁷⁵`, `30` `values_d3711.json` entries `3.0·10⁻⁴⁰`, own fits residual `1.7·10⁻¹⁵ / 2.1·10⁻¹⁵`, `h = 2: 3.5·10⁻⁸`, `h = 3: 6.0·10⁻⁵`); **Observation M66** verified (`10` functions at `X ≈ 150`, all `126` functions / `504` values `86` 2-var + `32` Weeks + `8` `0.7916` with `max rel 0.1703`, `d694` ratio `2.999966`, `(2 − s₁)(2 − s₂)` ratio to `4.1·10⁻⁵⁶`).

Labels: **proved** (a complete argument is written here), **derivation** (a calculation whose steps are written here, with the steps that are not justified named), **verified** (numerically, no proof), **classical**, **from memory**, **interpretation**, **heuristic**. Nothing in this addendum about the asymptotic behaviour is proved.

Notation of v159 and v179. f(q) = Σ_{m,n≥0} s₁^m s₂^n q^{(am²+dm)/2 + bmn + (cn²+en)/2}/((−q)_m(−q)_n) with a, c, d, e odd is one of the 126 functions of Corollary 44 of v179 (12 classes (a, b, c; s₁, s₂)). e(x) = e^{2πix}. φ(h/N) is the radial limit of f at e(h/N). It is a finite sum in both cases:

    N odd  (Theorem 156 of v165):   φ = g·Σ_{0≤r,s<N} s₁^r s₂^s ζ^{Q(r,s)}/((−ζ; ζ)_r(−ζ; ζ)_s),            g = 1/((1 − s₁/2)(1 − s₂/2)),
    N even (Theorem 184 of v179):   φ = 4·Σ_{1≤j,j′≤N/2} s₁^j s₂^{j′} ζ^{Q♭(j,j′)} (−ζ; ζ)_{j−1}(−ζ; ζ)_{j′−1},

with ζ = e(h/N), Q(r, s) = (ar² + dr)/2 + brs + (cs² + es)/2 and Q♭(j, j′) = ((a−1)j² − (d−1)j)/2 + bjj′ + ((c−1)j′² − (e−1)j′)/2. I call them the odd form and the even form. Throughout, gcd(p, h) = 1, X = p/h, ζ = e(−1/X) = e(−h/p), and

    η = e(X/2) = e(p/2h),        so that η^h = (−1)^p.

Log, Li₂ and the square roots are principal values. (η; η²)_n = Π_{j<n}(1 − η^{2j+1}).

---

## 0. Summary

1. **Lemma P178 (the saddles of the two forms; (i) to (iii) proved here, (iv) proved in v185, Lemma P179; §1).** A saddle of the odd form is a pair ℓ₁ = log x₁, ℓ₂ = log x₂ with −2π < Im ℓ_i < 0, Im ℓ_i ≠ −π and

       aℓ₁ + bℓ₂ − Log(1 + x₁) = 2πi·m,     bℓ₁ + cℓ₂ − Log(1 + x₂) = 2πi·n,       m ∈ ℤ + (1 − s₁)/4, n ∈ ℤ + (1 − s₂)/4.

   A saddle of the even form satisfies the same with a − 1, c − 1 for a, c and +Log for −Log. (i) x → 1/x maps the saddles of the odd form onto those of the even form. (ii) The two have the same matrix H = [[a − x₁/(1+x₁), b], [b, c − x₂/(1+x₂)]]. (iii) Their constants G, G♭ (item 2) satisfy G² = 16·G♭². (iv) Their exponents λ, λ♭ differ by an integer multiple of πi, and G = 4G♭ for the saddles with both arguments beyond π: λ − λ♭ = −πi(a + 2b + c + 2m + 2n + ρ₁ + ρ₂ − 2) and G = 4(−1)^{ρ₁+ρ₂}G♭ (Lemma P179 of v185; here checked for the saddles of positive volume of the 12 classes; the multiple is odd exactly when one of the signs is −1).
2. **Observation M63 (the term of a saddle; derivation in §2, verified).** Put

       λ = (i/2π)·(aℓ₁²/2 + bℓ₁ℓ₂ + cℓ₂²/2 + Li₂(−x₁) + Li₂(−x₂) + π²/6 − 2πi(mℓ₁ + nℓ₂)),
       G = x₁^{d/2} x₂^{e/2}·2/(√(1+x₁)·√(1+x₂)·√μ₁·√μ₂)        (μ₁, μ₂ the eigenvalues of iH),
       ρ_i = 1 if −Im ℓ_i > π, and 0 otherwise,
       Ω_σ(q) = Σ_{t₁,t₂≥0} (−1)^{dt₁+et₂} q^{at₁² + 2bt₁t₂ + ct₂² − 2mt₁ − 2nt₂}/((q; q²)_{t₁+ρ₁}(q; q²)_{t₂+ρ₂}),

   and for the even form λ♭ (the same with a − 1, c − 1 and the opposite sign of the dilogarithms and of π²/6), G♭ = x₁^{−(d−1)/2}x₂^{−(e−1)/2}/(2·√(1+x₁)·√(1+x₂)·√μ₁·√μ₂) and

       Ω♭_σ(q) = Σ_{t₁,t₂≥0} q^{(a−1)t₁² + 2bt₁t₂ + (c−1)t₂² − 2mt₁ − 2nt₂}·(q; q²)_{t₁+ρ₁}(q; q²)_{t₂+ρ₂}.

   2π·Re λ is the volume of the saddle in the sense of v159. For p odd the series Ω_σ converges absolutely at q = η (a geometric series over periods of length h with the ratios s₁/2, s₂/2); for p even Ω♭_σ(η) is a finite sum. The contribution of the saddle σ to φ(−h/p), for p → ∞ with h fixed, is

       X·e^{λX}·G·Ω_σ(η)·(1 + c₁/X + c₂/X² + …)        (p odd),
       4·X·e^{λ♭X}·G♭·Ω♭_σ(η)·(1 + c₁/X + c₂/X² + …)     (p even),

   with the same coefficients c_k in both lines and for all h. So the dependence on the numerator h and on the residue of p sits in one factor, a value at the root of unity η of order 2h or h. The two lines are one formula (Lemma P180 of v185): 4e^{λ♭X}G♭Ω♭_σ(η) is e^{λX}G times the sum of the summand of Ω_σ over the negative quadrant of indices.
3. **Observation M64 (edge terms; derivation in §3, verified).** A saddle of the sum in one variable, with the other index bounded, gives a term X^{1/2}e^{λ₁X} times a constant, a sum Ω¹(η) of the same kind in one variable, and a factor 1/(1 − s y^b/2) (odd form) or s y^b/(1 − 2s y^b) (even form) from the geometric series in the bounded index (s its sign, y the saddle). The formulas are in §3.
4. **Observation M65 (d3711 = (3, −1, 3; +, +; d = e = −1) at high precision; verified; §4.1).** From the exact values φ(−h/p) for h ≤ 4, 12 ≤ p ≤ 600 (1,569 values to 40 digits):
   - φ(−1/N) = N·e^{λN}(c₀ + c₁/N + …) + N^{1/2}e^{λ₂N}(d₀ + …) with λ = 0.2250548050 + 7.7442288380i (2π·Re λ = 1.4140610442, the volume of the class in v159) and λ₂ = 0.1500365367 + 4.3928584293i, the saddle in one variable of y³ = 1 + y: **2π·Re λ₂ is the volume of the Weeks manifold**, 0.94270736277692772092 (30 digits; the value of the volume is that of v183).
   - Fits over the even N and over the odd N in 150 ≤ N ≤ 600 give the same coefficients: c₀ to 1·10⁻¹³, c₁/c₀ = −0.601105031 + 0.032017586i to 1·10⁻¹⁰, c₂/c₀ = 1.08997 + 0.23000i to 10⁻⁶, d₀ to 1·10⁻⁵. c₀ = 2G = −1.2045395927662 + 1.1000701133624i (item 2, two saddles exchanged by the symmetry of the form) to 5·10⁻¹³, and d₀ = 1.1956643 + 0.7978559i is the value of item 3 to 1·10⁻⁵. v188 has both series from values up to N = 4801: about 50 coefficients c_k and 22 coefficients d_j, c₀ = 2G to 25 digits and d₀ to 15; the growth of the c_k is governed by the two saddles of volume 0 of the class, the d_j are determined by the c_k, and the terms of rate 0 of d3711 are identified there.
   - C(X) = lim φ(−h/p)e^{−λX}/(X·c₀) is the value given by item 2: C(N) = 1; C(X) = −1 ± 2i for X ≡ ½, 3/2 mod 2 (fit: 3·10⁻⁸); C = e(∓1/3) for p ≡ ±1 mod 6 and (−7 ∓ √−3)/2 for p ≡ ±2 mod 6, h = 3 (7·10⁻⁵); −(4 + 3√2) ∓ (1 + 4√2)i for p ≡ ±1 mod 8 and (3√2 − 4) ∓ (4√2 − 1)i for p ≡ ±3 mod 8, h = 4 (1.5·10⁻⁴).
5. **Observation M66 (the census; verified; §4.2, §4.3).** (a) For all 126 functions, at h = 1 (p = 133, 134) and h = 3 (p = 400, 401), φ(−h/p) is the sum of the terms of items 2 and 3 with Re λ within 0.1 of the largest, up to a relative difference below 0.17; the difference is of the order 1/X: for ten functions at X ≈ 150 and h ≤ 5, (φ/leading − 1)·X is the same number for all h and both parities, to 2·10⁻⁵ … 3·10⁻³ for the seven with one leading rate. (b) A saddle in two variables leads for 86 functions (8 classes, β = 1) and an edge term for 40 (4 classes, β = ½). For 32 of the 40, the classes (1, 1, 3; +, +), (1, −1, 3; −, +), (3, 2, 3; −, +), the rate is the volume of the Weeks manifold: |φ(−h/p)| ≍ X^{1/2}e^{0.150037·X}; for the class (3, 1, 1; −, +) it is 0.791583 (x³ + x + 1 = 0). These are the rates of the volume rule of v159 (Observation M40 there, found by fits at odd N and h = 1). (c) The class (3, −1, 3; −, +), which v159 calls oscillating, has two saddles of the volumes 1.328182 and 1.256523 with both arguments beyond π; both terms are present, and their sum fits. (d) At h = 1 the constant of a saddle with both arguments beyond π at even N is (2 − s₁)(2 − s₂) times the constant at odd N: 1 for the classes with s₁ = s₂ = +1, 3 for those with one sign −1 (checked on the exact values of d694: 2.99997).
6. **The answer (interpretation; §5).** The values at the roots of even and of odd order are one object in this sense: the two finite sums have the same saddles (x ↔ 1/x), the same rates, the same power series, and their terms differ only in the factor at η. They are not related by φ(−1/X) ≈ Φ(X)·φ(X): the factor at η is not φ(X) and not φ(X/2). It is a value of the pair (Ω_σ, Ω♭_σ), which has the shape of the pair (odd form, even form) itself: a series with factors 1/(q; q²) that converges at the roots with η^h = −1, and a terminating sum with factors (q; q²) at the roots of odd order; the pair is the set of radial limits of the one series Ω_σ in the disc (v185, Observation M67). This is the pattern of f(q) and ω(q) among the mock theta functions of order 3 (**classical, from memory**: under τ → −1/τ the function f goes to ω, whose series has the factors 1/(q; q²)²_{n+1}), here for functions whose values grow.
7. **What did not work** is in §5 item 6.

---

## 1. The saddles of the two forms

**Lemma P178 ((i) to (iii) proved here, (iv) proved in v185, Lemma P179).** The statement of §0 item 1.

*Proof of (i) to (iii).* The equations of the odd form say s₁x₁^a x₂^b = 1 + x₁ and s₂x₁^b x₂^c = 1 + x₂ after exponentiation (e^{2πim} = s₁), and conversely every solution of these two equations with arguments in (−2π, 0) other than −π gives m, n of the stated kind. Those of the even form say s₁x₁^{a−1}x₂^b(1 + x₁) = 1 and s₂x₁^b x₂^{c−1}(1 + x₂) = 1. With x′ = 1/x: s₁x′₁^{a−1}x′₂^b(1 + x′₁) = s₁(1 + x₁)/(x₁^a x₂^b) = s₁² = 1, and the same in the second variable. The argument of 1/x is in (−2π, 0) and is not −π if that of x is so (ℓ′ = −ℓ − 2πi). This is (i); a saddle beyond π (ρ = 1) goes to one before π (ρ = 0). (ii) H♭ = a − 1 + x′₁/(1 + x′₁) = a − 1 + 1/(1 + x₁) = a − x₁/(1 + x₁) on the diagonal, and b off it. (iii) (G/G♭)² = 16·x₁^d x₂^e·(1 + x′₁)(1 + x′₂)·x′₁^{d−1}x′₂^{e−1}/((1 + x₁)(1 + x₂)) = 16, because (1 + 1/x)/(1 + x) = 1/x. ∎

(iv) is proved in v185 (Lemma P179), with the closed forms. Script, part 1: all 20 saddles of positive volume of the 12 classes; (λ − λ♭)/πi is an integer to 10⁻¹⁸; part 5: G = 4G♭ for the 12 with ρ = (1, 1), and (λ − λ♭)/πi = 2, 3, 1, 3, 1, 2, 2, 3, 5, 4, 6, 2 for them, odd exactly in the classes with a sign −1.

The volumes 2π·Re λ > 0 of the 12 classes (script, part 1; "edge" is the largest volume of a saddle in one variable, §3):

| class (a, b, c; s₁, s₂) | functions | saddles in two variables (ρ if not (1, 1)) | edge | leading |
| --- | --- | --- | --- | --- |
| 1, −1, 3; −, + | 8 | none | 0.942707 | edge |
| 1, −1, 3; +, + | 8 | 1.588647 | 0.942707 | two variables |
| 1, 1, 3; −, + | 8 | 1.885415 | 0.942707 | two variables |
| 1, 1, 3; +, + | 8 | 0.471354 (1, 0) | 0.942707 | edge |
| 3, −1, 1; −, + | 8 | 1.588647 | 0.791583 | two variables |
| 3, −1, 3; −, + | 16 | 1.328182, 1.256523, 0.762120 (0, 1), 0.334480 (0, 1) | 0.942707 | two variables |
| 3, −1, 3; +, + | 10 | 1.414061 (two saddles) | 0.942707 | two variables |
| 3, 1, 1; −, + | 8 | 0.471354 (1, 0) | 0.791583 | edge |
| 3, 1, 3; −, + | 16 | 1.362985, 1.215371, 0.689453 (1, 0), 0.479233 (1, 0) | 0.942707 | two variables |
| 3, 1, 3; +, + | 10 | 1.962738 | 0.942707 | two variables |
| 3, 2, 3; −, + | 16 | 0.425086 (1, 0), 0.382188 (0, 1) | 0.942707 | edge |
| 3, 2, 3; +, + | 10 | 1.700343, 1.528751 | 0.942707 | two variables |

The leading volume of each class is the largest volume of v159 (table of §4 there). In every class the largest saddle in two variables that leads has ρ = (1, 1) in the odd form, so ρ = (0, 0) in the even form.

---

## 2. The term of a saddle (derivation)

**Step 1 (the product; derivation, verified).** Let P(r) = (−ζ; ζ)_r with ζ = e(−1/X), θ = 2πr/X, θ̄ = θ mod 2π, x = e^{−iθ̄} = ζ^r, and J the number of odd multiples of π below θ. Then

    P(r) = exp(−(iX/2π)(Li₂(−x) + π²/12))·((1 + x)/2)^{1/2}·(η; η²)_J·(1 + O(1/X))

for θ̄ away from π. *Derivation.* The function g(θ) = Log(1 + e^{−iθ}) has the period 2π and the mean 0, and ∫₀^θ g = −i(Li₂(−e^{−iθ}) + π²/12). Between two zeros of 1 + e^{−iθ} the Euler–Maclaurin formula gives the first two factors. Near θ_j = (2j+1)π, 1 + e^{−iθ} ≈ i(θ − θ_j), and the points of the sum are θ_j + (2π/X)(ν + α), ν ∈ ℤ, with α = frac(−(2j+1)X/2). By Stirling's formula for Γ(ν + α) and Γ(ν + 1 − α), the sum of Log(i(2π/X)(ν + α)) over the points on both sides exceeds its Euler–Maclaurin value by log(2π/(Γ(α)Γ(1−α))) + iπ(½ − α) = Log(1 − e(−α)), and e(−α) = η^{2j+1}. So every zero that is passed contributes the factor 1 − η^{2j+1}. *Check* (script, part 1b): |P/formula − 1| ≤ 0.85/X at the positions 0.2, 0.4, 0.6, 0.8 of every turn for (p, h) = (1009, 1), (1009, 2), (1009, 3), (1009, 5), (2017, 4) and, up to r < p/2, for (1010, 3), (2018, 5). For h = 1 and p odd the factor beyond θ = π is 1 − η = 2, and with it the formula returns (−ζ; ζ)_{N−1} = 1 at the end of the turn.

For p odd no factor vanishes. For p even, 1 − η^{2j+1} = 0 exactly when h divides 2j + 1; the first such zero is at θ = πh, that is r = p/2, where P vanishes.

**Step 2 (the turns).** In the odd form write r = X(u₁ + τ₁), s = X(u₂ + τ₂) with u_i ∈ [0, 1) and the turn numbers τ_i ∈ {0, …, h − 1}. With q₂(v) = (av₁² + 2bv₁v₂ + cv₂²)/2,

    ζ^{Q(r,s)} = e(−X·q₂(u) − (du₁ + eu₂)/2)·η^{2q₂(τ)}·(−1)^{dτ₁+eτ₂},

because the mixed terms are e(−(aτ₁ + bτ₂)(r − Xτ₁)) = e(X(aτ₁ + bτ₂)τ₁) on the integers r, and likewise in s. So on the pair of turns τ the term is a function of u alone, the same for all τ, times the constant η^{2q₂(τ)}(−1)^{dτ₁+eτ₂}/((η; η²)_{J₁}(η; η²)_{J₂}), with J_i = τ_i before π and τ_i + 1 beyond.

**Step 3 (the sum over a turn).** By Poisson summation the sum over the integers r, s of a turn is the sum over μ, ν ∈ ℤ of integrals with the extra factor e(−μr − νs). Together with the signs s₁^r, s₂^s this is e(−mr − ns) with m, n as in §0, and e(−mr) = e(−mXu₁)·η^{−2mτ₁}. In the variable ℓ = −2πiu the integrand is

    x₁^{d/2}x₂^{e/2}·2/(√(1+x₁)√(1+x₂))·exp(X·Λ(ℓ)),      Λ = (i/2π)(aℓ₁²/2 + bℓ₁ℓ₂ + cℓ₂²/2 + Li₂(−x₁) + Li₂(−x₂) + π²/6 − 2πi(mℓ₁ + nℓ₂)),

and the saddles of Λ are those of §1. The Gaussian integral at a saddle is X²·e^{λX}·(2π/X)/√det(2πiH) = X·e^{λX}/(√μ₁√μ₂). Summing over the turns gives X·e^{λX}·G·W_σ with

    W_σ = Σ_{0≤τ₁,τ₂<h} (−1)^{dτ₁+eτ₂} η^{aτ₁² + 2bτ₁τ₂ + cτ₂² − 2mτ₁ − 2nτ₂}/((η; η²)_{τ₁+ρ₁}(η; η²)_{τ₂+ρ₂}).

**Step 4 (the periods).** For p odd, Π_{j=t}^{t+h−1}(1 − η^{2j+1}) = 1 − η^{(2t+1)h} = 2, and the numerator at τ₁ + h is that at τ₁ times (−1)^{(a+d)h}·(−1)^{2m} = s₁. So the terms of Ω_σ(η) at t₁ + h are s₁/2 times those at t₁, the series converges absolutely, and Ω_σ(η) = g·W_σ (script, part 6: 60 periods against 4W to 10⁻¹⁵ for d3711, h = 2, 3). The term of the saddle is g·X·e^{λX}·G·W_σ = X·e^{λX}·G·Ω_σ(η).

**Step 5 (the even form).** For p even and h odd the sum runs over j ≤ p/2, that is over the turns τ ≤ (h − 1)/2, the last of them up to θ̄ = π. The same steps with (−ζ; ζ)_{j−1} = P(j)/(1 + x) give the phase η^{(a−1)τ₁² + 2bτ₁τ₂ + (c−1)τ₂² − 2mτ₁ − 2nτ₂} (the linear terms give e(((d−1)τ₁ + (e−1)τ₂)/2) = 1) and the factor (η; η²)_{τ₁+ρ₁}(η; η²)_{τ₂+ρ₂}, which vanishes for τ_i + ρ_i > (h − 1)/2. So the sum over the turns is the terminating sum Ω♭_σ(η), and the term is 4·X·e^{λ♭X}·G♭·Ω♭_σ(η).

**What is not justified.** (a) That the saddle is on a contour to which the integral can be deformed, and with which sign of √det. The formula takes √μ₁√μ₂; for the 12 saddles with ρ = (1, 1) both eigenvalues have positive real part; for the saddle with ρ = (1, 0) of d2829 the real parts are 0.79 and −0.047, and the same formula fits (§4.2). (b) The uniformity of step 1 near the zeros, and the tails of the Poisson sum. (c) Which saddles contribute: every saddle of positive volume that was tested does (those within 0.1 of the largest Re λ; §4), but no rule is derived. (d) The power series: the corrections c_k come from the expansion at the saddle, which is the same for all turns; that they are the same for the two forms is observed, not derived.

---

## 3. Edge terms (derivation)

Let the first index stay bounded and the second have a saddle y of the sum in one variable: cℓ − Log(1 + y) = 2πin (n ∈ ℤ + (1 − s₂)/4), λ₁ = (i/2π)(cℓ²/2 + Li₂(−y) + π²/12 − 2πinℓ), H₁ = c − y/(1 + y), ρ as before. For r bounded, ζ^{(ar²+dr)/2} → 1, (−ζ; ζ)_r → 2^r and ζ^{brs} = y^{br} at the saddle, so the sum over r ≥ 0 is 1/(1 − s₁y^b/2). In the odd form the sum over one period 0 ≤ r < p has a second end at r = p − k, where the terms are (s₁/2)·(s₁y^b/2)^{−k}; it contributes −(s₁/2)/(1 − s₁y^b/2), and the two ends together cancel the factor 1/(1 − s₁/2) of g. The term is

    p odd:    X^{1/2}·e^{λ₁X}·y^{e/2}·√2/(√(1+y)·√(iH₁))·Ω¹(η)/(1 − s₁y^b/2),          Ω¹(q) = Σ_{t≥0} (−1)^{et} q^{ct² − 2nt}/(q; q²)_{t+ρ},
    p even:   4·(s₁y^b/(1 − 2s₁y^b))·X^{1/2}·e^{λ₁♭X}·y^{−(e−1)/2}/(√(2(1+y))·√(iH₁♭))·Ω¹♭(η),    Ω¹♭(q) = Σ_{t≥0} q^{(c−1)t² − 2nt}(q; q²)_{t+ρ},

with the saddle of the even form ((c − 1)ℓ + Log(1 + y) = 2πin, H₁♭ = c − 1 + y/(1 + y)) in the second line, where the bounded index gives Σ_{j≥1} s₁^j 2^{j−1}y^{bj}. Ω¹(η) is the sum over one period divided by 1 − s₂/2. The same holds with the roles of the two indices exchanged.

**Heuristic step.** The geometric series is replaced by its value also when it diverges. In the even form it diverges in the cases tested (for the saddle that corresponds to y³ = 1 + y, |2y^b| = 2.30 for b = 1 and 1.74 for b = −1), and the formula fits (§4). In the odd form it converges there (|y^b/2| = 0.43 and 0.58).

For c = 3 and s₂ = +1 the saddle is a root of y³ = 1 + y, and 2π·Re λ₁ = 0.9427073628, the volume of the Weeks manifold (v183); for c = 3 and s = −1 it is a root of y³ + y + 1 = 0 with the volume 0.7915833303. For c = 1 there is no saddle of non-zero volume.

---

## 4. Numerics

`psi_star/v184/partner.py` (2.5 minutes; python-flint, mpmath), with the exact values of d3711 from `values.py` (`values_d3711.json`, 1,569 values, 4 minutes). The exact values are the finite sums in ball arithmetic (128 + 2.4N bits; the radius is below 10⁻³⁰ of the value). The run log ends with `all checks passed: True` (69 checks).

### 4.1 d3711

The two saddles of volume 1.414061 are (θ₁, θ₂) = (5.174582, 3.546338) with (m, n) = (−2, −1) and its image under the exchange of the variables. For the first,

    Ω_σ(q) = Σ (−1)^{t₁+t₂} q^{3t₁² − 2t₁t₂ + 3t₂² + 4t₁ + 2t₂}/((q; q²)_{t₁+1}(q; q²)_{t₂+1}),        Ω♭_σ(q) = Σ q^{2t₁² − 2t₁t₂ + 2t₂² + 2t₂}(q; q²)_{t₁}(q; q²)_{t₂},

and Ω_σ(−1) = 1, Ω♭_σ(1) = 1, Ω♭_σ(e(1/3)) = 1 + 2√−3. With λ♭ = λ − 2πi and G = 4G♭, C(X) = (Ω_σ(η) + Ω_σ′(η))/2 for p odd and C(X) = η^{−2}(Ω♭_σ(η) + Ω♭_σ′(η))/2 for p even.

Fits (least squares at 60 digits) of φ(−1/N)e^{−λN}/N by Σ_{k≤6} c_k N^{−k} + e^{(λ₂−λ)N}N^{−1/2}Σ_{k≤3} d_k N^{−k}, 150 ≤ N ≤ 600:

| | c₀ | c₁/c₀ | c₂/c₀ | d₀ | residual |
| --- | --- | --- | --- | --- | --- |
| N even (226 values) | −1.204539592765885 + 1.100070113363000i | −0.601105031 + 0.032017586006i | 1.089966 + 0.2299961i | 1.195659 + 0.797867i | 1.7·10⁻¹⁵ |
| N odd (225 values) | −1.204539592765807 + 1.100070113363033i | −0.60110503096 + 0.032017586099i | 1.089966 + 0.2299961i | 1.195657 + 0.797852i | 2.1·10⁻¹⁵ |
| items 2, 3 of §0 | −1.204539592766181 + 1.100070113362443i | | | 1.195664274 + 0.797855927i | |

The other numerators, by classes of p modulo 4h (fits of the same shape with 7 + 4, 6 + 3, 5 + 3 coefficients and X ≥ 100, 70, 60 for h = 2, 3, 4; two classes modulo 4h for each line):

| h | p | fitted C | C from Ω_σ, Ω♭_σ | c₁/c₀ of the fit |
| --- | --- | --- | --- | --- |
| 2 | 1 mod 4 | −0.99999998 + 2.00000002i, −1.00000004 + 1.99999996i | −1 + 2i | −0.6011 + 0.0320i |
| 2 | 3 mod 4 | −1.00000006 − 1.99999997i, −0.99999999 − 2.00000001i | −1 − 2i | −0.6011 + 0.0320i |
| 3 | 1 mod 6 | −0.499987 − 0.866012i, −0.500033 − 0.865968i | e(−1/3) | −0.589 + 0.029i, −0.578 + 0.069i |
| 3 | 2 mod 6 | −3.499998 − 0.866015i, −3.500021 − 0.866033i | (−7 − √−3)/2 | −0.600 + 0.034i, −0.605 + 0.032i |
| 3 | 4 mod 6 | −3.500000 + 0.866013i, −3.499979 + 0.866020i | (−7 + √−3)/2 | −0.601 + 0.030i, −0.597 + 0.032i |
| 3 | 5 mod 6 | −0.499986 + 0.866024i, −0.499981 + 0.866075i | e(1/3) | −0.596 + 0.040i, −0.623 + 0.060i |
| 4 | 1 mod 8 | −8.24232 − 6.65632i, −8.24260 − 6.65743i | −(4 + 3√2) − (1 + 4√2)i = −8.24264 − 6.65685i | −0.58 + 0.04i, −0.62 + 0.01i |
| 4 | 3 mod 8 | 0.24195 − 4.65706i, 0.24254 − 4.65648i | (3√2 − 4) − (4√2 − 1)i = 0.24264 − 4.65685i | −0.61 + 0.10i, −0.57 + 0.04i |
| 4 | 5 mod 8 | 0.24305 + 4.65643i, 0.24230 + 4.65679i | (3√2 − 4) + (4√2 − 1)i | −0.56 + 0.07i, −0.59 + 0.00i |
| 4 | 7 mod 8 | −8.24263 + 6.65755i, −8.24222 + 6.65702i | −(4 + 3√2) + (1 + 4√2)i | −0.62 + 0.06i, −0.59 + 0.05i |

The largest relative differences of C are 3.0·10⁻⁸ (h = 2), 6.7·10⁻⁵ (h = 3), 1.5·10⁻⁴ (h = 4). The closed forms in the fourth column are the values of the sums to 10⁻⁴⁰. C(X + 2) = C(X).

### 4.2 Ten functions at X ≈ 150

φ(−h/p) against the sum of the terms of §2, §3 with Re λ within 0.1 of the largest, at p = 150, 151 (h = 1), 301, 303 (h = 2), 451, 452 (h = 3), 601, 603 (h = 4), 751, 752 (h = 5). The table gives R = (φ/leading − 1)·X.

| function | class; d, e | terms used | R | largest difference among the ten values |
| --- | --- | --- | --- | --- |
| d3711 | 3, −1, 3; +, +; −1, −1 | two saddles, edge | −0.5937 + 0.0336i | 7·10⁻⁵ |
| d3734 | 3, −1, 3; +, +; −1, 1 | two saddles, edge | −0.3322 − 0.2730i | 2·10⁻⁵ |
| d4201 | 3, 1, 3; +, +; −1, −1 | one saddle | −0.9452 − 0.2443i | 8·10⁻⁵ |
| d429 | 1, −1, 3; +, +; 1, −1 | one saddle | −0.0783 + 0.5858i | 5·10⁻⁵ |
| d694 | 1, 1, 3; −, +; 1, −1 | one saddle | −1.831 − 0.272i | 2·10⁻⁴ |
| d681 | 1, 1, 3; +, +; 1, −1 | edge, one saddle (1, 0) | −0.197 + 0.208i | 3·10⁻³ |
| d437 | 1, −1, 3; −, +; 1, −1 | edge | 1.903 − 1.974i | 2·10⁻³ |
| d4526 | 3, 2, 3; −, +; −1, −1 | edge, two saddles | −0.88 + 0.42i | 0.03 |
| d3722 | 3, −1, 3; −, +; −1, −1 | three saddles, edge | between −3.7 − 0.5i and 1.4 + 2.3i | 5.9 |
| d2829 | 3, 1, 1; −, +; −1, 1 | edge, one saddle (1, 0) | between −1.5 + 1.0i and 0.1 + 12.6i | 12.6 |

For the first seven, R is the coefficient c₁/c₀ of the leading term at X ≈ 150, the same for the five numerators and both parities. For d3722 two terms of nearby rates (Re λ differ by 0.0114) with different power series are mixed. For d2829 the saddle in two variables (Re λ lower by 0.051) has an eigenvalue of iH with real part −0.047 and large corrections; at larger X the values settle: R = 1.341 + 1.595i at h = 1, p = 400 and 401, and 1.282 + 1.426i, 1.253 + 1.445i at h = 3, p = 601, 602.

### 4.3 All 126 functions at X ≈ 133

The same comparison at h = 1 (p = 133, 134) and h = 3 (p = 400, 401), 504 values:

| class | largest \|φ/leading − 1\| | largest difference of R among the four values of a function |
| --- | --- | --- |
| 1, −1, 3; −, + | 0.102 | 0.012 |
| 1, −1, 3; +, + | 0.094 | 0.003 |
| 1, 1, 3; −, + | 0.066 | 0.002 |
| 1, 1, 3; +, + | 0.055 | 0.036 |
| 3, −1, 1; −, + | 0.129 | 0.007 |
| 3, −1, 3; +, + | 0.131 | 0.009 |
| 3, 1, 3; +, + | 0.072 | 0.002 |
| 3, −1, 3; −, + | 0.170 | 2.2 |
| 3, 1, 1; −, + | 0.065 | 5.9 |
| 3, 1, 3; −, + | 0.069 | 0.70 |
| 3, 2, 3; −, + | 0.058 | 0.68 |
| 3, 2, 3; +, + | 0.165 | 1.2 |

The relative differences up to 0.17 are the first correction c₁/(c₀X): |c₁/c₀| grows with the linear coefficients (22.7 for d4037 with d = e = 5). In the first seven classes (60 functions) the four values of R agree; in the last five (66 functions) several terms of nearby rates contribute.

### 4.4 Even and odd N

At h = 1 the odd form gives the constant g·G·2^{−ρ₁−ρ₂} and the even form 4G♭ (only for ρ♭ = (0, 0)). For the 12 saddles with ρ = (1, 1) of the 8 classes where a saddle in two variables leads, the quotient of the constants (even N over odd N) is (2 − s₁)(2 − s₂) to 10⁻²⁰: 1 in the four classes with two signs +1, and 3 in the four classes with one sign −1, where (λ − λ♭)/πi is odd. On the exact values of d694: |φ(−1/400)|e^{−400 Re λ}/400 divided by the same at N = 401 is 2.99997. For the edge terms the quotient is 1 for the Weeks rate (d681, d437, d4526, d3711) and 3 for d2829 (λ₁ − λ₁♭ = 2πi). For the Weeks rate λ₁ − λ₁♭ = πi, so that the statement "the same constant at even and odd N" depends on which of the two exponents is used at all N; in §4.1 it is that of the odd form, and with that of the even form the constants at odd N would have the opposite sign.

A saddle with ρ = (1, 0) has ρ♭ = (0, 1), and Ω♭_σ(1) is then an empty sum: at h = 1 its term is present for odd N only. For h ≥ 3 it is present for both parities (d681, h = 3: with it R is −0.197 + 0.208i at p = 451 and 452).

---

## 5. Remarks

1. **One object (interpretation).** The radial limits at the roots of even order were obtained in v179 by a route that has nothing in common with the series at the roots of odd order (a contour in two variables, against absolute convergence). The asymptotic behaviour along −h/p treats them alike. The saddles correspond by x → 1/x, which is the mirror of v182 on the level of the saddle equations (Lemma P177 (iii) of v183); the rates are equal; the constants are equal up to the factor 4 (compare the factor 4σσ′ of the double mirror in Theorem 190 of v182); the power series are equal as far as the fits reach (c₁/c₀ to 10⁻¹⁰ for d3711). What distinguishes the two parities of p is the root η: of order 2h with η^h = −1, or of odd order h.

2. **The partner.** The factor at η is the value of the pair (Ω_σ, Ω♭_σ). Its two members are related as the two forms of f are: Ω♭_σ is Ω_σ with a − 1, c − 1 for a, c, the products moved from the denominator to the numerator, and the data (m, n, ρ) of the mirrored saddle. This is the pattern of the double mirror of v182 (α → α − 1 in both variables, b kept), with the base q² and half-integer steps; the rule of v182 for the linear terms was not compared. So x → −1/x takes the pair (odd form, even form) of f to a pair of the same shape, with the roles of the two kinds of roots exchanged: p odd, where f is given by a convergent series at ζ, corresponds to the convergent series Ω_σ at η; p even, where f is given by the terminating sum, corresponds to the terminating sum Ω♭_σ. There is one such pair for each saddle. The pair is the set of radial limits of the series Ω_σ in the disc, and Ω♭_σ is, up to a power of η and a sign, the sum of the summand of Ω_σ over the negative quadrant (v185, Lemma P180 and Observation M67).

3. **Against quantum modularity in its simplest form.** In the form in which it is stated for the Kashaev invariants of knots (**from memory**: Zagier; Garoufalidis and Zagier), φ(−1/X) ≈ φ(X)·Φ(1/X) with one series Φ for all X of a given fractional part, up to the exponential and the power of X. Here the factor that depends on the fractional part is C(X), not φ(X)/φ(0): at X = ½ the quotient of the two is 1 − 2i, at integers 1. The statement that holds is of the vector-valued kind: φ(−1/X) is a sum over saddles of a universal series times a value of a second function at η. For the Kashaev invariant the second function is the invariant itself (from memory); here it is not. No comparison with that literature was made; the search of the literature is planned (`tools/literature_search.py`).

4. **The relation to v159 and v183.** Observation M40 of v159 gave the rate and the power of N at h = 1 and N odd, by fits. Items 2 and 3 of §0 give the leading terms with their constants for all numerators and both parities, and account for the two findings that v159 left open: the oscillating class (two saddles of the volumes 1.328182 and 1.256523 with ρ = (1, 1), and two more of smaller volume), and why the largest volume is the rate (it is the largest among the terms present; all saddles of positive volume that were tested are present). The volume of the Weeks manifold enters in three ways: as the rate of 32 functions (edge term), as the second rate of the ten functions of the class of d3711, whose first rate is 3/2 times it, and (v183) as the volume whose companion at the real place gives the exponent 0.0024569 at odd order for other functions.

5. **The power series.** The coefficients c₁/c₀ depend on d, e (table of §4.2). For the saddles in two variables they are the first terms of the perturbative series of a saddle of a sum of Nahm type; no closed form was derived, and no comparison with the series of the manifolds of v183 (m003(−3,4), m009(4,1) for the volume 1.414061) was made.

6. **What did not work.**

   | what was tried | test and outcome | what it means |
   | --- | --- | --- |
   | φ(−1/X) ≈ Φ(X)·φ(X) (the quotient of quantum modularity) | d3711: C(½) = −1 + 2i, against φ(½)/φ(0) = −1 | the cofactor is not φ(X) |
   | The cofactor φ(X/2) (the involution x → −1/(2x) of level 2) | 4C(X)e(X/2) = φ(X/2) holds for X = 1, 2, ½, 3/2; at X = 1/3 it is 4e(−1/6) against φ(1/6) = 8 + 20√−3 | holds for h ≤ 2 only; the cofactor is a different sum |
   | A test of Ω♭_σ(η) as the radial limit of the series Ω_σ at η of odd order with t ≥ 0.01 | d3711: Ω_σ(e^{−t}) = 1.1997, 1.0825, 1.0406 for t = 0.04, 0.02, 0.01, tending to Ω♭_σ(1) = 1; Ω_σ(e(1/3)e^{−t}) = −13.2 − 2.0i, −17.7 − 3.4i, −4.8 − 0.7i, which do not settle | t was too large, and the comparison lacked the factor η^{−2}: for t ≤ 0.0025 the values converge to η^{−2}Ω♭_σ(η) = (−7 − √−3)/2 (v185, Observation M67) |
   | Fits of φ(−1/N)e^{−λN}/N by a power series in 1/N alone | through 5, 7, 9 values of N in [200, 300]: c₀ = −1.20455 + 1.10007i, −1.2030 + 1.1000i, −1.340 + 1.167i from even N and −1.20453 + 1.10008i, −1.2064 + 1.1003i, −1.069 + 1.035i from odd N | a second exponential is present; the fourth difference of the values (their alternating part) decays with the rate 0.0791 at N = 125 and 0.0768 at N = 250, extrapolated 0.0745, against Re(λ − λ₂) = 0.0750; this led to the saddle in one variable |
   | The edge term with the full factor g = 1/((1 − s₁/2)(1 − s₂/2)) | at odd p the prediction was off by the factor 1 − s/2 of the bounded index: d₀ of d3711 twice the fitted value, d681 by 0.4997, d437 by 1.51 | the upper end of the period contributes −(s/2)/(1 − sy^b/2); the factor of the bounded index cancels |
   | p not prime to h in the test of all functions (p = 201, h = 3) | d681: \|φ/leading − 1\| = 0.89 | e(−3/201) = e(−1/67): the formulas are for gcd(p, h) = 1 |
   | The comparison at X ≈ 60 … 70 for the classes where an edge term leads | d2901 at h = 3, p = 200: \|φ/leading − 1\| = 0.51; d437 at h = 5: R = −1.15 − 0.01i at p = 302 and 1.88 − 2.01i at p = 602, against 1.90 − 1.97i | terms of rates 0.05 … 0.09 below the leading one, times X^{1/2}, with large corrections; the term of 6 per cent of d437 at X = 60 has the rate 0 and the power X^{3/2} (v185, Observation M69) |
   | The saddles at 60 digits by the refinement of the double-precision search | G♭ was accurate to 10⁻³¹ only, and C(2/3) differed from (−7 − √−3)/2 by 10⁻³¹ (Newton's method stopped at the tolerance of the search) | fixed: six Newton steps at full precision; the closed forms of C hold to 10⁻⁴⁰ |

---

## 6. Open

1. A check of this addendum by the second instance.
2. Proofs: step 1 uniformly near the zeros; the contour through the saddles; which saddles contribute; the equality of the power series of the two forms. (Evidence on the contributing saddles from the growth of the coefficients and from the terms of rate 0: v187, v188; among them are saddles on the lines arg x = 0 and arg x = −π that the list of §1 excludes.)
3. Is the pair (Ω_σ, Ω♭_σ) the set of limit values of one function in the disc, and what are its values at −1/Y: does the map applied twice return to f? Answered in v185: the pair is the set of radial limits of the series Ω_σ (Observation M67 there), and at e(−1/N) the partner of d3711 grows with the volume of the regular ideal tetrahedron as rate, so the map does not return to f (Observation M68).
4. A closed form for λ − λ♭ ∈ πiℤ and for the sign in G = ±4G♭: Lemma P179 of v185.
5. The term of d437 at X ≈ 60: at h = 1 it is Z·N^{3/2}e^{iπN/3} with Z = −2e^{iπ/4} (N even) and (2/3)e^{iπ/4} (N odd), of rate 0, and not a term of a saddle of the list (v185, Observation M69; exact formulas in v187, Theorems 193 and 194). For the two saddles of volume 0 of this class the formula of Observation M63 does not give what is observed (v187, Observation M73: one of them appears, with 3/2 times the formula at odd N and with the same term at even N, where the formula gives 0). Open: a rule for the saddles with one eigenvalue of negative real part.
6. The same analysis for the 790 other sign-twist functions (a factor (−q), or an even quadratic coefficient), where the values at the roots are of other kinds (v180, v181).
7. The literature: asymptotics of Nahm sums at roots of unity and quantum modularity with a partner function (not searched here).

## Scripts

`psi_star/v184/partner.py` with `run_log.txt`; `psi_star/v184/values.py` with `values_log.txt` and `values_d3711.json`; `psi_star/v184/README.md`.
