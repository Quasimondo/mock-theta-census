# Mock theta search: addendum v166 (the two classes without saddle volume that are built on the fifth-order functions, written as sums over the shifted family Φ(e ± 2j) with the weights (−q; q)_{j−1}: for the class (1, −1, 2) this is an exact convergent formula, for the class (1, 1, 2) the series diverges but is the expansion near q = −1 to every order, with a proved error bound; the constant 3 + √5 and the coefficient 6φ + 4 follow)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v165.md`. Task: open item 3 of v165, a derivation of d259 ≈ 2(f₀ − f₁) at q = −1.

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v165/check_v165_168.py`, one script for v165 to v168, own code from the texts; nothing from `cells.py`, `ratio.py`, `shifted.py`, `limits.py`, `evenroots.py`; 6 minutes). **Lemma P159** (i) at six random points; (ii) both claims as series (k = −5, …, 0); (iii) at the roots of order 2, 4, 6, 8 for −3 ≤ r ≤ 6. **Theorem 157** as Laurent series against the double sums for d = −3, −1, 1, 3 and e = 0, 2, 4. **Theorem 158** for d259 at q = −e^{−t} (d259 from its double sum): the orders after J = 1, …, 8 terms are 1.04, 1.03, 2.06, 2.05, 3.08, 3.06, 4.10, 4.08 between t = 0.005 and 0.0025; **Corollary 33**: the remainder over t² is 139, 133. **Lemma P160** (c) at t = 0.01: |T_n(e)| is at most 0.022 times its bound (e = 0, 2, 4, all n); max h = π²/60; Li₂(1/φ) = π²/10 − log²φ. **Observation M44** (a): the radial limits of σ₁, σ₂ at e(1/2), e(1/4), e(1/6), e(3/8), two Richardson steps from 1 − ρ = 0.004, 0.002, 0.001, equal the terminating sums to 9·10⁻³ relative; σ(i) = −4 − 2i, σ₂(i) = 2 + 4i. The proofs were read: P159 (i) to (iii), including the uniqueness of a 2M-periodic solution; Theorem 157; P160 (a) (the entire function, D(0) = 0, the pairs of factors in [0, 1 + t]), (b) (the bound for (w; q)₂ with t ≤ δ′²/4 and the P = ⌊log 2/(2t)⌋ steps), (c) (the integral comparisons, h′, the maximum at e^{−2u} = 1/φ); Theorem 158 in both ranges of n; Corollary 33 term by term (j = 1, 2, 3 give 2 − 2ρ + (4 − 6ρ)t). No gap. Slips of my own: the sum over j in Theorem 157 cut at j = 60 (its terms are of order q^j only), a shift by q^{−j} applied after truncation, and σ_r near ρ = 1 computed with 300 bits, where terms of size e¹⁰⁰ cancel.

**Stress test (round 21)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v21_neon.md`, standalone script `psi_star/v175/stress_v21_neon.py`): nothing violated, no gap in any proof. **Lemma P159** verified at 6 exact complex points (`< 10⁻⁴⁰`), as exact Laurent series to `q²⁵⁰` (`−8 ≤ k ≤ 0`), and at even `N ≤ 12` (`−5 ≤ r ≤ 8`); **Theorem 157** verified to `q²⁵⁰` (`d ∈ {−3, −1, 1, 3}, e ∈ {0, 2, 4}`); **Lemma P160** (`max |T_n|/bound = 0.0215`, `Li₂(1/φ)` to 45 dps), **Theorem 158** (`d259, d287, d346, d61`, `J = 1..8`), **Corollary 33**, and **Observation M44** (a) (300 dps at `e(1/2), e(1/4), e(1/6), e(3/8)`) and (b) (`d259` at `i e^{−t}`, orders `1.22, 2.39, 3.54` at `J = 2, 6, 10`) all confirmed.

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (numerically, no proof), **classical** (from memory, not looked up), **interpretation**.

Notation of v161 and v163. Φ(e) = Φ_{2,+}(e) = Σ_{n≥0} q^{n²+en/2}/(−q)_n for even e, so f₀ = Φ(0), f₁ = Φ(2) are the fifth-order mock theta functions and Φ(e) + Φ(e + 2) = 2 + q^{1+e/2}·Φ(e + 4) (Lemma P156). T_n(e) = q^{n²+en/2}/(−q)_n. G(z) = Σ_{m≥0} z^m q^{m(m−1)/2}/(−q)_m and H(z) = G(−z); σ_r = G(q^r), π_k = H(q^k), σ = σ₁, π = π₁. The two classes are 𝔉_B(d, e) = Σ q^{(m²+2mn+2n²+dm+en)/2}/((−q)_m(−q)_n) = Σ_n T_n(e)·σ_{r+n} with d = 2r − 1, and 𝔉_A(d, e) = Σ (−1)^m q^{(m²−2mn+2n²+dm+en)/2}/((−q)_m(−q)_n) = Σ_n T_n(e)·π_{k₀−n} with d = 2k₀ − 1. In the census: d259, d287, d316 = 𝔉_B(1, e) and d346, d376, d404 = 𝔉_B(3, e); d61, d81, d101 = 𝔉_A(1, e) and d124, d147, d170 = 𝔉_A(3, e), for e = 0, 2, 4. φ = (1 + √5)/2. Near q = −1: q = −e^{−t}, t > 0.

---

## 0. Summary

1. **Lemma P159 (proved, given Lemma P158 (ii) of v163; §1).** (i) The sums P^{(J)}(z) = −2·Σ_{j=1}^{J} (−q)_{j−1} q^j z^{−j} satisfy P^{(J)}(z) + (1 − z)·P^{(J)}(zq) = 2 − 2(−q)_J z^{−J}; G satisfies the same equation with right side 2. (ii) π = 1 − Σ_{n≥0} (−1)^n q^{n+1}(−q)_n, and for k ≤ 0

       π_k = 2·Σ_{j≥1} (−1)^{j−1} (−q; q)_{j−1} q^{j(1−k)}.

   (iii) At a root of unity ζ of even order 2M the terminating sum 1 + Σ_i (−1)^i ζ^{r+i}(ζ^r; ζ)_i equals −2·Σ_{j=1}^{M} (−ζ; ζ)_{j−1} ζ^{j(1−r)}, for every integer r.
2. **Theorem 157 (proved, given Lemma P159; §2).** For odd d = 2k₀ − 1 and even e,

       𝔉_A(d, e) = Σ_{0≤n<k₀} T_n(e)·π_{k₀−n} + 2·Σ_{j≥1} (−1)^{j−1} (−q; q)_{j−1} q^{j(1−k₀)}·Φ^{≥k₀}(e + 2j),

   where Φ^{≥k}(e) is Φ(e) without its terms n < k. The series converges for |q| < 1. For d = −1 it is 𝔉_A(−1, e) = 2·Σ_j (−1)^{j−1} q^j (−q)_{j−1} Φ(e + 2j), and for the census members with d = 1 it is π + 2·Σ_j (−1)^{j−1}(−q)_{j−1}(Φ(e + 2j) − 1). The false theta function π occurs only in the k₀ first terms.
3. **Lemma P160 (proved; §3).** At q = −e^{−t}: (a) G(z) = 1 + z·Σ_{i≥0} (−q)^i (z; q)_i, and |G(z)| ≤ 9/t for real |z| ≤ 1. (b) For δ ≤ |z| ≤ 1, z real, the remainder τ^{(J)}(z) = G(z) − P^{(J)}(z) is at most C₁·|(−q)_J| + C₂·t^{−1}e^{−c/t}, and |(−q)_J| ≤ 2^J J!·t^{⌈J/2⌉}. (c) |T_n(e)| ≤ (4/t)·e^{h(nt)/t} for e ≥ 0, with h(u) = −u² + (π²/6 − Li₂(e^{−2u}))/4 ≤ π²/60.
4. **Theorem 158 (proved, given Lemma P160 and Theorem 157; §4).** Let e ≥ 0 be even and J ≥ 0. At q = −e^{−t}, t → 0:

       𝔉_B(2r − 1, e) = −2·Σ_{j=1}^{J} (−q; q)_{j−1} q^{j(1−r)}·Φ(e − 2j) + O(t^{⌈J/2⌉−2}·e^{π²/(60t)})        (r ≥ 1),

   and the sum of Theorem 157 cut after j = J has the error O(t^{⌈J/2⌉−3}·e^{π²/(60t)}). The term j has the factor (−q)_{j−1} = O(t^{⌈(j−1)/2⌉}), and Φ(e ∓ 2j) is a combination of f₀, f₁ and 1 with Laurent polynomials in q as coefficients. For the class (1, 1, 2) the full series over j diverges for every |q| < 1.
5. **Corollary 33 (proved, given Theorem 158 and the hypothesis (H) on f₀, f₁ at q = −1, which is Theorem 159 of v167; §4).** If |f₀| ≥ c·t^a·e^{π²/(60t)} and ρ = f₁/f₀ stays bounded, then d259/f₀ = 2 − 2ρ + (4 − 6ρ)·t + O(t²). With ρ → −φ (Theorem 159 of v167) this gives the limit 3 + √5 of v164 and the coefficient 6φ + 4 = 13.708 for the term in t.
6. **Observation M44 (verified here; proved in part: (b), at every root of even order, is Theorem 160 of v168; §5).** (a) The radial limit of σ_r at a root of unity is the terminating sum of Lemma P159 (iii) (six roots, orders 2 to 8). (b) Near q = i the expansion of Theorem 158 for d259 holds with the orders 1, 2, 3 after J = 2, 6, 10 terms, where the factors 1 + q², 1 + q⁶, 1 + q¹⁰ of (−q)_J are small. So the expansion is expected at every root of even order.

Numerical side of items 4 and 5 (`psi_star/v166/shifted.py`): for d259, d287, d346 and d61 the difference to the first J terms, divided by f₀, has the orders 1, 2, 3, 4 in t after J = 1, 3, 5, 7 terms (measured 1.00 to 1.05, 2.00 to 2.08, 2.99 to 3.10, 3.97 to 4.13 between t = 0.005 and 0.0025). (d259 + 2Φ(−2))/(t·f₀) = 17.88, 15.27, 14.41, 14.05 at t = 0.02, 0.01, 0.005, 0.0025, extrapolated 13.68, against 6φ + 4 = 13.71.

---

## 1. The series in (−q; q)_{j−1}

**Lemma P159 (proved, given Lemma P158 (ii) of v163).** The statements of §0 item 1.

*Proof.* (i) G(z) + G(zq) = Σ z^m q^{m(m−1)/2}(1 + q^m)/(−q)_m = 2 + Σ_{m≥1} z^m q^{m(m−1)/2}/(−q)_{m−1} = 2 + z·G(zq). For P = P^{(J)}: P(zq) = −2Σ_{j≤J}(−q)_{j−1}z^{−j}, so P(z) + (1 − z)P(zq) = −2Σ_{j=1}^{J}(−q)_{j−1}(1 + q^j)z^{−j} + 2Σ_{j=1}^{J}(−q)_{j−1}z^{1−j} = −2Σ_{j=1}^{J}(−q)_j z^{−j} + 2Σ_{j=0}^{J−1}(−q)_j z^{−j} = 2 − 2(−q)_J z^{−J}.

(ii) By Lemma P158 (ii), π_k = 2 − (1 + q^k)π_{k+1} for all integers k, so π = 2Σ_{n<N}(−1)^n(−q)_n + (−1)^N(−q)_N·π_{N+1} for every N. On the other side q^{n+1}(−q)_n = (−q)_{n+1} − (−q)_n gives 1 − Σ_{n<N}(−1)^n q^{n+1}(−q)_n = 2Σ_{n<N}(−1)^n(−q)_n + (−1)^N(−q)_N. The difference is (−1)^N(−q)_N(π_{N+1} − 1), and π_{N+1} − 1 = O(q^{N+1}). This is the first claim. Let Λ_k be the right side of the second claim; it converges for k ≤ 0 since |q^{1−k}| < 1. With y = q^{1−k}: (1 + 1/y)·Λ_k + Λ_{k−1} = 2Σ_{j≥1}(−1)^{j−1}(−q)_{j−1}(1 + q^j)y^j + 2Σ_{j≥1}(−1)^{j−1}(−q)_{j−1}y^{j−1} = 2Σ_{j≥1}(−1)^{j−1}(−q)_j y^j + 2Σ_{j≥0}(−1)^j(−q)_j y^j = 2, which is Λ_{k−1} = 2 − (1 + q^{k−1})Λ_k, the recurrence of π_k. And Λ₀ = 2Σ_{n≥0}(−1)^n q^{n+1}(−q)_n = 2 − 2π = π₀. So Λ_k = π_k for all k ≤ 0.

(iii) Call the two sides a_r and b_r. Both depend only on r mod 2M. In a_r the terms with i ≥ 2M vanish, because (ζ^r; ζ)_i then contains the factor 1 − ζ⁰. (1 − ζ^r)(ζ^{r+1}; ζ)_i = (ζ^r; ζ)_{i+1} gives (1 − ζ^r)·a_{r+1} + a_r = (1 − ζ^r) + 1 + ζ^r = 2 (the sums cancel except for the term i = 0 of a_r). By (i) with z = ζ^r and J = M, (1 − ζ^r)·b_{r+1} + b_r = 2 − 2(−ζ; ζ)_M ζ^{−Mr} = 2, since (−ζ; ζ)_M contains 1 + ζ^M = 0. A solution of this recurrence with period 2M is unique: s₀ = 2 from r = 0, and s_{r+1} = (2 − s_r)/(1 − ζ^r) for 1 ≤ r < 2M makes s_{2M} an affine function of s₁ with slope ±Π 1/(1 − ζ^r) ≠ 0, so s_{2M} = 2 fixes s₁. ∎

*Remarks.* 1. P^{(∞)}(z) = −2Σ_{j≥1}(−q)_{j−1}(q/z)^j is the solution of the equation of G as a series in 1/z. It converges for |z| > |q| and there G(z) − P^{(∞)}(z) is not zero: it is (−z; q)∞(−q/z; q)∞(q; q)∞/((−q; q)∞(q/z; q)∞), by the bilateral sum Σ_{n∈ℤ} (−1)^n q^{n(n−1)/2} z^n/(b; q)_n = (z, q/z, q; q)∞/((b, b/z; q)∞) (**classical**: a limit of Ramanujan's ₁ψ₁ sum; checked numerically at three points for b = −q). The difference vanishes at z = −q^k, k ≤ 0, which is (ii). At z = q^r, r ≥ 1, the series diverges: these are the points that the class (1, 1, 2) needs.

2. (ii) and (iii) are of the type of σ = 1 + Σ (−1)^n q^{n+1}(q)_n (Andrews, Dyson, Hickerson; v163). Whether they are in the literature was not searched.

---

## 2. The class (1, −1, 2)

**Theorem 157 (proved, given Lemma P159).** The statement of §0 item 2.

*Proof.* The double series converges absolutely. The sum over m is π_{k₀−n} (v163, proof of Theorem 155). For n ≥ k₀ the index is ≤ 0, and Lemma P159 (ii) gives π_{k₀−n} = 2Σ_j (−1)^{j−1}(−q)_{j−1}q^{j(1−k₀)}q^{jn}. The double sum over n ≥ max(k₀, 0) and j ≥ 1 converges absolutely, since |(−q)_{j−1}| is bounded and 1 − k₀ + n ≥ 1. Summing over n first gives Σ_{n≥k₀} T_n(e)q^{jn} = Φ^{≥k₀}(e + 2j). ∎

*Remarks.* 1. Checked as Laurent series below q²⁰⁰ against the double sums for d = −3, −1, 1, 3 and e = 0, 2, 4, and for the six census members against the census coefficients.

2. Theorem 155 of v163 writes 𝔉_A(1, e) = C_e·π + (remainder) with a Lambert-type series C_e. There π_{1−n} was split as α_n·π + ρ_n, and both parts grow like q^{−n²/2}. Lemma P159 (ii) is the statement that they cancel to a series in q^n. So the class is a sum over the shifted fifth-order family, plus k₀ terms with π.

3. Φ(e + 2j) = α·f₀ + β·f₁ + γ with Laurent polynomials α, β, γ in q, by Lemma P156. Their degrees grow like j²/4, so the sum over j cannot be split into three convergent series.

---

## 3. Bounds at q = −e^{−t}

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

## 4. The expansion near q = −1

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

---

## 5. Other roots of unity

**Observation M44 (verified here; proved in part: (b) is Theorem 160 of v168).** The statement of §0 item 6.

(a) `shifted.py`, part 5: σ_r(ρζ) from the definition at 1 − ρ = 0.002, 0.001, extrapolated linearly, against the terminating sum, for ζ = e(1/2), e(1/4), e(1/6), e(3/8), e(1/3), e(1/5) and r = 1, 2: relative difference at most 1.1·10⁻². Examples: σ(−1) = −2, σ(i) = −4 − 2i, σ₂(i) = 2 + 4i. For σ itself this is the known behaviour of σ at roots of unity (Cohen, Zagier; **classical**, from memory). At the roots of even order the value is −2Σ_{j≤M}(−ζ)_{j−1}ζ^{j(1−r)} by Lemma P159 (iii).

(b) d259 at q = i·e^{−t}: |X + 2Σ_{j≤J}(−q)_{j−1}Φ(−2j)|/max(|f₀|, |f₁|):

| t | J = 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0.005 | 5.7 | 0.33 | 0.35 | 0.28 | 0.42 | 0.077 | 0.080 | 0.068 | 0.093 | 0.029 |
| 0.0025 | 5.5 | 0.14 | 0.15 | 0.12 | 0.19 | 0.015 | 0.016 | 0.012 | 0.019 | 0.0025 |

The orders are 0.05, 1.2, 1.2, 1.3, 1.2, 2.4, 2.4, 2.5, 2.3, 3.5: they jump at J = 2, 6, 10. One further value, t = 0.00125 (not in the script, 40 seconds): 0.067, 0.072, 0.055, 0.090, 0.0033, 0.0036, 0.0028, 0.0044, 0.00028 for J = 2, …, 10, orders 1.1 and 2.2 and 3.2. The proof as in §4, with the bound of Lemma P160 (c) at q = ζ·e^{−t}, is in v168 (Lemma P162, Theorem 160).

---

## 6. Remarks

1. **What did not work.**

   | what was tried | test and outcome | what it means |
   | --- | --- | --- |
   | An exact remainder for the class (1, 1, 2): the power-series solution K_J(z) of the equation of z^J·τ^{(J)}(z) | Its coefficients are k_{J+i} = q^{i(i−1)/2}/(−q)_i: it is G itself plus the terms that were subtracted | No formula for the remainder; the bound of Lemma P160 (b) comes from iterating the equation twice instead |
   | The assumption that bounds on the terms cannot give the expansion, because the series of f₀ at q = −e^{−t} alternates | Σ|T_n| against |f₀|: the same exponential rate (0.1810 and 0.1774 at t = 0.005) | The assumption was wrong, and Theorem 158 has a short proof |
   | The expansion of d259 at a root of order 6, q = e(1/6)·e^{−t}, t = 0.01 and 0.005 (scratch run, not in the script) | Relative differences 0.9 to 1.6 for J = 3, …, 7 at both values of t, no order visible | The scale max(|f₀|, |f₁|) is only 473 at t = 0.005, so the terms that are exponentially smaller are not yet small; smaller t was not run |

2. The two classes built on σ and π are now reduced to the fifth-order functions near q = −1. The class of d1151 (third-order f) and the fourth class (sums over ψ₀, ψ₁) were not treated this way.

---

## 7. Open

1. A check of this addendum by the second instance.
2. (H) is Theorem 159 of v167 (elementary: the odd terms of f₀ are R = x²/(1 − x) = 2.89 times the even ones at the maximum x = φ^{−1/2}, so ρ → x(1 + R)/(1 − R) = −φ). Whether the asymptotics of f₀, f₁ at q = −1 are in the literature in this form was not looked up.
3. Theorem 158 for e < 0. At the other roots of even order it is Theorem 160 of v168.
4. The same for the class of d1151 and the fourth class.
5. Whether Lemma P159 (ii), (iii) and the series Σ(−q)_{j−1}w^j are in the literature (Fine's function F(−1, 0; w); Lovejoy and Osburn on double sums).

## Scripts

`psi_star/v166/shifted.py` with `run_log.txt` (2 minutes; python-flint; reads `census2/cands2.json`, writes nothing); `psi_star/v166/README.md`.
