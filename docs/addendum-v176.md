# Mock theta search: addendum v176 (the functions below the termwise bound at q = 1: a sign (−1)^m on a variable with the factor (−q)_m removes the interior maximum, and the sum over m becomes its value at the boundary, 1/(1 + 2y^b), up to exponentially small terms; so the 194 census functions with the factors (−q)_m, (−q)_n and a sign grow with the exponent of the single sum over n, which for 166 functions of the class "neither" is again a dilogarithm value that is not rational, and the 194 functions with (−q)_m, 1/(−q)_n and a sign tend to 2/3; with this, all 916 functions of sign-twist type are settled at q = 1, and all 361 of the class "neither" have a proved exponent)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v175.md`. Task: open item 3 of v173, the functions that grow below the termwise bound.

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v176/check_v176.py`, own code from the text; nothing from `boundary.py`; 45 seconds). **Lemma P170**: (b) on a grid (σ from −½ to 400, θ ≤ 2π/3, t = 0.01) log|P(s)| stays below (B(u⁺) + θ²/4)/t, with room (largest difference −0.015); ∫φ_θ = θ²/4 by quadrature and the formula for Re Li₂(e^{iα}); (c) |log P(s) − s·log 2| ≈ 5.3·t at three t; (d) for five r. **Theorem 175**: the four samples of the table: I_n as an alternating sum at 60 digits to the printed digits, and |I_n − L_n| (trapezoidal rule, step 0.02, double precision) 6·10⁻¹⁵, 7·10⁻¹⁴, 3·10⁻¹², 4·10⁻¹⁴, within the bound for T_n or the accuracy of the quadrature; θ₀(a/2 + ¼) = π/2. **Theorem 176**: the 194 functions (−, +; (−q)_m, (−q)_n) from the double sums in ball arithmetic (the inner sums alternate with terms up to e^{M/t}), f/ψ^{(c,e)} at t = 0.02, 0.01, 0.005, two Richardson steps: the errors of the table by row (largest 2·10⁻⁴, absolute), the constants (1/φ³ and 1/√5 exactly); the census exponents at q = 1 equal k_c(v_c)/(4π²) within 7·10⁻¹⁰. **Theorem 177**: the 194 functions (−, +; (−q)_m, 1/(−q)_n), all with s₂ = +1, extrapolate to 2/3 within 8.6·10⁻⁴; the five rows of the table to the printed digits; |f − 2/3| ≤ 0.022 at t = 0.005, (f − 2/3)/t between −4.46 and 0.74. **Corollary 41**: the 19 forms are the same in both families, both hypotheses hold (largest left sides 5·log²2/2 and log²2, smallest margins 0.69 at (3, −1, 1) and 1.17 at (3, 2, 2)); 300 + 228 + 194 + 194 = 916, and the 166 "neither" functions of the family of Theorem 176 are those with c = 2, 3. **Observation M52** (a), (b), (c) as above. The proofs were read: P170 (b) (φ_θ ≥ 0 and decreasing in j, the strip [−t/2, 0], the integral θ²/4, log P(σ) ≤ B(u)/t + log 2), (c), (d); Theorem 175 (the residues of 1/sin, the left side −cosh(πτ), (a/2 + ¼)θ₀ = π/2 and the gain −π²/(2a + 1), the uniform limit with Lemma P170 (c)); Theorem 176 (B(u) ≤ u·log 2 and the maximum Q* of a concave quadratic); Theorem 177 (dominated convergence with |γ_n| ≤ Cϑ^n). No gap. Two slips of my own: in an mpmath test I mixed Python's float π into the argument, which limits the accuracy to 10⁻¹⁶ against a tolerance of 10⁻²⁰; and I first compared the errors of M52 (b) as relative ones, while the table gives absolute errors (both recorded in `docs/checking-pitfalls.md`).

**Stress test (round 22)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v22_neon.md`, standalone script `psi_star/v188/stress_v22_neon.py`): nothing violated, no gap in any proof. **Lemma P170** (b)–(d) verified in Arb/mpmath (`∫ φ_θ = θ²/4` to `2.30·10⁻⁴¹`, Mellin identity to `1.55·10⁻³⁴`, grid excess `−1.1734 < 0`); **Theorem 175** and **Observation M52** (a) upgraded to C-level `acb_poly` Euler `q`-expansions resolving all four table rows below the theorem's bound (`1.44·10⁻¹⁶`, `4.28·10⁻²⁹`, `3.12·10⁻¹²`, `7.13·10⁻⁴⁰`) plus a new adversarial case `(3, −1, 1), n = 12, t = 0.02` (`3.59·10⁻²⁸ ≤ 6.32·10⁻²⁷`); **Corollary 41** confirmed (`300 + 228 + 194 + 194 = 916`, `19` forms, margins `0.689` and `1.170`, `166/361` "neither"); **Theorem 176** / **M52** (b) across all `194` functions (`max abs err 1.60·10⁻⁴`, census `κ` err `7.48·10⁻¹⁰`); **Theorem 177** / **M52** (c) across all `194` functions (`max ext err 8.57·10⁻⁴`, `max |f − 2/3| = 0.0223`, slope `∈ [−4.46, 0.74]`) plus synthetic adversarial `s₂ = −1` control converging to `2/9`.

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (numerically, no proof), **classical**.

Notation of v173 and v174: f(q) = Σ_{m,n≥0} s₁^m s₂^n q^{(am²+2bmn+cn²+dm+en)/2} F₁(m)F₂(n), Q(u, v) = (au² + 2buv + cv²)/2 positive definite, B(u) = Li₂(−e^{−u}) + π²/12 (so B′(u) = log(1 + e^{−u}), B(0) = 0), κ_term, κ(ζ); y_c the root of y^c(1 + y) = 1 in (0, 1), v_c = −log y_c, k_c(v) = −cv²/2 + B(v), ψ^{(c,e)} = Σ_n q^{(cn²+en)/2}(−q)_n. Throughout q = e^{−t}, t → 0⁺, F₁(m) = (−q)_m and s₁ = −1. Further

- P(s) = (−q)_∞/(−q^{s+1}; q)_∞ for Re s > −1, so P(m) = (−q)_m;
- g_n(s) = q^{(as²+ds)/2+bns}·P(s), and I_n = Σ_{m≥0} (−1)^m g_n(m), the sum over m at a fixed n;
- θ₀ = π/(a + ½), τ₀ = θ₀/t, and L_n = ½·∫_{−τ₀}^{τ₀} g_n(−½ + iτ)/cosh(πτ) dτ;
- G(u; v) = −au²/2 − bvu + B(u) and M(v) = sup_{u≥0} G(u; v) ≥ 0. The terms of I_n are of size e^{G(mt; nt)/t}.

---

## 0. Summary

1. **Lemma P170 (proved; §1).** (a) P is analytic in Re s > −1. (b) For s = σ + iτ with σ ≥ −½ and θ = t|τ| ≤ θ₁ < π: |P(s)| ≤ C·e^{(B(u⁺)+θ²/4)/t}, u = tσ, u⁺ = max(u, 0). (c) For |s| ≤ S, Re s ≥ −½: log P(s) = s·log 2 + O(t), uniformly. (d) ½·∫_{−∞}^{∞} r^{−½+iτ}/cosh(πτ) dτ = 1/(1 + r) for r > 0.
2. **Theorem 175 (the sum over m; proved, given Lemma P170; §2).** For a ≥ 1 and all n ≥ 0, with v = nt: I_n = L_n + T_n, where

       |L_n| ≤ C·e^{bv/2},     L_n − 1/(1 + 2e^{−bv}) → 0 uniformly for v ≤ V,     |T_n| ≤ (C/t)·e^{C₁v}·e^{(M(v) − π²/(2a+1))/t}.

   So the alternating sum, whose terms are as large as e^{M(v)/t}, equals the value 1/(1 + r) of the geometric series Σ (−r)^m at r = 2e^{−bv}, where the series itself diverges for r ≥ 1, up to o(1) and a term that is exponentially small if M(v) < π²/(2a + 1).
3. **Theorem 176 (proved, given Theorem 175; §3).** Let F₂ = (−q)_n, s₂ = +1, and log²2·(a + c − 2b)/(2(ac − b²)) < π²/(2a + 1). Then

       f/ψ^{(c,e)} → 1/(1 + 2y_c^b),        t·log|f| → k_c(v_c).

   So κ(1) = k_c(v_c)/(4π²): the exponent of the single sum over n, the maximum of the termwise exponent on the boundary u = 0. It is 1/240, 0.0024569, 0.0017469 for c = 1, 2, 3.
4. **Theorem 177 (proved, given Theorem 175; §3).** Let F₂ = 1/(−q)_n, s₂ = ±1, and log²2·c/(2(ac − b²)) < π²/(2a + 1). Then f(e^{−t}) → (1/3)·1/(1 − s₂/2): 2/3 for s₂ = +1. This is the regularised value f°(1) of v159, now as a radial limit.
5. **Corollary 41 (proved, given Theorems 176, 177, Theorems 168, 169 of v173, v174 and Lemma P155 of v159; §4).** In the census, at q = 1:
   - the 194 functions with (−, +; (−q)_m, (−q)_n) have the exponents of Theorem 176, which are the measured ones; the 166 of them with c = 2, 3 are of the class "neither";
   - the 194 functions with (−, +; (−q)_m, 1/(−q)_n) tend to 2/3;
   - so all 916 functions of sign-twist type are settled at q = 1: 300 with two factors 1/(−q) converge (Lemma P155), 228 grow with κ_term (v173, v174), 194 with the boundary exponent, and 194 tend to 2/3;
   - each of the 361 functions of the class "neither" has a proved exponent at one root: 181 by v174 and 166 here, none of them with a rational form of denominator up to 480 (that they are not rational multiples of π² is not proved; v173, §2, Remark 2), and 14 with 1/240 by Theorem 168. *(Note of 29 Dec 2026: the answer to search request S14 writes the three exponents as Rogers dilogarithm values of elements of the Bloch group that are not torsion, and names a preprint that would give transcendence if it holds; see the note in `docs/addendum-v173.md`, §2, item 2. Irrationality stays not proved.)*
6. **Observation M52 (verified; §4).** (a) For four samples, I_n computed as an alternating sum (terms up to 2·10⁴) and L_n by quadrature agree to between 10⁻¹² and 10⁻²⁰, within the bound for T_n or the accuracy of the quadrature. (b) For all 194 functions of Theorem 176, f/ψ^{(c,e)} extrapolates to 1/(1 + 2y_c^b) within 2·10⁻⁴. (c) For all 194 functions of Theorem 177, |f(e^{−t}) − 2/3| ≤ 0.022 at t = 0.005 and the extrapolated value is within 9·10⁻⁴ of 2/3; (f − 2/3)/t is between −4.5 and 0.8 there.

The rule at q = 1 for a sum of sign-twist type is now complete (Remark 1 of §5): each variable contributes its own factor or maximum.

---

## 1. The factor (−q)_m for complex m

**Lemma P170 (proved).** The statements of §0 item 1; in (b), C depends on θ₁ only.

*Proof.* (a) (−q^{s+1}; q)_∞ vanishes only where q^{s+1+j} = −1 for some j ≥ 0, that is at s = −1 − j + iπ(2l + 1)/t.

(b) Put x_j = e^{−t(σ+j)} for j ≥ 1, so 0 < x_j ≤ e^{−t/2} < 1 and q^{s+j} = x_j e^{∓iθ}. Then

    log|P(s)| − log P(σ) = Σ_{j≥1} φ_θ(x_j),     φ_θ(X) = log(1 + X) − log|1 + Xe^{−iθ}| = −½·log(1 − 2X(1 − cos θ)/(1 + X)²) ≥ 0.

X/(1 + X)² is increasing on (0, 1], so φ_θ(x_j) decreases in j and Σ_{j≥1} φ_θ(x_j) ≤ ∫₀^∞ φ_θ(e^{−t(σ+x)})dx = (1/t)·∫_{tσ}^∞ φ_θ(e^{−y})dy. For y in [−t/2, 0], φ_θ(e^{−y}) ≤ −log cos(θ₁/2), and

    ∫₀^∞ φ_θ(e^{−y})dy = ∫₀¹ (log(1 + X) − Re log(1 + Xe^{−iθ}))dX/X = π²/12 + Re Li₂(−e^{−iθ}) = θ²/4,

by Re Li₂(e^{iα}) = π²/6 − πα/2 + α²/4 for 0 ≤ α ≤ 2π (**classical**; checked numerically) at α = π − θ. So log|P(s)| ≤ log P(σ) + θ²/(4t) + ½·|log cos(θ₁/2)|. For real σ: P is increasing with P(0) = 1, so P(σ) ≤ 1 for σ < 0; for σ ≥ 0, with h(x) = log(1 + e^{−x}) decreasing, log P(σ) = Σ_{j≥1} (h(jt) − h((j + σ)t)) ≤ (1/t)∫₀^∞ h − (1/t)∫_{σt}^∞ h + log 2 = B(u)/t + log 2.

(c) log P(s) = −Σ_{j≥1} log(1 + q^j(q^s − 1)/(1 + q^j)). Here |q^s − 1| ≤ 2St for small t, Σ_j q^j/(1 + q^j) = (log 2)/t + O(1) and Σ_j q^{2j} ≤ 1/t. So log P(s) = −(q^s − 1)·((log 2)/t + O(1)) + O(S²t) = s·log 2 + O(t).

(d) For 0 < r < 1 apply the residue theorem to r^s·π/sin(πs) on the rectangle with the corners −½ ± iτ, K + ½ ± iτ: the residue at s = m is (−r)^m, and the three other sides tend to 0 for K, τ → ∞. This gives Σ_m (−r)^m = 1/(1 + r) for the integral. Both sides are analytic in r for |arg r| < π. ∎

---

## 2. The sum over m

**Theorem 175 (proved, given Lemma P170).** The statements of §0 item 2; C and C₁ depend on a, b, d (and V for the uniformity).

*Proof.* g_n is analytic in Re s > −1 and π/sin(πs) has the residue (−1)^m at s = m. So for K ≥ 0

    Σ_{m=0}^{K} (−1)^m g_n(m) = (1/2i)·∮ g_n(s)/sin(πs) ds

over the boundary of the rectangle with the corners −½ ± iτ₀, K + ½ ± iτ₀.

*The size of g_n.* For s = σ + iτ with σ ≥ −½ and θ = t|τ| ≤ θ₀ (θ₀ ≤ 2π/3): |q^{(as²+ds)/2+bns}| = e^{(−au²/2+aθ²/2−bvu)/t − du/2} with u = tσ. With Lemma P170 (b):

    |g_n(s)| ≤ C·exp((G(u⁺; v) + (a/2 + ¼)θ²)/t)·e^{|d|u⁺/2+|b|v/2}.

*The right side* tends to 0 for K → ∞, since G(u; v) → −∞ and |1/sin(π(K + ½ + iτ))| ≤ 1.

*The left side* is L_n: sin(π(−½ + iτ)) = −cosh(πτ). There |g_n| ≤ C·e^{bv/2}·e^{(a/2+¼)tτ²}, and (a/2 + ¼)tτ² ≤ (a/2 + ¼)θ₀|τ| = π|τ|/2, while 1/cosh(πτ) ≤ 2e^{−π|τ|}. So the integrand is at most C·e^{bv/2}e^{−π|τ|/2}, which gives the bound for L_n. For |τ| ≤ T₀ and v ≤ V, Lemma P170 (c) gives g_n(−½ + iτ) = r^{−½+iτ}(1 + O(t)) with r = 2e^{−bv}; the parts with |τ| > T₀ of L_n and of the integral of Lemma P170 (d) are at most C·e^{−πT₀/2}. So L_n − 1/(1 + r) → 0 uniformly.

*The two horizontal sides* are T_n. On them |1/sin(πs)| ≤ 4e^{−πτ₀}, and (a/2 + ¼)θ₀² − πθ₀ = −π²/(2a + 1) by the choice of θ₀. So

    |T_n| ≤ 4C·e^{−π²/((2a+1)t)}·e^{|b|v/2}·(1/t)·∫_{−t/2}^∞ e^{G(u⁺;v)/t+|d|u⁺/2}du.

G(·; v) is concave with G″ ≤ −½ and its maximiser is at most |b|v + log 2, so the integral is at most C·e^{C₁v}·e^{M(v)/t}. ∎

*Remarks.* 1. The contour cannot be moved further: the Gaussian factor grows like e^{aθ²/(2t)} off the real axis, against e^{−πθ/t} from 1/sin, and P adds e^{θ²/(4t)}. The best height is θ₀ = π/(a + ½), with the gain e^{−π²/((2a+1)t)}. For a = 1, 2, 3 this is π²/3, π²/5, π²/7.

2. So I_n is the Abel sum of a geometric series, not approximately but up to e^{−c/t}. The sum over m has no memory of the interior maximum of its terms.

---

## 3. The two cases

**Theorem 176 (proved, given Theorem 175).** The statement of §0 item 3.

*Proof.* f = Σ_n β_n·I_n with β_n = q^{(cn²+en)/2}(−q)_n, and ½·e^{k_c(nt)/t−ent/2} ≤ β_n ≤ e^{k_c(nt)/t−ent/2} (Theorem 169 of v174). Since B(u) ≤ u·log 2,

    k_c(v) + M(v) = sup_u H_odd(u, v) ≤ sup_u (−Q(u, v) + (u + v)·log 2) ≤ Q* − λ(v − v₀)²,     Q* = log²2·(a + c − 2b)/(2(ac − b²)),

with λ > 0 (the maximum of a concave quadratic form). By Theorem 175, Σ_n β_n|T_n| ≤ (C/t)·Σ_n e^{C₁v}·e^{(Q* − λ(v−v₀)² − π²/(2a+1))/t}, which tends to 0 exponentially by the hypothesis. For the main part let L = 1/(1 + 2y_c^b) and η > 0, and choose ε with |1/(1 + 2e^{−bv}) − L| ≤ η for |v − v_c| ≤ ε. For small t the n with |nt − v_c| ≤ ε contribute Σ β_nL_n within 2η·ψ^{(c,e)} of L times their part of ψ^{(c,e)}; the others contribute at most C·Σ β_ne^{bv/2} ≤ C_ε·e^{(k_c(v_c) − cε²/4)/t}; and ψ^{(c,e)} ≥ c₁·e^{k_c(v_c)/t} (Theorem 169). ∎

**Theorem 177 (proved, given Theorem 175).** The statement of §0 item 4.

*Proof.* f = Σ_n γ_n·I_n with γ_n = s₂^n q^{(cn²+en)/2}/(−q)_n. As in Theorem 169, 1/(−q)_n ≤ 2e^{−B(nt)/t}, and |γ_n| ≤ C·ϑ^n with ϑ < 1, uniformly in t. So |γ_n|·e^{M(v)/t} ≤ 2·exp(sup_u (−Q(u, v) + u·log 2)/t)·e^{|e|v/2} ≤ 2·e^{(Q** − λ(v−v₀)²)/t}·e^{|e|v/2} with Q** = log²2·c/(2(ac − b²)), and Σ_n |γ_n||T_n| → 0 exponentially by the hypothesis. In Σ_n γ_nL_n the terms are at most C·(ϑe^{|b|t/2})^n, and for fixed n: γ_n → (s₂/2)^n and L_n → 1/3 (Theorem 175 with v = nt → 0). So the sum tends to (1/3)·Σ_n (s₂/2)^n. ∎

*Remark.* In Theorem 176 the exponent is below κ_term whenever ∂H_odd/∂u(0, v_c) = log 2 − b·v_c > 0, which holds in the census classes (b ≤ 2 and 2v₂ = 0.56, 2v₃ = 0.40, v₁ = 0.48, all below log 2).

---

## 4. The census

**Corollary 41 (proved, given Theorems 176, 177, Theorems 168, 169 of v173, v174 and Lemma P155 of v159).** The statements of §0 item 5.

*Proof.* The two families have the same 19 forms (a, b, c), with a ≤ 3. The left side of the first hypothesis is at most 5·log²2/2 = 1.20 (for (1, −1, 2) and (2, −1, 1), against π²/3 and π²/5), and the smallest margin is 0.69, for (3, −1, 1): 0.72 against π²/7 = 1.41. The left side of the second is at most log²2 = 0.48, and the smallest margin is 1.17, for (3, 2, 2). The counts are in `boundary.py`, parts 0 and 3. ∎

**Observation M52 (verified).** The statement of §0 item 6.

`psi_star/v176/boundary.py` (ball arithmetic; the inner sums I_n are computed once for each (a, b, d) and used for all members).

(a) L_n by the trapezoidal rule with step 0.05, P(s) from its product:

| (a, b, d) | n | t | largest term of I_n | I_n | 1/(1 + 2e^{−bnt}) | \|I_n − L_n\| | bound e^{(M − π²/(2a+1))/t}/t |
| --- | --- | --- | --- | --- | --- | --- | --- |
| (2, −1, 0) | 6 | 0.05 | 50 | 0.26688196 | 0.27029090 | 1.4·10⁻¹⁶ | 7.8·10⁻¹⁵ |
| (1, 1, 1) | 10 | 0.05 | 1.2 | 0.46041821 | 0.45186276 | 2.8·10⁻²⁰ | 6.8·10⁻²⁸ |
| (3, 2, 1) | 4 | 0.05 | 1.2 | 0.43343814 | 0.42723356 | 3.1·10⁻¹² | 1.4·10⁻¹¹ |
| (2, −1, 0) | 15 | 0.02 | 2.0·10⁴ | 0.26897917 | 0.27029090 | 4.2·10⁻¹⁹ | 1.5·10⁻³⁷ |

In the second and fourth row the difference is the error of the quadrature, not T_n.

(b) Theorem 176, the 194 functions, t = 0.02, 0.01, 0.005, two Richardson steps:

| c | b | a | functions | κ(1) = k_c(v_c)/(4π²) | lim f/ψ^{(c,e)} = 1/(1 + 2y_c^b) | largest error |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | −1 | 2, 3 | 6, 8 | 1/240 | 1/φ³ = 0.236068 | 2·10⁻⁶ |
| 1 | 1 | 2, 3 | 6, 8 | 1/240 | 1/√5 = 0.447214 | 2·10⁻⁶ |
| 2 | −1 | 1, 2, 3 | 6, 9, 12 | 0.0024569 | 0.274015 | 3·10⁻⁵ |
| 2 | 1 | 1, 2, 3 | 6, 9, 12 | 0.0024569 | 0.398445 | 3·10⁻⁵ |
| 2 | 2 | 3 | 12 | 0.0024569 | 0.467359 | 6·10⁻⁵ |
| 3 | −1 | 1, 2, 3 | 8, 12, 16 | 0.0017469 | 0.290572 | 8·10⁻⁵ |
| 3 | 1 | 1, 2, 3 | 8, 12, 16 | 0.0017469 | 0.379025 | 8·10⁻⁵ |
| 3 | 2 | 2, 3 | 12, 16 | 0.0017469 | 0.426970 | 2·10⁻⁴ |

The census had measured these exponents (to 8·10⁻¹⁰ of k_c(v_c)/(4π²)); against κ_term of v173 they were "below the bound".

(c) Theorem 177: f(e^{−t}) at t = 0.02, 0.01, 0.005 and the extrapolated value, for five of the 194 functions:

| function | (a, b, c; d, e) | t = 0.02 | 0.01 | 0.005 | extrapolated |
| --- | --- | --- | --- | --- | --- |
| d67 | (1, −1, 2; 1, 0) | 0.640428 | 0.652474 | 0.659252 | 0.666534 |
| d900 | (2, −1, 1; 0, 1) | 0.644211 | 0.655139 | 0.660824 | 0.666654 |
| d1475 | (2, 1, 2; 0, 0) | 0.650047 | 0.657775 | 0.662049 | 0.666595 |
| d2979 | (3, −1, 2; −1, 0) | 0.628791 | 0.646608 | 0.656305 | 0.666528 |
| d4217 | (3, 1, 3; −1, −1) | 0.635245 | 0.649495 | 0.657613 | 0.666392 |

d900 is the function for which v159 computed the regularised value at the roots of order 3, 5, 7 (Observation M39).

---

## 5. Remarks

1. **The rule at q = 1.** For a sum of sign-twist type each variable acts by itself to leading order. A factor 1/(−q)_m: the terms decay like (s·y^b/2)^m and the variable contributes the factor 1/(1 − s·y^b/2) (v159, v174). A factor (−q)_m with s = +1: the terms grow to an interior maximum, which gives the exponent (Theorem 168). A factor (−q)_m with s = −1: the terms grow in the same way, but the sum is the value 1/(1 + 2y^b) of the divergent geometric series, exactly up to e^{−c/t} (Theorem 175). Here y = e^{−v} is where the other variable sits: at its maximiser if it grows, at 1 if it does not. This is Remark 1 of §2 of v173, now proved in all cases.

2. **"Below the bound" was the boundary value.** The exponent of Theorem 176 is the maximum of the termwise exponent H_odd on the edge u = 0, where the variable m is absent. So for the 166 functions of the class "neither" concerned, the census had measured the exponent of the single sum ψ^{(c,e)} = Σ q^{(cn²+en)/2}(−q)_n, and the double sum is this single sum times 1/(1 + 2y_c^b) to leading order.

3. **The roots of odd order.** At a root ζ of odd order N the same sign makes consecutive blocks of N terms alternate, with (−ζ; ζ)_{Nk+r} = 2^k(−ζ; ζ)_r (Lemma P155). The contour of Theorem 175 in the block index k should give the radial limit f°(ζ) for the classes with (−q)_m, 1/(−q)_n and a sign (Observation M39 of v159 for a factor (−q)). This is done in v177: the poles of P then begin at the height π/(N²t) in k, above the contour.

4. **What did not work.**

| what was tried | test and outcome | what it means |
| --- | --- | --- |
| the q-difference equation of S(z) = Σ_m z^m q^{(am²+dm)/2+bmn}(−q)_m, S(z) = 1 + zc·S(zq^a) + zcq·S(zq^{a+1}) with c = q^{(a+d)/2+bn}, to get S(−1) ≈ 1/(1 + 2c) | the equation gives the value formally (q → 1), but it expresses S(z) by values at smaller \|z\| only, and no bound for S on [−1, 0] follows | the bound needs the analytic continuation in m, not in z; hence the contour |
| the test "f(e^{−t}) approaches 2/3 monotonically" for the 194 functions of Theorem 177 | failed: the coefficient of t is between −4.5 and 0.8, so some functions approach from above and cross | no statement on the sign of the next term |
| the test "\|I_n − L_n\| below 5 times the bound for T_n" | failed in two of four samples, where the bound is 10⁻²⁸ and 10⁻³⁷ and the quadrature has the accuracy 10⁻¹⁹ | the samples confirm the representation to 10⁻¹², resp. 10⁻¹⁶; the bound itself is tested only where it is above the accuracy of the quadrature |

---

## 6. Open

1. A check of this addendum by the second instance.
2. The roots of odd order N > 1 for a factor (−q)_m with a sign (Remark 3): done in v177 (Theorems 178 to 180): the radial limit f°(ζ), which is Observation M39 of v159 for these classes, and the growth for two factors (−q).
3. The functions of R type that stay below the termwise bound at the roots of even order (the classes with two factors 1/(−q) and the measured exponent 1/60): done in v178 for all 15 classes at once (Theorems 181, 182 there), by the contour of Theorem 175 in the block index of the variable with an odd coefficient.
4. The expansion of f(e^{−t}) in powers of t in Theorem 177 (the numbers of M52 (c) fit a power series with a first coefficient between −4.5 and 0.8), and the constant in f ~ ψ^{(c,e)}/(1 + 2y_c^b) to the next order.
5. The functions with a factor 1/(q)_n or the coupling factor (open item 4 of v173).

## Scripts

`psi_star/v176/boundary.py` with `run_log.txt` (1 minute; python-flint, scipy; reads `census2/`, writes nothing); `psi_star/v176/README.md`.
