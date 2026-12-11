# Mock theta search: addendum v185 (the open questions of v184: the two partner sums of a saddle are the sums of one summand over the positive and over the negative quadrant, and they are the radial limits of one series in the disc, as the two finite sums of f are; the mirror of a saddle in closed form, with λ − λ♭ and G/G♭; the partner of d3711 grows at e(−1/N) with the volume of the regular ideal tetrahedron as rate, so −1/X does not lead back to f; the unidentified term of d437 has the rate 0, the power N^{3/2} and the phase e^{iπN/3}, and it is not a term of a saddle of the list)

Session of 8 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v184.md`. Task: the open questions of v184 (§6 there, items 2 to 5).

**Independent check** (Claude Opus, 8 Dec 2026, `psi_star/v185/check_v185.py`, own code from the text; nothing from `onefunction.py` or `partner.py`, uses my `../v184/check_v184.py`; 75 seconds). **Lemma P179** (a) to (d) for all 48 saddles of the 12 classes and every (d, e), to 10⁻⁴⁰. **Lemma P180**: (a) term by term at q = 0.37 + 0.21i (1,728 terms, all 48 saddles); N_σ(η) from the continued products against (−1)^{ρ₁+ρ₂}η^KΩ♭_σ(η), and (b), in 140 cases (eight functions, h ≤ 9); K = −2, N_σ(1) = 1, N_σ(e(1/3)) = (−7 − √−3)/2 for d3711. **Observation M67**: F_σ(ηe^{−t}) in ball arithmetic (t created at the working precision): at η = 1 0.1997, 0.08251, 0.04058, 0.02015; at e(1/3) −0.1330 − 0.0463i, −0.0637 − 0.0228i, −0.0320 − 0.0114i, extrapolated 3.8·10⁻⁴; at −1, i, e(1/6) F_σ(η) = 1, −1 + 2i, e(−1/3) and the differences of the text down to t = 0.0000390625, linear at the end; d4201 at η = 1 as stated. **Observation M68**: 2πc = 1.015019, β = 0.99156 (N = 160, 320, 640) and 1.015018, 0.9916 (N = 161, 321, 641), within 8·10⁻⁵ of 1.0149416. **Lemma P181** (a) to q¹⁰⁰ with the coefficients of z⁰ to z¹², (b) to q¹⁰⁰; the exponent iπ/3 of x = −1/2 to 50 digits; remark 1: the saddles of volume 0 of the class are ((−1 ± i)/2, ∓i) with the exponents 11πi/24 and 35πi/24. **Observation M69**: c₁ = 1.97555 − 1.84511i; the means of Z are −1.417 − 1.422i and 0.4705 + 0.4726i (d437), 1.399 + 1.411i and −0.4675 − 0.4752i (d457), within 0.016 of ∓2e^{iπ/4}, ±(2/3)e^{iπ/4}; even over odd is −3 within 0.05. The proofs were read. No gap. One difference of detail: the single values of Z depend on the smooth fit (6 or 8 coefficients move them by up to 0.1), so my values differ from the table by up to 0.07 and c₂ = −8.606 − 18.971i against −8.60 − 18.94i; the means and the constants do not depend on it at the stated level. Slip of my own (in `docs/checking-pitfalls.md`): fit-dependent single values first compared with the table at 0.01.

**Stress test (round 22)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v22_neon.md`, standalone script `psi_star/v188/stress_v22_neon.py`): nothing violated, no gap in any proof. **Lemma P179** (a)–(d) verified across all `48` saddles and all `126` functions (`2.21·10⁻⁷⁵`); **Lemma P180** (a) (`1,728` terms `4.07·10⁻⁷¹`) and **(b) extended to all `12` classes (`196` cases, `2.65·10⁻⁶⁹`)**; **Observation M67** verified via exact `O(T log T)` `acb_poly` convolution (`T = 1200`, `5,800` bits); **Observation M68** **extended to `N = 1280, 1281`** (`2πc = 1.0149605 / 1.0149604` vs `1.0149416`, `β = 0.99586 / 0.99587`); **Lemma P181** **extended**: (a) **symbolically in `ℤ[z][[q]]` to `q¹²⁰`** and (b) exact to **`q²⁵⁰`**; **Observation M69** verified (`x = −1/2` exponent `iπ/3` exact, vol-0 saddles `11π/24, 35π/24`, `d437/d457` `Z` means, `d681` scaled `∈ [0.19, 0.30]`).

Labels: **proved** (a complete argument is written here), **verified** (numerically, no proof), **derivation**, **classical**, **from memory**, **interpretation**, **heuristic**.

Notation of v184: f is one of the 126 functions with two factors 1/(−q) and odd a, c, d, e; A = [[a, b], [b, c]]; X = p/h, η = e(X/2); a saddle σ of the odd form has ℓ_i = log x_i with −2π < Im ℓ_i < 0, Im ℓ_i ≠ −π, the indices (m, n), ρ_i = 1 if −Im ℓ_i > π and 0 otherwise, the exponent λ and the constant G; λ♭, G♭, (m′, n′), ρ′ belong to the saddle x′ = 1/x of the even form (Lemma P178 of v184). Ω_σ and Ω♭_σ are the partner sums of Observation M63 of v184. The summand of the saddle σ is, for all integers t₁, t₂,

    T_σ(t₁, t₂; q) = (−1)^{dt₁+et₂} q^{at₁² + 2bt₁t₂ + ct₂² − 2mt₁ − 2nt₂}/((q; q²)_{t₁+ρ₁}(q; q²)_{t₂+ρ₂}),        1/(q; q²)_{−k} = (−1)^k q^{−k²}(q; q²)_k   (k ≥ 0),

the second formula being the continuation of 1/(q; q²)_u by (q; q²)_{u+1} = (1 − q^{2u+1})(q; q²)_u. F_σ(q) = Σ_{t₁,t₂≥0} T_σ is the series Ω_σ, and N_σ(q) = Σ_{t₁,t₂≤−1} T_σ is the sum over the negative quadrant.

---

## 0. Summary

1. **Lemma P179 (the mirror of a saddle in closed form; proved; §1).** For every saddle σ of the odd form, with ρ̄ = 1 − ρ: (a) ρ′ = ρ̄; (b) (m′, n′) = −(m, n) − Aρ − (A − 1)ρ̄; (c) λ − λ♭ = −πi·K with the integer K = a + 2b + c + 2m + 2n − ρ̄₁ − ρ̄₂; (d) G = 4·(−1)^{ρ₁+ρ₂}·G♭. For ρ = (1, 1): λ − λ♭ = −πi(a + 2b + c + 2m + 2n) and G = 4G♭. This proves part (iv) of Lemma P178 of v184 and gives its integer.
2. **Lemma P180 (the negative quadrant; proved; §2).** (a) N_σ(q) = (−1)^{ρ₁+ρ₂}·q^K·Ω♭_σ(q), term by term (t_i = −1 − n_i); at a root of odd order both are finite sums. (b) Hence the second line of Observation M63 of v184 is 4X·e^{λ♭X}·G♭·Ω♭_σ(η) = X·e^{λX}·G·N_σ(η), and the term of the saddle σ in φ(−h/p) is in both cases

       X·e^{λX}·G·ψ_σ(η)·(1 + c₁/X + …),        ψ_σ(η) = F_σ(η) = Σ_{t₁,t₂≥0} T_σ   for p odd,     ψ_σ(η) = N_σ(η) = Σ_{t₁,t₂≤−1} T_σ   for p even,

   with one exponent and one constant. This is the form of the values of f itself: Σ over m, n ≥ 0 of its terms at the roots of odd order (Lemma P155 of v159), Σ over m, n ≤ −1 of its continued terms at the roots of even order (Theorem 184 of v179, where the factor 4 is that of the continuation: 1/(−q; q)_{−j} = 2q^{−j(j−1)/2}(−q; q)_{j−1}).
3. **Observation M67 (the partner is the boundary function of one series; verified; §3).** For the saddle (m, n) = (−2, −1) of d3711 the series F_σ(q) = Σ (−1)^{t₁+t₂} q^{3t₁² − 2t₁t₂ + 3t₂² + 4t₁ + 2t₂}/((q; q²)_{t₁+1}(q; q²)_{t₂+1}) has the radial limits ψ_σ(η): at the roots of odd order η = 1, e(1/3), e(1/5), e(2/5) the values F_σ(ηe^{−t}) tend to N_σ(η) (at 1 and e(1/3) linearly in t, extrapolated to 3·10⁻⁴ and 4·10⁻⁴; at e(1/5), e(2/5) the differences fall from 19 and 17 to 0.72 and 0.68 between t = 0.005 and 0.00125), and at the roots of even order −1, i, e(1/6) they tend to the sum F_σ(η) of the series (linearly in t). The same at η = 1 for the saddle of d4201. So the answer to the open question 3 of v184 is yes: the pair (Ω_σ, Ω♭_σ) is the set of radial limits of the one series Ω_σ. The statement of v184 that Ω_σ has no radial limit at e(1/3) was drawn from t ≥ 0.01, where the values are far from the limit; it is withdrawn there.
4. **Observation M68 (the partner at e(−1/N); verified; §4).** ψ_σ(e(−1/N)) for the same saddle grows: log|ψ_σ| = c·N + β·log N + O(1) with 2πc = 1.01502 and β = 0.992 from N = 160, 320, 640 and from N = 161, 321, 641. The rate is, within 8·10⁻⁵, the volume 1.0149416 of the regular ideal tetrahedron (half the volume of the figure-eight knot complement; **classical, from memory**), the rate of ψ₁\* in the z-family. So x → −1/x applied to the partner does not lead back to f, whose values are bounded at the integers: the step from f to its partners is not an involution.
5. **Lemma P181 (a series identity and a decomposition of d437; proved; §5).** For |q| < 1 and all z, Σ_{m≥0} (−z)^m q^{m(m+1)/2}/(−q; q)_m = 1 − z·Σ_{j≥0} (−1)^j q^{j+1}(−zq; q)_j, and d437 = E(q) − U(q)·V₀(q) with U = Σ_{j≥0} (−1)^j q^{j+1}(−q; q)_j, V₀ = 1 + 2Σ_{n≥1} (−1)^n q^{n²}/(1 + q^n) and an explicit E.
6. **Observation M69 (the term of d437; verified; §5).** The term of d437 that v184 did not identify is, at h = 1,

       φ(−1/N) − (leading term with its power series) ≈ Z·N^{3/2}·e^{iπN/3},        Z = −2e^{iπ/4} for N even,   Z = (2/3)e^{iπ/4} for N odd

   (means over N = 40, …, 96 and 41, …, 97: −1.423 − 1.420i and 0.477 + 0.471i, against −1.414 − 1.414i and 0.471 + 0.471i; single values within 0.16 and 0.13). Its exponent iπ/3 is that of the saddle x = −1/2 of the sum in the first variable, which lies on the line arg x = −π that the list of saddles of v184 excludes; its power 3/2 is not that of a saddle in two variables (1) or of an edge term (½). So the terms of v184 are not all terms. d457, of the same class, has the same term with the opposite sign (Z = 2e^{iπ/4} and −(2/3)e^{iπ/4}), and d681, of the class (1, 1, 3; +, +) without a sign, has at even N a remainder of the same rate, about five times smaller. The terms of this kind do not grow; they are below the terms of v184 by the factor e^{−Re λ·X} and do not change any statement of v184 or of the earlier addenda (§5, remark 5). The decomposition with the product U·V₀ pointed to the source: v186 shows that U = 1 − Ψ with Rogers' false theta function Ψ, that V₀ is a divisor series, and that the term at odd N is in the mean four times the product of their radial limits (Observation M71 there); v187 shows that this product stands exactly next to the sum over the negative indices of the single sum (Theorem 193), and that at even N its place is taken by an explicit product Δ of two finite sums (Theorem 194), whose leading form is Z = −2e^{iπ/4}.
7. **What is still open** of the questions of v184: the contour argument and a rule for the saddles that contribute (§6).

---

## 1. The mirror of a saddle

**Lemma P179 (proved).** The statement of §0 item 1.

*Proof.* Let L_i = ℓ_i + 2πiρ_i. Since −π < Im L_i < π, L_i = Log x_i, and ℓ′_i = −ℓ_i − 2πi = −L_i − 2πiρ̄_i. This is (a): for ρ_i = 1, Im L_i ∈ (0, π) and Im ℓ′_i ∈ (−π, 0), so ρ′_i = 0; for ρ_i = 0, Im L_i ∈ (−π, 0) and Im ℓ′_i = −Im L_i − 2π ∈ (−2π, −π), so ρ′_i = 1.

Two classical facts: Li₂(−x) + Li₂(−1/x) = −π²/6 − ½Log²x for x not on the negative real axis; and Log(1 + 1/x) = Log(1 + x) − Log x for x not real, because arg(1 + x) lies strictly between 0 and arg x.

(b) The equations of the odd form are Aℓ − Log(1 + x) = 2πiν (ν = (m, n), Log applied to both components), that is AL − Log(1 + x) = 2πi(ν + Aρ). Those of the even form are (A − 1)ℓ′ + Log(1 + x′) = 2πiν′. The left side is −(A − 1)(L + 2πiρ̄) + Log(1 + x) − L = −(AL − Log(1 + x)) − 2πi(A − 1)ρ̄. So ν′ = −ν − Aρ − (A − 1)ρ̄.

(c) With Φ = ½ℓᵀAℓ + ΣLi₂(−x_i) + π²/6 − 2πiν·ℓ and Φ♭ = ½ℓ′ᵀ(A − 1)ℓ′ − ΣLi₂(−x′_i) − π²/6 − 2πiν′·ℓ′ (λ = iΦ/2π, λ♭ = iΦ♭/2π), the inversion formula gives

    Φ♭ = ½LᵀAL + ΣLi₂(−x_i) + π²/6 + 2πi((A − 1)ρ̄ + ν′)·L − 2π²ρ̄ᵀ(A − 1)ρ̄ − 4π²ν′·ρ̄,
    Φ  = ½LᵀAL + ΣLi₂(−x_i) + π²/6 − 2πi(Aρ + ν)·L − 2π²ρᵀAρ − 4π²ν·ρ.

By (b) the terms linear in L cancel in Φ − Φ♭. With ν′ from (b) and ρ + ρ̄ = (1, 1) the rest is −2π²(ρ + ρ̄)ᵀA(ρ + ρ̄) − 4π²ν·(ρ + ρ̄) + 2π²|ρ̄|² = −2π²(a + 2b + c + 2m + 2n − ρ̄₁ − ρ̄₂). So λ − λ♭ = −πiK. K is an integer, because 2m and 2n are.

(d) H is the same for the two saddles (Lemma P178 (ii)). e^{dℓ_i/2} = (−1)^{dρ_i}e^{dL_i/2} = (−1)^{ρ_i}e^{dL_i/2}; e^{−(d−1)ℓ′_i/2} = e^{(d−1)L_i/2}, because d − 1 is even; and √(1 + x′_i) = √(1 + x_i)·e^{−L_i/2}. So G♭ = e^{dL₁/2 + eL₂/2}/(2√(1+x₁)√(1+x₂)√μ₁√μ₂) and G = 4(−1)^{ρ₁+ρ₂}G♭. ∎

*Check* (script, part 1): all 48 saddles found for the 12 classes (20 of positive, 8 of zero and 20 of negative volume): (b), (c) to 10⁻²², (d) for three functions of each class to 10⁻²⁰.

---

## 2. The negative quadrant

**Lemma P180 (proved).** The statement of §0 item 2.

*Proof.* (a) Put t_i = −1 − n_i with n_i ≥ 0. Then t_i + ρ_i = −(n_i + ρ̄_i), and 1/(q; q²)_{t_i+ρ_i} = (−1)^{n_i+ρ̄_i} q^{−(n_i+ρ̄_i)²}(q; q²)_{n_i+ρ̄_i}. The exponent of q in T_σ(−1 − n₁, −1 − n₂) is

    a(n₁+1)² + 2b(n₁+1)(n₂+1) + c(n₂+1)² + 2m(n₁+1) + 2n(n₂+1) − (n₁+ρ̄₁)² − (n₂+ρ̄₂)²
      = (a−1)n₁² + 2bn₁n₂ + (c−1)n₂² + (2a + 2b + 2m − 2ρ̄₁)n₁ + (2c + 2b + 2n − 2ρ̄₂)n₂ + K,

and 2a + 2b + 2m − 2ρ̄₁ = −2m′, 2c + 2b + 2n − 2ρ̄₂ = −2n′ by Lemma P179 (b). The sign is (−1)^{d(n₁+1)+e(n₂+1)+n₁+ρ̄₁+n₂+ρ̄₂} = (−1)^{ρ̄₁+ρ̄₂} = (−1)^{ρ₁+ρ₂}, because d and e are odd. The factors are (q; q²)_{n₁+ρ′₁}(q; q²)_{n₂+ρ′₂}. This is the summand of Ω♭_σ times (−1)^{ρ₁+ρ₂}q^K. At a root η of odd order h the factor (η; η²)_k vanishes for k > (h − 1)/2, and both sides are finite sums.

(b) By Lemma P179 (c), (d): 4e^{λ♭X}G♭ = e^{λX}·e^{πiKX}·(−1)^{ρ₁+ρ₂}G, and e^{πiKX} = η^K. ∎

*Check* (script, part 2): 147 cases (eight functions, their saddles of volume ≥ 0, seven roots of odd order h ≤ 9): N_σ(η) from the continued products against (−1)^{ρ₁+ρ₂}η^KΩ♭_σ(η), and the term of v184 for p even against X·e^{λX}·G·N_σ(η), to 10⁻¹⁸.

For d3711 and the saddle (m, n) = (−2, −1), ρ = (1, 1): K = 3 − 2 + 3 − 4 − 2 = −2, (m′, n′) = (0, −1), N_σ(η) = η^{−2}Ω♭_σ(η); this is the factor η^{−2} of §4.1 of v184. N_σ(1) = 1, N_σ(e(1/3)) = (−7 − √−3)/2.

---

## 3. The series in the disc

**Observation M67 (verified).** The statement of §0 item 3.

`onefunction.py`, part 3: F_σ(ηe^{−t}) by direct summation in ball arithmetic (up to 1,200 terms in each variable and 5,600 bits at t = 0.000625, where the terms reach e^{600} before they cancel). The table gives F_σ(ηe^{−t}) − ψ_σ(η).

| t | η = 1 (ψ = 1) | η = e(1/3) (ψ = (−7 − √−3)/2) | η = e(1/5) (ψ = 7.1180 − 2.9919i) | η = e(2/5) (ψ = 4.8820 − 5.7921i) |
| --- | --- | --- | --- | --- |
| 0.04 | 0.1997 | −9.69 − 1.18i | | |
| 0.02 | 0.0825 | −14.24 − 2.57i | | |
| 0.01 | 0.0406 | −1.26 + 0.21i | | |
| 0.005 | 0.0202 | −0.693 − 0.123i | 17.5 − 7.6i | 11.7 − 11.8i |
| 0.0025 | | −0.1330 − 0.0463i | 4.40 − 2.27i | 2.32 − 3.12i |
| 0.00125 | | −0.0637 − 0.0228i | 0.671 − 0.271i | 0.500 − 0.464i |
| 0.000625 | | −0.0320 − 0.0114i | | |
| extrapolated (linear, last two) | 2.8·10⁻⁴ | 3.8·10⁻⁴ | | |

At the roots of even order the series converges at η, and F_σ(ηe^{−t}) − F_σ(η) is linear in t: at t = 0.01, 0.0025, 0.000625, 0.00015625, 0.0000390625 it is −0.123, −0.0370, −0.0098, −0.0025, −0.00062 at η = −1 (F_σ(−1) = 1); 0.431 − 0.621i, …, 0.0033 − 0.0048i at η = i (F_σ(i) = −1 + 2i); 0.255 + 0.740i, …, 0.0029 + 0.0087i at e(1/6) (F_σ = e(−1/3)). For the saddle (−3, −3) of d4201 at η = 1: 0.174, 0.125, 0.061, 0.030 at t = 0.04, …, 0.005, extrapolated 7·10⁻⁴ from N_σ(1) = 1.

At e(1/3) the values for t ≥ 0.01 are at a distance of 1 to 14 from the limit and do not look convergent; the linear regime begins near t = 0.0025. At e(1/5) and e(2/5) it is not yet reached at t = 0.00125.

**Reading (interpretation).** f and F_σ are objects of one kind: a double series in the disc with a summand defined on ℤ², whose radial limit at a root of unity is the sum of the summand over the positive quadrant where that sum converges (roots of odd order for f, of even order for F_σ) and over the negative quadrant where it terminates (even order for f, odd order for F_σ). For f this is proved (v165, v179). For F_σ it is Observation M67; the proof of v179 (a contour in two variables that turns the positive into the negative quadrant) should carry over, with the half-integer steps of (q; q²); this was not done.

---

## 4. The partner at e(−1/N)

**Observation M68 (verified).** The statement of §0 item 4.

`onefunction.py`, part 4: ψ_σ(e(−1/N)) exactly (ball arithmetic), as F_σ(η) for N even and N_σ(η) for N odd; the three-point fits give 2πc = 1.015019, β = 0.99156 (N even) and 1.015018, 0.9916 (N odd). Even and odd N again lie on one curve in modulus.

**Remarks.** (1) In the variable of the partner, η = e(x) with x = X/2, this is the growth at x = −1/N. In the base Q = q² of the products (Q^{1/2}; Q)_t the root is Q = e(−2/N), and the rate per unit of N/2 is 2.0299, the volume of the figure-eight knot complement, as for its Kashaev invariant (**from memory**). (2) The saddles of F_σ were not computed; the rate was read off the fit. (3) If −1/X led from the partner back to f, ψ_σ(e(−1/N)) would be bounded up to the factors of v184 read backwards. It is not, so the functions f, F_σ, … form a chain and not a pair.

---

## 5. The term of d437

d437 = Σ (−1)^m q^{(m²+m)/2 − mn + (3n²−n)/2}/((−q)_m(−q)_n), class (1, −1, 3; −, +). Its leading term at e(−h/p) is the edge term with the first index bounded and the second at the saddle of y³ = 1 + y (Weeks rate). v184 found a further term of 6 per cent at h = 5, X = 60.

**Lemma P181 (proved).** U and V₀ are those of §0 item 5. (a) For |q| < 1 and z ∈ ℂ,

    A(z) := Σ_{m≥0} (−z)^m q^{m(m+1)/2}/(−q; q)_m = 1 − z·Σ_{j≥0} (−1)^j q^{j+1}(−zq; q)_j.

(b) d437 = E(q) − U(q)·V₀(q), with

    E(q) = Σ_{n≥0} (q^{(3n²−n)/2}/(−q; q)_n)·(1 − Σ_{j<n} (−1)^j q^{j+1−n}(−q^{1−n}; q)_j).

*Proof.* (a) Let a_m be the m-th term of A(z). Then (1 + q^m)a_m(z) = −zq^m·a_{m−1}(z) for m ≥ 1, and q^m a_m(z) = a_m(zq). Summing over m ≥ 0: A(z) + A(zq) = 2 − zq·A(zq), that is A(z) = 2 − (1 + zq)A(zq). By K steps, with P_k = (−zq; q)_k: A(z) = 2Σ_{k<K} (−1)^k P_k + (−1)^K P_K·A(zq^K). Since P_k − P_{k−1} = zq^kP_{k−1}, 2Σ_{k<K} (−1)^kP_k + (−1)^KP_K = 1 + zΣ_{k=1}^{K} (−1)^k q^k P_{k−1}. So A(z) = 1 + zΣ_{k=1}^K (−1)^kq^kP_{k−1} + (−1)^KP_K(A(zq^K) − 1), and A(zq^K) − 1 = O(q^K). (b) The sum over m in d437 is A(q^{−n}). In its series the terms with j ≥ n contain (−q^{1−n}; q)_j = q^{−n(n−1)/2}(−q; q)_{n−1}·2·(−q; q)_{j−n}; their sum is 2(−1)^n q^{n − n(n−1)/2}(−q; q)_{n−1}·U. Multiplied by −q^{−n}·q^{(3n²−n)/2}/(−q; q)_n this is −2(−1)^n q^{n²}/(1 + q^n)·U for n ≥ 1, and −U for n = 0. ∎

For z = −1, (a) is the classical identity σ(q) = 1 + Σ (−1)^j q^{j+1}(q; q)_j of v179 §5. *Check* (script, part 5): (b) as power series to q^100.

**Observation M69 (verified).** The statement of §0 item 6.

`onefunction.py`, part 5: the smooth part of φ(−1/N)/leading is fitted at N = 240, …, 440 (1 + (1.9755 − 1.8451i)/N + (−8.60 − 18.94i)/N² + …) and subtracted at N = 40, …, 113.

| N even | \|φ/leading − smooth part\| | times e^{0.150037·N}/N | Z | N odd | \|…\| | times e^{0.150037·N}/N | Z |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 40 | 0.127 | 1.282 | −1.538 − 1.329i | 41 | 0.0439 | 0.503 | 0.571 + 0.556i |
| 48 | 0.0454 | 1.268 | −1.305 − 1.529i | 49 | 0.0108 | 0.344 | 0.372 + 0.398i |
| 56 | 0.0159 | 1.263 | −1.497 − 1.331i | 57 | 0.00526 | 0.477 | 0.536 + 0.534i |
| 64 | 0.00551 | 1.274 | −1.345 − 1.507i | 65 | 0.00138 | 0.366 | 0.416 + 0.405i |
| 72 | 0.00187 | 1.273 | −1.498 − 1.353i | 73 | 0.000614 | 0.480 | 0.532 + 0.544i |
| 80 | 0.000619 | 1.262 | −1.310 − 1.513i | 81 | 0.000153 | 0.358 | 0.379 + 0.422i |
| 88 | 0.000203 | 1.248 | −1.488 − 1.306i | 89 | 0.0000639 | 0.452 | 0.535 + 0.479i |
| 96 | 0.0000688 | 1.290 | −1.404 − 1.488i | 97 | 0.0000188 | 0.406 | 0.477 + 0.433i |

Z = (φ − leading·smooth part)·e^{−iπN/3}/N^{3/2}. Relative to the leading term the remainder is 1.27·N·e^{−0.150037·N} at even N: the rate of the leading term itself, so the remainder has the rate 0, and one power of N more than a term of a saddle in two variables would have. The exponent of the saddle x = −1/2 of Σ_m (−1)^m ζ^{m(m+1)/2}/(−ζ; ζ)_m (ℓ = −log 2 − iπ, m = −½) is (i/2π)(ℓ²/2 + Li₂(½) + π²/12 + iπℓ) = iπ/3 exactly.

**Remarks.** (1) The values of Z alternate with the period 16 in N around their mean, by about ±0.14: a second term with the relative phase e^{iπN/8}, that of the exponent 11πi/24 of the two saddles in two variables of volume 0 of this class ((x₁, x₂) = ((−1 + i)/2, −i) and its complex conjugate, in the field ℚ(i); the exponents are 11πi/24 and 35πi/24). The formula of v184 for these saddles removes a part of the alternation at odd N (largest deviation 0.128 → 0.092) and gives nothing at even N, where its sum over the turns is empty at h = 1. With the leading series to its smallest term, v187 (Observation M73) finds the term: e^{iπe/4}·N·e^{35πiN/24} at both parities, from the saddle ((−1 − i)/2, i) alone, 3/2 times the formula of v184 at odd N. (2) Z at even N is −3 times Z at odd N, the factor (2 − s₁)(2 − s₂) of v184 with a sign; in v187 it is the quotient of the two values of the false theta function, with the sign. (3) The dependence on h was not examined; at h = 5, p = 302 the term is 6 per cent of the leading term, at h = 1, N = 60 about 1 per cent. (4) **Two more functions** (script, part 5; same procedure, N = 40, …, 97). d457 = (1, −1, 3; −, +; d = e = 1), of the class of d437: the remainder times e^{0.150037·N}/N is 1.32, 1.56, 1.34, 1.54, 1.38, 1.51, 1.35, 1.57 at N = 40, 48, …, 96 and 0.43, 0.55, 0.42, 0.54, 0.45, 0.51, 0.43, 0.58 at N = 41, …, 97; the means of Z are 1.406 + 1.410i and −0.475 − 0.475i, that is 2e^{iπ/4} and −(2/3)e^{iπ/4} within 0.01: the term of d437 with the opposite sign. d681 = (1, 1, 3; +, +; d = 1, e = −1), whose leading term is also the edge term of the Weeks rate and which has no sign and no saddle on the line arg x = −π in the first variable: at even N the remainder decays with the rate 0.140 and its scaled values are 0.27, 0.30, 0.28, 0.22, 0.19, 0.22, 0.23, 0.20, so a term of rate 0 is present there too, about five times smaller, with a power between 1 and 3/2; at odd N the remainder decays with the rate 0.087 only, which is the first correction of the saddle in two variables of this class (ρ = (1, 0), present at odd N only, 0.075 below the leading rate), and a term of rate 0 cannot be seen under it. (5) **Where such terms can be seen, and what they do not affect.** A term of rate 0 is smaller than the leading term by e^{−Re λ·X}. It was seen in the three functions looked at whose leading rate is 0.150; these belong to the 40 functions with an edge term as leading term (rates 0.126 and 0.150). For the other 86 functions the leading rate is 0.21 to 0.31 and a term of rate 0 would be below the accuracy of the comparisons of v184 at the X used there; whether they have one is not known. No earlier statement depends on its absence: the radial limits (v165 to v182) are statements at each root separately; the fits of the volume rule (v159, v160) were made at N = 301, …, 361, where a term of rate 0 of this size is below 10⁻¹³ of the value of a growing function (10⁻¹⁷ for the rate 0.150); the comparisons of v184 were made at X ≥ 133, where it is below 10⁻⁵. The functions without a saddle volume of v160 (24 functions; d1151 grows like N) show this layer by itself. (6) The product U·V₀ of Lemma P181 is a candidate for the source (taken up in v186: the term is 4Ψ°V₀° in the mean, with Ψ = 1 − U the false theta function; the product −U°V₀° itself is too small by a factor of about 4): V₀ has the denominators 1 + q^n, which are small where ζ^n is near −1, and U is the part of A(z) with the saddle x = −1/2. Neither factor has a radial limit at a root of unity by itself, and the product was not evaluated there.

---

## 6. Remarks and open questions

1. **Which saddles contribute.** Nothing new is proved. The evidence of v184 stands (every saddle of positive volume within 0.1 of the largest exponent is present), with two additions: the saddles of volume 0 of the class of d437 seem present at odd N (§5, remark 1; v187: one of the two is present at both parities, with the weight 3/2 against the formula at odd N, the other is absent), and there are terms that are not terms of a saddle of the list (Observation M69). A rule would have to include the saddles on the line arg x = −π and the zeros of 1 + x.

2. **The chain.** f → F_σ (one for each saddle) → … : each step x → −1/x leads to series of the same kind (a summand on ℤ², positive and negative quadrant), with the roots of even and odd order exchanged, and with a growth along e(−1/N) whose rate is a volume: 1.414061 for d3711, 1.014942 for its partner.

3. **What did not work.**

   | what was tried | test and outcome | what it means |
   | --- | --- | --- |
   | The term of d437 as the term of the two saddles of volume 0 (formula of v184) | at h = 5, p = 302 the value of R = (φ/leading − 1)X changes from −1.15 − 0.01i to −1.40 + 0.18i, against 1.90 − 1.97i for large X | these saddles are too small by a factor 10 and have the wrong power of N |
   | The radial limit of F_σ at e(1/3) from t ≥ 0.01 (v184) | the values −13.2 − 2.0i, −17.7 − 3.4i, −4.8 − 0.7i do not settle | t was too large; at t ≤ 0.0025 the difference from N_σ halves with t |
   | Linear extrapolation at e(1/5), e(2/5) from t = 0.0025, 0.00125 | 3.5 and 2.6 away from N_σ | the linear regime is not reached; only the fall of the differences is reported |
   | The ball arithmetic with t entered before the precision is set | a radius of 5·10⁻⁸ at 1,200 bits | t must be created at the working precision |
   | A derivation of Z = −2e^{iπ/4} from the product U·V₀ | not attempted beyond the orders of magnitude (U of the order N^{1/2}, V₀ of the order N) | done in v187 from the single sum of v186: Z is the leading form of the product Δ of Theorem 194 |

4. **Open.** (a) A check of this addendum by the second instance. (b) A proof of Observation M67 by the method of v179. (c) The saddles and the terms of F_σ at e(−h/p): its partners, and whether the chain closes after more steps. (d) The terms of rate 0 (Observation M69): the two constants are derived in v186 and v187 for the four functions with d = 1 (exact formulas at every root of unity, Theorems 193 and 194 of v187; the asymptotic forms verified); open are the dependence on h, the four functions of the class with d = 3, the term of d681 at even N, and whether the 86 functions with a larger leading rate have such terms. (e) The contour argument for the terms of v184.

## Scripts

`psi_star/v185/onefunction.py` with `run_log.txt`; `psi_star/v185/README.md`. The script uses `psi_star/v184/partner.py`.
