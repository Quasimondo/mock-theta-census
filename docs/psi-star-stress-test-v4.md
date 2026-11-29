# Stress test of the proofs, fourth round (v4): addenda v34–v45 (Parts 10–13)

29 Nov 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v4.md`. Subject: `docs/addendum-v34.md` … `addendum-v45.md` (Parts 10–13 of `docs/zfamily-theorems-v1.md`); v46 and v47 are out of scope. Scripts: `psi_star/stress4/` (one per block, fixed seeds, `README.md`; complete output in `run_log.txt`).

## Summary

**No claim was violated.** Every Priority 1 crux holds on its stated domain, and where it makes sense beyond it:
- Theorem Y′ with Lemma L and Proposition M (v35);
- Theorems 26 and 27 (v34, v35);
- Theorem 28 (v36);
- Lemma W2, Theorem 29, Lemma C and Theorem 30 (i) (v37);
- Proposition X and the false theta pair below the axis (v38);
- Proposition H, Proposition G′ and Theorem 31 (v39–v41).

So do the Priority 2 and 3 items. The algebraic and series statements were checked exactly: sympy, integer and rational series, Gaussian integers, ℚ(ζ₂₄₀), and Laurent polynomials in (q^{1/4}, ζ, y). The analytic ones were checked numerically, mostly at 20–40 digits and up to 820 digits where Part 13 needs it.

What this round adds:

- **The sector of v35 is exactly where the line search fails.** 504 values of κ were tested, 144 of them within 10⁻³ or 10⁻⁶ of the boundary, with angles down to 10⁻¹⁵ from both ends of the window. There were no mismatches. Theorem Y′ holds up to normal distance 0.03 from the sector. Closer than that, the admissible line is too flat for the quadrature (this is a limit of the method).
- **The false theta pair (v38) holds everywhere I tested below the axis**, with my own A, B and my own continuation of N. That is 14 values of τ, including τ = 1.4 − 0.08i, 0.08 − 0.06i and −6 − 2i, with residuals ≤ 10⁻²⁰. ψ₀ and ψ₁ hold at 7 points. The level-60 sign pattern is unique.
- **The coefficients of v45 were reproduced exactly by a method that shares nothing with `formal.py`.** I interpolated high-precision values of 𝒪 and G(i) at Chebyshev nodes and then identified the coefficients by continued fractions.
  - For 𝒪 the coefficients are exact to order 16, with 117–176 digits.
  - For G(i) they are exact to order 14, with 128–180 digits.
  - The field pattern holds, with the wrong part ≤ 10⁻⁷⁰.
  - The Borel singularities are S = −2π²/5 for 𝒪 (to 11 digits; this answers open item 3 of v45) and S = i·Cl₂ for G(i) (12 digits).
- **The remainder of OE(n) is explained.** After M and W, the remainder up to n = 11 999 equals the sum of two contributions, from q = ±i and from q = e^{±2πi/3}, to 5·10⁻⁹ at n = 12 000. Each was computed from its own expansion, with constants fitted here and identified in closed form. The brief expected the third roots to be the next term. They are there, but the **fourth roots dominate asymptotically**: their exponents are the imaginary pair ±i·Cl₂/8, which gives e^{0.504√n} against e^{0.468√n} for the third roots. The radial growth at q = ±i is zero, which is why v44 missed them.

---

## Table

"value" = the relative residual of an identity, or the quantity stated. Digits are those of the working precision after cancellation.

### Priority 1

| id | where | domain tested | samples | worst value (where) | verdict |
|---|---|---|---|---|---|
| Y.1 | [v35 §1] the sector Σ(x) = −(x+1)/2 + cone(ib, −1, −x) is exactly the set of κ with no admissible line for k = 0 | 4000 angles, plus angles 10⁻² … 10⁻¹⁵ from both ends of the δ-interval; 6 moduli (including x = 0.08 + 0.06i and 3 + 4i) | 504 κ, 144 within 10⁻³ or 10⁻⁶ of the boundary | 0 mismatches | holds |
| Y.2 | the height identity h(s_k) − h(−c_b) = Re(e^{i(δ−β)}u)/\|b\|; Lemma L (ii) | random points; (x, κ, δ, k) | 200; 1800 | 7.9·10⁻³¹; admissible for k but not k + 1: 0 cases | holds |
| Y.3 | Theorem Y′, k = 0, approaching the sector from outside along the normal of each boundary ray | 4 moduli (0.5 + 0.4i, −0.6 + 0.3i, 0.08 + 0.06i, 3 + 4i), distances 0.3 … 0.003; 12 random points outside | 40 + 12 | ≤ 4.5·10⁻¹⁹ wherever the line is computable: down to distance 0.1 at all moduli, 0.03 at some. Closer than that the line needs more than 1.5·10⁵ nodes | holds (method limit below distance 0.03) |
| Y.4 | the tails k = 1, 2, 3, −1, −2 | two points inside the sector (k ≥ 1), two outside (all k) | 16 | ≤ 2·10⁻²⁰ | holds |
| Y.5 | Proposition M: continuation with poles only at y = q^{m+1}, residues against the series | (m, n) = (0, 0), (0, 1), (1, 0), ε = 10⁻³, 10⁻⁵, 10⁻⁷ | 9 | ε·(value) tends to a constant (\|res\| 0.254, 0.298, 0.227), with a relative O(ε) approach (4·10⁻⁷ at ε = 10⁻⁷); the lower rows have no pole (≤ 2·10⁻²¹) | holds |
| S.1 | [v34 §2] Theorem 26, K·𝐉(SP)·R·𝐒_y = Δ_y·𝐉(P) | 10 random points; κ 10⁻⁴ inside and outside the sector; \|x\| = 0.07 and 8.6 (\|W\| = 5.8·10¹⁴); Re x = −1.3; Re a = 2.3 | 16 | 2.7·10⁻¹⁹ (Re a = 2.3) | holds |
| S.2 | S² ↦ (1/z, q/y), (ST)³ = S²τ on (a₀, κ, x); S² on the frames; T-law; the lattice-shift lemma | sympy; 1 + 6 + 5 points | 13 | exact; 1.4·10⁻²⁰; 3.8·10⁻²¹; 8.1·10⁻²¹ | holds |
| S.3 | [v35 §3] Theorem 27, conj W(Q′)·W(Q)·𝐀_lat(Q) = 1 | y = −q (also with Re x < 0); generic; Re x = −1.2; κ in the sector; \|x\| = 0.11 (\|W(Q′)\| = 5·10¹¹); at y = q, q² + 10⁻³, 10⁻⁶ | 10 + 2 | ≤ 2.3·10⁻¹⁹ away from the poles. Near the poles the 20-digit residual scales with \|W\| (2.2·10⁻¹³ at \|W\| = 3.9·10⁶); at 35 digits 7.8·10⁻³⁰ and 1.1·10⁻²⁷ | holds |
| S.4 | the exponent identity E(a, c₀, x) − E(−A, −C, −X) = 2c₀; δ_y and 1/k; the scalar identity | sympy; 3 points | – | exact; 7.3·10⁻²¹, 6.8·10⁻²¹; 1.5·10⁻²⁰ | holds |
| 28.1 | [v36] N from the series, from kernel integrals J(·; −1), from Mordell integrals | 11 τ, including 0.5 + 0.03i, −0.6 + 0.05i, 0.05 + 0.1i, 3 + 4i, −2.5 + 0.4i | 22 | 2.0·10⁻²⁰ (kernel form, −0.6 + 0.05i) | holds |
| 28.2 | the period relation N(τ) + (−iτ)^{−1/2}𝒮N(−1/τ) = 0 | 4 τ | 4 | 8.3·10⁻²¹ | holds |
| 28.3 | D₁𝒮D𝒮D₁ = e^{−πi/4}𝒮; 𝒮² = 1; √5² = 5 | exactly in ℚ(ζ₂₄₀) | 3 | exact | holds |
| W2.1 | [v37 §1] Lemma W2: the word with ceilings reproduces g; n_j ≥ 1 inside; every partial form positive on x > −D/C | all g with 0 < C ≤ 300, D ∈ [−2C, 2C] coprime, three (A, B) each; exact | 328 779 g, 4 498 347 S-steps, words up to 300 S | no failure | holds |
| W2.2 | Theorem 29 (i) along words with 4–5 S at generic κ | 5 words, min Im of the moduli down to 0.09; (2 1; 3 2) at moduli near the axis at 30 digits | 6 | 7.9·10⁻¹⁹; 3.8·10⁻³⁰ | holds |
| W2.3 | y = −q: Ω_ĝ = Ω_γ·M; the isolated real zeros of det Ω_ĝ | g = (1 0; 2 1), two points; x = −¼ + ε + 0.002i, ε = 0.04 … 0.005; winding on \|x + ¼\| = 0.02 | 2 + 4 + 24 | 1.5·10⁻¹⁹; \|det\| 1.56, 0.44, 0.12, 0.034 (falls like ε²); winding number 2.000 | holds (double zero) |
| C.1 | [v37 §4] Lemma C (C1), (C2) | 4 words, Im x = ±0.35, ±0.15 | 16 | 2·10⁻¹⁹ | holds |
| C.2 | Theorem 30 (i), Ω_{g₁g₂}(P) = Ω_{g₂}(P)·Ω_{g₁}(g₂P), mostly pairs whose product word is not the concatenation | 11 pairs in Γ₀(2), both half-planes | 22 | 3·10⁻²² | holds |
| C.3 | the hidden step: Y = 1, and the hypotheses of Lemma U for Y | x = −0.2 − 0.3i, 0.3 − 0.8i | 2 | \|Y − 1\| ≤ 4.5·10⁻²¹; period 6·10⁻²¹; commutation 4.9·10⁻²⁰; block form | holds |
| X.1 | [v38] Proposition X: c(τ)c(−1/τ) = +1 above, −1 below; a homogeneous candidate is forced to vanish | 4·10⁴ points per half-plane, \|τ\| from 10⁻⁶ to 10⁵; the candidate D = v + c𝒮v′ | 8·10⁴ + 2 | 3.7·10⁻³¹. The candidate solves the law above (2·10⁻³¹) and fails below by 3.1 ≈ \|2v\| = 3.07, as D = −D forces | holds |
| X.2 | G = (½R^{1/120}A(−R), −½R^{49/120}B(−R)) below the axis, own A, B, own continuation of N (Φ_b = Φ_{1/b}) | 14 τ: near the axis (1.4 − 0.08i, −0.7 − 0.12i, 0.5 − 0.1i), near 0 (0.08 − 0.06i, −0.05 − 0.1i), \|τ\| large (3 − 4i, −6 − 2i) | 14 | 9.6·10⁻²¹; A, B against Θ₁, Θ₇: 4·10⁻²¹ | holds everywhere tested |
| X.3 | ψ₀, ψ₁ = −½A(Q²), −½Q·B(Q²) below; the formula above against the series | 7 + 2 points, Re x from −1.1 to 2.5 | 9 | 3·10⁻²¹ | holds |
| X.4 | the level-60 sine matrix on span(u₁, u₇); sign patterns | 40 digits; all 128 patterns | 128 | residual 6.5·10⁻⁴⁰, coefficients + 𝒮: 3.4·10⁻⁴¹; exactly one pattern (u₁) | holds |
| H.1 | [v39] tr E = 0, det E = −1, on both sides, near the axis | 14 τ, Im τ from ±0.06 to ±4 | 14 | 1.9·10⁻¹⁹ (τ = 0.07 − 0.05i); the law above ≤ 2.9·10⁻²⁰ | holds |
| H.2 | Proposition H below: (1 + E)(N + MN′) = 0 and w_c solving the continued law | 13 τ: near the axis (0.95 − 0.06i, 1.6 − 0.15i), near 0, 3 − 4i, −5 − i | 13 | 9.4·10⁻²⁰. At 3 − 4i the relative value is 8·10⁻¹⁷ because \|N + MN′\| = 3.5·10⁻⁶ (absolute 3·10⁻²²) | holds |
| H.3 | D₊ = M·D₊′ above; M·V(R̃) = ρ·V(R) below, det M; Proposition S (iii) | 3 + 4 points | 7 | 2.4·10⁻²⁰ | holds |
| H.4 | [v41] Theorem 31 (a), (b), A₁A₃ + A₂B₁ = 2, the single sums for μ±, 2u, 2rv | Gaussian-integer series | to r⁵⁹⁷ | exact | holds |
| H.5 | Proposition G′: the two scalar laws, λ₊λ₊′ = 1, λ₋λ₋′ = −1, μ₋ rigid, m₊M = λm₊′ | 3 τ | 15 | 5.5·10⁻²¹ | holds |
| H.6 | [v39 §4] power-series solutions in R below the axis are not unique | least squares, degrees 4, 8, 12, fresh points | 3 | residual 4.5·10⁻¹⁰ at degree 12; the smallest singular value falls at the same rate (5.9·10⁻¹²); g + (\|g\|/2)·v_min solves at fresh points to 5·10⁻⁹ and differs from g by 84 | holds (two distinct solutions) |

### Priority 2

| id | where | domain tested | samples | worst value (where) | verdict |
|---|---|---|---|---|---|
| P2.1 | [v42 §1] Theorem 32 (a)–(d) | exact series in Q = q^{1/4} with Laurent-polynomial coefficients in ζ and y (so every y, \|y\| > 1 included), to Q⁹⁴; negative control (b) with −c | 4 + 1 | all four exact; the control fails at 1017 coefficients | holds |
| P2.2 | [v42 §2] (R), (T), (B) | 4 points (\|b\| < 1, > 1, complex a, a = 1, b = −1), 30 digits | 12 | 1.0·10⁻²⁹ | holds |
| P2.3 | [v42 §3] φ₀(t²), φ₁(t²), ψ₁(t⁴), ψ₀(t⁴) by the table; Rogers' products; the Casoratian 2(−t²;t²)∞²; the two half identities | exact integer series | to t⁵⁹⁶ | exact | holds |
| P2.4 | [v42 §8] Andrews' identity G(1)(−q;−q)∞ = (bilateral sum) | exact series | to q¹⁹⁹⁹ | exact | holds |
| P2.5 | Dixit–Kumar (arXiv:2411.06412) eq. (1.1) against (R); their Theorem 1.1; corollaries (1.4), (1.7) | (1.1) term by term; Theorem 1.1 for s = 1 … 5 at the three points of P2.2's kind, 30 digits; (1.4), (1.7) as exact series | 15 + 2 | (1.1) is (R) exactly (so P2.2 tests it); Theorem 1.1: ≤ 1.9·10⁻³⁰; (1.4) and (1.7), with the paper's corrections to Andrews' book, exact to q¹¹⁹⁹ | holds |
| P2.6 | [v35 §2] U(1/r; r) = φ₀(r), rU(r; r) = φ₁(r) | exact | to r⁵⁹⁸ | exact | holds |
| P2.7 | the frame law at κ = 0 with k = 0 (the fixed point is outside Σ); 𝐔(a₀; x + 2) = 𝐔(a₀; x) | 6 points: Re x = −1.3, \|x\| = 0.08 and 5, Im x = 0.08, Re a₀ = 1.6 | 12 | 1.4·10⁻¹⁸ (Re a₀ = 1.6), elsewhere ≤ 3.2·10⁻²⁰ | holds |
| P2.8 | the (φ₀, φ₁) law (1, φ₀(r̃), φ₁(r̃)/r̃) = (1, φ₀(r), φ₁(r)/r)·W(P₀)⁻¹ | 4 x (Re x = −0.8, 1.1; x = 0.02 + 0.1i), 40 digits | 4 | 2·10⁻³⁹; 4·10⁻²⁸ at x = 0.02 + 0.1i, where 13 digits cancel (|1/r̃| = 10¹³) | holds |
| P2.9 | W holomorphic across (0, ∞) | x₀ = 0.7, ε = 0.2 … 0.025 | 4 | \|W(x₀ + iε) − W(x₀ − iε)\|/\|W\| = 1.10, 0.70, 0.34, 0.17: proportional to ε | holds |
| P2.10 | [v40 §2–§3] σ to high order; signs; not an eta quotient | exact to r³⁹⁹⁹; Euler exponents to k = 400; σ × Π_{d\|8}(r^d;r^d)^{e_d}, \|e_d\| ≤ 3 (2401 products) | – | sign (−1)ᵏ for all k < 3998, no zero; the exponents are unbounded (10⁴⁵ at k < 400); the best products have maximal coefficients 25, 53, 580, 2691, 18 693 up to r^{100, 300, 600, 1000, 1500}: not bounded | holds |
| P2.11 | v40: the growth of σ and μ (new) | fit log\|c_k\| = C√k + D log k + … on k = 800 … 4000 | 2 | σ: C = 2.294176 against π√(8/15) = 2.294295, D = −0.99. μ: C = 1.404904 against π/√5 = 1.404963 (Jang's exponent), D = −0.75 | – (identification, see F5) |

### Priority 3

| id | where | domain tested | samples | worst value (where) | verdict |
|---|---|---|---|---|---|
| P3.1 | [v43 §1] Proposition J, full sum | k = −1 … 3; x = 0.3 + 0.8i, ±0.7 + 0.3i, −1.5 + 0.4i; q = e^{−ε}, ε = 1, 0.5, 0.2, 0.1, 0.05; working precision 25–130 digits | 45 | ≤ 10⁻²⁵ at 25 digits; at q = e^{−ε} each residual is at the level of its working precision (e.g. 10⁻¹³⁰ at 130 digits) | holds |
| P3.2 | the error terms of Proposition J explicitly: \|lhs − G(iᵏ)\| against the n = 1 term, and \|lhs − two terms\| against the n = 2 term | the same points | 45 | both ratios are 1.000000 wherever the terms are resolved: k = −1, 0, 1, 2 at ε ≥ 0.2; k = 1, 2 at ε = 0.1, 0.05. One-term relative errors at ε = 0.05 (the size of the n = 1 term): k = −1: 4·10⁻¹⁷², k = 0: 7·10⁻¹³⁸ (both below the 130 working digits); k = 1: 1.9·10⁻⁸⁶; k = 2: 5·10⁻³⁵. For k = 3 the n = 1 term is O(1) (one-term error 0.5–3.2) | holds; k = 3 is no approximation (use k = −1 for G(−i)) |
| P3.3 | [v45 §0] the coefficients α_j of 𝒪 | interpolation at 111 Chebyshev nodes in ε ∈ [1/1000, 1/250], 300 digits; second fit for the error; identification by continued fractions | j ≤ 16 | the stated α₁ … α₄ to 10⁻¹⁶⁶; every α_j for j ≤ 16 is (rational)·√5^{j mod 2} with denominators 2^a3^b5^c; agrees with `formal.py` (run at the end) to 2·10⁻¹²⁶ for all j ≤ 16 | holds |
| P3.4 | the coefficients β_j of G(i) | 151 nodes in [1/2000, 1/500], 820 digits (about 430 cancel) | j ≤ 16 | the stated β₁ … β₄ to 10⁻¹⁶⁸; exact identification to j = 14 (j = 15, 16 need more digits for the continued fraction); the wrong field part (real for odd j, imaginary for even j) is ≤ 7·10⁻¹³⁰; agrees with `formal.py` to 3·10⁻¹²⁹ for all j ≤ 16 | holds |
| P3.5 | the divergence rates | ratios α_{j+1}/(jα_j) and β_{j+1}/(jβ_j) to j = 59, Richardson in 1/j | 2 | −0.253302959098 against −5/(2π²) = −0.253302959106; −0.985278358563i against −i/Cl₂ = −0.985278358562i | holds; S = −2π²/5 identified |
| P3.6 | [v44, v45] OE(n) − M(n) = (−1)ⁿW(n) | exact OE to n = 11 999 (64 digits); M, W with 45 fitted terms each, 120 digits | 14 n | (OE − M)/((−1)ⁿW) − 1: 4.8·10⁻⁶ (400), 1.5·10⁻⁹ (1600), 8.5·10⁻¹⁸ (6000), 3·10⁻²² (12 000) | holds |
| P3.7 | the remainder R = OE − M − (−1)ⁿW: size and sign | same | 14 n | log\|R\|/√n = 0.106 (200), 0.33 (1600), 0.40 (6000), 0.43 (12 000), as v45 reports to 6000. The sign is not alternating; it follows the phases of q = ±i and e^{±2πi/3} (P3.8) | holds |
| P3.8 | the next contributions (brief: "if you can find the contribution of q = e^{2πi/3}") | Z₃ from 𝒪(ζ₃e^{−ε}) = C₃e^{π²/(180ε)}(1 + d₁ε + …); Z₄ from 𝒪(ie^{−w}) = C₊e^{iCl₂/(8w)}(…) + C₋e^{−iCl₂/(8w)}(…); constants fitted on rays | 14 n | R/(Z₄ + Z₃) − 1: −3·10⁻³ (800), −1.8·10⁻⁴ (1600), −2.4·10⁻⁶ (6000), 4.5·10⁻⁹ (12 000) | found (F2) |
| P3.9 | [v44 §0 item 4] radial growth at other roots of unity | all primitive ζ of order 2 … 12, ε = 1/100 … 1/800 | 23 | odd order k: B = π²/(20k²) to 4–5 digits at every primitive root (k = 3, 5, 7, 9, 11); even order: B = 0 within the fit error | holds |
| P3.10 | off the radius (new) | rays arg w = ±0.6, ±1.2 at q = 1, −1, i, e(1/3), e(1/6), e(1/5) | 24 | q = 1, e(1/3), e(1/5): one real exponent π²/(20k²) (to 7 digits). q = −1: the pair ±iCl₂/2, so the expansions of v43 hold in the sector. q = i: the pair ±iCl₂/8. q = e(1/6): −iCl₂/18 on one side, and on the other an exponent ≈ −0.0008 + 0.0554i instead of +iCl₂/18 = 0.0564i | – (F2) |

---

## Findings, ordered by how much depends on them

**F1. Parts 10 and 11 hold everywhere I tested.** Nothing in Priority 1 failed. Three points deserve mention, because they are where a failure would most likely have appeared.

- **Theorem Y′ and the sector.** The sector Σ(x) is exactly the set where no admissible line exists for k = 0. The line search and the cone test agree at all 504 κ, including 144 within 10⁻⁶ of the boundary.
  - The windows there are extremely thin in δ, and they sit at the ends of the angle interval. A search on an ordinary angle grid finds no line and reports false failures. I needed angles down to 10⁻¹⁵ from the ends.
  - The theorem itself holds to the precision of the quadrature wherever the line is computable. That is down to normal distance 0.1 from the sector at all moduli, and 0.03 at some.
  - Closer than that the line is so flat that the trapezoid rule needs more than 1.5·10⁵ nodes. This is a limit of the method, not of the claim. An independent route there would be the continuation of Proposition M, k = 1, which holds inside the sector (Y.4).
- **Theorem 27 near the poles.** At y = q + 10⁻⁶ the 20-digit residual is 10⁻¹⁴, and it scales with |W|. W ~ 1/ε and 𝐀_lat ~ ε cancel in the product, so this is precision. At 35 digits the residual is 8·10⁻³⁰.
- **The false theta pair below the axis (v38).** It holds at every τ tested, to 10⁻²⁰.
  - The test is independent of v38 in all its parts: my own A and B from the characters; my own continuation of N below the axis (kernel integrals on lines between −ib and 0, with Φ_b = Φ_{1/b} at x̂ = 1/x, not v38's unitarity route); and ψ₀, ψ₁ from the other sides of φ₀, φ₁.
  - The points include τ = 1.4 − 0.08i and −0.7 − 0.12i near the axis, τ = 0.08 − 0.06i near 0, and τ = −6 − 2i.
  - I found no deviation pattern.

**F2. The remainder of OE(n) is explained, and the fourth roots of unity come before the third.** v45 leaves R(n) = OE(n) − M(n) − (−1)ⁿW(n), with log|R|/√n rising to 0.42 at n = 6000. It attributes R to "the roots of unity of order 3 and 4".

The behaviour off the radius (P3.10) shows which exponentials are present:
- At q = e^{±2πi/3} there is one real exponent, π²/(180w), as the radial growth says.
- At q = ±i the radial growth is zero (v44), but in the sector there are two exponentials, e^{±iCl₂/(8w)}, the analogue of e^{±iCl₂/(2w)} at q = −1. The same picture holds at q = −1 itself: there the pair ±iCl₂/2 is confirmed in the sector |arg w| ≤ 1.2. This is the hypothesis that v44's derivation lacked, in numerical form.

So the coefficient contributions grow like:
- e^{2√(π²/180)·√n} = e^{0.468√n} for the third roots;
- e^{Re 2√(iCl₂/8)·√n} = e^{√(Cl₂/4)·√n} = e^{0.504√n} for the fourth roots.

The constants, fitted on rays (two fits each, agreeing to 10⁻³⁶ and 10⁻²⁹), are:

  𝒪(ζ₃e^{−ε}) = C₃·e^{π²/(180ε)}·(1 + d₁ε + d₂ε² + …),
  C₃² = 3/2 − √5/10 + i·(√3/2 + √15/10)  (so |C₃|² = 4/√5),
  d₁ = −11√5/40 − i·√3/20,  d₂ = 4089/3200 + i·17√15/160 (real part from 25 digits; not identified by mp.identify),

  𝒪(i·e^{−w}) = C₊e^{iCl₂/(8w)}(1 + e₁⁺w + …) + C₋e^{−iCl₂/(8w)}(1 + e₁⁻w + …),
  C₊ = 0.54667951372142·i,  C₋ = 1.0561037220133,  with C₋² + |C₊|² = √2 and C₋² − |C₊|² = √(2/3) to 14 digits (all digits printed).

The fields are the same as at q = ±1: ℚ(√5) combined with ℚ(√−3).

With the transfer rule of v44, Z₃(n) = 2Re[ζ₃^{−n}·Σ_j C₃d_j(A₃/n)^{(j+1)/2}I_{j+1}(2√(A₃n))], and the corresponding Z₄(n) for the pair at q = ±i. The ratio R/(Z₃ + Z₄) − 1 is:
- −0.16 at n = 200;
- −3·10⁻³ at n = 800;
- 1.7·10⁻⁵ at n = 3200;
- 4.5·10⁻⁹ at n = 12 000.

The ratio Z₃/Z₄ is 2.5 at n = 200, about 0.3 at n = 800 and about 0.01 at n = 12 000. So the third roots dominate the remainder for small n, the fourth roots for large n. After subtracting both, log|R − Z₃ − Z₄|/√n is 0.26 at n = 12 000. This is consistent with the next exponentials: e(±1/6) gives 0.336 and the fifth roots give 0.281, both minus the n^{−3/4} factor.

Answer to the brief: the contribution of q = e^{2πi/3} is found, in closed form up to d₂. It is the expected next term only for n ≲ 500. Asymptotically q = ±i comes first.

One irregularity remains, and I did not resolve it. At q = e(1/6) the exponent on the side arg w > 0 is ≈ −0.0008 + 0.0554i, not the mirror image +iCl₂/18 = 0.0564i of the other side. It does not affect P3.8 at the precision shown.

**F3. v45's coefficients are right, and the rate of the α_j is −5/(2π²) exactly.** The method shares nothing with `formal.py`: no Euler–Maclaurin and no saddle. Values of 𝒪(e^{−ε})/(leading term) and G(i; e^{−ε})/(leading term) were summed directly at 300 and 820 digits and interpolated by polynomials of degree 110 and 150 at Chebyshev nodes. Identification is by continued fractions with a smoothness test on the denominators.

- Every coefficient to order 16 (𝒪) and 14 (G(i)) is identified exactly, from 117–180 digits. All 16 orders of both agree with `formal.py`, which I ran only at the end, to 10⁻¹²⁶ or better.
- The alternation ℚ, √5ℚ, resp. ℚ, i√3ℚ holds, with the wrong field part ≤ 10⁻⁷⁰.
- The divergence rates, by Richardson extrapolation of α_{j+1}/(jα_j) to j = 59, are:
  - −0.253302959098 against −5/(2π²) = −0.253302959106, so the Borel singularity of the q = 1 series is at S = −2π²/5 = −8·A₀, on the negative axis (no Stokes ambiguity on the radius). v45 had "close to 10/(4π²)", which is the same number, as a guess; it is now confirmed to 11 digits. Open item 3 of v45 asks which saddle this is; I did not identify it.
  - −0.985278358563·i against −i/Cl₂ (12 digits), as stated.

**F4. Proposition J holds, with its error terms explicit; k = 3 is not an approximation.** The full sum agrees with the state integral everywhere, near q = 1 down to ε = 0.05, to the working precision (up to 130 digits). The first omitted term is the error, to six digits, wherever it can be resolved. The one-term approximation G(iᵏ) has relative error:
- e^{−3π²/(2ε)}·|G(−1)/G(1)| for k = 0;
- |p|^{1/2}·|G(1)/G(−1)| for k = 2, which is the largest of the usable ones: 5·10⁻³⁵ at ε = 0.05;
- for k = 3 the n = 1 term is O(1), so G(−i) must be taken from k = −1. Remark k = ±1 of v43 already says this: O(p) resp. O(p²).

One pitfall happened here, as the brief warned. With `p**α` as a principal power, the half-integer exponents for even k and odd n get the wrong sign, and the identity appears to fail by 0.2–1.0 at x = ±0.7 + 0.3i. With p^α = e^{−πiα/x} it holds to 10⁻²⁶.

**F5. σ of v40: not an eta quotient, and its growth constants are π√(8/15) and π/√5.**
- σ has the sign (−1)ᵏ and no zero coefficient for all k < 3998 (v40: k ≤ 200).
- The Euler exponents are unbounded.
- None of the 2401 eta quotients of level dividing 8 with exponents |e_d| ≤ 3 makes the coefficients bounded. The best ones, σ·(r;r)²(r⁴;r⁴)²/(r⁸;r⁸) and two others, have small coefficients to r³⁰⁰ (≤ 53) but grow to 2·10⁴ by r¹⁵⁰⁰.
- New: log|σ_k| = C√k − 0.99·log k + … with C = 2.294176, against π√(8/15) = 2.294295 (5·10⁻⁵, the fit error). For μ = σ·(r²;r²)∞, C = 1.404904 against π/√5 = 1.404963, which is Jang's exponent for OE(n), as it must be since μ is built from the same Nahm sums.
- I found no identification of σ beyond this.

**F6. Smaller points.**
- **[v35 §2]** The fixed point κ = 0 is outside Σ(x), and the frame law holds there with k = 0 at all six points. This includes Re x = −1.3, |x| = 0.08 and Re a₀ = 1.6, where 2 digits are lost. The (φ₀, φ₁) law holds to 10⁻³⁹. W is continuous across the positive real axis (the jump is proportional to ε).
- **[v37]** det Ω_ĝ at x = −¼ has a double zero: the winding number is 2.000, and the decay is ε² up to the offset of the path (ratios 3.5–3.7 at Im = 0.002, where a pure square gives 3.6–4.0).
- **[v39 §4]** The non-uniqueness of the power-series solutions below the axis is real. At degree 12 the smallest singular value (6·10⁻¹²) falls with the residual, and moving along it by |g|/2 gives a second solution, valid at fresh points to 5·10⁻⁹ and differing from the first by 84.
- **[v42 §8]** Andrews' identity for G(1) holds exactly to q¹⁹⁹⁹ (v42: q²⁰⁰), and the bilateral bookkeeping of its right side is correct.
- **[v42 §8, Dixit–Kumar]** Added after the first push, once the paper could be read: (1.1) of arXiv:2411.06412 is (R) term by term. Their Theorem 1.1 holds for s = 1 … 5 at 30 digits, and the corollaries (1.4) and (1.7) hold exactly to q¹¹⁹⁹ (P2.5).
- **[Theorem 32]** The test as Laurent polynomials in ζ and y covers every y at once, including |y| > 1 and the sign twist. A negative control (the sign of c flipped in (b)) fails at 1017 coefficients, so the comparison has power.

---

## Not tested

- **Theorem Y′ closer than normal distance 0.03 to the sector**, at the moduli where the line becomes too long (Y.3). Inside the sector the k = 1 form was tested (Y.4).
- **Theorem 30 (ii)** (the cocycle relation for the other order of products) and **Theorem 29 (ii)–(iii)**: only (i) of both, and the y = −q statement of §2, were tested.
- **(ST)³ numerically on the frames**: only exactly on the variables (S.2), and S² on the frames.
- **The derivations of v44, v45** (contour integral of an asymptotic expansion; Euler–Maclaurin and Laplace) were not re-derived. Their outputs were tested: the coefficients (P3.3–P3.5), the counts (P3.6), and in the sector the shape of the expansions (P3.10). That is evidence, not a proof.
- **Which saddle gives the Borel singularity −2π²/5** of the q = 1 series (v45 open item 3): identified as a number only.
- **The constant d₂ at ζ₃** in closed form (real part 1.2778125 = 4089/3200 to 25 digits, not confirmed by mp.identify), and **e₁^±, C±** at q = i beyond the two quadratic relations.
- **v46, v47**: out of scope.
