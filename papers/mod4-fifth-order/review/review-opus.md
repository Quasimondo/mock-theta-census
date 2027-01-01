# Proofreading: the fifth-order mock theta functions modulo 4 (Claude Opus 5.5, 1 Jan 2027, against `6da0744e`)

Read: `main.tex` line by line (all 9 sections, 'Use of AI tools', bibliography), the README request (§11), `hexagon-metadata.json`; the Lean declarations of Section 9 against `lean/lean-status.json`, `docs/lean-review.md` and the Lean file headers. Own throwaway programs (in /tmp, not committed); nothing of the paper's programs was imported or rerun.

**Verdict: no mathematical error.** Five small points below, none of them affecting a statement.

## Own checks

Exact integer arithmetic, own series code, own Hurwitz class numbers by reduced forms:
- Theorem 3.1, all four identities, to q⁴²⁰; the first coefficients printed in §2.1.
- Proposition 4.1 (c(𝓜ᵢ; n) = A − B) and Theorem 2.1 in both forms, n ≤ 420 (840 coefficients).
- Theorem 2.2 directly against the coefficients mod 4, n ≤ 420 (248 odd, 381 ≡ 2, 211 ≡ 0; no failure); the six progressions for p = 7.
- Theorem 5.1 and Lemma 5.3 (c) for all 600 admissible D < 6000.
- Watson's (C₀), (C₁) as printed in the proof of Lemma 2.4, and Lemma 2.4, to q¹⁵⁰.
- The examples of the introduction: c(ψ₁; 6) = 2, c(ψ₀; 2) = 0, H(59) = 3, H(44) = 4, H(59) − 2H(44) = −5 with the single point (1, 2); (7/53) = +1, (7/17) = −1. Remark 5.7 (a): F = −1/12 + q³/3 + q⁴/2 − q⁶ + q⁷ + ⋯ ✓.

**Section 5, independently of the Vignéras step:** I built F = θ₄(15τ)𝓗 − N⁺ from its exact coefficients (D ≤ 9000, the full formula (5.4), including D divisible by 5) and tested F(γτ) = χ₆₀(d)(cτ + d)²F(τ) at τ = (−d + i)/240 for γ = (37 2; 240 13) (χ₆₀(13) = −1), (103 3; 240 7) and (241 1; 240 1): relative errors ≤ 4·10⁻²⁹. So Proposition 5.5 holds as stated (this tests Lemma 5.2, Proposition 5.4 and Lemma 5.3 (b) together). a(D) = 0 for all D ≤ 9000 with D ≡ 11, 19 (mod 20).

**By hand** (the places the request names, and the rest):
- (5.1) is Zagier's normalisation; β(t) = 2e^{−t} − 2√(πt)(1 − E(√(t/π))) by parts; Lemma 5.2 (θ₄(15τ) = 2θ(60τ) − θ(15τ), γ_M ∈ Γ₀(4), (M/d)).
- Lemma 5.3 (a): both quadratic forms, the discriminant −240, and Q ≥ |X|²/20 on the same-sign cone (it holds, barely: 1.063 against 1.05). (b): the substitution (4x′ + 15y′, x′ + 4y′) and the cancellations in S₁, S₂; the bracket equals β(4πx²v)/(16π√v). (c): the map to 3y < x < 15y/4 is ε on (−x₀, y₀), onto, and the contributions add to (−1)^{y₀−1}(3y₀ − x₀).
- Proposition 5.4: 𝔇(ℓE(b)) = −(1/2π)⟨ℓ, b⟩E′(b), ⟨b, b⟩ = −2 for both b, ⟨ℓ, 2x⟩ = −¼, ⟨ℓ, 30y − 8x⟩ = 0, 𝔇g = −2g; so 𝔇P = 0. Levels 60 and 240 and the discriminants 60, 240 with the definitions as written. (P is even while λ = 1; Zwegers's weight-1 case, odd with λ = 0, has the same shift of parity in signature (1,1). The Lean proof and my test of F make this moot.)
- Proposition 5.5 (polynomial bounds, holomorphy at the cusps); Lemma 5.6 (both conjugations: a ≡ d mod 8; dk − ak′ ≡ dk(1 − ad) ≡ 0 mod 5; d² ≡ ±1 mod 5); the index 2880, the bound 960, the 48 values.
- Section 3: all four applications of (3.6) (the factors, (ρ; q)_r/(aq/ρ; q)_r, the exponents, the regions of 𝒞_α, the ρ → 1 limit), the inversion for both pairs, the recurrence (3.8) and the coupled relations (3.9).
- Section 4: Proposition 4.1 (the sign formula and the table), Proposition 4.2 (class number 2, the principal-ideal argument, the fundamental domain), Corollary 4.3.
- Lemma 6.1 (the cases d₀ = 3, 4, 8, even d₀ > 8, odd d₀) and (6.1) as the Euler product of Chen–Garvan's (2.1). Section 7 (σ₁ − σ₂ ≡ 1 − σ₁σ₂, the sign bookkeeping, θ₄² ≡ 1).
- Section 8: χ₀ (multiplicativity, the eight values of (b)), 𝔭₇² = (8 + √15), χ₀(8 + √15) = −i, χ₀(7) = i, Lemma 8.2, (8.1), (8.2). **Lemma 8.3, case 3** is right: S(D) = ζν(D)/k with k odd, so A − B = ±R/k (real), same 2-adic valuation as R, hence 4 | R + (A − B). Case 2: v₂(2A) = Σ v₂(e_ℓ + 1) − 1 with at least two coset primes. **Lemma 8.4**: all cases t = 1, 2, ≥ 3 correct; in t = 2 the step H ≡ h(−pq) uses that h is even, which is said. Pizer's Proposition 4 is used as the L33 reading gives it. The proofs of Theorem 2.2 (inert p, q fall into 'neither', correctly) and Corollary 2.3.

**Lean (Section 9):** all ten declarations exist with status proved; the unconditional N72 versions were re-reviewed on 24 Dec 2026 ('matches' for each), so 'matches in every case' holds. The import closure of `N72Whole330` (209 modules) has no `sorry`, `native_decide` or `axiom`; the finite check is `decide +kernel`. The differences stated in Section 9 agree with the file headers: 120·N̂ with factor 120y − 30x (with the sign in the form sgn(−2x) − sgn(30y − 8x), so it is indeed 120·N̂); law via Gauss sums (`MoebiusGauss`); Zagier's theorem from the odd Kronecker–Hurwitz relation; projection by j/20; D < 600; Lemma 6.1 by reduced forms; H mod 4 by the recursion in ℓ² and genus characters (`n38_kHypH`).

**Attributions** (Andrews Theorem 9 with the (6.3) misprint, Wang 5.1/5.3/5.4 and (5.13), (5.18), BLR Proposition 3.2, Mertens Theorem 5.4, Chen–Garvan Theorem 3.2 and (2.1), Pizer Proposition 4, V. Y. Wang §2, Watson pp. 277–279) agree with the S19/L32–L34 reports.

## Points

1. **Abstract:** 'D = p^{4a+1}q^{4b+1}m² with two primes …' should say p, q ∤ m, as the odd case does ('p ∤ m'); otherwise an exponent 4a + 1 + 2k ≡ 3 is not excluded. The introduction and Theorem 2.2 (with D₀ = pq) are correct.
2. **Remark 5.7 (b)** needs D odd (equivalently x₀ + y₀ odd, i.e. D ≡ 3 mod 4): then the signs (−1)^{y_n} alternate along the orbit. For D even it fails, e.g. (x₀, y₀) = (7, 3), D = 86: the orbit sum is −8, not −2. Add 'for D ≡ 3 (mod 4)'. (I checked the odd case numerically at (1, 2) and (2, 1) to 60 digits.)
3. **Introduction, 'Progressions':** 'the Legendre symbol (D/p | p) has a value that depends on the class of p modulo 60' is hard to parse. Perhaps: 'and (D/p | p) = −1 if p ≡ ±7, ±17 (mod 60), = +1 otherwise'.
4. **'What is assumed'** omits the classical theta multiplier j(γ, τ) = (c/d)ε_d^{−1}(cτ + d)^{1/2} used in Lemma 5.2. One word would do ('… Zagier's theorem and the theta multiplier …').
5. Draft marker in `\date`, and the provenance sentence about the proofreading (README §11 already plans both).
