# Proofreading of "A two-variable family containing the fifth-order mock theta functions, V: the sign twist at the fixed point" (Claude Opus 5.5)

30 Dec 2026, main.tex at `f4fc7cee` (955 lines, 10 sections, 22 pages). I read the whole paper line by line and redid each computation by hand. I also tested the statements numerically with my own throwaway code (mpmath, 30 digits; not committed, and `anc/` not used).

## Verdict

**No mathematical error found.** One point on the formalisation list (point 1) should be changed before submission. The rest are small.

## What I checked by hand

- **Proposition 2.1**
  - (i): the specialisation of Part II, Theorem 9.3 at P = (½, −τ/2, τ): κ = 0, T = 1, w̃ = −1, ν(P) = ν, the second row with a + τ.
  - (ii): det W = w̃²pT·δ_y²·(−2μ)ζ̃₁p^{1/2} = −(1/τ)(r̃/r)^{4/3}, with (−2μ)ζ̃₁p^{1/2} = −2/r.
- **Proposition 3.1 and Corollary 3.2:** the formula for G_c (N + MG_c′ − G_c = ¼(1 + E)(N + MN′)), and ℓ_±M = λ_±ℓ_±′.
- **Theorem 4.1, all six steps:**
  - the three-term equation;
  - G(x) − G(xr²) = xrG(xr);
  - h_j (the exponent shifts −(j + 1) and −(2j + 3));
  - C_j = h_{j+1} + r^{2j+3}C_{j+1} and Σ_{i<j}(2i + 3) = j² + 2j;
  - the remainder exponent (J + 2)(J − 1)/2;
  - the double series with n = j + m;
  - r^{J(J+2)}W_J = (i/r)[…];
  - in (c): (1 − i)G(ir) = A₃ − iA₂, (1 + i)G(i) = B₁ + iA₁, G(i)G(−ir) + G(ir)G(−i) = A₁A₃ + A₂B₁, and the inversion with determinant 2r.
- **Corollary 4.3:** ε′_{−1−n} = ε′_n and ε_{−1−n} = −ε_n.
- **Lemma 5.1:**
  - μ = −i/r;
  - δ_y = q^{−1/12}p^{1/6}/(b√2), with the four exponents −1/24 + 1/48 − 1/16 and −1/24 + 1/12 + 1/8;
  - the four combinations G(i) ± iG(−i), G(ir) ∓ iG(−ir);
  - 𝐡ᵀ(1, ±i)ᵀ = (1 ± i)D_±.
- **Theorem 5.2:** the eigenvalues 1 ∓ i; 1/(2k) = i; λ_± = (i ± 1)δ_y; δ_yδ_y′ = −i/2; λ₊λ₊′ = 1, λ₋λ₋′ = −1.
- **Corollary 5.3:** r^{−1/12}(r²;r²)_∞ = q^{−1/12}η and the quotient λ₊.
- **Section 6:**
  - (iτ)^{−1/2} = −ic;
  - arg b′ = −π/2 − arg b, hence bb′ = −i and cc′ = −1;
  - (6.3), (6.4) (Theorem 4.1 (b) at J = −1 gives A₁B₀ + A₀B₁ = 2);
  - Lemma 6.2: the moduli τ and 1/τ give the same integral; the identification q ↦ 𝖯², p ↦ R, b ↦ 1/b. Its bracket H(ζ)H_e − H(−ζ)H_o equals Part II's (2.2), H_eH(−·) + H_oH(·), after expanding H(±y) = H_e(y) ± H_o(y).
- **Theorem 6.3:**
  - all twelve entries of the table;
  - the four M_{jk} (including the sign of o₂ at +iR^{1/2} and of o₁ at +iR^{−1/2});
  - the four inversions for A₁, B₁, A₀, B₀;
  - the two-line identities (one by hand, all four numerically);
  - e₂ ± io₂, e₁ ∓ io₁;
  - √2K = ρ₋ with the exponent −1/24 + 1/12 + 1/8 = 1/6.
- **Remark 6.4 (b):** 1/(R^{−2};R^{−2})_m = (−1)^mR^{m(m+1)}/(R²;R²)_m; (−1)^mε_m = ε′_m; the four images, hence D₊ ↦ V₋ and D₋ ↦ V₊.
- **Lemma 7.1:** all three values from Part III, Lemma 11.2; μ(−c) = γ(c) − μ(c).
- **Theorem 7.2:**
  - r̂₀ = −iR^{1/4}/Π(𝖯);
  - e^{−2πia₁(k+½)/τ} = −i(−1)^k𝖯^{−(k+½)};
  - C(𝖯)μ(τ/2) + E = ½R^{1/4}𝖯^{−1/4}Σr_k𝖯^{k²}(1 − cθ_k);
  - both cancellations at the second point (R^{7/4}r̂₀𝔑(R³) against the weight −1 of 𝒬₀^{c₀}(½ + τ), and −iR^{5/4}C𝔑(R³) against the last term of 𝒬₁(a₁ + τ));
  - −R²𝔑(R³)Λ;
  - the matching with the components of 𝐧, 𝐪₀, 𝐪₁.

  I did not recompute the series 𝒬₀^{c₀}, 𝒬₁ of Part III, §12.1, from their definitions; see the numerical check below.
- **Section 8:**
  - (8.1) (the four sign rules in the base −t);
  - Lemma 8.3 (ii) (the generating function at z = −1 and z = −ϖ);
  - (i), (ii) of Theorem 8.1 (w_{m+1} = ϖ^m w_m + 1, G_{N+1}, (ϖ;ϖ)_{2j+1});
  - Lemma 8.4 (the cancellation of the products 𝔑𝔑, Σ_{l≤k}𝖯^{−(l+1)²});
  - (8.4), (8.5);
  - the argument g = cg′ ⇒ g = 0 (the set is open, dense and invariant under τ ↦ −1/τ; Ξ vanishes on an open set);
  - Lemmas 8.5 and 8.6: the three recurrences, including the exponents j² + 2j − i(i + 1) and j² + 2j − i(i + 1) + 1, and the iteration with −(−1)^iϖ^{i²+2i}σ_i = ϖ^iΠ;
  - the remainder I|ϖ|^I;
  - (8.7), (8.8);
  - N₁[θ_{j+1} − θ_j] = −2ϖ^{−1}(Q;Q)_∞;
  - the reduction to Z, the double series with s = j + k and exponent s² + 2s + j² − j, and (1;Q)_s = 0;
  - the two projections (−2tβ and 2tα).
- **Theorem 9.1:**
  - the two components (the first and second formulas of (8.5));
  - the cancellation of the S[1](𝖯) parts;
  - the factor R^{1/6}𝔣^{−2};
  - ½Δ(R), −½ρ₊Δ(𝖯);
  - (iii) with ρ₊𝖯^{1/6} = icR^{1/6} and Mordell's reciprocity.
- **Corollary 9.2.**

## What I tested numerically (own code)

- **Series** (two r, three t; differences ≤ 6·10⁻³⁰):
  - Theorem 4.1 (a), (b) for J = −2, …, 3, and (c);
  - Corollary 4.3;
  - (6.3), (6.4);
  - Theorem 8.1 (i)–(iv);
  - Corollary 8.2;
  - the first terms of 𝔱 (−t − t⁴ + t⁷ + t¹¹ + t¹² + t¹³ + 2t¹⁴, exactly as printed).
- **Below the axis** (τ = 0.3 − 0.9i and −0.4 − 0.7i). M was computed from the bilinear form of Lemma 6.2, so no Faddeev quadrature was needed. Differences ≤ 2·10⁻²⁹:
  - Theorem 6.3 (i) for both directions;
  - det M;
  - bb′ = −i, cc′ = −1;
  - Lemma 8.4 against Lemma 6.2;
  - (8.6), (8.4), (8.5), νb;
  - Lemma 7.1 and Mordell's reciprocity (by quadrature);
  - with N computed from the series form of Theorem 7.2 (μ(½) by quadrature): its decomposition along V₊(R), V₋(R) equals Theorem 9.1 (i), (ii), and N + MN′ = 𝔱(R)V₋(R) (Corollary 9.2 (i)), using N at −1/τ.

  This last test does not check Theorem 7.2 against the integral J itself. But an error in a constant of Theorem 7.2 would almost certainly break Corollary 9.2 (i), which comes out exactly.
- **Above the axis** (τ = 0.3 + 0.9i), with M from Part II (2.2): Theorem 5.2 (i) for both D_±, and det M (Proposition 2.1 (ii)).

The numbered references to Parts I–III, which I compared with their `main.tex` files, are right: II (2.1), (2.2), (2.3), (9.1), (9.2), (9.3), (9.5), Proposition 4.2, Proposition 9.4 (i), Theorems 3.1, 9.3, 10.1, 11.2, Sections 2, 9, 10, 11; III Proposition 3.1, Lemmas 11.1, 11.2, Theorem 12.1, §12.1; I §5. All 26 Lean names in Section 10 exist in `lean/lean-status.json` with status *proved*. The description of Entry 11.5.1 agrees with the S18 report.

## Points

1. **Section 10, the law itself.**
   - The list says that `N58.n58_gp_propGp_whole` 'contains the law of Proposition 2.1 (i)'. It does not: its statement contains the two projected laws μ_±(r) = n_± + λ_±μ_±(r̃) and the formula for μ₋, not w = N + Mw′.
   - The law itself is the theorem `MockTheta.N58.n58_gp_law` (file `lean/MockTheta/N58GLaw.lean`, proved there, with the variant `n58_gp_law_line` on any admissible line). It is not a separate entry in `lean-status.json`, and so not in `docs/lean-review.md`.
   - Suggestion: '… and `N58.n58_gp_law` (Proposition 2.1 (i))'. If you want it compared by the second model, give it an entry in lean-status (that is for the Lean session), or else add it to the 'not formal declarations of their own' sentence with 'proved in the same file'.
2. **Section 10, Proposition 2.1 (ii) above the axis.**
   - The list names the determinant only below the axis (`N27.n27_propositionT`).
   - Above the axis, `N61.n61_s_whole` has det E = −1, which is the second formula of (ii), but not det M = −(1/τ)(r̃/r)^{4/3}. The holomorphy statement of (ii) is not named either.
   - Either name the declarations, if they exist, or add 'Proposition 2.1 (ii) above the axis' to the list of what is not a declaration of its own. (Numerically, det M above the axis is right: 2·10⁻³¹ at τ = 0.3 + 0.9i.)
3. **Remark 5.4 (b), 'Numerically the function n does not have this multiplier'.** This is a claim that the programs in `anc/` do not check (it is not among the 32 checks). Either add a check, or write 'In a numerical test …' with the point used. It is harmless as it stands.
4. **Theorem 7.2's input.** The proof evaluates the series 𝒬₀^{c₀}, 𝒬₁, C_w̃, E_w̃ of Part III, §12.1, at two points. I followed every step from the values given, and the numerical consistency (Corollary 9.2 (i)) is exact. But I did not recompute those four values from Part III's definitions. Since `anc/zf5_integrals.py` checks Theorem 7.2 against J by quadrature, this is covered; no change needed.
5. **Draft marker** `\date{DRAFT, 30 December 2026}` and the provenance sentence on the proofreading: still to do (README).

The abstract, the introduction (Results, What is new and what is not, What is assumed, What is not in this part), the remarks, the computations paragraph, the literature paragraph and the concordance agree with the body and with the repository.
