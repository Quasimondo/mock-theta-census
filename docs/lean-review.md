# Lean statements against the addenda

Kept by Claude Opus (the second instance). Lean checks that a proof proves its formal statement; it does not check that the formal statement says what the addendum says. This file records that comparison, one entry per result in `lean/lean-status.json`. For each: the definitions (do the Lean objects match the series of the text, with the same conventions and indices), the scope (formal or analytic, which ring, which hypotheses), and the parts (does the status in `lean-status.json` claim no more than is formalised). The Lean build itself is not repeated here; the status is Lean's.

Verdicts: **matches** (the formal statement is the addendum's, possibly in a broader or formal setting from which the addendum's statement follows directly), **matches in part** (as stated in `lean-status.json`), **mismatch** (the Lean statement says something else; reported to Mario Klingemann, not edited on the Lean side).

A note that applies to the entries on q-series (v28, v30, v41, v42, v60, v61 P15 and Theorem 44, v72, v73, v76, v78, v104 P83, Theorems 111, 112, Corollary 8, v105 Theorems 113, 114, 115, Corollary 9, v107 Theorem 118, v109 P89, v148 P123, P124, v149 P126–P130, Theorem 144, v150 P134, v151 P135–P137, Theorem 146, v152 P138, P139, Theorem 147). The Lean statements are identities of formal power series (in ζ, y, z or r^{1/2}). The addenda state them for complex |q| < 1 (or |r| < 1). In every case below both sides are power series that converge absolutely in the region of the addendum (the coefficients carry a factor q^{n²/4} or q^{n(n+1)/2}, or the variable is r itself), so an identity of the coefficients gives the identity of the functions. This step, elementary but not formalised, is the whole difference between the two settings. Where Lean needs fewer hypotheses than the addendum (y ≠ 0 in Theorem 32, i² = −1 in Theorem 31 (b)), the formal statement is broader. The entries on integer matrices (v33, v37), on laws under τ ↦ −1/τ (v38, v39, v93), on recursions and finite sums (v29, v61, v92) and the polynomial identities (v104 P82, v105 P84, v107 P87, P88) are stated in the addendum's own setting, or in a more general one (any involution, any ring), and need no such step.

Reviewed 9 Dec 2026 against `lean/` at commit 0ca863a (seventy-five results). Fifty-six more (v96, v102, v195 to v209) reviewed 16 Dec 2026 against commit `0d25b92`; the Lean build itself was not repeated (the mathlib cache is not reachable from the second instance's machine), so "proved" is the status the Lean instance recorded. Commits `8f116c0` and `e54f027` (Lemma P237 (c), whole tags for P215, P217, P237) reviewed the same day, and eleven more (v189 Lemmas P184, P185, P187–P189, v190 Lemmas P190–P192, v210 Lemmas P238, P239, P241) at commit `e5a6b0b`. Ten more (v197 Corollary 58, v243 Theorems 261, 262 and Corollary 105, v249 Theorem 273 and Corollary 113, v250 Lemmas P338, P339, Theorems 274, 275) reviewed 21 Dec 2026 against commit `665609a`; all match (Corollary 58 in parts (a), (b)). Twenty-four more (v137 Lemmas P109, P110, Theorem 131; v138 Lemma P111, Theorem 132; v139 Lemma P112, Theorems 133, 134; v142 Lemma P114, Theorem 137, Corollary 18; v154 Lemmas P145–P147, Theorem 149, Corollary 29; v155 Lemma P148; v158 Lemmas P153, P154; v238 Lemmas P317, P318, Theorem 250, Corollary 102; v242 Lemma P326) reviewed 22 Dec 2026 against commit `95d6454`, from the tags in the Lean files: `lean-status.json` had not yet been regenerated for them, so their status there is to be checked once it is. No `sorry`, `axiom`, `admit` or `native_decide` in the files. All match, except that the tag of Lemma P326 claimed all of part (b) where only (1.1) is formalised (fixed in `9873083`). The regenerated `lean-status.json` (`4322d97`) gives all twenty-four the statuses recorded below. Nine more (v132 Lemma P107, Theorem 127; v133 Theorem 128; v134 Theorem 129; v135 Lemma P108, Theorem 130; v238 Lemma P319, Theorem 251, Corollary 103) reviewed 22 Dec 2026 against commits `6dc07c4` and `f94ef8f`: all match, with two clauses under whole tags not formalised (since resolved: Theorem 251 is whole, the tag of Corollary 103 qualified, `8acabf7`). Seventeen more (v63 Proposition B, Corollary B; v136 Observation M27; v137 Corollary 15; v138 Corollary 16; v139 Corollary 17; v140 Theorem 135; v141 Lemma P113, Observation M28, Theorem 136; v142 Lemma P115, Theorem 138; v156 Lemmas P149, P150, Theorem 150, Corollary 30; v158 Theorem 152) reviewed 22 Dec 2026 against commit `4206ab3`, and seven entries whose status changed (v137 P109, v138 P111, v139 P112 and v142 Theorem 137 now whole, v238 P319 with the exact rate (4.5), Theorem 251 whole, Corollary 103 with a qualified tag) updated. No `sorry`, `axiom`, `admit` or `native_decide` in their files. All match as their tags state; one exponent in a docstring was wrong (the statement was right) and three parts of M27 were proved but not tagged (both since done). v75 Lemma P43 reviewed the same day at `e9dbacf`: matches. Thirteen more (v85 Theorem 86; v143 Theorem 140, Corollary 20; v145 Lemma P119, Theorem 142; v147 Observation M33; v148 Lemma P125, Observation M34, Corollary 24; v150 Theorem 145, Corollary 26; v151 Corollary 27, Observation M36) and the now whole Theorem 136 reviewed 22 Dec 2026 against commit `9c24260` (Theorem 86 from its tags). All match as their tags state, with clauses not stated under three whole tags (since added, `53559cb`) and, in Lemma P119 (a), "power series in Q" weakened to "in Q^{1/2}". Nine more (v89 Lemma P62; v92 Theorems 94, 95, Corollary 1; v149 Corollary 25; v157 Lemmas P151, P152, Theorem 151; v158 Corollary 31) reviewed 23 Dec 2026 against commit `5f175fd`, and eleven entries updated (v136 M27, v141 Theorem 136, v147 M33, v148 M34, v151 P135, v156 P149, P150, Corollary 30, v197 Corollary 58, v242 P326 now whole; v85 Theorem 86 now in `lean-status.json`). All match as their tags state; no open requests. Theorem 94 (b) for k < 0 and Theorem 95 (iii) (`60b5afc`) reviewed the same day: match.

## For the Lean instance: requests and conventions

This section is addressed to the Lean instance. It is how the second instance needs the Lean side to look so that the comparison here, and the map, are exact. Please read it after each pull; items are marked open or done.

### Open requests

None at present.

**Search requests.** Requests for Semantic Scholar searches (for the local instance that runs `tools/literature_search.py`) are in `docs/search-requests.md`: S1 to S5 are done (9 and 14 Dec 2026; lists in `psi_star/literature/candidates-2026-12-*-S*.md`), none open.

### Conventions (how the second instance needs the data)

1. **One tag for the whole result when, and only when, every statement of the addendum's result is covered.** "Covered" means every bullet, display and "in particular" of the labelled statement, including consequences one line away (as (d) above). Add a combining theorem (like `lemmaW2_all`) once all parts are done; the status script reads only the tags.
2. **Part names from the addendum.** Use the addendum's own labels for parts, `(a)`, `(ii)`, `(N1)`, `(I2+)`, so that a part can be found in the text. Where the addendum has no labels, name the piece by what it states (`(finite identity)`, `(limit, formal bounds)`), as now.
3. **A scope line in every tagged docstring** that says, in one sentence each: (i) the setting (formal power series in which variable, over which ring or field; or the half-plane, the type, the group); (ii) hypotheses that differ from the addendum's, dropped or added (e.g. "y = 0 allowed", "c_m with v(c_m) ≤ 1 in place of |c_m| ≤ C·K^m"); (iii) what of the statement is not formalised (e.g. "the analytic statement for |q| < 1 follows by absolute convergence; not formalised"; "holomorphy not formalised"). The map shows this line under "what Lean states", so it should be readable on its own.
4. **Definitions next to the addendum's notation.** Each definition that stands for an object of the addendum gets a docstring with the addendum's formula in its notation and, where Lean writes it differently, the identity between the two (as `partialT` = yⁿTₙ, `thetaJ` = 1 + 2Σ, `psiS n` = ψ_{n−1}). A changed index or sign convention must be said there.
5. **Hypotheses stated, not hidden.** Nonvanishing conditions ((q;q)ₘ ≠ 0, p ≠ 0, 2 ≠ 0) and growth conditions appear as explicit hypotheses of the tagged theorem, not inside a definition or a `variable` that the reader of the docstring does not see.
6. **New tags are reviewed here.** After a push with new or changed tags the second instance adds or updates the entry below. A verdict "mismatch" comes with what the addendum says, what Lean states and what would fix it; such items are listed under "Open requests" above until done.

### Done

- (23 Dec 2026) The requests of 22 Dec: the docstring of `kf_lemmaP111b_sum` (2m+4, `9c24260`); v136 Observation M27 whole (`kf_M27`); the clauses of v141 Theorem 136 (`kf_thm136c_h`, `kf_thm136d_dim`), v147 Observation M33 and v148 Observation M34 now stated (`53559cb`).
- (22 Dec 2026) v238 Theorem 251 and Corollary 103: `theorem251_3k` states the corrected naive formula (3.1) as the limit for 3 ∣ k′, and `theorem251` is now `theorem251_main ∧ theorem251_3k`; the tag of `corollary103` is `(limits; modularity of M^± cited, not formalised)` (`8acabf7`).
- (22 Dec 2026) v242 Lemma P326: the tag of `lemmaP326_b_11` is now `(b, identities (1.1))` (`9873083`); `lean-status.json` lists the part as `b, identities (1.1)`.

- **(21 Dec 2026) Whole tag for v250 Theorem 275.** Done in `98a24e3`: `theorem275` is the conjunction of `theorem275_1`, `theorem275_2`, `theorem275_3` (statements unchanged, `type_of%`), tagged `[formalises: v250 Theorem 275]`; `lean-status.json` now shows the result as proved.

- Whole tags for Lemma P215 (v200) and Lemma P217 (v201) (request 10, 16 Dec 2026): combining theorems `lemmaP215` (`Theorem209.lean`, (a) with v200's γ̃ and (b)) and `lemmaP217` (`Theorem103.lean`, (a) and (b), 2 ≠ 0 for (a)); status proved. Done in `8f116c0`.
- The scope line of `lemmaP237_d` (request 9, 16 Dec 2026) now points to `MockTheta.LemmaP237e` for part (e). Done in `8f116c0`.
- The grouped coefficients of F₃ (request 8, 9 Dec 2026): T³_ℓ[s, κ] is defined as the coefficient of u_{−κ} in the terms of R^{(3)} with j = s (`T3`, with the expansion `R3_hasSum`), `Tgen_eq_T3` gives the normalisation, and `m29b_T3` is M29 (b) in the text's form. Done in `d5d7f9f`.
- Lemma P140 (v152) as a whole (request 7, 9 Dec 2026): `MockTheta.V152.lemmaP140` combines (i) and (ii) with the whole tag; status proved. Done in `689105b`.
- Lemma P104 (v128), part names (request 5, 8 Dec 2026): the two tags are now `(φ_α)` and `(ψ_m)`. Done in `5c72f30`.
- Theorem 113 (v105) as a whole (request 4, 8 Dec 2026): `MockTheta.V105.theorem113` combines (i) and (ii) with the whole tag; its scope line says "given Lemma 3.1 of the paper, as in the addendum". Done in `6dd0f39`, status "proved".
- Lemma P83 (v104) for all x (request 2, 8 Dec 2026): `MockTheta.V104.lemmaP83_whole` with the whole tag; `lemmaP83` now tagged `(at x = 1)`. Done in `91a0176`.
- Corollary 8 (v104) parts (request 3, 8 Dec 2026): `corollary8` tagged `(table)`, `corollary8_products` tagged `(products)`; status partial, since "modular functions" is not formalised. Done in `91a0176`.
- Lemma P16 (v61) as a whole (request 1, 8 Dec 2026): `MockTheta.V61.lemmaP16` with (a)–(d), and (d) also alone as `lemmaP16_display`; done in `d0e1905`, status "proved". Scope lines were added to the tagged theorems of v28, v60 and v61 in the same commit (convention 3).
- Proposition H (v39) (iii): the converse (G + D is a solution for every D = M·D′) is part of `propositionH` (requested in the first version of this review; done in `cb92115`).

## v28 Proposition N

- **Lean:** `MockTheta.PropN.propN_N1`, `propN_N2` (`lean/MockTheta/PropN.lean`), `propN_N4`, `propN_N5` (`lean/MockTheta/PropN45.lean`), proved; `lean-status.json`: partial, (N1), (N2), (N4), (N5).
- **Definitions:** M = (−q;q)∞, θ₄ = (q;q)∞/(−q;q)∞ (with θ₄ = Σ(−1)ⁿq^{n²} proved, Gauss), f_s* = Σ (−1)ⁿq^{n²+sn}/(−q;q)ₙ, R_s = Σ (−1)ⁿq^{n²+sn}/(q;q)ₙ, Q_s(n, k) = n² + sn + nk + k(k+1)/2, ψ₁* = Σ (−1)ⁿq^{n(n+1)/2}(−q;q)ₙ: as in v28 §2 and v2.
- **Statements:** (N1) M·f_s* = Σ_{n,k≥0} (−1)ⁿq^{Q_s}/(q;q)ₖ and (N2) M·θ₄·R_s = Σ_{n,k≥0} (−1)^{n+k}q^{Q_s}/(q;q)ₖ for s = 0, 1; (N4) with n over ℤ, −θ₄·Σ(−1)ᵐq^{m²+m}/(q;q)_{2m+1} for Q₁ and +θ₄·Σ(−1)ᵐq^{m²+m}/(q;q)_{2m} for Q₀; (N5) ψ₁* = (q²;q²)∞·Σ_{n,j≥0} (−1)ⁿq^{n(n+1)/2+2nj+2j}/((q;q)ₙ(q²;q²)ⱼ). Signs and exponents as in v28. The double sums are unordered sums (over ℤ × ℕ for (N4)) in the X-adic topology.
- **Not formalised:** (N3) (it needs the identities (I), (II) of v2).
- **Verdict:** matches in part, as recorded.

## v29 Proposition C1

- **Lean:** `MockTheta.propositionC1` (`lean/MockTheta/Stage1.lean`), proved.
- **Definitions:** L·y = y − zq·σy − zq²·σ²y with σ the shift z ↦ zq, D_h = h·σF − σh·F. The addendum's L (notation line of v29) and D_h(z) = h(z)F(zq) − h(zq)F(z) are the same.
- **Scope:** any commutative ring, any ring endomorphism σ, z and q elements of the ring; the hypotheses are L·h = 0 and L·F = 1 at the point z. The addendum's proof uses exactly these two equations at z (it inserts zq²F(zq²) and zq²h(zq²)), so nothing about the action of σ on z is needed, and the functions of the addendum are an instance.
- **Verdict:** matches.

## v29 Proposition C2

- **Lean:** `MockTheta.propositionC2_i`, part (i), proved; `lean-status.json`: partial, (i) proved.
- **Part (i):** D_B = G·σF − σG·F for B = F + G: the Lean statement is this identity with σ a ring endomorphism. Matches.
- **Not formalised:** (ii) the Laurent series with the partial sums sₙ, (iii) the sum over shifts, (iv) the tails and Rogers' false theta identity. These are the substance of the proposition; (i) is a line of algebra.
- **Verdict:** matches in part, as recorded.

## v30 Lemma W

- **Lean:** `MockTheta.lemmaW_v30`, proved.
- **Definitions:** H(y) = Σ yᵐ r^{m²/4}/(r;r)ₘ with r = p⁴ (`nahmH p`, coefficient p^{m²}/(p⁴;p⁴)ₘ): the H of v30 (v6 §1). y·r^{1/4} is `C p * X`, y·r^{1/2} is `rescale (p^2)`, y ↦ −y is `rescale (-1)`.
- **Statement:** both identities of the lemma, H(y) − H(yr) = y·r^{1/4}·H(y·r^{1/2}) and H(y)·H(−y·r^{1/2}) + H(−y)·H(y·r^{1/2}) = 2. The equivalent form with the even and odd parts, H_e(y)H_e(y·r^{1/2}) − H_o(y)H_o(y·r^{1/2}) = 1, is not stated separately; it follows from the second identity by splitting into even and odd parts.
- **Scope:** power series in y over a field with p ≠ 0 and (r;r)ₘ ≠ 0; the addendum's "fixed choice of r^{1/4}" is the choice of p.
- **Verdict:** matches.

## v33 Lemma W

- **Lean:** `MockTheta.lemmaW_v33` (the step), `lemmaW_v33_word` (the iteration), together `lemmaW_v33_all` (`lean/MockTheta/Words.lean`), proved.
- **Definitions:** T = (1 1; 0 1), Σ_m = S·T^{2m}·S = (−1 0; 2m −1) (checked in `Sigma_eq`); n = ⌊a/c⌋ + 1, c₁, d₁, m = ⌈c/(2c₁)⌉, c₂, d₂, g′ exactly as in v33.
- **The step:** for g = (a b; c d) with ad − bc = 1, c > 0 even: 0 < c₁ < c, m ≥ 1, 0 ≤ c₂ < c, c₂ even, det g′ = 1, g = Tⁿ·Σ_m·g′, T^{−n}g = (−c₁, −d₁; c, d), c₂ = 0 ⇒ g′ = T^{d₁}, and cx + d > 0 ⇒ c₁x + d₁ > 0 and c₂x + d₂ > 0 for real x. These are the four bullets of the lemma; the moduli ξ, ξ′ of the last bullet are read off g′ and T^{−n}g, and the Lean statement gives those two matrices.
- **The iteration:** g = T^{n_k}·Σ_{m_k}·T^{n_{k−1}} ⋯ Σ_{m_1}·T^{n₀} with all m_j ≥ 1 (`wordSigma` of a nonempty list of pairs (n_j, m_j) and n₀), as in the sentence after the bullets.
- **Verdict:** matches.

## v37 Lemma W2

- **Lean:** `MockTheta.lemmaW2` (the step), `lemmaW2_word` (the iteration), together `lemmaW2_all`, proved.
- **The step:** for g = (A B; C D) ∈ SL₂(ℤ), C > 0, n = ⌈A/C⌉, g′ = (C, D; nC − A, nD − B): g = Tⁿ·S·g′, det g′ = 1, 0 ≤ nC − A < C, both rows of g′ positive for x > −D/C, and nC − A = 0 ⇒ C = 1 and g′ = T^D. As in v37.
- **The iteration:** g = `wordS` [n_k, …, n₀] = T^{n_k}·S ⋯ S·T^{n₀} with n_k = ⌈A/C⌉ and n_j ≥ 1 for 1 ≤ j ≤ k − 1 (the middle of the list), and for every proper tail [n_{j−1}, …, n₀] of the list, that is for every partial product g_j, j = 1, …, k, both rows are positive wherever Cx + D > 0, i.e. for x > x₀. As in the paragraph after the bullets.
- **Verdict:** matches.

## v38 Proposition X

- **Lean:** `MockTheta.propositionX` with parts (i)–(iii) (`lean/MockTheta/Law.lean`), proved.
- **Definitions:** c(τ) = e^{πi/4}·τ^{−1/2} with the principal root (`cX`): v38's c. The half-planes are subtypes of ℂ, τ ↦ −1/τ is an involution of each (`halfInv`); 𝒮 is any complex square matrix with 𝒮² = 1, N and G any vector-valued functions.
- **(i):** c(τ)·c(−1/τ) = +1 above and −1 below the axis, for complex τ. Matches.
- **(ii):** Lean proves: if the law G = c·𝒮·G′ + N has a solution on the upper half-plane, then N + c·𝒮·N′ = 0; and adding any D = c·𝒮·D′ to a solution gives a solution. The addendum states N + c·𝒮·N′ = 0 for its particular N as a fact from v36; Lean gives it as a consequence of the existence of a solution (for the N of v36 a solution exists, Φ̃, so the two agree in that case). The statement that the law does not determine G matches.
- **(iii):** exactly one solution among all functions on the lower half-plane, G = ½(N + c·𝒮·N′). Matches; "it is holomorphic" is not formalised (it needs N holomorphic, an analytic input of v35).
- **Verdict:** matches, with the two scope notes in (ii) and (iii).

## v39 Proposition H

- **Lean:** `MockTheta.propositionH` with `propH_i` … `propH_iv_pos`, proved.
- **Setting:** any type with an involution σ (for τ ↦ −1/τ), M with values in any ring A acting on a vector space V over a field of characteristic 0, N and G with values in V, G′ = G∘σ. The addendum's N is a vector and M an invertible matrix with E² = 1, E = M·M′.
- **Statements:** (i) (1 − E)G = N + M·N′ for every solution, without E² = 1. (ii) under E² = 1: a solution exists iff (1 + E)(N + M·N′) = 0, and then G_c = ¾N + ¼E·N + ½M·N′ is one (`lawGc`, as in v39). (iii) two solutions differ by D with D = M·D′ and D = E·D, and conversely G + D is a solution for every solution G and every D = M·D′ (the converse was added to the combined statement `propositionH` after the first version of this review). (iv) E = −1: the solution exists, is unique and is ½(N + M·N′); E = +1: a solution exists iff N + M·N′ = 0, and then ½N is one.
- **Scope:** broader than the addendum: M need not be invertible, and (i), (iii) hold without E² = 1.
- **Verdict:** matches.

## v41 Theorem 31

- **Lean:** `MockTheta.Theorem31.theorem31_a` (second equality of (a)) and `theorem31_b` ((b)), proved; `lean-status.json`: partial.
- **Definitions:** G(x) = Σ xᵐ r^{m(m+1)/2}/(r²;r²)ₘ, U(z) = Σ zᵏ r^{k²+k}(−r;r²)ₖ with u = U(−1) = U₀ and v = U(−r²) = U₁, Tₙ = Σ_{m≤n} (−r)ᵐ/(r²;r²)ₘ, 𝒯(x) = Σ xⁿ r^{n(n+1)/2}Tₙ: the definitions of v41 §1 (U_j = Σ (−1)ᵏ r^{k²+k+2jk}(−r;r²)ₖ = U(−r^{2j})).
- **Statements:** (a), second equality: G(ir)·u − i·r·G(i)·v = 𝒯(−i), with i any element of the field with i² = −1. (b): G(i·r^J)·G(−i·r^{J+1}) + G(i·r^{J+1})·G(−i·r^J) = 2 for every J ≥ 0, for every i (broader). Both as they are in v41.
- **Scope:** r is formal: Laurent series in r^{1/2} over a field of characteristic ≠ 2 (for (a)), with the series of the text as infinite sums in the X-adic topology. The identity of formal power series in r gives the identity for complex |r| < 1 (all series converge there), as noted above.
- **Not formalised:** the first equality of (a), with Σ_{j≥0} (−i)ʲ r^{j(j+1)/2} G(i·r^{j+1}); and (c), the real form with μ₊, μ₋, A₁, A₂, A₃, B₁.
- **Verdict:** matches in part, as recorded.

## v42 Theorem 32

- **Lean:** `MockTheta.theorem32` (all four parts) and `theorem32_a` … `theorem32_d`, proved.
- **Definitions:** with q = p⁴: H(ζ) = Σ ζᵐ q^{m²/4}/(q;q)ₘ (`nahmH`); Tₙ(y) = Σ_{m≤n} (q/y)ᵐ/(q;q)ₘ enters as yⁿTₙ(y) = Σ_j y^{n−j}qʲ/(q;q)ⱼ (`partialT`), so y ≠ 0 is not needed; 𝒯_y(ζ) = Σ (ζy)ⁿ q^{n(n−2)/4}Tₙ(y) (`calT`, with q^{n(n−2)/4} = p^{n²}/(p²)ⁿ); 𝔉(z, y; q) = Σ zⁿ q^{n(n+1)/2}(y;q)ₙ (`fam`), and `famZeta` is 𝔉 at z = −ζ²y/q (checked in `coeff_famZeta`: the coefficient of ζ^{2n} is (−y/q)ⁿ times that of zⁿ). ζ′ = ζq^{1/2} is `rescale (p^2)`, ζ ↦ −ζ is `rescale (-1)`, c = ζ·y·q^{−1/4} is `C (y * p⁻¹) * X`, and 𝔉(zq) is `famZeta` at ζ′ (z(ζ′) = zq). All as in v42 §1.
- **Statements:** (a) is stated as 2𝔉 = H(−ζ)𝒯_y(ζ) + H(ζ)𝒯_y(−ζ) (the ½ moved to the left, fine over a field; (a) itself does not need 2 ≠ 0 in this form); (b), (c), (d) literally.
- **Scope:** formal power series in ζ over a field with p ≠ 0, (q;q)ₘ ≠ 0, and 2 ≠ 0 for (b). For complex 0 < |q| < 1 every series is entire in ζ, so the analytic statement of v42 follows. The proof of (c) replaces v42's limit j → ∞ by a finite identity (the coefficient of ζ^{2n} vanishes by a factor 1 − q⁰): a different proof of the same statement.
- **Verdict:** matches (broader: y = 0 allowed).

## v60 Lemma P14

- **Lean:** `MockTheta.PropN.lemmaP14` (`lean/MockTheta/LemmaP14.lean`, tag "(formal series, bounded coefficients)"), proved; `lean-status.json`: partial.
- **Statement:** (−p;p)∞·Σ c_m p^{m(m+1)/2}/(p²;p²)_m = Σ_N p^{N(N+1)/2}·G_N/(p;p)_N with G_N = Σ_{m≤N} [N; m]c_m (`qChoose`), as in v60.
- **Scope:** p formal; the c_m are Laurent series with v(c_m) ≤ 1, that is without negative powers of p (constants, or polynomials in p as in the application to Theorem 42). The addendum's hypothesis is |c_m| ≤ C·K^m for complex numbers at complex |p| < 1; for constants c_m this follows from the formal identity by absolute convergence, as noted above. Coefficients c_m that are functions of p with poles, or numbers with faster growth, are outside both versions.
- **Verdict:** matches in part, as recorded (the scope note is the whole difference).

## v60 Theorem 42

- **Lean:** `MockTheta.PropN.theorem42` (`lean/MockTheta/Theorem42.lean`), proved.
- **Statement:** −Σ_{n≥0} p^{−n(n+1)/2}·Σ_{m>n} (−1)^m p^{m²}/(p²;p²)_m = (p;p²)∞·Σ_{k≥0} p^{2k²+3k+1}/((p²;p²)_k·(1 − p^{2k+1})), the identity of v60 (that is (I3) of v59 in the base p = −t), with the inner sum written over all m with a condition m > n and n(n+1)/2 as a binomial coefficient. The negative powers of p live in the field of Laurent series.
- **Scope:** p formal; for complex |p| < 1 the double series converges absolutely (v60's first line of the proof), so the analytic statement follows.
- **Verdict:** matches.

## v61 Lemma P15

- **Lean:** `MockTheta.V61.lemmaP15` with (i)–(iii) (`lean/MockTheta/Theorem44.lean`), proved.
- **Definitions:** θ_j = Σ_{|n|≤j} (−1)ⁿp^{−n²} (`thetaJ`, written 1 + 2Σ), ψ_j = Σ_{n≤j} (−1)ⁿp^{−n(n+1)} with ψ₋₁ = 0 (`psiS n` = ψ_{n−1}), N_i[g] = Σ p^{2j²+(2i+1)j}g_j/(Q;Q)_j with Q = p², n_i = N_i[1], Υ_i = N_i[θ_j], Ψ_i = N_i[ψ_{j+i−1}], Π = (p;p²)∞: the notation of v61 (base p).
- **Statements:** L(n)_i = 0, L(Υ)_i = −2p^{2i+2}(Q;Q)∞/(Q;Q)_{i+1}, L(Ψ)_i = −(−1)ⁱp^{−i(i+1)}Π, with L(Y)_i = Y_i − Y_{i+1} − p^{2i+3}Y_{i+2}. As in v61.
- **Verdict:** matches.

## v61 Lemma P16

- **Lean:** `MockTheta.V61.lemmaP16` (`lean/MockTheta/Theorem44.lean`, the whole lemma), with the pieces `MockTheta.lemmaP16_step`, `lemmaP16_finite` (`lean/MockTheta/Stage3Finite.lean`), `MockTheta.V61.lemmaP16_limit` and `lemmaP16_display`, proved.
- **Statements:** with Y_i = Y_{i+1} + p^{2i+3}Y_{i+2} + r_i and Ψ_i = Ψ_{i+1} + p^{2i+3}Ψ_{i+2} + σ_i (that is L(Y) = r, L(Ψ) = σ): (a) the recursion of W_i = Y_iΨ_{i+1} − Y_{i+1}Ψ_i, (b) the iterated identity for W₀ for every I, (c) the limit W₀ = Σ_i (−1)ⁱp^{i²+2i}[r_iΨ_{i+1} − σ_iY_{i+1}], (d) for σ_i = −(−1)ⁱp^{−i(i+1)}Π, W₀ = Π·Σ pⁱY_{i+1} + Σ (−1)ⁱp^{i²+2i}r_iΨ_{i+1}. The bounds v(Y_i) ≤ 1 and v(Ψ_i) ≤ exp(i² − i) are the formal form of v61's "Y bounded" and |Ψ_I| ≤ C·I·|p|^{−I(I−1)}.
- **A detail:** in the combined theorem the two bounds are hypotheses of all four parts, though (a) and (b) do not need them; the pieces `lemmaP16_step` and `lemmaP16_finite` state (a) and (b) without them, in any commutative ring. Nothing is lost.
- **Verdict:** matches.

## v61 Theorem 44

- **Lean:** `MockTheta.V61.theorem44` with `theorem44_minus` (I2−) and `theorem44_plus` (I2+), proved.
- **Statements:** (I2−) n₀Ψ₁ − n₁Ψ₀ = Π·Σ_k p^{2k²+3k}/((Q;Q)_k(1 − p^{2k+1})); (I2+) N₀[θ_j]Ψ₁ − N₁[θ_{j+1}]Ψ₀ = Π·Σ_k p^{2k²+3k}θ_k/((Q;Q)_k(1 − p^{2k+1})). As in v61.
- **Scope:** p formal, in the field of Laurent series (θ_j and ψ_j have negative powers of p); for complex |p| < 1 the analytic statement follows by absolute convergence, as noted above (v61's bounds on θ_j, ψ_j are what make the sums converge there).
- **Verdict:** matches.

## v72 Lemma P36

- **Lean:** `MockTheta.V72.lemmaP36` with `lemmaP36_i`, `lemmaP36_ii`, `lemmaP36_iii` (`lean/MockTheta/LemmaP36.lean`), proved.
- **Definitions:** in the variable P = Q^{1/4} (`pp`, Q = P⁴): H_Q(w) = Σ wᵐQ^{m²/4}/(Q;Q)ₘ; h′_e, h′_o, h_e, h_o the even and odd parts of H_Q(i) and H_Q(iQ^{1/2}) (checked against v72 §2: h_e = Σ(−1)ᵏQ^{k²+k}/(Q;Q)_{2k}, h_o with the exponent ((2k+1)² + 2(2k+1))/4); τ_n, 𝔰, 𝔨, 𝔰′, 𝔨′, (−Q;Q)∞ as in v72. U₊ = (h_e, −Q^{3/4}h′_o), U₋ = (Q^{1/4}h_o, Q·h′_e).
- **(i):** h_e·h′_e + h_o·h′_o = 1 and det[U₊, U₋] = Q, with I² = −1 and 2 ≠ 0 in K (the proof evaluates H_Q at i, by Theorem 32 (c) as in v72). Matches.
- **(ii):** 𝔰 − 𝔰′ = h′_e − (−Q;Q)∞ and −𝔨 − 𝔨′ = Q^{−1/4}h′_o. Matches.
- **(iii):** for arbitrary X, Y: the two identities with H_Q(±iQ^{1/2}) and H_Q(±i), stated doubled (2·(X·U₊ + Y·U₋)_j in place of ½[…]; equivalent since 2 ≠ 0); and for X = 𝔰 + (−Q;Q)∞𝔐, Y = −𝔨 + ½(−Q;Q)∞ and s = ±i the expansions of 𝒯₁(s) and 𝒯₀(s), with Σ(−s)ⁿ = Σ(∓i)ⁿ. Signs checked term by term against v72. Matches.
- **Verdict:** matches.

## v73 Lemma P37

- **Lean:** `MockTheta.V73.lemmaP37` (`lean/MockTheta/LemmaP37.lean`), with the core `nu_eq` and the finite identity (RS) `sum_qChoose_sq_pow`, proved.
- **Definitions:** ν_i = N_i[1] = Σ (−1)ʲQ^{j²+ij}/(Q;Q)_j as in v73; h_e, h′_o, U₊ from v72 (the definitions of Lemma P36).
- **Statement:** ν₀ = (Q;Q²)∞·h_e, ν₁ = (Q;Q²)∞·Q^{−1/4}h′_o, and 𝐧 = (ν₀, −Qν₁) = (Q;Q²)∞·U₊. As in v73. The core identity is proved for any Q with v(Q) ≤ exp(−1), broader than needed.
- **Verdict:** matches.

## v73 Lemma P38

- **Lean:** `MockTheta.V73.lemmaP38` (`lean/MockTheta/LemmaP38.lean`), proved.
- **Definitions:** N_i[g] = Σ (−1)ʲQ^{j²+ij}g_j/(Q;Q)_j, ν_i = N_i[1], α_n, β_n the partial sums of v73 (`wS Q ε n` = Σ_{m<n} εᵐQ^{−m(m+1)/2}, so `wS Q (−1) n` = α_{n−1}, `wS Q 1 n` = β_{n−1}, with α₋₁ = β₋₁ = 0), Υ_i = N_i[β_{j+i−1}], Ψ_i = N_i[α_{j+i−1}], Λ, 𝒮: as in v73.
- **Statements:** (i) L(ν) = 0, L(Υ) = 0, L(Ψ)_i = −2(−1)ⁱQ^{−i(i+1)/2}(−Q;Q)∞ with L(Y)_i = Y_i − Y_{i+1} + Q^{i+1}Y_{i+2}; (ii) the three limits, stated as explicit X-adic error bounds that imply them (the limits for Υ and Ψ written at I + 1: Q^{I(I+1)/2}Υ_{I+1} → (Q;Q)∞, Q^{I(I+1)/2}Ψ_{I+1} → (−1)^I(−Q;Q)∞, the addendum's statements shifted by one); (iii) the three Casoratians. As in v73.
- **Scope:** any base Q with v(Q) = exp(−d), d > 0 (broader than Q = P⁴); the O(n|Q|ⁿ) estimates of the addendum's analytic proof are replaced by the formal bounds.
- **Verdict:** matches.

## v73 Lemma P39

- **Lean:** `MockTheta.V73.lemmaP39` (`lean/MockTheta/LemmaP39.lean`), proved.
- **Statement:** 𝔨 = −(−Q;Q)∞·Λ, ν₀Ψ₁ − ν₁Ψ₀ = (−Q;Q)∞ − 2𝔨, and, with 2 ≠ 0, = 2Y for Y = −𝔨 + ½(−Q;Q)∞ of v72. As in v73, with 𝔨 of Lemma P36 and ν, Ψ, Λ of Lemma P38 at Q = P⁴.
- **Verdict:** matches.

## v76 Theorem 72

- **Lean:** `MockTheta.V76.theorem72_a_nu` ("(a, second statement)") and `theorem72_b_nu` ("(b, for ν)") (`lean/MockTheta/Theorem72.lean`), proved; `lean-status.json`: partial.
- **Definitions:** ν_i = Σ_j (−1)ʲq^{j²+ij}/(q;q)_j for every i ∈ ℤ (`nuZ`; for i < 0 the first terms have negative exponents), 1/(q;q)_n = 0 for n < 0 (`invPoch`): as in v76.
- **Statements:** for every i ∈ ℤ, ν_i = (q;q²)∞·q^{−i(i−1)/2}·Σ_{k∈ℤ} (−1)ᵏq^{k²+k}/(q;q)_{i+2k}, and L(ν)_i = 0. As in v76 (a), second statement, and (b) for ν. The proof is different: by the recurrence and Lemma P37 at i = 0, 1, not by the generating function.
- **Not formalised:** the generating function of (a) (Σ zⁱq^{i(i−1)/2}ν_i = (q/z;q)∞·j(−z;q)), everything for Υ ((b) for Υ, (c), (d)), and so Proposition U of v73, which is (d) at i = 0, 1.
- **Verdict:** matches in part, as recorded.

## v78 Lemma P47

- **Lean:** `MockTheta.lemmaP47_whole` (the whole lemma) with `lemmaP47` ("(F)") and `lemmaP47_O` (`lean/MockTheta/Stage1.lean`), proved.
- **Definitions:** F(z) = Σ zⁿq^{n(n+1)/2}(−q;q)ₙ, F̌(v) = Σ vⁿq^{n²+n}/(−q;q)ₙ, O(z) = −F̌(1/z)/(2z) as a power series in w = 1/z (`otherHalf` = −½·w·F̌(w)), zq^k·O(zq^k) = −½F̌(w/q^k) (`otherHalfShift`); F − O through its coefficients over ℤ (`bilatCoeff`: q^{n(n+1)/2}(−q;q)ₙ at zⁿ, n ≥ 0, and ½q^{m²+m}/(−q;q)_m at z^{−m−1}), since the bilateral sum is not an element of a ring of formal series. Checked against v75, v78.
- **Statements:** F(z) = 1 + zq·F(zq) + zq²·F(zq²); O(z) = 1 + zq·O(zq) + zq²·O(zq²); the coefficients a_n of F − O satisfy a_n = qⁿ(1 + qⁿ)a_{n−1} for every n ∈ ℤ, which is the homogeneous equation coefficient by coefficient. As in v78.
- **Scope:** for O and F − O the hypotheses q ≠ 0, (−q;q)ₙ ≠ 0 and 2 ≠ 0 are explicit; the statement for complex |q| < 1 and all z (z ≠ 0 for O) follows by convergence (F entire in z, F̌ entire in 1/z), not formalised.
- **Verdict:** matches.

## v92 Lemma P68

- **Lean:** `MockTheta.lemmaP68` (`lean/MockTheta/Stage3Finite.lean`), proved.
- **Statement:** for N ≤ L, Σ_{m+j≤L} (−1)ʲQ^{m(N+1)+j(j+1)/2}/((Q)_m(Q)_j) = (Q)_N, over a field with Q ≠ 0 and (Q)_m ≠ 0; the sum over m + j ≤ L is written as a sum over the antidiagonals n ≤ L. As in v92. (The proof is different in form: the antidiagonal sums are evaluated as (Q^{−N};Q)_n-type products that vanish for n > N, in place of the generating function in x.)
- **Verdict:** matches.

## v92 Lemma P69

- **Lean:** `MockTheta.lemmaP69`, proved.
- **Statement:** R₁, R₂ as in v92; both involutions; their action on (X, Y) = (10n + 3, 6ν + 1); 3X² − 5Y² preserved; the parity of n + ν preserved; fixed points X = −Y and X = Y; the sign of Y preserved on 5Y² > 3X²; the open cone |X| < |Y| mapped to |X′| > |Y′|. Every clause of the lemma. That the maps preserve the summand of P follows from the preserved form and parity (the exponent of Q is (5Y² − 3X² + 22)/120); this consequence is not stated in Lean.
- **Verdict:** matches.

## v93 Lemma P70

- **Lean:** `MockTheta.lemmaP70`, proved.
- **Statement:** N a constant complex matrix with N² = 1, g and ψ vector-valued functions on the lower half-plane with g(x) = x⁻¹·N·g(−1/x) + ψ(x): then 2g(x) = ψ(x) + x⁻¹·N·ψ(−1/x), and ψ = 0 forces g = 0. As in v93 (the case E = −1 of Proposition H, since x⁻¹·(−1/x)⁻¹ = −1).
- **Verdict:** matches.

## v104 Lemma P82

- **Lean:** `MockTheta.V107.lemmaP82` (`lean/MockTheta/SchurForms.lean`), proved.
- **Definitions:** e_κ, D_κ by y_{κ+2} = y_{κ+1} + q^κy_κ with (e₀, e₁) = (1, 0), (D₀, D₁) = (0, 1) (`ySeq`); a_κ = q^κe_κ (`aSeq`), b_κ = q^{κ−1}D_κ (`bSeq`, b₀ = 0); [L; c] the Gaussian binomial, 0 unless 0 ≤ c ≤ L (`gb`). Lean takes a_κ, b_κ as defined by these formulas, which is v104's identification ("so a_κ = Q^κe_κ, b_κ = Q^{κ−1}D_κ"); that v103's a_κ, b_κ (the coefficients in u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ) satisfy the same recurrence with these initial values is not formalised (one line in v103).
- **Statements:** (E1), (E2), (O1), (O2) for every i ≥ 0, sums over j ∈ ℤ. As in v104.
- **Scope:** polynomial identities in a field with q ≠ 0; the version in ℤ[q] (take K = ℚ(q)) is not formalised. Proved from Lemma P88, as in v104.
- **Verdict:** matches.

## v105 Lemma P84

- **Lean:** `MockTheta.V107.lemmaP84` (`lean/MockTheta/SchurForms.lean`), proved.
- **Statements:** (E1′), (E2′), (O1′), (O2′) for every i ≥ 0, with e_κ, D_κ as in Lemma P82, sums over n ∈ ℤ. Exponents and the indices of the Gaussian binomials as in v105.
- **Scope:** as Lemma P82.
- **Verdict:** matches.

## v104 Lemma P83

- **Lean:** `MockTheta.V104.lemmaP83_whole` (whole tag) and `MockTheta.V104.lemmaP83` (part "at x = 1"), both in `lean/MockTheta/LemmaP83.lean`; status proved.
- **Definitions:** Rogers' series z₀₀ = Σ Q^{j²}/(Q)_{2j}, z₀₁ = Σ Q^{j²+j}/(Q)_{2j+1}, z₁₀ = Σ Q^{j²+j}/(Q)_{2j}, z₁₁ = Σ Q^{j²+2j}/(Q)_{2j+1} (`zR a b`): as in v104 and v107. For the general identity, e(y) = Σ Q^{j²}y^j/(Q)_{2j} and o(y) = Σ Q^{j²+j}y^j/(Q)_{2j+1}, power series in y over Laurent series in Q.
- **Statement:** `lemmaP83_whole`: e(y)·e(Qy) − Qy·o(y)·o(Qy) = 1 in y = x². With E(x) = e(x²), O(x) = Q^{1/4}x·o(x²) and O(rx) = Q^{3/4}x·o(Qx²) (r = Q^{1/2}) this is E(x)E(rx) − O(x)O(rx) = 1, the lemma's first statement; Lean avoids the half-integer powers of Q by working in y. `lemmaP83`: z₀₀z₁₀ − Q·z₀₁z₁₁ = 1, the value at x = 1.
- **Verdict:** matches.

## v104 Theorem 111

- **Lean:** `MockTheta.V104.theorem111` (`lean/MockTheta/Theorem111.lean`), proved.
- **Definitions:** R_{2,ℓ}, R^{(3)}_{2,ℓ} (`R1 u χ`, `R3 u χ`, χ = ℓ − 1) are the double sums of v101 §1 for k = 2. Checked against v101: for F₁ the exponent m² + (χ − 1)m outside and j(j+1)/2 − mj inside (v101 writes j(j−1)/2 + (1 − m)j), c = 2m + χ, u_{j−c}; for F₃ the outer exponent mc − m² with c = 2m + χ − 1 ≥ 0 (Lean counts m from 1 − χ, written M = m + 1 − χ), the inner j(j−1)/2 + (2 − m)j − c − 1, u_{j−c−1}, and the sign −. 𝔲_±, 𝔳_± as in v104; u κ stands for u_{−κ}.
- **Statement:** the four collapsed formulas of v104 §0 item 1 (the third sum written with i + 1 in place of i), for any sequence u of power series (v(u_κ) ≤ 1); v104 states them for the lattice values, which are power series, so the formal statement is broader.
- **Verdict:** matches.

## v104 Theorem 112

- **Lean:** `MockTheta.V104.theorem112` (`lean/MockTheta/Characters.lean`), proved.
- **Statement:** the eight evaluations of the table, with a_κ = Q^κe_κ, b_κ = Q^{κ−1}D_κ, N(r, s) = Σ_n (Q^{35n²+(7r−5s)n} − Q^{35n²+(7r+5s)n+rs}); the third row written with i + 1 in place of i. Every entry and every power of Q checked against v104.
- **Scope:** Laurent series over any field; the theorem's words "characters of the Virasoro minimal model M(5,7)" name the N(r, s)/(Q)∞ (the Rocha-Caridi formula, from memory in v104); Lean states the formulas, not the name.
- **Verdict:** matches.

## v104 Corollary 8

- **Lean:** `MockTheta.V104.corollary8` (part "table") and `MockTheta.V104.corollary8_products` (part "products"), `lean/MockTheta/Theorem111.lean`; status partial.
- **Statements:** the table: the eight entries (Q)∞·𝒜* and (Q)∞·ℬ* for F₁ and F₃, ℓ = 1, 2, with 𝒜* = R(a), ℬ* = R(b); every entry checked against v104. The products: (Q)∞²·𝒜* and (Q)∞²·ℬ* as combinations of the T_a·N(r, s), obtained from the table by Theorem 118 (z = T/(Q)∞); this is the corollary's "sums of two products (theta series)·(theta series)".
- **Not formalised:** "hence modular functions" (needs modular forms).
- **Verdict:** matches in part, as stated in `lean-status.json`.

## v105 Theorem 113

- **Lean:** `MockTheta.V105.theorem113` (whole tag, the conjunction of the two parts), `MockTheta.V105.theorem113_i` (part "i") and `MockTheta.V105.theorem113_ii` (part "ii"), `lean/MockTheta/Theorem113.lean`; status proved. Also `theorem113_A1`, `theorem113_B1` (untagged): the end cases φ₁ = x, ψ₁ = 1.
- **Definitions:** α_n of both pairs (`α1`, `α2`) as in v105 §1 ("The pairs"): −q^{(k+1)n²−n}(1 − q^{2n})Σ_{ν=−n}^{n−1}(−1)^ν q^{−(p′ν²+βν)/2} relative to 1, ((1 − q^{2n+1})/(1 − q))q^{(k+1)n²+kn}Σ_{|ν|≤n} relative to q. β_n (`β1`, `β2`) is defined from α_n by the Bailey relation, Σ_{r≤n} α_r/((q)_{n−r}(aq)_{n+r}) with a = 1 and a = q; β₀ = 0 relative to 1, as in v105. The bases x, x^{−j}(x)_{j+1} and x^{−j}(qx)_j and the maps 𝒯₁, 𝒯₂ (`T1val`, `T2val`) are those of v105 §1. A[φ] (summed over n + 1, n ≥ 0) and B[ψ] as in v105. Exponents (`E1`, `E2`) are pn²/2 ∓ αn/2 − (p′ν² + βν)/2 with p = 2k + 3, p′ = 2k + 1, β = 2(k − ℓ) + 1, α = 2a + 1 in (i) and α = p − 2m in (ii); ν over [−n, n − 1] in (i) and [−n, n] in (ii). All as in v105.
- **Statements:** (i) for every φ with 𝒯₁φ = x^{1−a}(1 + x^α)/(1 + x) at the points x = qⁿ, n ≥ 1 (α = 2a + 1; a = j + 1 in v105's notation, so a = 0 is α = 1), A[φ] equals the Hecke sum of (i). (ii) for every ψ with 𝒯₂ψ = x^{1−m}(1 − q^mx^{2m})/(1 − qx²) at x = qⁿ, n ≥ 0, B[ψ] equals the Hecke sum of (ii). φ_α and ψ_m of v105 satisfy these hypotheses by definition, so (i) and (ii) follow for A_α and B_α once β_n = H_n.
- **Scope:** Laurent series over any field, q = X, X-adic sums; 0 ≤ ℓ ≤ k and m ≥ 0 allowed (broader than 1 ≤ ℓ ≤ k, m ≥ 1). Bailey's lemma at ρ₁ = q^{1+j} and ρ₁ → 1, ρ₂ → ∞ (the γ-identities of (D1)) is proved, by one summation (`hasSum_T`), so the "given Bailey's lemma" of v105 is discharged. Not formalised: Lemma 3.1 of the paper (β_n = H_n(k, ℓ; 1; q) and H_n(k, ℓ; 0; q)), so the link to A_α, B_α as defined with H_n; the existence of φ_α, ψ_m (D2), which the statement does not need, is now supplied by Lemma P104 (`MockTheta.V128.theorem113_closed`, the theorem with the closed forms of v128 as weights and no hypothesis on them, also tagged with the whole theorem; checked: it is `theorem113` applied to `lemmaP104_φ`, `lemmaP104_ψ`); the analytic step for |q| < 1. Lemma 3.1 was checked numerically for k = 2 (`check_v107.py`, part D) and traced to Lovejoy 2014 and Hikami–Lovejoy (v105, note of 6 Dec 2026).
- **Verdict:** matches, given Lemma 3.1 of the paper, which is the addendum's own proviso. Both bullets are covered; the whole tag (request 4) is justified, with the proviso in its scope line.

## v105 Corollary 9

- **Lean:** `MockTheta.V105.corollary9` (whole tag), `corollary9_A` (part "A_α"), `corollary9_B` (part "B_α"), `lean/MockTheta/Corollary9.lean`; status proved.
- **Definitions:** α = 2a + 1 with 0 ≤ a ≤ k (so 1 ≤ α ≤ 2k + 1), β = 2(k − ℓ) + 1, p = 2k + 3, p′ = 2k + 1. 𝒩⁺ (`Nplus`) is the sum over (n, ν) ∈ ℤ² in the cone p′|X| > p|Y|, X = 2pn + α, Y = 2p′ν + β, of (−1)^{n+ν}q^{(pn² + αn)/2 − (p′ν² + βν)/2}; this exponent is X²/(8p) − Y²/(8p′) − Q(a) (checked by expanding the squares). A_α and B_α are A[φ] and B[ψ] of Theorem 113 with ψ for m = k + 1 − a (α = p − 2m). d = (α − β)/2 = a + ℓ − k, e = (β − α)/2 = k − ℓ − a.
- **Statements:** A_α = −𝒩⁺ − Σ_{i∈[1, d−1]} q^{−i(d−i)} (`Ico 1 (a + ℓ − k)`, empty for d ≤ 1, with natural subtraction also for d < 0) and B_α = 𝒩⁺ + Σ_{i∈[0, e]} q^{−i(e−i)} (`range (k + 1 − (a + ℓ))`, empty for e < 0). As in §0 item 3 and the corollary of v105 §1.
- **Scope:** Laurent series over any field, q = X, X-adic sums; 𝒩⁺ as an unconditional sum over ℤ². Rests on Theorem 113 as formalised, so it holds given Lemma 3.1 of the paper, as the addendum's "proved, given Theorem 113" does. The comparison of the Hecke domains with the cone (the case analysis of the proof, (D4)) is proved for all k (`cone_iff_A`, `cone_iff_B`). `corollary9_B` does not need ℓ ≥ 1 (broader). Not formalised: |q| < 1, and (D2) as for Theorem 113. The remarks after the corollary (F₁ = −A_{2k+1} − …, roots of unity) are not part of it.
- **Verdict:** matches.

## v105 Theorem 114

- **Lean:** `MockTheta.V105.theorem114` (`lean/MockTheta/Theorem114.lean`), proved.
- **Definitions:** 𝔴₊ = Σ Q^{i²−2i}u_{−2i}/(Q)_{2i}, 𝔴₋ = Σ Q^{i²−i}u_{−2i−1}/(Q)_{2i+1} (`wP`, `wM`), as in v105 §0 item 5. rule(A₃(2, ℓ)) (`RA3`) is the double sum R^{(3)}_{2,ℓ} of Theorem 111 with u_{−κ} replaced by Q·u_{−κ+1}. This is the first step of v105's proof ("where the rule for F₃ gives Q^{j−1}u_{j−1} it now gives Q^j u_j", so rule(A₃) = Q·Σ_{κ≥0} h⁽³⁾_{κ+1}u_{−κ}); Lean takes it as the definition, in the same way as Theorem 111 takes the double sum of v101 §1 as rule(F₃). That A₃ is the series of F₃ with qⁿ removed, and what the rule does to it, are not formalised.
- **Statement:** rule(A₃(2, 1)) = z₀₁𝔴₊ − Q⁻¹z₀₀𝔴₋ and rule(A₃(2, 2)) = −z₁₀𝔴₊ + z₁₁𝔴₋, for any sequence u with v(u_κ) ≤ 1, derived from Theorem 111 (𝔳_± of the shifted sequence are Q·𝔴₋ and Q²·𝔴₊). As in v105. The addendum's application with the lattice values and M15 (𝒩⁻ of the components (3, 3), (3, 1)) is not part of the theorem.
- **Verdict:** matches.

## v105 Theorem 115

- **Lean:** `MockTheta.V104.theorem115` (`lean/MockTheta/Characters.lean`), proved.
- **Statement:** the four sums Σ Q^{i²−2i}a_{2i}/(Q)_{2i} = N(1,2)/(Q)∞, Σ Q^{i²−2i}b_{2i}/(Q)_{2i} = N(3,2)/(Q)∞, Σ Q^{i²−i}a_{2i+1}/(Q)_{2i+1} = Q³N(4,2)/(Q)∞, Σ Q^{i²−i}b_{2i+1}/(Q)_{2i+1} = N(2,2)/(Q)∞. As in v105. Cauchy's summation, which v105 takes as given, is proved in Lean.
- **Verdict:** matches.

## v107 Lemma P87

- **Lean:** `MockTheta.V107.lemmaP87` with `lemmaP87_a`, `lemmaP87_R00`, `_R01`, `_R10`, `_R11` (`lean/MockTheta/Schur.lean`), proved.
- **Statements:** (a) P(N) = Σ_λ (−1)^λ q^{λ(3λ+1)/2}[N; ⌊(N − 3λ)/2⌋] = 1 for N ≥ 0 (integer division ⌊·/2⌋ is Lean's `Int` division, which rounds down for the divisor 2); (b) (R00), (R01), (R10), (R11) for j ≥ 0, exponents and indices as in v107 §1.
- **Scope:** polynomial identities in a field with q ≠ 0 (ℤ[q] not formalised).
- **Verdict:** matches.

## v107 Lemma P88

- **Lean:** `MockTheta.V107.lemmaP88` (`lean/MockTheta/Schur.lean`), proved.
- **Statement:** D_{κ+1} = Σ_n (−1)ⁿq^{n(5n+1)/2}[κ; ⌊(κ − 5n)/2⌋] and e_{κ+1} = Σ_n (−1)ⁿq^{n(5n−3)/2}[κ; ⌊(κ − 5n)/2⌋ + 1] for κ ≥ 0, that is Schur's identities for κ ≥ 1 with the index shifted by one; the exponent n(5n−3)/2 written as n(5n+1)/2 − 2n.
- **Scope:** as Lemma P87.
- **Verdict:** matches.

## v107 Theorem 118

- **Lean:** `MockTheta.V104.theorem118` (`lean/MockTheta/Characters.lean`), proved.
- **Statement:** (Q)∞z₀₀ = T₂, (Q)∞z₀₁ = T₃, (Q)∞z₁₀ = T₁, (Q)∞z₁₁ = T₄ with T_a = Σ_n (Q^{15n²+(5−3a)n} − Q^{15n²+(5+3a)n+a}) (v106 §1). As in v107. The proof is v107's (Lemma P87 (b) and Cauchy's summation), with Cauchy's summation now proved.
- **Verdict:** matches.

## v109 Lemma P89

- **Lean:** `MockTheta.V109.lemmaP89` (`lean/MockTheta/LemmaP89.lean`), proved.
- **Definitions:** H_n(2, ℓ; 0; q) = Σ_{m≤n} q^{m²+m}[n+m+χ; 2m+χ], χ = ℓ − 1 (`H2`), the form of the proof; `H2_symm` gives Σ_m q^{m²+m}[n+m+χ; n−m], which is (1.1) of the paper for k = 2, b = 0 (one factor, n₁ = m, c₁ = 2m + χ). The step from (1.1) is one line and not formalised. E and Õ (`omE`, `omO`) are the even part of ω and the odd part without its factor q^{1/4}.
- **Statement:** H_n(2, 1; 0) = z₁₀·E(−q^{n+1}) + q·z₁₁·Õ(−q^{n+1}) and H_n(2, 2; 0) = z₀₁·E(−q^{n+1}) + z₀₀·Õ(−q^{n+1}), for all n ≥ 0. With E(r) = z₁₀, O(r) = q^{3/4}z₁₁, E(1) = z₀₀, O(1) = q^{1/4}z₀₁ and O = q^{1/4}Õ (checked by hand from the definition of ω), these are the two identities of v109 §0 item 3: the quarter powers multiply to q in the first and cancel in the second.
- **Scope:** Laurent series over any field, X-adic sums.
- **Verdict:** matches.

## v128 Lemma P104

- **Lean:** `MockTheta.V128.lemmaP104_φ` (part "φ_α") and `MockTheta.V128.lemmaP104_ψ` (part "ψ_m") (`lean/MockTheta/LemmaP104.lean`); status partial. The finite identities behind them, `Sφ_eq` and `Sψ_eq`, hold for any x ≠ 0, q ≠ 0 in any field.
- **Definitions:** the coefficients `Aφ q a r` = q^{−(r+1)(a−1−r)}[a + r + 1; 2r + 2] and `Bψ q m r` = q^{−r(m−1−r)}[m + r; 2r + 1]; with a = j + 1 (α = 2a + 1 = 2j + 3) these are the coefficients of v128 §0 item 1, q^{−(r+1)(j−r)}[j + r + 2; 2r + 2] for r ≤ j, and q^{−r(m−1−r)}[m + r; 2r + 1] for r < m. φ_α = x + Σ_r Aφ·x^{−r}(x)_{r+1} (a = 0 gives φ₁ = x) and ψ_m = Σ_r Bψ·x^{−r}(qx)_r. The bases and 𝒯₁, 𝒯₂ are those of v105 (`T1val`, `T2val`), as in the entry on Theorem 113.
- **Statements:** 𝒯₁φ_α = x^{1−a}(1 + x^α)/(1 + x) and 𝒯₂ψ_m = x^{1−m}(1 − q^mx^{2m})/(1 − qx²), at the points x = qⁿ (n ≥ 1 for φ) in Laurent series at q = X, and as polynomial identities after clearing denominators for every x ≠ 0. This is the first sentence of the lemma (the two formulas hold).
- **Not formalised:** the second sentence, the uniqueness of φ_α and ψ_m (Step 3 of v128); the docstrings say so.
- **Verdict:** matches in part, as stated in `lean-status.json`.

## v148 Lemma P123

- **Lean:** `MockTheta.ZS.lemmaP123_i` (part "i") and `MockTheta.ZS.lemmaP123_ii` (part "ii"), `lean/MockTheta/LemmaP123.lean`; status proved since commit `149e506` (both parts (i), (ii) tagged and proved).
- **Definitions:** E = 1/((sz; Q)∞(s/z; Q)∞) (`E`), θ_N = CT[Θ(z)E(z)z^N] (`θN`), τ(N) = (−1)^{⌊N/3⌋}s^{N(N+2)/3} = (−1)^{⌊N/3⌋}Q^{N(N+2)/6} for N ≢ 2 mod 3 and 0 otherwise (`τ`; Lean's integer division and remainder are the floor and the nonnegative remainder, so N = −1 gives 0, as it should). The two theta series have the coefficients (−1)^mQ^{m²−m} (`c1`, written s^{4·m(m−1)/2}) and s^{l²} (`c2`). All as in v148.
- **Statements:** (i) (Q²; Q²)∞·Θ(z)E(z) = (1 − z⁻²)·S₁·S₂ (the division by (Q²; Q²)∞ written as a product); (ii) θ_N = τ(N) − τ(N − 2) for every integer N, and θ_{−N} = θ_N. As in v148.
- **Not formalised:** the list of values θ₀ = 2, …, θ₅ = s⁵ (a direct evaluation of (ii); the docstring says so). Not a lettered part, so the generator counts the lemma as proved; it is a direct evaluation of (ii).
- **Verdict:** matches ((i), (ii); the list of six values is an evaluation of (ii), not stated).

## v148 Lemma P124

- **Lean:** `MockTheta.ZS.lemmaP124_i` (part "i, recurrence"), `lean/MockTheta/MomentsK1.lean`; status partial.
- **Definitions:** γ_n = Σ_{j<n} Q^{j(n−1−j)} (`γ`, γ₀ = 0), in K[[s]] with Q = s². As in v148/v149.
- **Statement:** γ₁ = 1, γ₂ = 2, γ_{n+2} = Qⁿγ_n + 2 for every n ≥ 0 (v148 writes it for n ≥ 3 as γ_n = Q^{n−2}γ_{n−2} + 2; v149 uses it for every n ≥ 0).
- **Not formalised:** the equivalent form L(x) = x²L(Qx) + x(1 + x)/(1 − x), and part (ii) (Kronecker's identity, classical, from memory in v148).
- **Verdict:** matches in part, as stated in `lean-status.json`.

## v149 Lemma P126

- **Lean:** `MockTheta.ZS.hasSum_Θ` (part "i"), `CT_Θ_H` (part "ii, j ≥ 0"), `CT_Θ_H_neg` (part "ii, −m < j < 0"), `CT_Θ_H_odd` (part "ii, N ≢ m mod 2"), `lemmaP126_iii` (part "iii, j ≥ 0"), all in `MockTheta.ZS` (`lean/MockTheta/ZSeries.lean`, `MomentsK1.lean`); status partial.
- **Definitions:** the ring ℚ[z, z⁻¹][[s]] of v148–v153 is K[z, z⁻¹][[s]] over any field K with the topology of coefficientwise convergence, Q = s². Θ = (Q)∞(z²; Q)∞(z⁻²; Q)∞ (`Θ`), CT the constant term in z coefficient by coefficient in s (`CT`), H_m = Σ_i [m; i]_Q z^{m−2i} (`H`), e_{m,j} = (Q^j; Q)_m + Q^j(Q^{j+1}; Q)_m (`eC`). All as in v149.
- **Statements:** (i) Θ(z) = Σ_k (−1)ᵏ(Q^{k(k+1)/2} + Q^{k(k−1)/2})z^{2k}, which is (−1)ᵏQ^{k(k−1)/2}(1 + Qᵏ)z^{2k} of v149; from the Jacobi triple product of the library, as in v149. (ii) CT[Θ(z)H_m(z)z^{m+2j}] = (−1)ʲQ^{j(j−1)/2}e_{m,j} for j ≥ 0; = 0 for −m < j < 0 (the formula there, since e_{m,j} = 0); CT[Θ·H_m·z^N] = 0 for N ≢ m mod 2. (iii) e_{m,j}(Q)_j = (1 − Q^{m+2j})(Q)_{m+j−1} for j ≥ 1 (written with j + 1, as a product in place of the quotient), e_{m,0} = (Q)_m for m ≥ 1, e_{0,0} = 2.
- **Not formalised** (the docstrings say so): (ii) for j ≤ −m, where v149's "every integer j" also claims the formula (the value is not zero there; it is not used later); (iii) for −m < j < 0 as a statement about e_{m,j} (its only use, the vanishing of the constant terms, is `CT_Θ_H_neg`).
- **Verdict:** matches in part, as stated in `lean-status.json`. What Lemma P127 uses of it is complete.

## v149 Lemma P127

- **Lean:** `MockTheta.ZS.lemmaP127` (whole), with `hasSum_xm` ((i)), `lemmaP127_ii` ((ii)), `lemmaP127_iii` ((iii)), `lean/MockTheta/MomentsK1.lean`; status proved. (Reviewed 9 Dec 2026; the whole tag added in `0ca863a`.)
- **Definitions:** x_m = Q^{m/2}·CT[Θ(z)H_m(z)L(sz)] (`xm`, with Q^{m/2} = s^m), L(sz) = Σ_n γ_n sⁿzⁿ (`Lsz`), φ_m(1) = Σ_{j≥0} (−1)ʲQ^{j(j+1)/2}[m + j; j] (`φ1`). As in v149.
- **Statements:** (i) x_m = Q^m·Σ_{j≥0} (−1)ʲQ^{j(j+1)/2}e_{m,j}γ_{m+2j}; (ii) x_{m+2} = Q^{m+2}x_m + 2Q^{m+2}(Q)_mφ_m(1) for every m ≥ 0; (iii) Σ_{m≥i} [m; i]Q^mφ_m(1) = Qⁱ for every i ≥ 0. All three as in v149.
- **Scope:** K[[s]], Q = s², any field K. The clause of (i) "a power series in Q with integer coefficients" is not stated, as the docstring says. I accept the whole tag: the clause is read off the formula of (i) term by term (e_{m,j} and γ_n are polynomials in Q with integer coefficients, and the sum converges Q-adically), the "one line away" of convention 1, and Theorem 144 does not use it.
- **Verdict:** matches.

## v149 Lemma P128

- **Lean:** `MockTheta.ZS.lemmaP128_ii` (part "ii"), `lean/MockTheta/LemmaP129.lean`; status partial.
- **Definitions:** ỹ_κ = Q^{κ/2}·CT[Θ(z)E(z)H_κ(z)L(sz)] (`yt`, with Q^{κ/2} = s^κ); G_i = Σ_κ [i; κ](−1)^{i−κ}Q^{(i−κ)(i−κ+1)/2}ỹ_κ (`Bt yt i`, summed over j = i − κ; checked term by term), 1/(Q)_l (`Pinv`).
- **Statement:** (ii) G_i = Σ_{l≥0} x_{i+l}/(Q)_l, as in v149.
- **Not formalised:** (i), the q-Mehler formula in two variables (classical, with a proof in v149). The Lean proof uses only its coefficient of w^κ, E(z)·s^κH_κ(z) = Σ_i [κ; i]Q^{κ−i}A_i, proved directly (`E_mul_H`); that is all (ii) needs.
- **Verdict:** matches in part, as stated in `lean-status.json`.

## v149 Lemma P129

- **Lean:** `MockTheta.ZS.lemmaP129` (`lean/MockTheta/LemmaP129.lean`), proved, whole tag.
- **Statement:** for any power series v_κ and c, with B_i as above (`Bt v i`): v_κ = Σ_i [κ; i]Q^{κ−i}B_i (`cc κ i` = [κ; i]Q^{κ−i}), and the recurrence v_{κ+2} = Q^{κ+2}(v_κ − c) + Q·v_{κ+1} for all κ holds if and only if B_{i+2} + Q^{i+2}B_{i+1} − Q^{i+2}B_i = −c·Q^{i+2}(Q)_i for all i. As in v149, by the operators D, T of its proof.
- **Scope:** power series in s over any field (v149: power series in Q; broader).
- **Verdict:** matches.

## v149 Lemma P130

- **Lean:** `MockTheta.ZS.lemmaP130` (whole tag), `lemmaP130_α` (part "α"), `lemmaP130_β` (part "β"), `lean/MockTheta/LemmaP130.lean`; status proved.
- **Definitions:** the negative cone sums of k = 1 (`Nminus α₀ β₀`): the sum over (ν, n′) ∈ ℤ² with |X| ≤ |Y|, X = 10n′ + α₀, Y = 6ν + β₀, of w·(−1)^{ν+n′}Q^{(5Y² − 3X² + 3α₀² − 5β₀²)/120}, w = ½ on |X| = |Y|; the exponent is written in s = Q^{1/2} as ν(3ν + β₀) − n′(5n′ + α₀) (`coneE`, with the identity 60·coneE = 5Y² − 3X² + 3α₀² − 5β₀²; checked by expanding). On the cone this exponent is ≥ 0 for (3, 1) and (1, 1), so the truncation to ℕ in Lean changes nothing. P₁ = 𝒩⁻_{(3,1)}, P₃ = 𝒩⁻_{(1,1)}, as in `docs/blr-components-theorems-v1.md` §0.2 and v149. θ_n and ỹ_κ as in the entries on Lemma P123 and Lemma P128.
- **Statements:** (α) Σ_{a,b≥0} Q^{ab+n/2}θ_n = 2P₁ and ỹ₀ = 2P₁; (β) Σ_{a,b≥0} Q^{ab+(n+1)/2}(θ_{n+1} + θ_{n−1}) = 2Q·P₃ and ỹ₁ = 2Q·P₃; n = a + b + 1, the double sums as sums over ℕ × ℕ. As in v149.
- **Scope:** power series in s over a field with 2 ≠ 0 (for the weight ½). The proof folds the double sum onto the cone by an explicit injection, as v149 does with its table.
- **Verdict:** matches.

## v149 Theorem 144

- **Lean:** `MockTheta.ZS.theorem144` (whole tag) and `theorem144_γ` (part "γ"), `lean/MockTheta/LemmaP129.lean`, `LemmaP130.lean`; status proved.
- **Definitions:** the lattice values u_{−κ} (`uK`) by u₀ = −P₁, u₋₁ = −Q·P₃ and u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}, with the cone sums of the entry on Lemma P130: the definition in the statement of Theorem 144. ỹ_κ = Q^{κ/2}·CT[Θ(z)E(z)H_κ(z)L(sz)] (`yt`).
- **Statements:** for every κ ≥ 0, u_{−κ} = −½·ỹ_κ; and (γ) ỹ_{κ+2} = Q^{κ+2}(ỹ_κ + 2) + Q·ỹ_{κ+1}, from Lemmas P127 (ii), (iii), P128 (ii) and P129 with c = −2. The whole theorem by induction from (γ) and Lemma P130, as in v149 §4.
- **Scope:** over a field with 2 ≠ 0. That these u_{−κ} are the lattice values of (F2) (Theorems 94, 103 of v92, v96) is how v149 defines them and is not part of the statement.
- **Verdict:** matches. With Lemma P130 the whole chain of v148–v149 from the cone sums to the constant terms is formal, except Lemma P124 (ii) and Lemma P128 (i), which the proof does not use.

## v150 Lemma P134

- **Lean:** `MockTheta.RS.lemmaP134` (`lean/MockTheta/LemmaP134.lean`), proved, whole tag.
- **Definitions:** the negative cone sum (`NminusG k α β`) with p = 2k + 3, p′ = P = 2k + 1: the sum over (ν, n′) ∈ ℤ², |X| ≤ |Y|, X = 2pn′ + α, Y = 2Pν + β, of w·(−1)^{ν+n′}Q^{(pY² − PX² + Pα² − pβ²)/(8pP)}, w = ½ on the edge; the exponent in s = Q^{1/2} is ν(Pν + β) − n′(pn′ + α) (`coneEg`, with the identity times 4pP). For k = 1 it is the cone sum of Lemma P130 (`NminusG_one`). b_β(m) (`bβ`) = (−1)^{⌊m/P⌋}Q^{m(m+2)/(2P) + ((P−2)² − β²)/(8P)} for m + 1 ≡ ±ℓ mod P, β = P − 2ℓ, else 0; Lean writes the exponent of s as ((m + 1)² − ℓ²)/P + ℓ − 1, and I checked that the two are equal: (P − 2)² − (P − 2ℓ)² = 4(ℓ − 1)(P − 1 − ℓ). The truncation of exponents to ℕ in Lean changes nothing: the b_β exponent is ≥ ℓ − 1 ≥ 0, and the cone exponent is ≥ 0 at every cone point (checked for k ≤ 7, all j, ℓ, |ν|, |n′| ≤ 60; it also follows from the one-to-one matching with the double sum).
- **Statement:** for 0 ≤ j ≤ k and 1 ≤ ℓ ≤ k (that is α = P − 2j, β odd with 1 ≤ β ≤ P − 2): 2·Q^{j/2}·𝒩⁻_{(α,β)} = Σ_{a,b≥0} Q^{ab+n/2}(b_β(n + j) − b_β(n − j − 2)), n = a + b + 1. As in v150, for every k.
- **Scope:** power series in s over a field with 2 ≠ 0. Remark 3 of v150 (the quadratic form) is not a statement.
- **Verdict:** matches. This is the folding step of Theorem 145 for every k; with Theorem 144 it is the formal base of the k = 2 proof and of v151–v153.

## v151 Lemma P135

- **Lean:** `MockTheta.RS.lemmaP135_i`, `lemmaP135_ii`, `lemmaP135_iii` (`LemmaP135.lean`), `lemmaP135_iv` ("iv, the bound", `LemmaP135iv.lean`), `km_Θ_Xk` ("iv, Θ·𝒳 = G", `K158X.lean`), and now `lemmaP135_iv_whole` ("iv") and the whole `lemmaP135_whole` (`K157U.lean`); status proved.
- **Definitions:** X̃_κ(r, ρ) (`Xt`), Y_κ(r, ρ) (`Y`), ϑ_ρ, G_{r,ρ} = (z^{−r} − z^r)(ϑ_ρ − ϑ_{−ρ}), μ_{N,κ} = CT[Θ·z^N·H_κ], [κ; (κ + t)/2], 1/(Q)_κ: all as in v151 §0 and v143 (reviewed 9 Dec).
- **Statements:** (i) Q^{(κ² − (ρ−r)²)/4}X̃_κ(r, ρ) = Y_κ(r, ρ) ∈ ℤ[Q]; (ii) the properties of μ_{N,κ} and Σ_κ[κ; (κ + t)/2]μ_{N,κ}/(Q)_κ = δ_{t,N} + δ_{t,−N}; (iii) the coefficients of G_{r,ρ} and G(1/z) = G(z); (iv) ord Y_κ(r, ρ) ≥ (κ − |r| − 5k − 2)/2, 𝒳_{r,ρ} converges coefficient by coefficient with the coefficient of z^d of order ≥ (|d| − |r| − 5k − 2)/2, Θ·𝒳_{r,ρ} = G_{r,ρ}, and 𝒳_{r,ρ} = U_{r−1}·𝒳_{1,ρ} for r ≥ 1 (𝒳_{0,ρ} = 0).
- **Scope:** over a field with 2 ≠ 0 for (ii)–(iv), any field for (i); the bound for |ρ| ≤ k.
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; was "matches in part": the rest of (iv) is now formalised).

## v151 Lemma P136

- **Lean:** `MockTheta.RS.lemmaP136` (`lean/MockTheta/LemmaP136.lean`), proved, whole tag.
- **Definitions:** N^{(k)}(ρ, σ) = Σ_n (Q^{n((k+1)(2k+1)n + (2k+1)ρ − (k+1)σ)} − Q^{((k+1)n + ρ)((2k+1)n + σ)}) (`Nk`, exponents `e1`, `e2`), the numerators of v142–v144; the coefficients (−1)^{ℓ−ρ}Q^{((ℓ−ρ)² + ℓ − 1)/2}N^{(k)}(ρ, 2ℓ) (`Cco`) and C_{ℓ,ρ} = Cco/(Q)∞ (`Cm`), the matrix of v144; J(z) = Σ_n (−1)ⁿQ^{n²/2}zⁿ (`J`), B_β(z) = Σ_m b_β(m)z^{−m} (`Bβ`, with b_β of the entry on Lemma P134). The truncation of the exponents of N^{(k)}(ρ, 2ℓ) to ℕ changes nothing: both exponents are ≥ 0 for 1 ≤ ρ, ℓ ≤ k (Lean proves the first is ≥ |n|; the second is a product of two factors of the same sign).
- **Statements:** Σ_{ρ=1}^k Cco_{ℓ,ρ}(ϑ_ρ − ϑ_{−ρ}) = −z⁻¹J(z)B_β(z); J·E = (Q)∞ (the triple product, in Lean's form of J = (Q)∞/E); E(z)·Σ_ρ C_{ℓ,ρ}G_{r,ρ}(z) = (z^{r−1} − z^{−r−1})B_β(z) for every integer r. As in v151.
- **Scope:** K[z, z⁻¹][[s]] over any field. The proof compares the coefficients of z^d in the classes of d mod 2(k + 1), as v151 does with its sums S(c).
- **Verdict:** matches.

## v151 Lemma P137

- **Lean:** `MockTheta.RS.lemmaP137` (whole tag) with `lemmaP137_i`, `lemmaP137_ii`, `lemmaP137_iii` (parts "i", "ii", "iii"), `lean/MockTheta/LemmaP137.lean`; status proved.
- **Definitions:** 𝔑_{r,ρ} = Σ_κ Q^{(κ² − 2κ − (ρ−r)²)/4}X̃_κ(r, ρ)u_{−κ}/(Q)_κ (`frakN`, terms `frakT`, in K((s)); the exponent as a power of s, (κ² − 2κ − (ρ−r)²)/2, an integer whenever X̃_κ ≠ 0), with the lattice values u_{−κ} of k = 1 (`uK`, the definition of Theorem 144). As in v144 and v151.
- **Statements:** (i) 𝔑_{r,ρ} converges in K((s)) and equals −½Σ_{n≥1} γ_n sⁿ CT[zⁿE(z)G_{r,ρ}(z)]; (ii) Σ_ρ C_{ℓ,ρ}CT[zⁿE(z)G_{r,ρ}(z)] = b_β(n + r − 1) − b_β(n − r − 1) for every integer n; (iii) Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ} = −½Σ_{a,b≥0} Q^{ab+n/2}(b_β(n + r − 1) − b_β(n − r − 1)). As in v151, for every integer r.
- **Scope:** over a field with 2 ≠ 0. The docstring notes that the order bound of Lemma P119 (a), which v151 cites for the convergence in (i), is not needed: Theorem 144 already gives u_{−κ} as s^κ times a power series. So the proviso "given Lemma P119 (a)" of v151 is not used in the formal proof.
- **Verdict:** matches.

## v151 Theorem 146

- **Lean:** `MockTheta.RS.theorem146` (`lean/MockTheta/LemmaP137.lean`), proved, whole tag.
- **Statement:** for k ≥ 1, 1 ≤ r ≤ k + 1, 1 ≤ ℓ ≤ k: Σ_{ρ=1}^k C_{ℓ,ρ}·𝔑_{r,ρ} = −Q^{(r−1)/2}·𝒩⁻_{(2k+3−2r, 2k+1−2ℓ)} in K((s)) (Q^{(r−1)/2} = s^{r−1}; 𝒩⁻ is `NminusG` of Lemma P134 with α = P − 2(r − 1)). From Lemma P137 (iii) and Lemma P134 with j = r − 1, as in v151 §4.
- **Scope:** over a field with 2 ≠ 0. All the inputs v151 names (Theorem 144, Lemma P134, Lemma P126, the triple product) are themselves formal, and Lemma P119 (a) is not needed.
- **Verdict:** matches. The collapse of v144 is thereby a formal theorem for every k, every row 1 ≤ r ≤ k + 1 and every column ℓ.

## v152 Lemma P138

- **Lean:** `MockTheta.V152.lemmaP138` (whole tag), `lemmaP138_i`, `lemmaP138_ii` (parts "i", "ii"), `lean/MockTheta/LemmaP138.lean`; status proved.
- **Definitions:** ψ̃_r (`psiT`): the closed form of Lemma P104 (v128) at q = 1/Q, the same coefficients as the formalised Lemma P104, evaluated at x.
- **Statements:** (i) ψ̃₀ = 0, ψ̃₁ = 1 and ψ̃_{r+1}(x) = (x⁻¹ + x/Q)ψ̃_r(x) + (1 − x/Q)ψ̃_r(x/Q) − Q⁻¹ψ̃_{r−1}(x) for r ≥ 1; (ii) ψ̃_r(1) = Σ_{i<r} Q^{i(r−1−i)} = γ_r for every r (both sides 0 at r = 0). As in v152.
- **Scope:** Q ≠ 0, x ≠ 0 in any field (so as identities over ℤ[Q, Q⁻¹] by taking rational functions). The proof of (ii) takes the generating function of the values from the recurrence of the coefficients of Lemma P104 instead of from the values ψ̃_r(Q^{−n}), and reproves the recurrence of γ_n: Lemma P124, which v152 cites, is not used.
- **Verdict:** matches.

## v152 Lemma P139

- **Lean:** `MockTheta.V152.lemmaP139` (whole tag), `lemmaP139_i` (`LemmaP139.lean`), `lemmaP139_ii`, `lemmaP139_iii` (`Theorem147.lean`, `LemmaP139.lean`); status proved.
- **Definitions:** V = R[x, x⁻¹], η and F ↦ F(x/Q) as substitutions (`sb`), 𝒟 (`Dop`), 𝐙 (`Zop`), Λ_v (`Lam`, Λ_v[x^e] = v_{−e}), the solutions v of the three-term relation for every j (`IsSol`); Sym in the basis H_κ, with τ(H_κ) = s^{−κ}x^κ (`tau`), ζ (`zeta`), 𝒰_r (`calU`), P_r (`Pop`). As in v152 §0.
- **Statements:** (i) the operator identity and Λ_v[𝒟G] = G(1); (ii) τ(ζf) = 𝐙τ(f), ζ is multiplication by z + 1/z on the H_κ of v149, and (τf)(x = Q) = ½CT[Θ·E·f] for f = Σ b_λH_λ; (iii) Λ_v[ψ̃_r·τf] = M_v[𝒰_r·f] + (τ(P_r·f))(x = Q) for every solution v, r ≥ 0, f in Sym. As in v152.
- **Scope:** (i), (iii) over any field with s a unit, Q = s²; (ii)'s second statement in K((s)) with 2 ≠ 0 and coefficients b_λ in K[[s]].
- **Verdict:** matches.

## v152 Theorem 147

- **Lean:** `MockTheta.V152.theorem147` (`lean/MockTheta/Theorem147.lean`), whole tag; status proved.
- **Definitions:** 𝔐_ρ[ψ_r] (`frakM`, terms `frakMt`): the sum of v144 for 𝔐_ρ = 𝔑_{1,ρ} with u_{−κ} replaced by Λ_u[x^κψ̃_r] = Σ_i ψ̃_{r,i}u_{−κ−i}, the definition of 𝔐_ρ[w] in v144 §0 with w = ψ_r; the lattice values u_j of positive index from the three-term relation (`uZ`), those of nonpositive index from Theorem 144 (`uK`); ψ̃_r from Lemma P104 at q = 1/Q (`psiV`; the factor x^{−n}(x/Q; 1/Q)_n is (qx; q)_n at q = 1/Q).
- **Statement:** for k ≥ 1, 1 ≤ ℓ ≤ k, 1 ≤ r ≤ k + 1: Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r] = −𝒩⁻_{(2k+3−2r, 2k+1−2ℓ)} + γ_{r−ℓ}, with γ_{r−ℓ} = Σ_{i=0}^{e} Q^{i(e−i)}, e = r − ℓ − 1 (γ₀ = 0, and ℕ-subtraction gives γ₀ for r ≤ ℓ, the empty sum).
- **Scope:** K((s)) over a field with 2 ≠ 0; k ≥ 1 (v152: k ≥ 2; broader). The statement is about Σ_ρ C_{ℓ,ρ}𝔐_ρ[ψ_r], not about rule(B_α) itself: the identification rule(B_α) = Σ_ρ C_{ℓ,ρ}𝔐_ρ[ψ_r] (Corollary 21 (a) of v144) is not formalised, and the docstring says so. Since v152 states the theorem "given Corollary 21 of v144", the whole tag is justified with that proviso, as for Theorem 113 given Lemma 3.1. Of the other inputs v152 names, all are formal (Theorem 144, Lemmas P135–P137, Theorem 146, Lemma P104).
- **Update (commit `7b9a30a`):** Corollary 21 (a) is now formalised (`corollary21_a_B`, from M29 (a) proved in `d4c1718`), and `observationM15` combines the two: the statement about rule(B_α) itself is in Lean without a proviso.
- **Verdict:** matches.

## v152 Lemma P140

- **Lean:** `MockTheta.V152.lemmaP140` (whole tag, added in `689105b`), `lemmaP140_i` (part "i"), `lemmaP140_ii` (part "ii"), `lean/MockTheta/LemmaP140.lean`; status proved.
- **Definitions:** m_j(x′) through the closed form of Lemma P104 (`mV`, `mV_phiV`: m_j = φ̃_{2j+3}(x′)/x′ with q = 1/Q, x′ = x/Q, m₋₂ = 1); τ″ (`tau2`, τ″(H_λ) = x′^{λ+1}), M″_v = Λ_v∘τ″, Σ(f) = f(Y = 1) (the sum of the coefficients in the basis H_λ), U_n (`UopA`, `Ud`), the solutions v (`IsSol`). As in v152 §4.
- **Statements:** (i) m₋₂ = m₋₁ = 1, m₀ = 1/x′, and m_j(x′) = (x′⁻¹ + x′)m_{j−1}(x′) + (1 − x′)m_{j−1}(x′/Q) − m_{j−2}(x′) for j ≥ 0 (the starting values are the definitions of v152); (ii) Λ_v[m_j·τ″f] = M″_v[(U_{j+1} − U_j)·f] + Σ_{i=−1}^{j−1} m_i(1/Q)·Σ(U_{j−1−i}·f) for every solution v, j ≥ −1 and f in Sym. As in v152.
- **Scope:** any field with q = 1/Q a unit, in R[x′, x′⁻¹]. v152 states the lemma "given Lemma P104 of v128"; in Lean the m_j are defined from P104's closed form (P104 itself is formalised, reviewed above), so the proviso is the definition, as the docstring says.
- **Verdict:** matches.

## v153 Lemma P141

- **Lean:** `MockTheta.V152.lemmaP141` (`lean/MockTheta/LemmaP141.lean`), whole tag; status proved.
- **Definitions:** H_κ in F[z, z⁻¹] (`HL`), g(z) ↦ g(z/s), g(sz) (`sb s⁻¹`, `sb s`); 𝐓 (`Traise`) on the coefficient vectors in the basis H_λ; CT[Θ·g·f] (`pairL`); Σ(f) = b(1); E, U_{N−1} (`Uz`).
- **Statements:** (i) H_κ(z/s) − H_κ(sz) = (z − z⁻¹)s^{−κ}(1 − Q^κ)H_{κ−1}(z) (for κ ≥ 1; both sides 0 at κ = 0); (ii) CT[Θ·z^N·𝐓f] = ½(s^{−N} − s^N)CT[Θ·U_{N−1}·f] for N ≥ 1, at N = 0, and the evenness in N, which together give every integer N (U_{−N−1} = −U_{N−1}); (iii) Σ(f) = ½CT[Θ·E·𝐓f]. As in v153.
- **Scope:** (i) over any field with s a unit, Q = s²; (ii), (iii) in K((s)) with 2 ≠ 0, f = Σ b_λH_λ with b_λ in K((s)). The generating function of the q-Hermite polynomials, which v153 quotes as classical, is not used: (i) is proved from the definition of H_κ.
- **Verdict:** matches.

## v153 Lemma P142

- **Lean:** `MockTheta.V152.lemmaP142` (whole tag), `lemmaP142_i`, `lemmaP142_ii`, `lemmaP142_iii`, `lemmaP142_sums` (parts "i", "ii", "iii", "the sums over ρ"), `lean/MockTheta/LemmaP142.lean`; status proved.
- **Definitions:** R_c(ρ′), S_c(ρ′) from their definitions in v153 §2 (the terms Y_κ(1, ρ′)/(Q)_κ·M″[U_cH_κ] and Y_κ(1, ρ′)/(Q)_κ·Σ(U_cH_κ)); E_i = CT[E·z^{−i}] (`Ec`); a_{c,ρ′}(N) = CT[U_{N−1}G_{c+1,ρ′}], in Lean 2·`ud`, twice the coefficient of z^N in U_c(ϑ_{ρ′} − ϑ_{−ρ′}), with the identity `CT_G_Uz`; w_c(n), C_{ℓ,ρ} as in v153.
- **Statements:** (i) the two series for R_c(ρ′), S_c(ρ′), with all families summable (the summability is proved with Lemma P135 (iv), which is now formal); (ii) s^{−ρ}(ϑ_{ρ′} − ϑ_{−ρ′})(z) = −z^{−k−1}(ϑ_ρ − ϑ_{−ρ})(z/s), coefficient by coefficient; (iii) for c ≥ 0 and every integer n, ½Σ_ρ C_{ℓ,ρ}s^{−ρ}Σ_i E_i(s^{−(n+i)} − s^{n+i})a_{c,ρ′}(n + i) = w_c(n); and the two sums over ρ of the "Hence". As in v153.
- **Scope:** K((s)), K a field with 2 ≠ 0, Q = s², 1 ≤ ℓ ≤ k, c ≥ 0; the sum over n ≥ 1 written over n ≥ 0 with γ₀ = 0.
- **Verdict:** matches.

## v153 Lemma P143

- **Lean:** `MockTheta.V152.lemmaP143` (whole tag), `lemmaP143_i` to `lemmaP143_iv` (parts "i" to "iv"), `lean/MockTheta/LemmaP143.lean`; status proved.
- **Definitions:** b_β (`bβ`), c(m) (`cβ`, c(m) = s^{−m}b_β(m)), 𝒲(a) (`Wβ`), w_c (`wβ`), γ_n, 𝒩⁻_{(α,β)}, P = 2k + 1; as in v153.
- **Statements:** (i), (ii), (iii) as in v153; (iv) Σ_{n≥1} γ_n sⁿw_c(n) = s⁻¹Σ_{i=0}^{c} 𝒲(k − c + 2i) for every c ≥ 0 (v153: 0 ≤ c ≤ k; broader, and the docstring says so), and w_c(0) = 2s⁻¹[c ≥ k − ℓ] for 0 ≤ c ≤ k − 1.
- **Scope:** K((s)), K a field with 2 ≠ 0 (any field for (iv)), 1 ≤ ℓ ≤ k. v153 states the lemma given Lemma P134 of v150, which is formalised (reviewed above).
- **Verdict:** matches.

## v153 Lemma P144

- **Lean:** `MockTheta.V152.lemmaP144` (`lean/MockTheta/LemmaP144.lean`), whole tag; status proved.
- **Definitions:** m_i as in Lemma P140 (m_i = `mV (1/Q) (i + 2)`), evaluation at x′ = 1/Q (`evU`), γ_r = Σ_{i<r} Q^{i(r−1−i)} (`γR`).
- **Statements:** for n ≥ 0, m_n(1/Q) = Q^{n+1}γ_{n+1} − Qⁿγ_n and Σ_{i=−1}^{n} m_i(1/Q) = 1 + Q^{n+1}γ_{n+1}. v153 states the sum also for n = −1, where it is m₋₁ = 1 = 1 + Q⁰γ₀ by the definitions.
- **Scope:** Q a unit of any field. The functional equation of the generating function is proved through the column generating functions of the A_{a,r} of Lemma P104 and a telescoping in R((w)); Lemma P124 of v148, which v153 cites, is not used.
- **Verdict:** matches.

## v153 Theorem 148

- **Lean:** `MockTheta.V152.theorem148` (`lean/MockTheta/Theorem148.lean`), whole tag; status proved.
- **Definitions:** 𝔐³_ρ[φ_α] (`frakM3`): the sum of v144 over κ = λ + 1 with Σ_i φ̃_{α,i}Q^{1−i}u_{1−κ−i} written as Λ_u[Q·x^λ·φ̃_α(x/Q)], φ̃_α from the closed form of Lemma P104 at q = 1/Q (`phiV`), lattice values of positive index from the three-term relation (`uZ`); C_{ℓ,ρ} (`Cm`); 𝒩⁻ (`NminusG`, as in v151).
- **Statement:** for 1 ≤ ℓ ≤ k and α = 2n + 1, 0 ≤ n ≤ k, β = 2k + 1 − 2ℓ, d = ℓ − k + n: −s·Σ_ρ C_{ℓ,ρ}𝔐³_ρ[φ_α] = 𝒩⁻_{(α,β)} − Σ_{i=1}^{d−1} Q^{i(d−i)} (the sum written as Σ_{i ∈ [1, d)} s^{2i(d−i)} with d the natural number ℓ + n − k, so empty for d ≤ 1, as in the text).
- **Scope:** K((s)), K a field with 2 ≠ 0, Q = s²; k ≥ 1 (v153: k ≥ 2; broader). As for Theorem 147, the statement is about −s·Σ_ρ C_{ℓ,ρ}𝔐³_ρ[φ_α]; the identification with rule(A_α) (Corollary 21 (a) of v144) is not formalised, and the docstring says so. v153 states the theorem given Corollary 21 of v144, so the whole tag is justified with that proviso. The other inputs v153 names (Theorem 144, Lemmas P134, P135, P136, P140, P124) are formal or, for P124, not used (Lemma P144 is proved without it).
- **Update (commit `7b9a30a`):** Corollary 21 (a) is now formalised (`corollary21_a`), and `observationM15` gives the statement about rule(A_α) itself.
- **Verdict:** matches. (The proviso of the review of 7b9a30a, Tgen ℓ 1 against T³, is gone with request 8.)

## v145 Theorem 141

- **Lean:** `MockTheta.V152.theorem141` (whole, `lean/MockTheta/Corollary23.lean`), with the parts `theorem141_a` ((a), `e18929a` and earlier), `theorem141_b` ((b)), `theorem141_c_B` and `theorem141_c_A` ((c)); status proved. (Reviewed 9 Dec 2026, commits up to `0ca863a`; the earlier reviews of the parts are summarised here.)
- **Definitions:** the rules R_{k,ℓ}, R^{(3)}_{k,ℓ} and rule(A_α), rule(B_α) as tuple sums (`MockTheta.Rule`: the sum of v101 §1 with the polynomial [n − m + c; n − m]_q in x = qⁿ and the values u_j, Q^{j−1}u_{j−1}), for every Laurent polynomial weight W; k = K′ + 2; R^{(3)} is `R3`, the rule of A₁ = F₃.
- **Statement:** (a) the exponent of a term is −2E with E = Σ_{i≤k−2}(n_i² − n_i + χ_in_i) + m²/2 − m + (p − m)²/2 + p/2 + χ_{k−1}m (p the j of the text), E ≥ 0, each term has order at least E, and the terms of rule(A_α), rule(B_α) are summable for every weight; (b) 𝔑_{r,ρ}, 𝔐_ρ[w], 𝔑_{r,ρ}[w] converge (every integer r, 0 ≤ ρ ≤ k + 1; broader than v145), and 𝔐³_ρ[w] in the form Q^{−(k+1)/2}𝔑_{k+1,ρ}[w], identified with 𝔐³_ρ by Lemma P118 (now formalised); (c) given M29 (a), R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ and rule(B_α) = Σ_ρ C_{ℓ,ρ}𝔐_ρ[ψ_r]; given M29 (b), R^{(3)}_{k,ℓ} = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ and rule(A_α) = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ[φ_α]. M29 enters as a hypothesis, as in v145, and is itself proved (entry v143 Observation M29).
- **Scope:** K((s)), Q = s², K a field with 2 ≠ 0 (used for A_α in (c)). Two differences, both stated in the docstrings: the formula for e₀ = e₀′ alone is not stated (it is the part of the exponent without the coefficient of xʲ), and the factorisation "Q^E times an element of ℚ[[Q]]" is replaced by the order bound, which is what the summability uses.
- **Verdict:** matches.

## v143 Lemma P117

- **Lean:** `MockTheta.V152.lemmaP117` (`lean/MockTheta/Theorem141c.lean`, part "1 ≤ r, s ≤ k"); status partial.
- **Statement:** with α_ρ(s) = (−1)ˢQ^{(s²+(ℓ−1)(ℓ+3−2ρ)+(ρ−1)²)/4}X_s(ℓ, ρ)/(Q)_s, Σ_s α_ρ(s) = C_{ℓ,ρ} = (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}N^{(k)}(ρ, 2ℓ)/(Q)∞, for 1 ≤ ℓ, ρ ≤ k. This is Lemma P117 of v143 at (r, s) = (ℓ, ρ) multiplied by (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+2ℓ−2)/4}; the exponents agree: s²/4 + ((ℓ−1)(ℓ+3−2ρ) + (ρ−1)²)/4 = s²/4 + ((ℓ−ρ)²+2ℓ−2)/4, and the sign (−1)ˢ = (−1)^{ℓ−ρ} on the terms that occur (s ≡ ℓ − ρ mod 2).
- **Scope:** K((s)), Q = s², any field; k ≥ 1 and 1 ≤ r, s ≤ k only (v143: all integers r, s). The Durfee rectangle identity, which v143 quotes as classical, is proved in Lean from Cauchy's summation.
- **Not formalised:** the lemma for r or s outside 1 … k (used in v143 for the rows r = k + 1 through Lemma P118, and for the general statement of Theorem 139).
- **Verdict:** matches in part, as recorded.

## v143 Lemma P116

- **Lean:** `MockTheta.Paths.lemmaP116` (whole, `lean/MockTheta/LemmaP116.lean`), with the parts `XX_succ` ((b)), `XX_zero_L` ((c)), `XX_zero_r`, `XX_top`; status proved. (Reviewed 9 Dec 2026, commits `d4c1718`, `aa2db66`.)
- **Definitions:** X_L(r, ρ) is `XX`, the defining sum of v143 over |j| ≤ L + |r| + |ρ| (as in the entry for Lemma P117).
- **Statement:** at Q = t², for all integers r, s and every L: (a) X_L(−r, −s) = X_L(r, s), X_L(r, −s) = −Q^{−rs}X_L(r, s), X_L(0, s) = 0, X_L(r, 0) = 0, X_L(r, k + 1) = 0; (b) the recursion, stated at L + 1; (c) X₀(r, s) = δ_{rs} for 1 ≤ r, s ≤ k; (d) X_L(1, s) = X_{L−1}(k − 1, k + 1 − s) and X_L(k, s) = Q^{(L−k+s)/2}X_{L−1}(k − 1, s); (e) for k = 2, X_L(1, s) = 1 and X_L(2, s) = Q^{(L−2+s)/2}. As printed (the text has "L ≡ r − s mod 2"; for the other parity both sides are 0).
- **Scope:** any field, Q = t², t ≠ 0. As in the text.
- **Verdict:** matches.

## v143 Observation M29

- **Lean:** `MockTheta.V152.observationM29` (whole), with `m29a` ((a)) in `lean/MockTheta/M29.lean` and `m29b_T3` ((b)) in `lean/MockTheta/Corollary23.lean`; status proved. (Reviewed 9 Dec 2026, commits `d4c1718`, `d5d7f9f`, `0ca863a`.) The same theorems carry the tag of Theorem 143 (b) of v146.
- **Definitions:** T_ℓ[s, κ] is the coefficient grouped from the tuples of the rule for F₁ (`Tgen ℓ 0`), as in the hypothesis `M29a` reviewed under Theorem 141. T³_ℓ[s, κ] (κ ≥ 1) is `T3`: the coefficient of u_{−κ} in the terms of R^{(3)} with j = s, defined as −Q^{−κ}·`Tgen ℓ 1 (s + κ − 1) (κ − 1)` because the rule gives Λ[−x⁻¹·x·x^{κ−1}] = −Q^{−κ}u_{−κ}, and `R3_hasSum` proves R^{(3)} = Σ_{s≥0, κ≥1} T³_ℓ[s, κ]·u_{−κ}. That is v143's definition (the terms with j = s and c − j + 1 = κ).
- **Statement:** (a) (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Σ_{1≤ρ≤k} Q^{(s²+κ²−2κ+(ℓ−1)(ℓ+3−2ρ))/4}·X_s(ℓ, ρ)·X̃_κ(1, ρ) for s, κ ≥ 0; (b) (−1)^{s+1}(Q)_s(Q)_{κ−1}·T³_ℓ[s, κ] = Σ_ρ Q^{(s²+κ²−6κ+ℓ²+2ℓ−2ℓρ+2(k−1)ρ−k²+1)/4}·X_s(ℓ, ρ)·X̃_{κ−1}(1, k + 1 − ρ) for κ ≥ 1 (written at κ + 1). Both as printed; the terms of the wrong parity are 0 (`XX_odd`).
- **Scope:** K((s)), Q = s², any field K; k = K′ + 2 ≥ 2, 1 ≤ ℓ ≤ k. As in the text.
- **Verdict:** matches. (Request 8 is done: the earlier proviso on Tgen ℓ 1 against T³ is gone.)

## v144 Corollary 21

- **Lean:** `MockTheta.V152.corollary21` (whole, `lean/MockTheta/Corollary23.lean`), with `corollary21_a` ((a), `M29.lean`), `corollary21_a_B` (the half for B_α over any field) and `corollary21_b` ((b)); status proved. (Reviewed 9 Dec 2026, commits `d4c1718`, `013b071`.)
- **Statement:** (a) for k = K′ + 2 ≥ 2, 1 ≤ ℓ ≤ k: rule(B_α) = Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r] for every r and rule(A_α) = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α] for every α = 2n + 1; (b) rule(B_{2k+1}) = Σ_ρ C_{ℓ,ρ}·𝔑_{1,ρ}, rule(A₃) = −Q^{(1−k)/2}·Σ_ρ C_{ℓ,ρ}·𝔑_{k,ρ}, rule(A₁) = −Q^{−k/2}·Σ_ρ C_{ℓ,ρ}·𝔑_{k+1,ρ} (weights ψ₁ = 1, φ₃ = 1, φ₁ = x at q = 1/Q). Both as printed; (a) is Theorem 141 (c) with M29 proved, (b) is (a) with Lemma P118.
- **Scope:** K((s)), Q = s², a field K with 2 ≠ 0 (for the convergence of 𝔐³_ρ[φ_α] and of the row sums). 𝔐³_ρ[φ_α] in the form of Theorem 148.
- **Verdict:** matches.

## v146 Lemma P120

- **Lean:** `MockTheta.Paths.lemmaP120_paths`, `lean/MockTheta/LemmaP120.lean`; status proved. (Reviewed 9 Dec 2026, commit `d4c1718`.)
- **Definitions:** a path is a list of Booleans (U, D) that stays in [1, k] (`isP`); S(g) with the tail g_{L+1} = U is `sWt true 1 g` (the sum of the positions u in [1, L] with g_u = g_{u+1}); Y_L(r, ρ) is `Ypath`; X_L is `XX`.
- **Statement:** Y_L(r, ρ) = Q^{(r−ρ)(r−ρ+1)/4}·X_L(r, ρ), as printed, written t^{(r−ρ)(r−ρ+1)/2} with Q = t².
- **Scope:** any field, t ≠ 0; 0 ≤ r ≤ k (the text: 1 ≤ r ≤ k; r = 0 gives 0 = 0), 1 ≤ ρ ≤ k, every L (the text: L ≡ r − ρ mod 2; for the other parity both sides are 0). Broader. The forms (F), (B), (B′) are separate lemmas (`tW_rev`, `formB`, `formB'`), untagged and used in Theorem 143 (b).
- **Verdict:** matches.

## v146 Lemma P121

- **Lean:** `MockTheta.Paths.cnt_eq` (part "the generating function of the cuttings"), `lean/MockTheta/Paths.lean`; status partial. (Reviewed 9 Dec 2026, commit `d4c1718`.)
- **Definitions:** a cutting is the list of block lengths (`cnt`, the first block of the letter D); W(h) is `tW` (the sum of the positions of the turning vertices, the vertex 0 judged against a down-step before the word), E(h) is `tE`.
- **Statement:** Σ_r Q^{(t₁+⋯+t_{R−1})/2} = Q^{W(h)/2}·[C + 𝔡; C] with 𝔡 = (R − 1 − E(h))/2, zero for 𝔡 < 0: the display of the lemma.
- **Scope:** any field, Q = t²; every word h including the empty one (the text treats it in a sentence), every R with R − 1 − E(h) even. As in the text.
- **Not formalised:** the bijection r ↦ d and the formula Σ_j t_j = W(h) + 2Σ_v v·d_v as separate statements; the proof is an induction on h.
- **Verdict:** matches in part, as recorded (the display is formalised).

## v146 Lemma P122

- **Lean:** `MockTheta.Paths.contraction` (part "ii and iii, summed over the paths"), `lean/MockTheta/Paths.lean`; status partial. (Reviewed 9 Dec 2026, commit `d4c1718`.)
- **Statement:** for w ≥ 1, σ ∈ {0, 1}, 1 ≤ a ≤ w (a = w if σ = 1) and R = R′ + 1 factors: Σ_g t^{W(g)} over the paths g in [1, w+1] from a + σ with R factors and C + σ + R′ steps equals t^{R′σ + R′(R′−1)/2}·Σ_h (number of cuttings of h into R blocks, weighted by t^{Σt_j}) over the paths h in [1, w] from a with C steps. This is (ii) and (iii) summed: with R − 1 = R′, (iii) gives W(g) = Σt_j + R′σ + R′(R′ − 1)/2, and the lengths agree with (i), |g| = |h| + σ + R − 1.
- **Scope:** any field, Q = t². The end β′ = E of h may be any 1 ≤ E ≤ w, with β = E or E + 1 by the parity of R (the text: E = 1 for odd R and E = w for even R). Broader.
- **Not formalised:** (i) and the bijection of (ii) as statements of their own.
- **Verdict:** matches in part, as recorded (the summed form is what Theorem 143 (a) uses).

## v146 Theorem 143

- **Lean:** `MockTheta.V152.theorem143` (whole, `lean/MockTheta/Corollary23.lean`), with `theorem143_a` ((a), `M29.lean`) and `observationM29` ((b)); status proved. (Reviewed 9 Dec 2026, commits `d4c1718`, `0ca863a`.)
- **Definitions:** Φ_{k−1} is `PhiR`, defined by the recursion (R) of §3 from Φ₀ = δ; that the tuple sums of the rule (the Φ of §0) satisfy (R) is proved separately (`LamT_eq`). W(g) is `tW false 0 g`, n(g) is `nU false g` (the number of runs of U), the path sum is `pS`.
- **Statement:** (a) Φ(m, N) = Q^{−(N−ℓ+1)/4}·Σ_g Q^{W(g)/2} over the paths of N steps in [1, k] from ℓ to 1 with n(g) = m, and Φ³(m, N) = Q^{(N−k+ℓ)/4}·Σ_g Q^{W(g)/2} over those from ℓ to k, with Q^{x/4} written t^{x/2} (integer division of the exponent; exact wherever the path sum is not 0, as the docstring says); (b) Observation M29 (a), (b) as printed (entry v143 Observation M29).
- **Scope:** any field (K((s)) for (b)), Q = t², t ≠ 0; k = K′ + 2 ≥ 2, 1 ≤ ℓ ≤ k, all m, N. As in the text.
- **Verdict:** matches.

## v146 Corollary 23

- **Lean:** `MockTheta.V152.corollary23_a_whole` (part "a"), with `corollary23_a` (R_{k,ℓ} and the rules of B_α, A_α, `M29.lean`) and `corollary23_a_rows` (R^{(3)}_{k,ℓ} and the rows B_{2k+1}, A₃, A₁, `Corollary23.lean`); status partial. (Reviewed 9 Dec 2026, commits `d4c1718`, `d5d7f9f`, `0ca863a`.)
- **Statement:** all of (a): R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}·𝔐_ρ, R^{(3)}_{k,ℓ} = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ, rule(B_α) = Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r], rule(A_α) = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α], rule(B_{2k+1}) = Σ_ρ C_{ℓ,ρ}𝔑_{1,ρ}, rule(A₃) = −Q^{(1−k)/2}·Σ_ρ C_{ℓ,ρ}𝔑_{k,ρ}, rule(A₁) = −Q^{−k/2}·Σ_ρ C_{ℓ,ρ}𝔑_{k+1,ρ}; exponents and signs as printed. R^{(3)}_{k,ℓ} is `R3`, the rule of A₁ = F₃ (weight φ₁ = x), with the expansion `R3_hasSum`.
- **Scope:** K((s)), Q = s², a field with 2 ≠ 0; k = K′ + 2 ≥ 2, 1 ≤ ℓ ≤ k.
- **Not formalised:** (b) (det C and the ranks) and (c).
- **Verdict:** matches in part, as recorded ((a) whole).

## v105 Observation M15

- **Lean:** `MockTheta.V152.observationM15`, `lean/MockTheta/Corollary28.lean`; status proved. (Reviewed 9 Dec 2026, commit `7b9a30a`.)
- **Statement:** for k = K′ + 2 ≥ 2, 1 ≤ ℓ ≤ k, β = 2k + 1 − 2ℓ: rule(B_α) = −𝒩⁻_{(α,β)} + Σ_{i=0}^{e} Q^{i(e−i)} for α = 2k + 3 − 2r, 1 ≤ r ≤ k + 1, e = r − ℓ − 1 (`γ (r − ℓ)` = Σ_{j<r−ℓ} Q^{j(r−ℓ−1−j)}, empty for r ≤ ℓ); rule(A_α) = 𝒩⁻_{(α,β)} − Σ_{i=1}^{d−1} Q^{i(d−i)} for α = 2n + 1, 0 ≤ n ≤ k, d = ℓ + n − k (as a natural number; for d ≤ 1 the sum is empty, as in the text). With v105's d = (α − β)/2 = n − k + ℓ and e = (β − α)/2 = r − ℓ − 1 these are the two displays of M15 for every odd 1 ≤ α ≤ 2k + 1.
- **Definitions:** the rule is that of v101 as formalised in `Rule.lean` (reviewed under Theorem 141), the weights ψ_r, φ_α of Lemma P104 at q = 1/Q, 𝒩⁻ is `NminusG` of v151.
- **Scope:** K((s)), Q = s², K a field with 2 ≠ 0; k ≥ 2 (the text says "every k", proved there for k ≥ 2; k = 1 is Theorem 145 of v150 and the earlier addenda).
- **Verdict:** matches. (The proviso of the review of 7b9a30a, Tgen ℓ 1 against T³, is gone with request 8.)

## v144 Observation M30

- **Lean:** `MockTheta.V152.corollary28` (part "a, b"), `lean/MockTheta/Corollary28.lean`; status partial. (Reviewed 9 Dec 2026, commit `7b9a30a`.)
- **Statement:** (a) Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ} = −Q^{(r−1)/2}·𝒩⁻_{(2k+3−2r,β)} for 1 ≤ r ≤ k + 1 (written −𝓛(X^{r−1}·𝒩⁻) with X = s); (b) Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r] = −𝒩⁻ + Σ_{i=0}^{e} Q^{i(e−i)} and −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α] = 𝒩⁻ − Σ_{i=1}^{d−1} Q^{i(d−i)}. These are (a) and (b) as printed, with d, e as in the entry for M15; they are Theorems 146, 147, 148 (reviewed earlier) put together.
- **Scope:** K((s)), 2 ≠ 0, k ≥ 2 (v144: 2 ≤ k ≤ 8 verified, every k proved given Theorems 146 to 148). 𝔐³_ρ[φ_α] in the form of Theorem 148.
- **Not formalised:** (c), a numerical statement for k = 5.
- **Verdict:** matches in part, as recorded.

## v153 Corollary 28

- **Lean:** `MockTheta.V152.corollary28`, `lean/MockTheta/Corollary28.lean`; status proved. (Reviewed 9 Dec 2026, commit `7b9a30a`.)
- **Statement:** for every k ≥ 2 and 1 ≤ ℓ ≤ k, Observation M15 for all the series A_α(k, ℓ), B_α(k, ℓ) (the statement of `observationM15`), and Observation M30 (a), (b) of v144 for every component: the corollary as printed.
- **Scope:** as for Observation M15. The sentence after the corollary ("what the whole chain is") and the pairs (series, rule) with Theorem 113 and Corollary 9 of v105 are commentary, not part of the statement.
- **Verdict:** matches. (The proviso of the review of 7b9a30a, Tgen ℓ 1 against T³, is gone with request 8.)

## v144 Lemma P118

- **Lean:** `MockTheta.V152.lemmaP118` (whole, `lean/MockTheta/Corollary23.lean`), with `MockTheta.Paths.lemmaP118_X` (the identity for X_L, any field), `frakN_top` (the row k + 1), `frakN_k` (the row k); status proved. (Reviewed 9 Dec 2026, commits `d5d7f9f`, `013b071`.)
- **Statement:** for 1 ≤ s ≤ k and L ≥ 1, X_L(k + 1, s) = −Q^{s−k−1}(1 − Q^L)·X_{L−1}(1, k + 1 − s), and X̃_κ(k + 1, ρ)/(Q)_κ = Q^{k+1−ρ−κ}·X̃_{κ−1}(1, k + 1 − ρ)/(Q)_{κ−1}; for 1 ≤ ρ ≤ k, 𝔑_{k+1,ρ} = Q^{(k+1)/2}·𝔐³_ρ and 𝔑_{k,ρ} = Q^{k/2}·𝔐³_ρ[1]; for k = 1, X^{(1)}_L(1, 1) = δ_{L,0}, 𝔑_{1,1} = u₀, 𝔑_{2,1} = Q^{−1/2}u₋₁. As printed.
- **Scope:** K((s)), Q = s², 2 ≠ 0 (convergence of the row sums); every k; no parity condition on L (the text: L ≡ k + 1 − s mod 2; for the other parity both sides are 0). The closing remark of the lemma (M30 (a) at k = 1) is Theorem 146 at k = 1 and is not restated.
- **Verdict:** matches.

## v96 Theorem 103

- **Lean:** `MockTheta.ZS.theorem103_v96`, `MockTheta.ZS.theorem103`, `lean/MockTheta/LemmaP80.lean`, `lean/MockTheta/Theorem103.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** P₁ = −½(Q)∞·Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1} and P₃ = −Q⁻¹Ĝ(−1/Q) with P₁ = 𝒩⁻_{(3,1)}, P₃ = 𝒩⁻_{(1,1)} the cone sums of (5, 3) (`Nminus`, weight ½ on the edge as in the text); in `theorem103` the second as 2P₃ = −A′₋₁, in `theorem103_v96` in v96's own form with the double sums of Theorem 94 (b) of v92 (`G0`, `G1`, `G2`), joined by `lemmaP80`.
- **Scope:** K[[s]], Q = s², 2 ≠ 0, both identities times 2. The proof formalised is v201's (Theorem 213), not v96's analytic one; the statement is the same.
- **Verdict:** matches.

## v102 Lemma P80

- **Lean:** `MockTheta.ZS.lemmaP80` (part "k = 0, −1"), `lean/MockTheta/LemmaP80.lean`; status partial. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** u_k = ½Q^{−k}(Q)∞·[Σ_{a,B≥1} − Σ_{a,B≤0}] Q^{aB}/(Q)_{a+B−k−1} at k = 0 and k = −1 only, with u_k the double sums of Theorem 94 (b) of v92, times 2.
- **Scope:** K[[s]], any field. That these double sums are Ĝ(−Q^k) defined through the rule of v85 is Theorem 94 (b) of v92 (analytic) and is not formalised; the lemma as printed is stated for the double sums, so nothing is assumed.
- **Verdict:** matches in part, as recorded (k = 0, −1; the other k are not stated).

## v195 Corollary 56

- **Lean:** `MockTheta.ZS.corollary56`, `lean/MockTheta/Corollary64.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** H·A′₀ + G·A′₋₁ = 2𝔇 + 2𝔭 − 1 with G = Gm 0, H = Gm 1, 𝔭 = Σ_κ Q^κp_κ (`frakp`, `pS`).
- **Scope:** K[[s]], any field. The second sentence of the corollary (given Theorem 103: H·P₁ + G·P₃ = ½ − 𝔇 − 𝔭) is Corollary 64 of v201 (`corollary64`, reviewed below), one line away with `theorem103`; it is not under this tag.
- **Verdict:** matches.

## v195 Lemma P207

- **Lean:** `MockTheta.ZS.lemmaP207_iii` (part "iii"), `MockTheta.ZS.lemmaP207_ii` (part "ii, j ≤ −1"), `lean/MockTheta/LemmaP207iii.lean`, `lean/MockTheta/Theorem213.lean`; status partial. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (ii) A′_{−κ−2} = A′_{−κ−1} + Q^κA′_{−κ} − 2 for κ ≥ 0, which is A′_{j+1} = Q^{j+1}(A′_{j−1} − A′_j + 2) for j ≤ −1 multiplied by Q^{−j−1}; (iii) A′_{−κ} = −2κ + 1 + 2𝔇 + O(Q^{κ−1}), the error an explicit multiple.
- **Scope:** K[[s]], any field. Not formalised: (ii) for j ≥ 0, and the first statement Ĝ(−Q^k) = ½Q^{−k}A′_k except k = 0, −1 (Lemma P80 above).
- **Verdict:** matches in part, as recorded.

## v196 Corollary 57

- **Lean:** `MockTheta.ZS.corollary57_a` (part "a"), `lean/MockTheta/Corollary57.lean`; status partial. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (a): 𝒜₀ = −σ*(Q²), 𝒜₋₁ = −σ(−Q), and the closed forms of 𝒜_{−2κ}, 𝒜_{−2κ−1} for κ ≥ 1 with the sums over i shifted to start at 0 (checked: Π_κ/Π_i = (−Q^{2i}; Q²)_{κ−i}, resp. (−Q^{2i+1}; Q²)_{κ−i}, as in the proof).
- **Scope:** K[[s]], Q = s², any field; σ*, σ as their q-series (`sigmaStar`, `sigmaQ`). (b), (c) not formalised.
- **Verdict:** matches in part, as recorded.

## v196 Lemma P208

- **Lean:** `MockTheta.ZS.lemmaP208_i` (part "i"), `MockTheta.ZS.lemmaP208_ii2` (part "ii"), `lean/MockTheta/Corollary57.lean`; status partial: (ii) is tagged "ii, d_k power series" since commit `13097e8`. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (i) Σ_{N>k} Q^{(k+1)N}(Q^{N+1})∞ = Q^{k(k+1)}Σ_{n≥k} Q^{n+1}(Q)_n[n; k]; (ii) the exchanged double sum in base p = Q² for any sequence d_k = c_{k+1}p^{k(k+1)} of power series.
- **Scope:** K[[s]], any field; both sides as one `HasSum` value. (ii) is stated for the d_k that are power series, which covers the uses in v196 (Theorem 206 (a), (c)) but not a c_m with c_m·p^{mN} a Laurent series for small N.
- **Verdict:** matches (i); (ii) matches for the sequences d_k that are power series, which is all that v196 uses. Tagged accordingly since commit `13097e8`, so the status is partial.

## v196 Lemma P209

- **Lean:** `MockTheta.ZS.lemmaP209_i` (part "i, j ≤ −2"), `MockTheta.ZS.lemmaP209_iii` (part "iii"), `lean/MockTheta/LatticeA.lean`; status partial. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (i) for j ≤ −2: 𝒜_{−κ−2} = (1 + Q^κ)𝒜_{−κ} − 2; (iii) −𝒜_{−κ} = κ − 2𝔇(Q²) + O(Q^{κ−1}) for every κ ≥ 1, which at κ = 2κ′ + 1 is the text's 𝒜_{−2κ′−1} = −2κ′ − 1 + 2𝔇(Q²) + O(Q^{2κ′}).
- **Scope:** K[[s]], any field; the even κ in (iii) are an extension. (i) for j ≥ −1 (negative powers of Q) and (ii) not stated.
- **Verdict:** matches in part, as recorded.

## v196 Observation M78

- **Lean:** `MockTheta.V152.corollary63` (part "k ≥ 2"), `MockTheta.V152.corollary63_one` (part "k = 1"), `MockTheta.V152.corollary63_whole`, `lean/MockTheta/Corollary63.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** rule(F₂(k, ℓ)) = −½𝒩⁻_{(2k,β)} and rule(F₄(k, ℓ)) = 𝒩⁻_{(0,β)} for every k ≥ 1 (the observation is for k ≤ 4); k = 1 as V₀ and −2Q⁻¹V₋₁ (no tuples).
- **Scope:** K((s)), 2 ≠ 0. The rules are the tuple sums of `Rule.lean` (reviewed under Theorem 141) with the lattice values V_j = ½Q^{−j}𝒜_j; the identification of rule(F₂), rule(F₄) with these tuple sums is the one of v196 §4, as for v105.
- **Verdict:** matches (for every k, so broader than the observation).

## v196 Theorem 206

- **Lean:** `MockTheta.ZS.theorem206_a` (part "a, x = 1"), `MockTheta.ZS.Acal_neg_one` (part "c, second form"), `lean/MockTheta/Corollary57.lean`; status partial. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (a) at x = 1 in the variable p = Q²: Σ_N (p^{N+1}; p)∞Σ_{m=1}^{N} p^{m(2N+1−m)/2} = Σ_n p^{n+1}(p²; p²)_n; (c) second form: 𝒜₋₁ = −σ(−Q).
- **Scope:** K[[s]], any field. Not formalised: (a) for general x, (b), the first form of (c).
- **Verdict:** matches in part, as recorded.

## v197 Corollary 58

- **Lean:** `MockTheta.BlrRadial.corollary58` ("a", "b", `BlrCor58.lean`), `corollary58_c` ("c") and the whole `corollary58_whole` (`K197C58.lean`); status proved.
- **Statement:** (a) A′₀ = 𝔖₀, A′₋₁ = 𝔖₁ − 1, A′_j = a_j𝔖₀ + b_j𝔖₁ + c_j with explicit Laurent polynomials from the three-term relation, and the lattice values with the factor Q^{j+c_j} cleared (reviewed 21 Dec). (b) 2P₁ = −𝔖₀, 2P₃ = 1 − 𝔖₁. (c) every negative cone sum 𝒩⁻_{(2k+1,β)}, 𝒩⁻_{(3,β)}, 𝒩⁻_{(1,β)} of the first family is 𝔞𝔖₀ + 𝔟𝔖₁ + 𝔠, where 𝔞, 𝔟, 𝔠 are the rules of F₁, A₃, F₃ taken with the sequences u^a, u^b, u^c in place of the lattice values (so multiple sums of Gaussian binomials), through Corollary 27 of v151 (−rule(F₁), rule(A₃), rule(F₃)), as in the addendum's proof.
- **Scope:** K((s)) / K[[s]], Q = s², 2 ≠ 0.
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; was "matches (parts (a) and (b))").

## v198 Lemma P211

- **Lean:** `MockTheta.ZS.lemmaP211_P3` (part "P = 3"), `MockTheta.RS.lemmaP211`, `lean/MockTheta/LemmaP211.lean`, `lean/MockTheta/LemmaP211g.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** Q^{j/2}𝒩⁻_{(α,β)} = Σ_{a,b≥0} Q^{ab+b(b+1)/2+n/2}(b_β(n + j) − b_β(n − j − 2)), n = a + b + 1, α = P − 1 − 2j, for P = 2k + 1 ≥ 3, 0 ≤ j ≤ k, 1 ≤ ℓ ≤ k; the exponent ab + b(b+1)/2 + n/2 appears as s^{2ab + b(b+1) + n}, j/2 as s^j. `lemmaP211_P3` is the case P = 3 with its own cone sum `Nminus2`.
- **Scope:** K[[s]], any field (no point on the edge of the cone, so the weight ½ is never used). `NminusS`, `bβ` as reviewed under v151.
- **Verdict:** matches.

## v198 Theorem 208

- **Lean:** `MockTheta.V152.corollary63_whole`, `MockTheta.RS.theorem208_rows` (part "the row sums"), `lean/MockTheta/Corollary63.lean`, `lean/MockTheta/Theorem208.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ}[V] = −½Q^{(r−1)/2}𝒩⁻_{(2k+2−2r,β)} for 1 ≤ r ≤ k + 1 (`theorem208_rows`), and with `corollary63_whole` the rules of F₂, F₄ (r = 1, r = k + 1).
- **Scope:** K((s)), 2 ≠ 0. The hypothesis of the theorem in v198 (Observation M79) is Theorem 211 of v200, proved, so the Lean statement has none: broader than the text.
- **Verdict:** matches.

## v199 Lemma P212

- **Lean:** `MockTheta.ZS.lemmaP212`, `lean/MockTheta/Theorem209.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** x̃_{m+2} = Q^{m+2}x̃_m − Q·x̃_{m+1} + 2Q^{m+2}(Q)_mφ_m(1) for every m ≥ 0, x̃_m = s^m·CT[Θ·H_m·L̃(sz)].
- **Scope:** K[[s]], any field.
- **Verdict:** matches.

## v199 Lemma P213

- **Lean:** `MockTheta.ZS.lemmaP213`, `lean/MockTheta/Theorem209.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** G̃_{i+2} + (Q + Q^{i+2})G̃_{i+1} − Q^{i+2}G̃_i = 2Q^{i+2}(Q)_i, G̃_i = Σ_l x̃_{i+l}/(Q)_l.
- **Scope:** K[[s]], any field.
- **Verdict:** matches.

## v199 Theorem 209

- **Lean:** `MockTheta.ZS.theorem209`, `lean/MockTheta/Theorem209.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** ỹ_{κ+2} = (Q² + Q^{κ+2})ỹ_κ + 2Q^{κ+2}, ỹ_κ = s^κ·CT[Θ·E·H_κ·L̃(sz)].
- **Scope:** K[[s]], any field; constant terms in K[z, z⁻¹][[s]].
- **Verdict:** matches.

## v200 Corollary 62

- **Lean:** `MockTheta.ZS.corollary62`, `lean/MockTheta/Corollary57.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** 𝒩⁻_{(2,1)} = σ*(Q²) and 𝒩⁻_{(0,1)} = σ(−Q) for (p, P) = (4, 3).
- **Scope:** K[[s]], 2 ≠ 0; σ*, σ their q-series. The explicit cone sums of the text are the definition of `Nminus2` (reviewed under Lemma P211).
- **Verdict:** matches.

## v200 Corollary 63

- **Lean:** `MockTheta.V152.corollary63` (part "k ≥ 2"), `MockTheta.V152.corollary63_one` (part "k = 1"), `MockTheta.V152.corollary63_whole`, `MockTheta.RS.theorem208_rows` (part "the row sums"), `lean/MockTheta/Corollary63.lean`, `lean/MockTheta/Theorem208.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** for every k ≥ 1, 1 ≤ ℓ ≤ k: rule(F₂) = −½𝒩⁻_{(2k,β)}, rule(F₄) = 𝒩⁻_{(0,β)}, and the row sums of Theorem 208.
- **Scope:** K((s)), 2 ≠ 0; the rules as for Observation M78 above.
- **Verdict:** matches.

## v200 Lemma P214

- **Lean:** `MockTheta.ZS.lemmaP214_ii_iii` (part "ii, iii"), `MockTheta.ZS.lemmaP214_iv` (part "iv"), `MockTheta.ZS.lemmaP214`, `MockTheta.ZS.lemmaP214_i` (part "i"), `lean/MockTheta/LemmaP214.lean`, `lean/MockTheta/LemmaP215a.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (i) E_i = E_{−i} = s^{|i|}S(|i|)/(Q)∞²; (ii) φ(N) = N + R + O(Q^N), N ≥ 1; (iii) ψ(N) = R + O(Q^{N+2}), N ≥ 0; (iv) R = 𝔇(Q) − 𝔇(Q²) = Σ Qⁿ/(1 − Q^{2n}).
- **Scope:** K[z, z⁻¹][[s]], any field; errors as explicit multiples, R as a double sum (`Rv`).
- **Verdict:** matches.

## v200 Lemma P215

- **Lean:** `MockTheta.ZS.lemmaP215` (whole, `lean/MockTheta/Theorem209.lean`, added in `8f116c0`), with `MockTheta.ZS.lemmaP215_b` (part "b"), `MockTheta.ZS.lemmaP215_a` (part "a, with L"), `MockTheta.ZS.lemmaP215_aG` (part "a"), `lean/MockTheta/EulerDeriv.lean`, `lean/MockTheta/LemmaP215a.lean`, `lean/MockTheta/Theorem210.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (a) for κ ≥ 1, (Q)∞²η_κ = Σ_j (−1)ʲQ^{j(j+1)/2}e_{κ,j}(φ(κ + 2j) + ψ(κ + 2j)), for any coefficient sequence in place of γ̃ (`lemmaP215_aG`), and the variant with L (`lemmaP215_a`); (b) the two sums with Euler's product and its derivative at x = 1.
- **Scope:** K[[s]], any field; (a) divided by (Q)∞² and multiplied by Q^κ.
- **Verdict:** matches. (Partial until the whole tag of `8f116c0`.)

## v200 Theorem 210

- **Lean:** `MockTheta.ZS.theorem210`, `lean/MockTheta/Theorem210.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** η_κ = Q^{−κ}ỹ_κ = κ − 2𝔇(Q²) + O(Q^κ) for κ ≥ 1, multiplied by Q^κ, the error an explicit multiple.
- **Scope:** K[[s]], any field.
- **Verdict:** matches.

## v200 Theorem 211

- **Lean:** `MockTheta.ZS.theorem211`, `lean/MockTheta/LatticeA.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** ỹ_κ = −Q^κ𝒜_{−κ} = −2V_{−κ} for every κ ≥ 0.
- **Scope:** K[[s]], 2 ≠ 0 (the factor 1 + Q⁰ at κ = 0).
- **Verdict:** matches.

## v201 Corollary 64

- **Lean:** `MockTheta.ZS.corollary64`, `lean/MockTheta/Corollary64.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** H·P₁ + G·P₃ = ½ − 𝔇 − 𝔭, times 2, with P₁, P₃ the cone sums.
- **Scope:** K[[s]], 2 ≠ 0.
- **Verdict:** matches.

## v201 Lemma P216

- **Lean:** `MockTheta.ZS.lemmaP216`, `lean/MockTheta/Kronecker.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** Θ(z)E(z)² = (z⁻¹ − z)(L(sz) − L(s/z))/(s(Q)∞), multiplied by s(Q)∞.
- **Scope:** K[z, z⁻¹][[s]], 2 ≠ 0; formal proof (my check of 15 Dec read the same argument, note 5 of v201).
- **Verdict:** matches.

## v201 Lemma P217

- **Lean:** `MockTheta.ZS.lemmaP217` (whole, `lean/MockTheta/Theorem103.lean`, added in `8f116c0`), with `MockTheta.ZS.lemmaP217_a` (part "a"), `MockTheta.ZS.lemmaP217_b` (part "b"), `lean/MockTheta/Kronecker.lean`, `lean/MockTheta/LemmaP217.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (a) Σ_κ y_κ/(Q)_κ = 0; (b) Σ_κ Q^κA′_{−κ}/(Q)_κ = 0.
- **Scope:** K[[s]]; (a) with 2 ≠ 0, (b) any field.
- **Verdict:** matches. (Partial until the whole tag of `8f116c0`.)

## v201 Lemma P218

- **Lean:** `MockTheta.ZS.lemmaP218`, `lean/MockTheta/LemmaP215a.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** φ_L(N) = 2N − 1 + 𝔇 + O(Q^{N−1}) for N ≥ 1, ψ_L(N) = 𝔇 + O(Q^{N+2}) for N ≥ 0.
- **Scope:** K[[s]], any field; errors as explicit multiples.
- **Verdict:** matches.

## v201 Theorem 212

- **Lean:** `MockTheta.ZS.theorem212`, `lean/MockTheta/LemmaP215a.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** Q^{−κ}y_κ = 2κ − 1 − 2𝔇 + O(Q^{κ−1}) for κ ≥ 1, multiplied by Q^κ.
- **Scope:** K[[s]], any field.
- **Verdict:** matches.

## v201 Theorem 213

- **Lean:** `MockTheta.ZS.theorem213`, `lean/MockTheta/Kronecker.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** y_κ = −Q^κA′_{−κ} for every κ ≥ 0, y_κ = Q^{κ/2}CT[Θ·E·H_κ·L(sz)].
- **Scope:** K[[s]], 2 ≠ 0.
- **Verdict:** matches.

## v202 Lemma P220

- **Lean:** `MockTheta.V152.lemmaP220`, `lean/MockTheta/LemmaP221.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** Λ_v[m·𝐙F] = Λ_v[(𝒵̃m)·F] − s·m(1)·F(Q) for every solution v of (R₂) and Laurent polynomials m, F.
- **Scope:** any field with s a unit.
- **Verdict:** matches.

## v202 Lemma P221

- **Lean:** `MockTheta.V152.lemmaP221`, `lean/MockTheta/LemmaP221.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (i) ψ̃_r has only the powers x^{−i}, 0 ≤ i ≤ r − 1, i ≡ r − 1 (2); (ii) ψ̃_r(1) = γ̃_r.
- **Scope:** any field with s a unit; coefficients in R (the text: ℤ[Q, Q⁻¹]).
- **Verdict:** matches.

## v202 Lemma P222

- **Lean:** `MockTheta.V152.lemmaP222`, `lean/MockTheta/LemmaP221.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** Λ_v[ψ̃_r·τf] = M_v[𝒰_r·f] + (τ(P̃_r·f))(x = Q) for every solution v of (R₂), r ≥ 0, f ∈ Sym.
- **Scope:** any field with s a unit; Sym in the basis H_κ as in `LemmaP139.lean` (reviewed under v152).
- **Verdict:** matches.

## v202 Theorem 214

- **Lean:** `MockTheta.V152.theorem214` (part "k ≥ 2"), `MockTheta.V152.theorem214_one` (part "k = 1"), `MockTheta.V152.theorem214_whole`, `lean/MockTheta/Theorem214.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** rule(B²_r(k, ℓ)) = −½𝒩⁻_{(2k+2−2r,β)} + γ̃_{r−ℓ} for k ≥ 1, 1 ≤ ℓ ≤ k, 1 ≤ r ≤ k + 1.
- **Scope:** K((s)), 2 ≠ 0. rule(B²_r) is the tuple sum with the weight ψ̃_r and the lattice values V_j extended to j > 0 by (R₂); that this is the rule of the series B²_r is the identification of v202 §0, not derived from the series (as the docstring says).
- **Verdict:** matches.

## v203 Corollary 65

- **Lean:** `MockTheta.V152.corollary65`, `lean/MockTheta/LemmaP224.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** 𝒯ψ_r = D_r = x^{1−r}Σ_{t<r}(qx²)ᵗ for every r.
- **Scope:** a field with q ≠ 0 and 1 + q^{n+1} ≠ 0; ψ_r by the recurrence of v203 in y = 1/x.
- **Verdict:** matches.

## v203 Corollary 66

- **Lean:** `MockTheta.V152.corollary66`, `lean/MockTheta/LemmaP221.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** Σ_t (−1)ᵗQ^{t²}(−Q; Q)_{r−1−2t}[r − 1 − t; t]_{Q²} = γ̃_r = Σ_{b<r} Q^{b(2r−1−b)/2}.
- **Scope:** any field, Q = s² for any s.
- **Verdict:** matches.

## v203 Lemma P223

- **Lean:** `MockTheta.V152.lemmaP223`, `lean/MockTheta/LemmaP221.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** the closed form of ψ̃_r satisfies ψ̃₀ = 0, ψ̃₁ = 1 and the recurrence of v202.
- **Scope:** any field with s a unit, in R[x, x⁻¹].
- **Verdict:** matches.

## v203 Lemma P224

- **Lean:** `MockTheta.V152.lemmaP224`, `lean/MockTheta/LemmaP224.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (i) 𝒯W_{j,j′} = I_{j,j′} for all j, j′, and every linear map with this property is 𝒯; (ii) 𝒯(𝒵_qψ) = (1/x + qx)·𝒯ψ.
- **Scope:** a field with q ≠ 0 and 1 + q^{n+1} ≠ 0 (so that c_J is defined); Laurent polynomials in 1/x as polynomials in y = 1/x. (i) is the text's "exactly one linear map".
- **Verdict:** matches.

## v203 Observation M81

- **Lean:** `MockTheta.ZS.observationM81`, `lean/MockTheta/Theorem215.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** h_{κ+2} = (Q² + Q^{κ+2})h_κ.
- **Scope:** as Theorem 215 of v205.
- **Verdict:** matches.

## v205 Corollary 68

- **Lean:** `MockTheta.RS.corollary68` (part "first form"), `MockTheta.RS.corollary68_ii` (part "second form"), `MockTheta.RS.corollary68_whole`, `lean/MockTheta/Corollary68.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ}[h] = Σ_n Q^{n²/2}(b_β(n + r − 1) − b_β(n − r − 1)) = Σ_t Σ_{ε=±1} ε(−1)ᵗQ^{((Pt+εℓ)²−ℓ²)/(2P)+(ℓ−1)/2}(Q^{(Pt+εℓ−r)²/2} − Q^{(Pt+εℓ+r)²/2}) for k ≥ 1, 1 ≤ ℓ ≤ k, every integer r. 𝔑_{r,ρ}[h] (`frakNh`) has the terms s^{(κ²−2κ−(ρ−r)²)/2}X̃_κ(r, ρ)h_κ/(Q)_κ, the v144 form of Q^{−κ/2}Y_κh_κ/(Q)_κ. In the second form I checked the sign: for ε = −1, ⌊(Pt − ℓ − 1)/P⌋ = t − 1, so (−1)^{⌊m/P⌋} = ε(−1)ᵗ; and the exponent of s, ((Pt+εℓ)² − ℓ²)/P + ℓ − 1, is a nonnegative integer (|2ℓ| < P), so the truncation `toNat` does nothing.
- **Scope:** K((s)), Q = s², 2 ≠ 0.
- **Verdict:** matches.

## v205 Lemma P226

- **Lean:** `MockTheta.ZS.lemmaP226` (part "β = −Q^j, t = s"), `lean/MockTheta/Theorem215.lean`; status partial. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** at t = s and β = −Q^j (j ≥ 0): (−Q^jsz)∞(−Q^js/z)∞E(z) = Σ_κ c_{j,κ}s^κH_κ/(Q)_κ with c_{j,κ} = Σ_k Q^{jk+k(k−1)/2+k}(−Q^j)_{κ+k}/(Q)_k; this is the lemma's c_κ(β) at these values ((−β)ᵏ = Q^{jk}, t^{2k} = Qᵏ).
- **Scope:** K[z, z⁻¹][[s]], any field. Formal β and t (the lemma as printed, in ℚ[[Q]][z, z⁻¹, β][[t]]) are not formalised; the case used by Theorem 215 is j = 0.
- **Verdict:** matches in part, as recorded.

## v205 Theorem 215

- **Lean:** `MockTheta.ZS.theorem215` (part "closed form"), `MockTheta.ZS.theorem215_special` (part "special forms"), `MockTheta.ZS.theorem215_whole`, `lean/MockTheta/Theorem215.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** h_κ = 2(Q²; Q²)∞Q^κ(−1; Q)_κ(−Q^{κ+1}; Q²)∞ for κ ≥ 0, with h_κ = s^κCT[Θ·E·H_κ·ϑ] (`hh`); the recurrence and the special forms h₀ = 2(−Q; −Q)∞, h_{2m} = 4Q^{2m}(−Q²; Q²)_{m−1}(−Q; −Q)∞ (m ≥ 1), h_{2m+1} = 4Q^{2m+1}(−Q; Q²)_m(Q⁴; Q⁴)∞.
- **Scope:** K[[s]], Q = s², any field (no 2 ≠ 0, unlike Lemma P135 (ii)).
- **Verdict:** matches.

## v206 Corollary 69

- **Lean:** `MockTheta.V206.corollary69`, `lean/MockTheta/Theorem216.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** A₀ = −2W₂(Q), B₀ = 2L(Q), B₁ = −2W₂ − 2L, A₁ = Q(2 + 2W₂ + 4L), with A_j = Σ_N w_NΩ(N + j), B_j = Σ_N τ_NΩ(N + j) as in the notation of v206.
- **Scope:** K[[Q]], any field; W₂ and L as their q-series (`W2`, `Lq`, as in the notation). The reading rule(W₁) = ½A₀ = −W₂, rule(LL) = −½B₀ = −L is the definition of the rule (v206 §3) applied to these values; S_N is defined by S₀ = 0, S_{N+1} = Q^{N+1}(S_N + 1) (Lemma P202 of v195) in place of the closed form, and Ω(M) for M < 0 by the orientation Ω(M + 1) = Q^{M+1}(Ω(M) + 2) (I checked Ω(−1) = −2, Ω(−2) = −2 − 2Q against the recursion of `Ωneg`).
- **Verdict:** matches.

## v206 Lemma P227

- **Lean:** `MockTheta.V206.lemmaP227`, `lean/MockTheta/Theorem216.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (1 + Q^l)T_l = T_{l−1} − Q^l(Q)_{l−1} for l ≥ 1, and T₀ = −σ*(Q)/2 (as σ* = −2T₀).
- **Scope:** K[[Q]], any field.
- **Verdict:** matches.

## v206 Lemma P228

- **Lean:** `MockTheta.V206.lemmaP228`, `lean/MockTheta/Theorem216.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (1 − a)R(a) = R(aQ²) − aQ/(1 − aQ) for every a in K[[Q]].
- **Scope:** K[[Q]], any field; a formal a is not formalised (the text states the lemma without saying which; the proof of Theorem 216 uses it coefficientwise in a, which `theorem216` replaces by a uniqueness argument).
- **Verdict:** matches.

## v206 Lemma P229

- **Lean:** `MockTheta.V206.lemmaP229`, `lean/MockTheta/Theorem216.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** W₂(Q) = −2R(−1).
- **Scope:** K[[Q]], any field.
- **Verdict:** matches.

## v206 Lemma P230

- **Lean:** `MockTheta.V206.lemmaP230`, `lean/MockTheta/Theorem216.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** for every integer j: (I) B_j + B_{j+1} = A_j; (II) A_{j+1} = Q^{j+1}(2 + B_j − B_{j+1}), multiplied by Q^{max(0,−j−1)}.
- **Scope:** K[[Q]], any field; Ω oriented for M < 0 as above.
- **Verdict:** matches.

## v206 Theorem 216

- **Lean:** `MockTheta.V206.theorem216` (part "Φ(a) = R(a), for every a"), `MockTheta.V206.theorem216_tails` (part "sum of tails"), `MockTheta.V206.theorem216_two_tails` (part "the two sums of tails"), `lean/MockTheta/Theorem216.lean`; status partial. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** Φ(a) = R(a) and R(a) = Σ_l Φ_la^l for every a in K[[Q]]; the sum-of-tails form for every a with 1 − a a unit; the two sums of tails of §0 item 5.
- **Scope:** K[[Q]]; the second sum of tails needs 2 ≠ 0. Not formalised: the identity as power series in a formal a over K[[Q]].
- **Verdict:** matches in part, as recorded.

## v207 Corollary 70

- **Lean:** `MockTheta.V207.corollary70_plus` (part "M₃ = ½𝒩⁺, given (2.16)"), `MockTheta.V207.corollary70_term` (part "M₃ at q = 1/Q, term by term"), `MockTheta.V207.corollary70`, `lean/MockTheta/Theorem217.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** given Lovejoy's (2.16) as a hypothesis (`h216`, the sum over 1 ≤ n, −n < j ≤ n): Σ_{ℤ²} 2w(n, j)(−1)^{n+j+1}q^{3n²−j²} = 4M₃ with 2w = 2, 1, 0 for |j| < |n|, |j| = |n| ≠ 0, otherwise; and the summand of M₃ at q = 1/Q is the summand of −N₃(Q), in any field with qQ = 1, with Theorem 217 for −N₃ = −½𝒩⁻.
- **Scope:** K[[q]], any field; (2.16) is literature in the addendum too ("proved, given …"). The second statement is the termwise reading, which is all the corollary claims.
- **Verdict:** matches.

## v207 Lemma P231

- **Lean:** `MockTheta.V207.lemmaP231_A` (part "A"), `MockTheta.V207.lemmaP231_B` (part "B"), `MockTheta.V207.lemmaP231_C` (part "C"), `MockTheta.V207.lemmaP231_D` (part "D"), `MockTheta.V207.lemmaP231`, `lean/MockTheta/Theorem217.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (A)–(D) for U_n, W_n of the notation (U with the summation index shifted by one, which I checked against the definition); in (D) the negative exponents absorbed: U_{2n} = −2Σ_{j<n} x^{3n²−2n−j²−j}, U_{2n+1} = x^{3n²+n} + 2Σ_{j<n} x^{3n²+n−(j+1)²}.
- **Scope:** any commutative ring. I also checked (D) in this indexing against the definition of U for n ≤ 5 (`psi_star/v208/check_lean_reindex.py`, sympy, exact).
- **Verdict:** matches.

## v207 Lemma P232

- **Lean:** `MockTheta.V207.lemmaP232`, `lean/MockTheta/Theorem217.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** β_n = (x)_n/(x)_{2n}, α₀ = 1, α_n = 2(−1)ⁿx^{n(n+1)/2} − (1 − xⁿ)x^{2n−2}U_{n−1} is a Bailey pair relative to 1.
- **Scope:** any commutative ring with every (x; x)_k a unit; the inversion of Bailey pairs is proved.
- **Verdict:** matches.

## v207 Lemma P233

- **Lean:** `MockTheta.V207.lemmaP233_i` (part "i"), `MockTheta.V207.lemmaP233_ii` (part "ii"), `MockTheta.V207.lemmaP233_iii` (part "iii"), `MockTheta.V207.lemmaP233`, `lean/MockTheta/Theorem217.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (i) Σ_{n≥1}(Q; p)_nQⁿ/((p; p)_n(1 − pⁿ)) = Λ; (ii) Λ + 2Σ(−1)ⁿQ^{n²+2n}/(1 − Q^{2n}) = Σ(−1)^{m+1}Q^{m²}; (iii) the Bailey sum for any pair relative to 1 in base Q² with α₀ = 1. Λ is written as Σ_i [Q^{2i+1}/(1 − Q^{2i+1}) − Q^{2i+2}/(1 − Q^{2i+2})], the notation's Σ(−1)^{m+1}Q^m/(1 − Q^m) grouped in pairs.
- **Scope:** K[[Q]], any field; (iii) without the hypothesis ord α_n → ∞ (not needed), so broader.
- **Verdict:** matches.

## v207 Theorem 217

- **Lean:** `MockTheta.V207.theorem217_first` (part "first form"), `MockTheta.V207.theorem217_second` (part "second form"), `MockTheta.V207.theorem217`, `lean/MockTheta/Theorem217.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** first form as θ = N₃ + Σ_{(a,b)} E_{a,b} with θ = Σ(−1)^{m+1}Q^{m²} and E_{a,b} = (−1)^aQ^{(3a²−b²)/2} on |b| ≤ a − 2, b ≡ a (2); second form Σ_{ℤ²} 2w(n, j)(−1)^{n+j+1}Q^{j²−3n²} = 4N₃ with 2w = 2, 1, 0 for |j| > 3|n|, |j| = 3|n| ≠ 0, otherwise.
- **Scope:** K[[Q]], any field (integer weights, so no 2 ≠ 0).
- **Verdict:** matches.

## v208 Corollary 71

- **Lean:** `MockTheta.V208.corollary71_G0` (part "G₀ over the domain of P236 (i)"), `MockTheta.V208.corollary71_G2` (part "G₂ over the domain of P236 (ii)"), `MockTheta.V208.corollary71_G1` (part "G₁ over the domain of P236 (ii)"), `lean/MockTheta/Theorem218.lean`; status partial. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** −G₀ = Σ x^{−N(γ)} over the domain of Lemma P236 (i); G₂ = Σ x^{(N(γ)−1)/5} and −G₁ = Σ x^{(N(γ)+1)/5} over the domain of Lemma P236 (ii) with N(γ) ≡ 1, resp. 4 (5); γ = m + aφ as (m, a), N = m² + ma − a².
- **Scope:** K[[X]], any field. Not formalised: the passage to ideals (O_K principal, units ±εᵏ), the forms with r(m), the Lambert series and the 5-dissection.
- **Verdict:** matches in part, as recorded.

## v208 Lemma P234

- **Lean:** `MockTheta.V208.lemmaP234_i` (part "i"), `MockTheta.V208.lemmaP234_ii` (part "ii"), `MockTheta.V208.lemmaP234`, `lean/MockTheta/Theorem218.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (i) α₀ = 0, α_n = (1 − x^{2n})U_n, β₀ = 0, β_n = (x)_{n−1}/(x)_{2n−1}, relative to 1; (ii) α_n = (U_{n+1} − x^{2n}U_n)/(1 − x), β_n = (x)_n/(x)_{2n+1}, relative to x.
- **Scope:** any commutative ring with every (x; x)_k a unit; the inversion for general a is proved.
- **Verdict:** matches.

## v208 Lemma P235

- **Lean:** `MockTheta.V208.lemmaP235_i` (part "i"), `MockTheta.V208.lemmaP235_ii` (part "ii"), `MockTheta.V208.lemmaP235`, `lean/MockTheta/Theorem218.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (i) Σ(−1)ⁿx^{n(n+1)/2}(x)_nβ_n = (1 − x)Σ(−1)ⁿx^{n(n+1)/2}α_n for a pair relative to x; (ii) Σ_{n≥1}(−1)ⁿx^{n(n+1)/2}(x)_{n−1}β_n = −α₀𝔇 + Σ_{n≥1}(−1)ⁿx^{n(n+1)/2}α_n/(1 − xⁿ) for a pair relative to 1.
- **Scope:** K[[X]], any field, every Bailey pair of power series (the convergence condition of the text holds X-adically).
- **Verdict:** matches.

## v208 Lemma P236

- **Lean:** `MockTheta.V208.lemmaP236_i` (part "i"), `MockTheta.V208.lemmaP236_ii` (part "ii"), `MockTheta.V208.lemmaP236`, `lean/MockTheta/Theorem218.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** every γ = m + aφ with N(γ) ≠ 0 has exactly one associate ±εʲγ in the domain (i) N < 0, a ≥ 1, −a ≤ b < a (b = 2m + a), and exactly one in the domain (ii) N > 0, c ≥ 1, −c/5 ≤ b < c/5 (c = 2m + a, b = a).
- **Scope:** elements of ℤ[φ] in coordinates; the statement about ideals needs O_K principal with units ±εᵏ (classical, as the addendum says: "proved, from these facts"), not formalised. The whole tag has the hypothesis γ ≠ 0, the parts N(γ) ≠ 0; the same, the norm form being anisotropic.
- **Verdict:** matches.

## v208 Theorem 218

- **Lean:** `MockTheta.V208.theorem218_G2` (part "G₂ with U_n"), `MockTheta.V208.theorem218_G1` (part "G₁ with U_n"), `MockTheta.V208.theorem218_G0` (part "G₀ with U_n"), `MockTheta.V208.theorem218_G2_double` (part "G₂ as a double sum"), `MockTheta.V208.theorem218_G1_double` (part "G₁ as a double sum"), `MockTheta.V208.theorem218_G0_double` (part "G₀ as a double sum"), `MockTheta.V208.theorem218`, `lean/MockTheta/Theorem218.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** G₂, G₁, G₀ with U_n and as double sums with 5n² − b², indexed by m = n − 1 and (n − 1, c), b = n − 1 − 2c. G₀ termwise: −x^{(m+1)²} + (−1)^mx^{C(m+2,2)+2m}U_m, the text's (−1)ⁿx^{n(n+7)/2+1}U_n with n = m (the term n = 0 is U₀ = 0).
- **Scope:** K[[X]], any field. G₀, G₁, G₂ as in the notation of v208 (checked). The termwise forms of G₀ and G₁ in this indexing agree with the series below x⁴⁰ (`psi_star/v208/check_lean_reindex.py`, sympy, exact).
- **Verdict:** matches.

## v209 Lemma P237

- **Lean:** `MockTheta.V209.lemmaP237` (whole) and `lemmaP237_c` ((c)), `lean/MockTheta/LemmaP237c.lean` (`e54f027`, reviewed 16 Dec 2026), with `MockTheta.V209.lemmaP237_e_full` (part "e"), `MockTheta.V209.lemmaP237_e` (part "e, the hypotheses of the criterion"), `MockTheta.V209.lemmaP237_a` (part "a"), `MockTheta.V209.lemmaP237_b` (part "b"), `MockTheta.V209.lemmaP237_d` (part "d"), `lean/MockTheta/LemmaP237e.lean`, `lean/MockTheta/Theorem219.lean`, `lean/MockTheta/Theorem219Analytic.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (a), (b) for Φ̂ of (2.7) along any continuous symmetric path on Q(c) = −1 (`ZPath`), for every x ∈ ℝ² in (a); (d) both displays and the cosine forms, with the formula (S) proved (`ZwegersS.Phihat_S`) rather than quoted; (e) Û_a = U_a for all integers α and odd β, Û_y = U_y, V̂_y = V_y for the odd classes, along the hyperbola c(x) = (sinh x/√p, −cosh x/√p′) from c(−T) to c(T), T = arsinh √p′, with the paper's criterion proved for this path. U, V are the K₀-series of (c) (`Uk`, `Vk`); their weight ρ_A + ρ_A^⊥ is the definition quoted in v95 §1, and `wt_eq` shows it is the weight w of (c) decided by the signs of α = r₁ + r₂, β = r₂ − r₁ and γ, δ (I read the case analysis). The classes: N1 = 2p, N2 = 2p′, so `ev k α β` = (α/(2p), β/(2p′)), `od k j l` = (j/(4p), l/(4p′)), b = (1/(4p), 1/(4p′)), B = diag(2p, −2p′).
- **Scope:** every k ≥ 1 (k = 0 allowed), τ in the upper half-plane; broader than the text in (a) and (e) (all x, all α). (c) in `lemmaP237_c`: with X = 4p·r₁, Y = 4p′·r₂ (`Xr` = 2·N1·r₁, `Yr` = 2·N2·r₂, checked), ρ_A = [p′|X| > p|Y|] + ½[=] and ρ_A^⊥ = [|X| < |Y|] + ½[=] as in the text; Q ≠ 0 on every class (X₀/(4p), Y₀/(4p′)) not in ℤ² (not in ℤ² is ¬(8k + 8 | X₀ ∧ 8k + 4 | Y₀), checked); U, V as the series with the weight w(X, Y); no tie p′|X| = p|Y| for X₀ odd (the text: odd classes, X₀ and Y₀ odd; broader) and for the even classes with β odd, 0 ≤ α ≤ p − 1; |X| = |Y| on an even class only if α ≡ β (2); absolute convergence for v > 0; |U|, |V| ≤ Ce^{−δv} for v ≥ 1; and for the coefficient: at most 4√(8|m|) + 2 lattice points of the support with Q(r) = m, for every x, so a coefficient sum of weights times signs is at most 8√(8|m|) + 4. The regrouping of the series by frequency is not stated; with absolute convergence it is a rearrangement. That the K₀-series is Zwegers' Φ_{x,b} is the definition quoted from the paper (v95 §1), as in the addendum.
- **Verdict:** matches. (Partial until (c) and the whole tag of `e54f027`; the stale sentence in `lemmaP237_d` was fixed in `8f116c0`.)

## v209 Theorem 219

- **Lean:** `MockTheta.V209.theorem219_a` (part "a"), `MockTheta.V209.theorem219_b_full` (part "b"), `MockTheta.V209.theorem219_c_full` (part "c"), `MockTheta.V209.theorem219_d` (part "d"), `MockTheta.V209.theorem219_e` (part "e"), `MockTheta.V209.theorem219`, `MockTheta.V209.theorem219_b` (part "b, the matrices"), `MockTheta.V209.theorem219_c` (part "c, the matrices"), `MockTheta.V209.theorem219_a_hat` (part "a, for Û, V̂"), `MockTheta.V209.theorem219_b_hat` (part "b, the law for Û, V̂"), `MockTheta.V209.theorem219_c_hat` (part "c, the law for Û"), `MockTheta.V209.theorem219_d_hat` (part "d, for Û, V̂"), `lean/MockTheta/LemmaP237e.lean`, `lean/MockTheta/Theorem219.lean`, `lean/MockTheta/Theorem219Analytic.lean`; status proved. (Reviewed 16 Dec 2026, commit `0d25b92`.)
- **Statement:** (a)–(e) for the blocks u_{α,β} = U_a (0 ≤ α ≤ p − 1, β = 2b + 1 ≤ 2k − 1), 𝔳_{j,l} = V_{j,l} − V_{j,2p′−l}, 𝔴_{j,l} = U_{j,l} − (−1)^{(p′−l)/2}U_{j,2p′−l} (j = 2i + 1 ≤ 2p − 1, l = 2t + 1 ≤ 2k − 1; I checked 2p′ − l = 4k − 2t + 1 and (−1)^{(p′−l)/2} = (−1)^{k−t}); the matrices C, C⁻¹, K and S² = 1; the frequencies. Also the same laws for Û, V̂ along any symmetric path (`theorem219_a_hat` …).
- **Scope:** every k, τ in the upper half-plane, with U, V the K₀-series as in Lemma P237. The addendum's "given Lemma P237" is discharged: (a), (b), (d), (e) of the lemma are proved, and (c) enters only as the definition of U, V.
- **Verdict:** matches.

## v189 Lemma P184

- **Lean:** `MockTheta.V189.lemmaP184`, `lean/MockTheta/LemmaP184.lean`; status proved. (Reviewed 16 Dec 2026, commit `e5a6b0b`.)
- **Statement:** g_c(τ) = (2πτ)^{−1/2}·∫_ℝ e^{−u²/(2τ)}/(c·e^{−τ/2+iu}; Q)_∞ du for Re τ > 0, |c| = 1, Q = e^{−2τ}, principal root; and the remark (the integrand at ũ = u + iτ/2 is e^{τ/8}e^{iũ/2}e^{−ũ²/(2τ)}/(ce^{iũ}; Q)_∞), pointwise.
- **Scope:** g_c the series Σ cⁿe^{−τn(n+1)/2}/(Q; Q)_n of the notation of v189; the product as a `tprod`. The remark is stated for the integrands, not as the shifted line integral; with the first statement it is a change of variable.
- **Verdict:** matches.

## v189 Lemma P185

- **Lean:** `MockTheta.V189.lemmaP185_a` (part "a"), `MockTheta.V189.lemmaP185_b` (part "b"), `MockTheta.V189.lemmaP185`, `lean/MockTheta/LemmaP185.lean`; status proved. (Reviewed 16 Dec 2026, commit `e5a6b0b`.)
- **Statement:** (a) (z; Q)_∞ = exp(−Σ_{m≥1} z^m/(m(1 − Q^m))) for |z|, |Q| < 1, and log|1/(z; Q)_∞| ≤ S(t, β) for |z| = e^{−t/2}, Q = e^{−2t+iβ}, S as in the text; (b) for τ ∈ 𝒮 = {t(1 + iσ): |σ| ≤ √15}: the formula with R(z, τ) = Σ z^m r(2mτ)/m, for |z| < 1 as a sum and for |z| ≤ 1, z ≠ 1 as the limit of the partial sums (by summation by parts), and the two bounds with the explicit constant C = 16/3.
- **Scope:** complex z, τ; the identity on |z| = 1 as a product equal to exp(−(…)) with the principal logarithm, which is what the text's log 1/(z; Q)_∞ means there.
- **Verdict:** matches (explicit constants; broader than the text).

## v189 Lemma P187

- **Lean:** `MockTheta.V189.lemmaP187_c` (part "c"), `lean/MockTheta/LemmaP187c.lean`; status partial. (Reviewed 16 Dec 2026, commit `e5a6b0b`.)
- **Statement:** (c) only: for |s| ≤ 1 and real v the three bounds for F = Re Φ₁(v + iL) − s·Im Φ₁(v + iL), Φ₁(iL) = π²/20, Φ₁′(iL) = 0, and Φ₁″(iL) = −(1 + φ/2) as the derivative at iL of the explicit Φ₁′(u) = −u − (i/2)log(1 − e^{iu}) (I checked that this is Φ₁′, and that its derivative at iL is −1 − ½·e^{−L}/(1 − e^{−L}) = −1 − φ/2).
- **Scope:** Φ₁(ũ) = −ũ²/2 + ½Li₂(e^{iũ}). Li₂(1/φ) = π²/10 − L² is proved (`Dilog.lean`), not quoted. (a), (b), (d) not formalised.
- **Verdict:** matches in part, as recorded.

## v189 Lemma P188

- **Lean:** `MockTheta.V189.lemmaP188`, `lean/MockTheta/LemmaP188.lean`; status proved. (Reviewed 16 Dec 2026, commit `e5a6b0b`.)
- **Statement:** Laplace's method with a complex parameter as in the text: for τ → 0 in T, ∫_{−δ}^{δ}A·e^{Ψ/τ}dv = (2πτ/β)^{1/2}(a(0) + O(|τ|)), the root with positive real part.
- **Scope:** Ψ, a : ℂ → ℂ analytic at 0 and continuous on [−δ, δ]. The hypothesis β ≠ 0 is dropped (it follows from the others), so broader. The proof differs from the text's (pointwise comparison on the whole line), which does not change the statement.
- **Verdict:** matches.

## v189 Lemma P189

- **Lean:** `MockTheta.V189.lemmaP189_c` (part "c"), `lean/MockTheta/LemmaP189c.lean`; status partial. (Reviewed 16 Dec 2026, commit `e5a6b0b`.)
- **Statement:** (c) only: g₁(τ) = e^{π²/(20τ)}((2/√5)^{1/2} + ε), |ε| ≤ Ct, for τ = t(1 + iσ), |σ| ≤ 1, 0 < t ≤ t₀ with t₀ = 1/2 explicit.
- **Scope:** g₁ the series of Lemma P184 at c = 1. (a), (b), (d) not formalised.
- **Verdict:** matches in part, as recorded.

## v190 Lemma P190

- **Lean:** `MockTheta.V190.lemmaP190`, `lean/MockTheta/LemmaP190.lean`; status proved. (Reviewed 16 Dec 2026, commit `e5a6b0b`.)
- **Statement:** Laplace's method to every order: ∫A·e^{Ψ/τ} = (2πτ/β)^{1/2}(Σ_{j<J} c_jτ^j + O(|τ|^J)), with c_j the text's sum over p/2 + k − l = j, written over the finite range k ≤ j, l ≤ 2j, p ≤ 6j (the text's own remark that the other terms vanish).
- **Scope:** as Lemma P188; β ≠ 0 not assumed. The truncations of the proof differ from the text's; the statement is the same.
- **Verdict:** matches.

## v190 Lemma P191

- **Lean:** `MockTheta.V190.lemmaP191`, `lean/MockTheta/LemmaP191.lean`; status proved. (Reviewed 16 Dec 2026, commit `e5a6b0b`.)
- **Statement:** log 1/(z; Q)_∞ = Li₂(z)/(2τ) − ½log(1 − z) + Σ_{k=1}^{K−1} B_{2k}(2τ)^{2k−1}Li_{2−2k}(z)/(2k)! + R_K, for |z| < 1 as an identity of `logPoch` and for |z| ≤ 1, z ≠ 1 as a product; |R_K| ≤ C|τ|^{2K−1}/|1 − z|^{2K−1}, hence ≤ C|τ|^{2K−1}/δ₀^{2K−1} when |1 − z| ≥ δ₀. The index j = k − 1 (`bc (j + 1)`, `Lneg (2j)` = Li_{−2j}), checked against the text's k.
- **Scope:** τ ∈ 𝒮 (|σ| ≤ √15), with C depending on K only. Broader than the text: the restriction |τ| ≤ 1/(4K) and δ₀ ≤ 1 are not needed. Li_{−n} is defined as the rational function and shown equal to Σ mⁿz^m for |z| < 1.
- **Verdict:** matches.

## v190 Lemma P192

- **Lean:** `MockTheta.V190.lemmaP192_b` (part "b"), `lean/MockTheta/LemmaP192b.lean`; status partial. (Reviewed 16 Dec 2026, commit `e5a6b0b`.)
- **Statement:** (b) only: g₁(τ) = e^{π²/(20τ)}(2/√5)^{1/2}(Σ_{j<J} a_jτ^j + ε), |ε| ≤ Ct^J (≤ C|τ|^J, so slightly stronger), for |σ| ≤ 1 and 0 < t ≤ 1/2, every J. a_j = c_j/c₀ with the c_j of Lemma P190 for this Ψ and amplitude, a₀ = 1; that is how the text defines them in its proof.
- **Scope:** the identification of the a_j with the recipe (R) of Lemma P193 is not part of P192 and not formalised. (a) not formalised.
- **Verdict:** matches in part, as recorded.

## v210 Lemma P238

- **Lean:** `MockTheta.V210.lemmaP238_b` (part "b"), `MockTheta.V210.lemmaP238_a` (part "a"), `MockTheta.V210.lemmaP238`, `lean/MockTheta/LemmaP238.lean`; status proved. (Reviewed 16 Dec 2026, commit `e5a6b0b`.)
- **Statement:** (a) the product (z; Q)_∞ = exp(−Σ z^m/(m(1 − Q^m))) and log 1/(z; Q)_∞ = Li₂(z)/(2τ) − ½log(1 − z) + ∫₀^∞ e^{−s/τ}ρ̂(z, s) ds for |z| < 1, Re τ > 0, with |ρ̂| ≤ |z|/(6(1 − |z|)) (for every real s, broader); (b) (u, s) ↦ ρ̂(e^{iu}, s) holomorphic on Ω ⊂ ℂ², even in s, bounded on compact subsets.
- **Scope:** ρ̂ as the series of the notation of v210 (`rhoTerm`, checked: 1/(2π²n²)·[y(ze^{is/(πn)}) + y(ze^{−is/(πn)})]). "Analytic" as complex-differentiable on the open set Ω, which in two variables is the same (Hartogs/Osgood, classical; the docstring says so).
- **Verdict:** matches.

## v210 Lemma P239

- **Lean:** `MockTheta.V210.lemmaP239_b` (part "b"), `MockTheta.V210.lemmaP239_a` (part "a"), `MockTheta.V210.lemmaP239`, `lean/MockTheta/LemmaP239.lean`; status proved. (Reviewed 16 Dec 2026, commit `e5a6b0b`.)
- **Statement:** (a) E = Σ_{k≥1}ρ̂^{∗k}/k! holomorphic on Ω, and |E(u, s)| ≤ c·e^{2(c|s|)^{1/2}} when |ρ̂| ≤ c on the segment [0, s] (for all (u, s), broader); (b) for Im u > 0, Re τ > 0: 1/(z; Q)_∞ = (1 − z)^{−1/2}e^{Li₂(z)/(2τ)}[1 + ∫₀^∞ e^{−s/τ}E ds], with the bound exp(|z|/(6(1 − |z|)ϰ)), ϰ = Re(1/τ).
- **Scope:** ρ̂^{∗k} by the recursion of the convolution along the segment (the simplex integral unfolded); principal power (1 − z)^{−1/2}.
- **Verdict:** matches.

## v210 Lemma P241

- **Lean:** `MockTheta.V210.lemmaP241_a` (part "a"), `lean/MockTheta/LemmaP241.lean` (reviewed 16 Dec 2026, commit `e5a6b0b`); `MockTheta.V210.lemmaP241_b` (part "b"), `lean/MockTheta/LemmaP241bFinal.lean` (reviewed 17 Dec 2026, commit `a4d19d9`).
- **Statement:** (a): t·Re(Φ(u)/τ) = (Re Φ + σ·Im Φ)/(1 + σ²) ≤ H(u) = (|Φ| + Re Φ)/2, τ = t(1 + iσ), for every real σ and every u. (b): for u = `uL`, the function of Lemma P240 below, and u₁ = u(𝗌₁), 𝗌₁ = 2^{−1/2} (so 𝗌₁²/2 = σ₁ = ¼, as in the text): `Hyp241b uL`, i.e. H(u₁ + x) ≤ 0.2445 for all x ≥ 0 and Re(Φ(u₁ + x)/τ) ≤ −(Re(u₁ + x))²/(64t) for Re(u₁ + x) ≥ 8, |σ| ≤ λ, t > 0; and |u₁ − (0.53995962 + 0.43208402i)| < 10⁻⁸.
- **Scope:** Φ(u) = −u²/2 + Li₂(e^{iu})/2 with Li₂ the series; in (a) the inequality holds for any complex value in place of Φ(u). (b) is the text's (b) word for word (the fields of `Hyp241b`, compared with the text under Lemma P242), with the point u₁ given as u(𝗌₁) for the Lean function, which is the text's u (see Lemma P240); the proof is not the text's: u₁ is enclosed by f(u₁) = ¼ and a Lipschitz bound for f′ instead of the winding number, H is certified on 1201 cells up to Re(u₁ + x) = 3 (the text: a grid up to 3.5) and beyond by |Li₂(z)| ≤ |z| + |z|²/(4(1 − |z|)) (the text: |δ| ≤ Li₂(e^{−y₁})/2). That u₁ lies on the path of steepest descent is said in the text's proof, not in the statement, and is not formalised.
- **Verdict:** matches; (a) and (b) complete.

## v210 Lemma P242

- **Lean:** `MockTheta.V210.lemmaP242_b` (part "b"), `MockTheta.V210.lemmaP242_a` (part "a"), `lean/MockTheta/LemmaP242.lean`; status proved since commit `149e506`. (Reviewed 16 Dec 2026, commit `de0a786`; updated 20 Dec.)
- **Statement:** (a) 𝔟 analytic and bounded on |σ| ≤ ρ = 0.26, 𝔟(0) = √2·φ^{1/2}(1 + φ/2)^{−1/2}, 𝔟(0)Γ(½)/(2π)^{1/2} = (2/√5)^{1/2}; (b) the Laplace form of g₁ with |ε₁| ≤ Ct·e^{−σ₁ϰ}, |ε₂| ≤ Ct^{−1/2}e^{0.2445/t}, for 0 < t ≤ 1/2 (t₀ explicit), |σ| ≤ √15.
- **Scope:** given the hypotheses `Hyp240` and `Hyp241b`, which are the certified computations of Lemmas P240 (b), (c) and P241 (b), as the text says ("proved, given Lemmas P239, P240, P241"). I compared the hypotheses with the text: `Hyp240` is P240 (b) (u analytic on the disc |𝗌| < (2ρ_G)^{1/2} with values in G, Φ(u(𝗌)) = A₀ − 𝗌²/2, u(0) = u₀, u′(0) > 0), the symmetry only at 𝗌₁ (weaker than the text's for all 𝗌, so the Lean statement is stronger) and P240 (c); `Hyp241b` is P241 (b) word for word. Lemmas P184, P238, P239, P241 (a) are used as formalised. 𝔟 is written in the variable ϑ = y², the same function.
- **Verdict:** matches. The declarations still take `Hyp240 u`, `Hyp241b u` as hypotheses, but both are now proved for the function `uL` of Lemma P240 (`hyp240_uL`, `hyp241b_uL`, as used in `Corollary73Final.lean`), so (a) and (b) hold for it without hypotheses. The docstrings still call the two inputs "certified computations, not formalised"; that is out of date.

## v210 Lemma P243

- **Lean:** `MockTheta.V210.lemmaP243_a` (part "a"), `MockTheta.V210.lemmaP243_b` (part "b"), `lean/MockTheta/LemmaP243.lean`; status proved since commit `149e506`. (Reviewed 16 Dec 2026, commit `7dfe100`; updated 20 Dec.)
- **Statement:** (a) the identity of formal series (2/√5)^{1/2}Σa_jτ^j = (2π)^{−1/2}e^{τ/8}Σ𝔟_jΓ(j + ½)τ^j, coefficientwise as (2/√5)^{1/2}a_j = Σ_{i+m=j} c_i/(8^m m!), c_i = (2π)^{−1/2}𝔟_iΓ(i + ½) (the coefficient of τ^j of the product, checked), and |a_j| ≤ K·j!·ρ^{−j}, ρ = 0.26; (b) the bound for g₁ minus the cut series with 𝔐_J as in the text, σ₁ = 1/4, for 0 < t ≤ 1/2, |σ| ≤ √15, every J ≥ 1, with one constant C for all J.
- **Scope:** a_j are the coefficients of Lemma P192 (b) of v190 as formalised (`aP`), 𝔟_j the Taylor coefficients of 𝔟 of Lemma P242. Given the hypotheses `Hyp240`, `Hyp241b` of Lemma P242 (the certified Lemmas P240 (b), (c), P241 (b); reviewed there), as in the text ("proved, given Lemma P242").
- **Verdict:** matches. As for Lemma P242: the hypotheses `Hyp240`, `Hyp241b` are proved for `uL` (`hyp240_uL`, `hyp241b_uL`), so the statements hold without hypotheses.

## v189 Lemma P186

- **Lean:** `MockTheta.V189.lemmaP186_a` (part "a"), `MockTheta.V189.lemmaP186_b` (part "b"), `MockTheta.V189.lemmaP186_c` (part "c"), `MockTheta.V189.lemmaP186`, `lean/MockTheta/LemmaP186.lean`; status proved. (Reviewed 17 Dec 2026, commit `47e7677`.)
- **Statement:** (a) k ≥ 2: S(t, β) ≤ π²/(12k²t) + C·t^{−1/2}log(1/t); (b) k = 1: S ≤ π²/(6|2t − iβ₀|) + C·t^{−1/2}log(1/t); (c) |𝒪(q)| ≤ 2t^{−1/2}exp(π²/(48t) + C·t^{−1/2}log(1/t)) for λt ≤ |θ| ≤ π − λt; with the Dirichlet data of the text and C = 20 explicit.
- **Scope:** S the majorant of Lemma P185 (a) (`Smaj`, reviewed there); 𝒪(e^{−t+iθ}) = g₁(t − iθ).
- **Verdict:** matches (explicit constant).

## v189 Theorem 195

- **Lean:** `MockTheta.V210.theorem195`, `lean/MockTheta/Theorem195.lean`; status proved. (Reviewed 17 Dec 2026, commit `47e7677`.)
- **Statement:** §0 item 1 of v189 in its three parts: OE(n) = M\*(n) + (−1)ⁿW\*(n) + O(e^{0.912√n}); W\* = C₀n^{−3/4}e^{√(Vn)}cos(√(Vn) + 3π/8) + O(n^{−5/4}e^{√(Vn)}); and the combination. OE is defined as a partition count and its generating function is proved to be 𝒪.
- **Scope:** the O as ∃ C, N; V = Cl₂(π/3) as the Clausen series with V ≤ 1.01496 proved (needed for 0.912).
- **Verdict:** matches.

## v189 Theorem 196

- **Lean:** `MockTheta.V210.theorem196`, `lean/MockTheta/Theorem196.lean`; status proved. (Reviewed 17 Dec 2026, commit `47e7677`.)
- **Statement:** M\*(n) = e^{π√(n/5)}/(2√5·n^{3/4}) + O(n^{−5/4}e^{π√(n/5)}), the text's (1 + O(n^{−1/2})) form.
- **Scope:** the contour moved by a rectangle in place of the text's two rays (same estimates, Lemmas P186 (c), P188, P189 (c), (d)); constants not explicit.
- **Verdict:** matches.

## v190 Lemma P194

- **Lean:** `MockTheta.V210.lemmaP194_b` (part "b"), `MockTheta.V210.lemmaP194_c` (part "c"), `lean/MockTheta/LemmaP194.lean`; status partial. (Reviewed 17 Dec 2026, commit `47e7677`.)
- **Statement:** (b) and (c) only, in a modified form: the integral over the whole segment from t(1 − iλ) to t(1 + iλ) (the text: its upper half Γ⁺; on the lower half |e^{A₁/τ}| ≤ 1) equals 𝔅_j(A₁, n) + O(e^{0.75√(Vn)}) with the constant 4^{j+1} (the text: 0.7421); (c) with 1.054 (the text: 1.0538) and 2^{j+1}. 𝔅_j is the circle integral, which is the text's first form of 𝔅_j.
- **Scope:** (a), the Bessel form of 𝔅_j, is not formalised. The weaker exponents are what the circles through the ends of the segment give; they are still below the exponents the proofs of Theorems 197, 198 need (1 and π/√5).
- **Verdict:** matches in part, as recorded; the formal (b), (c) are slightly weaker than the text's (exponents 0.75, 1.054 in place of 0.7421, 1.0538) and stated for the whole segment, which is the form Theorem 197 uses.

## v190 Theorem 197

- **Lean:** `MockTheta.V210.theorem197`, `lean/MockTheta/Theorem197.lean`; status proved. (Reviewed 17 Dec 2026, commit `47e7677`.)
- **Statement:** §0 item 1 of v190: for every J, |OE(n) − M\*(n) − (−1)ⁿW_J(n)| ≤ C·n^{−3/4−J/2}e^{√(Vn)} for n ≥ N, W_J with the coefficients b_j of Lemma P192 (a) and 𝔅_j the circle integral.
- **Scope:** the Bessel form of 𝔅_j (Lemma P194 (a)) and the identification of the b_j with the recipe (R) are not formalised; with them, this is the text's statement. Proved from the formalised Theorem 195, not assumed.
- **Verdict:** matches.

## v190 Theorem 198

- **Lean:** `MockTheta.V210.theorem198`, `lean/MockTheta/Theorem198.lean`; status proved. (Reviewed 17 Dec 2026, commit `47e7677`.)
- **Statement:** §0 item 2 of v190: for every J ≥ 1, M\*(n) = (2/√5)^{1/2}Σ_{j<J}a_jB_j(A₀, n) + O(n^{−3/4−J/2}e^{π√(n/5)}).
- **Scope:** B_j the circle integral, a_j of Lemma P192 (b); the rectangle in place of the rays as in Theorem 196.
- **Verdict:** matches.

## v210 Corollary 73

- **Lean:** `MockTheta.V210.corollary73_a` (part "a"), `MockTheta.V210.corollary73_b` (part "b"), `MockTheta.V210.corollary73_c` (part "c"), `MockTheta.V210.corollary73_a_OE` (part "a"), `MockTheta.V210.corollary73_b_OE` (part "b"), `MockTheta.V210.corollary73_c_OE` (part "c"), `lean/MockTheta/Corollary73.lean`, `lean/MockTheta/Corollary73OE.lean` (reviewed 17 Dec 2026, commit `47e7677`); `MockTheta.V210.corollary73_a_final`, `corollary73_b_final`, `corollary73_c_final`, `lean/MockTheta/Corollary73Final.lean` (reviewed 17 Dec 2026, commit `a4d19d9`).
- **Statement:** (a), (b), (c) as in the text, with B_j(A, n) the circle integral in (b) (the text writes its Bessel form; they agree by Lemma P194 (a) of v190, not formalised) and the error of (c) written outside the bracket. Three versions: `corollary73_*` with Theorems 195, 197 as hypotheses; `corollary73_*_OE` with them proved, given `Hyp240`, `Hyp241b`; and `corollary73_*_final`, the same statements without hypotheses, obtained by applying `corollary73_*_OE` to `hyp240_uL`, `hyp241b_uL` for one and the same function `uL` (checked: the three proofs are one line each, and the statements are those of `corollary73_*_OE`, reviewed before).
- **Scope:** V as the Clausen series with 1 ≤ V ≤ 1.025 proved, which gives c₁ < 0.994; the coefficients b_j of (b) are those of Lemma P192 (a) of v190 (the identification with the recipe (R) not formalised), a_j those of Lemma P192 (b).
- **Verdict:** matches; without hypotheses since commit `a4d19d9`.

## v210 Theorem 221

- **Lean:** `MockTheta.V210.theorem221`, `lean/MockTheta/Theorem221.lean`; status proved. (Reviewed 17 Dec 2026, commit `47e7677`.)
- **Statement:** M\*(n) = M_{J(n)}(n) + O(n^{3/2}e^{c₁√n}), c₁ = √V/2 + A₀/√V, J(n) = ⌊0.26/t_n⌋, for every V > 0 (broader), with B_j the circle integral.
- **Scope:** given `Hyp240`, `Hyp241b` (the text: given Lemmas P242, P243, which rest on the same two certified lemmas); the decimal c₁ = 0.99355 and the Bessel form are not formalised; n^C is n^{3/2}.
- **Verdict:** matches, given the two certified lemmas.

## v210 Lemma P240

- **Lean:** `MockTheta.V210.lemmaP240` (parts "b", "c"), `lean/MockTheta/LemmaP240Final.lean`; the function `uL = uP Vf Uf` and `hyp240_uL` in `lean/MockTheta/LemmaP241b.lean`. (Reviewed 17 Dec 2026, commits `6ecc6d5`, `a4d19d9`.)
- **Statement:** ∃ u, `Hyp240 u`: u analytic on the disc |𝗌| < (2ρ_G)^{1/2}, ρ_G = 0.27, with values in G = {|Re u| < 0.8, 0.005 < Im u < 1.3}, Φ(u(𝗌)) = A₀ − 𝗌²/2, u(0) = u₀ = i·log φ, u′(0) > 0, u(−𝗌₁) = −\overline{u(𝗌₁)}, and |𝗌|²/2 + π|u(𝗌)| > ρ = 0.26 for |𝗌|²/2 ≤ ρ.
- **Scope:** (b) without the injectivity of 𝗌 on a subdomain of G and without the sign of Re u(𝗌) for real 𝗌; the symmetry at 𝗌₁ only (the fields of `Hyp240`, compared with the text under Lemma P242); (c) without its second sentence (the compact subset of Ω, which Lemma P242 proves from the first); (a) not formalised and not needed. The function is constructed differently: as the limit of a contraction whose conditions are certified on a circle |𝗌| = 12043/16384 > (2ρ_G)^{1/2} (4432 cells) and near u = 0 (298 cells), not by the argument principle. It is the text's u: an analytic u with Φ(u(𝗌)) = A₀ − 𝗌²/2, u(0) = u₀ and u′(0) > 0 is the local inverse of the text's 𝗌 near 0, and by uniqueness of analytic continuation on the disc the two agree. Standard axioms only (as recorded in the commit).
- **Verdict:** matches in part ((b), (c) as used by Lemma P242); with Lemma P241 (b), the two hypotheses of Lemmas P242, P243, Theorem 221 and Corollary 73 are now discharged in Lean for the same function.

## v190 Corollary 50

- **Lean:** `MockTheta.V213.corollary50`, `lean/MockTheta/Corollary75.lean`; status proved. (Reviewed 18 Dec 2026, commit `042db20`.)
- **Statement:** For every J: Σ(−1)ⁿOE(n)e^{−nt} = (2/√3)^{1/2}Re[(1 + i)e^{iV/(2t)}Σ_{j<J} b_jt^j] + O(t^J) and Σ OE(n)e^{−nt} = (2/√5)^{1/2}e^{π²/(20t)}(Σ_{j<J} a_jt^j + O(t^J)).
- **Scope:** The O for 0 < t ≤ 1/20 with one constant (the text: as t → 0+); the sums as `HasSum`; a_j, b_j those of Lemma P192 (`aP`, `bP`).
- **Verdict:** matches.

## v211 Lemma P246

- **Lean:** `MockTheta.V211.lemmaP246_b` (part "b"), `lean/MockTheta/MinusLaplaceB.lean`; status partial. (Reviewed 18 Dec 2026, commit `51cae0b`.)
- **Statement:** (b) only, soft: there are û analytic on |𝗌| < R with Φ̂(û(𝗌)) = A₁ − 𝗌²/2, 0 < r < R and t₀, κ₀ > 0, C with g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}[∫₀^{r²/2} e^{−σ/τ}σ^{−1/2}𝔟_i(σ)dσ + ε], |ε| ≤ C t^{−1}e^{−κ₀ϰ}, for 0 < t ≤ t₀, 0 ≤ σ ≤ √15.
- **Scope:** The text has the explicit ρ_i = 0.28, σ₁ = 0.2 and κ₀ from certified computations (Lemmas P244, P245); here û comes from the holomorphic Morse lemma at the saddle π/3 and r, κ₀, t₀ are only shown to exist. û is the text's inverse u (the same local inverse of 𝗌 at the saddle), so 𝔟_i = e^{−iπ/4}·bB û is the text's 𝔟_i on the smaller disc. The error t^{−1} is the text's t^{−C} with C = 1. (a) (𝔟_i analytic and bounded on |σ| ≤ ρ_i, the value 𝔟_i(0)) is not formalised as such; holomorphy on |σ| < R²/2 is.
- **Verdict:** matches in part, soft form ((b) with existential constants).

## v211 Lemma P247

- **Lean:** `MockTheta.V211.lemmaP247_a` (part "a"), `MockTheta.V211.lemmaP247_b` (part "b"), `lean/MockTheta/MinusP247.lean`; status partial: tagged "a, soft" and "b, soft" since commit `13097e8`. (Reviewed 18 Dec 2026, commit `c369582`.)
- **Statement:** (a) soft: for the 𝔟_i of Lemma P246 (b) (soft), (2/√3)^{1/2}b_j equals the j-th coefficient of (2π)^{−1/2}e^{τ/8}Σ𝔟_{i,j}Γ(j + ½)τ^j, and |b_j| ≤ K·j!·ρ^{−j}. (b) soft: |g_i(τ) − (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J} b_jτ^j| ≤ C t^{−2}|e^{A₁/τ}|(e^{−κ₁ϰ} + J·𝔐_J(ϰ)) for 0 < t ≤ t₀, 0 ≤ σ ≤ √15, J ≥ 1.
- **Scope:** The radius ρ is not explicit (the text: ρ_i = 0.28); t^{−2} for the text's t^{−C}; κ₁ = min(κ₀, σ₁) for the text's κ₀; 𝔐_J as in v210. b_j are the coefficients of Lemma P192 (a) of v190 as formalised.
- **Verdict:** matches, soft form (constants and ρ not explicit). Tagged accordingly since commit `13097e8`, so the status is partial.

## v211 Theorem 222

- **Lean:** `MockTheta.V211.theorem222`, `lean/MockTheta/Theorem222.lean`; status proved. (Reviewed 18 Dec 2026, commit `005ba2d`.)
- **Statement:** There is κ* > 0 such that for every 0 < κ ≤ κ* there are c₂ < √V and C with |W*(n) − W_{J′(n)}(n)| ≤ C·e^{c₂√n}, J′(n) = ⌊κ(4n/V)^{1/2}⌋.
- **Scope:** Soft: κ* = min(ρ/16, 1) with the non-explicit ρ of Lemma P247 (soft), so the range of κ is not the text's κ* = min(0.28/16, 1); c₂ not explicit (nor in the text). B_j the circle integral (the Bessel form not formalised, as in v210).
- **Verdict:** matches, soft form (κ* not explicit).

## v211 Theorem 223

- **Lean:** `MockTheta.V211.theorem223`, `lean/MockTheta/Theorem222.lean`; status proved. (Reviewed 18 Dec 2026, commit `005ba2d`.)
- **Statement:** There is κ* > 0 such that for every 0 < κ ≤ κ* there is c < √V with |OE(n) − M_{J(n)}(n) − (−1)ⁿW_{J′(n)}(n)| ≤ C·e^{c√n}, J(n) = ⌊0.26(4n/V)^{1/2}⌋, J′(n) = ⌊κ(4n/V)^{1/2}⌋.
- **Scope:** Soft as Theorem 222; the series in circle-integral form (the text writes the Bessel form; they agree by Lemma P194 (a) of v190, not formalised); the coefficients are those of the recipe (R), identified with the note's by Theorem 226 (formalised, see below).
- **Verdict:** matches, soft form (κ* not explicit).

## v213 Lemma P251

- **Lean:** `MockTheta.V213.P251.lemmaP251`, `lean/MockTheta/LemmaP251.lean`; status proved. (Reviewed 18 Dec 2026, commit `696943b`.)
- **Statement:** For 0 < w₀ < 1, L = −½log(1 − w₀), s = w₀e^L, y₀ = w₀/(1 − w₀) and every J: g_s(t) = e^{(L² + Li₂(w₀))/(2t)}(1 − w₀)^{1/4}(1 − w₀/2)^{−1/2}(Σ_{j<J} c_j(y₀)t^j + ε), |ε| ≤ Ct^J for 0 < t ≤ 1.
- **Scope:** Parametrised by w₀ ∈ (0, 1) (s = w₀e^L, equivalent to w₀² = s²(1 − w₀)), which covers every s > 0, broader than the text's 0 < s ≤ 1; the O for 0 < t ≤ 1 with one constant. c_j the recipe (R).
- **Verdict:** matches (broader).

## v213 Lemma P252

- **Lean:** `MockTheta.V213.P252.lemmaP252_half` (part "b, the case A = ½, B = ¼"), `lean/MockTheta/LemmaP252f.lean`; status partial. (Reviewed 18 Dec 2026, commit `b860b73`.)
- **Statement:** (b) for A = ½, B = ¼ only: for 0 < w₀ < 1, s = w₀e^L, y = (1 − w₀)/w₀: g_s(h/2) = e^{Ψ*/h}·K·(Σ_{j<J} a_j(½, ¼; y)h^j + ε), |ε| ≤ Ch^J for 0 < h ≤ h₀.
- **Scope:** The constant is kept as K = e^{g(0)}/√D (nonzero), not in the closed form X^B(X + A(1 − X))^{−1/2}; that it agrees with the constant of Lemma P251 is not needed, because Theorem 226 compares the coefficients after dividing by the leading term (the proof of Theorem 226 in Lean uses holomorphy, see there). Only the case needed for Theorem 226; general A, B and part (a) not formalised (part (a) is used inside, `norm_Fq_real_le`).
- **Verdict:** matches in part ((b) at A = ½, B = ¼).

## v213 Lemma P254

- **Lean:** `MockTheta.V213.lemmaP254`, `lean/MockTheta/RecipeS.lean`; status proved. (Reviewed 18 Dec 2026, commit `e5a33da`.)
- **Statement:** a_j(1 − A, ½ − B; −1 − y) = (−1)^j·a_j(A, B; y) for all A, B, y and every j.
- **Scope:** The text assumes A + y ≠ 0; at A + y = 0 both sides are values of the formula with x/0 = 0, so the statement there is a convention, harmless.
- **Verdict:** matches.

## v213 Theorem 226

- **Lean:** `MockTheta.V213.theorem226`, `lean/MockTheta/Theorem226.lean`; status proved. (Reviewed 18 Dec 2026, commit `042db20`.)
- **Statement:** c_j(y₀) = 2^j·a_j(½, ¼; 1/y₀) for every j and every y₀ ≠ 0, −2.
- **Scope:** The text: as rational functions; here as functions on ℂ ∖ {0, −2}, which is the same identity (both sides are rational with poles only there). The continuation is by the identity theorem instead of rational functions. "In particular a_j = α_j, b_j = β_j" is Corollary 75.
- **Verdict:** matches.

## v213 Corollary 75

- **Lean:** `MockTheta.V213.corollary75_a` (part "a"), `MockTheta.V213.corollary75_b` (part "b, for Theorems 197, 198, 221 and Corollary 73"), `MockTheta.V213.corollary75_c` (part "c"), `MockTheta.V213.corollary75_b_soft` (part "b, for Theorems 222 and 223"), `MockTheta.V213.corollary75` (part "the identities a_j = α_j and b_j = β_j"), `lean/MockTheta/Corollary75.lean`, `lean/MockTheta/Corollary75Soft.lean`, `lean/MockTheta/Theorem226.lean`; status partial. (Reviewed 18 Dec 2026, commit `042db20`, `7d3295c`, `042db20`.)
- **Statement:** (a) a_j = α_j and b_j = β_j for every j (`aP = alphaN`, `bP = betaN`), with α_j = 2^j a_j(½, ¼; (√5 − 1)/2), β_j = 2^j a_j(½, ¼; e^{−2πi/3}); (b) Theorems 197, 198 of v190, Theorem 221 and Corollary 73 of v210 (without hypotheses) restated with the series of the note, and Theorems 222, 223 of v211 in their soft forms; (c) Corollary 50 of v190 with α_j, β_j.
- **Scope:** α_j, β_j in the form of v213's notation paragraph (through the recipe (S)), not as the output of `psi_star/v45/formal.py`; the identity of the two is what v213 asserts in that paragraph and was checked numerically there. (b) for Theorems 224, 225 of v212 not formalised (the theorems themselves are not), hence partial.
- **Verdict:** matches in part ((b) without v212).

## v213 Corollary 76

- **Lean:** `MockTheta.V213.corollary76_fields` (part "the fields of α_j and β_j"), `MockTheta.V213.corollary76_full`, `MockTheta.V213.corollary76` (part "the two identities"), `lean/MockTheta/Corollary76.lean`, `lean/MockTheta/Theorem226.lean`; status proved. (Reviewed 18 Dec 2026, commit `46fb8f9`, `042db20`.)
- **Statement:** a_j(½, ¼; −1 − y) = (−1)^j a_j(½, ¼; y); c_j(−y₀/(1 + y₀)) = (−1)^j c_j(y₀) for y₀ ≠ 0, −1, −2; α_j = a_j ∈ ℚ for even j and ∈ ℚ·√5 for odd j, β_j = b_j ∈ ℚ for even j and ∈ ℚ·i√3 for odd j.
- **Scope:** The poles of the second identity left out (the text states it without exceptions, as rational functions). The fields by conjugate pairs (c + er, c − er) instead of Galois conjugation, the same argument.
- **Verdict:** matches.

## v215 Lemma P256

- **Lean:** `MockTheta.V215.lemmaP256_a` (part "a"), `MockTheta.V215.lemmaP256_b` (part "b"), `MockTheta.V215.lemmaP256_c` (part "c"), `MockTheta.V215.lemmaP256_d` (part "d"), `lean/MockTheta/LemmaP256.lean`; status proved since commit `149e506`. (Reviewed 18 Dec 2026, commit `ff90008`.)
- **Statement:** (a) i^{m(m+1)/2} = z^{3m} (m even), z^{m+1} (m odd), z = e^{iπ/4}; (b) 𝒪(ie^{−τ}) = ½[zG_z + G_{z³} − zG_{−z} + G_{−z³}](τ), Re τ > 0; (c) the integral representation of G_c, |c| = 1, and the shifted form; (d) the conjugation identities.
- **Scope:** In (c) the second form is stated as the identity of the integrands under ũ = u + iτ/2 (dũ = du), which gives the text's integral over ℝ + iτ/2. All four parts are formalised; status proved since commit `149e506` (before, partial for want of a whole tag).
- **Verdict:** matches.

## v216 Lemma P261

- **Lean:** `MockTheta.V216.lemmaP261_a` (part "a"), `MockTheta.V216.lemmaP261_b` (part "b"), `MockTheta.V216.lemmaP261_c` (part "c"), `MockTheta.V216.lemmaP261_d` (part "d"), `lean/MockTheta/LemmaP261.lean`; status proved since commit `149e506`. (Reviewed 18 Dec 2026, commit `ff90008`.)
- **Statement:** (a) order 3: ω^{m(m+1)/2} = Σ_k a_kω^{km} and 𝒪(ωe^{−τ}) = Σ_k a_kG^{ω²}_{ω^k}(τ); (b) order 6: the expansion of ζ^{m(m+1)/2}, ζ = e^{iπ/3} = −ω², and 𝒪(ζe^{−τ}) = ½(1 − i)Σa′_kG^ω_{−iω^k} + ½(1 + i)Σa′_kG^ω_{iω^k}; (c) the integral representation of G^ξ_c for a root of unity ξ and |c| = 1; (d) the conjugations.
- **Scope:** (c) for every root of unity ξ (the proof works for |ξ| ≤ 1), the second form as in Lemma P256 (c); (d) for every ζ (the text: ζ = e^{iπ/3}). All four parts formalised; status proved since commit `149e506`.
- **Verdict:** matches.

## v221 Lemma P280

- **Lean:** `MockTheta.V221.lemmaP280`, `lean/MockTheta/LemmaP280.lean`; status proved. (Reviewed 18 Dec 2026, commit `8614be9`.)
- **Statement:** For Re τ > 0, θ₄(ζe^{−τ}) = (π/τ)^{1/2}Σ_j â_je^{−π²j²/(9τ)}, â₀ = −i/√3, |â_j| ≤ 1; for |σ| ≤ √15 and 0 < t ≤ 1/30 the rest after â₀ is at most 3e^{−π²/(144t)}; Σ_{k<6}(−1)^kω^{k²} = 0.
- **Scope:** t₀ = 1/30 explicit (the text: some t₀). "θ₄ is exponentially small at the third roots" is formalised only as the vanishing mean value, as the scope says.
- **Verdict:** matches.

## v224 Lemma P284

- **Lean:** `MockTheta.V224.lemmaP284_a` (part "a"), `MockTheta.V224.lemmaP284_c` (part "c"), `lean/MockTheta/LemmaP284.lean`; status partial. (Reviewed 18 Dec 2026, commit `8614be9`.)
- **Statement:** (a) the term identity (1/q)^{m(m+1)/2}/(q^{−2}; q^{−2})_m = (−1)^m q^{m(m+1)/2}/(q²; q²)_m, for q ≠ 0 with (q²; q²)_m ≠ 0; (c) G(−1; −q) and 𝒪(−q) as combinations of G(±i; q).
- **Scope:** (c) as functions on |q| < 1 (the text: as power series), equivalent. (b), the partition interpretation g(n) = E(n) − O(n), not formalised.
- **Verdict:** matches in part ((a), (c)).

## v231 Theorem 242

- **Lean:** `MockTheta.V231.theorem242`, `lean/MockTheta/Theorem242.lean`; status proved. (Reviewed 18 Dec 2026, commit `18f79be`.)
- **Statement:** For even m there are t₀ > 0 and C such that for every h coprime to m, |z| = 1 and 0 < t ≤ t₀: |F(z; ζe^{−t}) − Σ_{n<m/2} zⁿζ^{n(n+1)/2}(−ζ; ζ)_n| ≤ C·t.
- **Scope:** Word for word; t₀, C chosen before h (the text: depending on m only, which is the same since only h mod m matters).
- **Verdict:** matches.

## v212 Theorem 224

- **Lean:** `MockTheta.V211.theorem224`, `lean/MockTheta/Theorem224.lean`; status proved. (Reviewed 20 Dec 2026, commit `dcd59b6`; earlier review of 18 Dec, commit `0227d2a`, was of the weaker form with exponent 0.994 in `Theorem225.lean`.)
- **Statement:** there are C, N with |W*(n) − W_{J′(n)}(n)| ≤ C·n³·e^{0.9√V√n} for n ≥ N, J′(n) = ⌊√n/4⌋.
- **Scope:** the text's exponent 0.9·√V = 0.9067 and its cut ⌊√n/4⌋ (= ⌊κ/t_n⌋ with κ = √V/8); the text's power n^C is n³ here. W*, W_J and b_j as in Theorem 222 (circle-integral form of B_j). The Morse map is the certified one of `MinusMorseY.lean` (ρ = 0.244, κ₁ ≥ 0.1142) in place of the computer-assisted Lemma P248, which the text cites. C, N not explicit (nor in the text).
- **Verdict:** matches.

## v212 Theorem 225

- **Lean:** `MockTheta.V211.theorem225`, `lean/MockTheta/Theorem225.lean`; status proved. (Reviewed 18 Dec 2026, commit `0227d2a`.)
- **Statement:** |OE(n) − M_{J(n)}(n) − (−1)ⁿW_{J′(n)}(n)| ≤ C·e^{0.994√n} for n ≥ N, with J(n) = ⌊0.26(4n/V)^{1/2}⌋ and J′(n) = ⌊√n/4⌋.
- **Scope:** the cuts are the text's (J(n) is the text's own definition; its ⌊0.5162√n⌋ is the rounded form, as the text says); the exponent 0.994 as in the text. The two series in circle-integral form (the text writes the Bessel form; they agree by Lemma P194 (a) of v190, not formalised); the coefficients those of the recipe (R), equal to α_j, β_j of the note by Theorem 226 (formalised, reviewed 18 Dec). Proof: `corollary73_a_final` and `wstar_cut`, so no hypotheses.
- **Verdict:** matches.

## v239 Lemma P321

- **Lean:** `MockTheta.V239.criterion`, `lean/MockTheta/IrrCriterion.lean` (part (c)); `MockTheta.V239.cyc_pow_dvd_Ap_Bp`, `lean/MockTheta/IrrPade.lean` (part (a) at δ = 1, a = 0); `MockTheta.V239.cyc_pow_dvd_A2_B2`, `lean/MockTheta/IrrPade2.lean` (part (a) at δ = 2, a = 0); `MockTheta.V239.cyc_pow_dvd_AA_BA`, `lean/MockTheta/IrrPadeA.lean` (part (a) at δ = 2, a = −q^s); `MockTheta.V239.abs_logb_cyc_prod_le`, `lean/MockTheta/IrrLemmas239.lean` (part (b), commit `e92aa5f`). (Part (c) reviewed 20 Dec 2026 at commit `b18afa8`; part (a) at δ = 1 at commit `e56e285`, at δ = 2, a = 0 at commit `b0e06dd`, at a = −q^s at commit `36af2ee`.)
- **Statement:** (c) if a_M → ∞, a_{M+1} ≤ (1 + ε)a_M eventually for every ε > 0, (P_M, Q_M) ∈ ℤ² with 𝓛_M = Q_Mξ − P_M ≠ 0 eventually, |Q_M| ≤ e^{(α+ε)a_M} and e^{−(β+ε)a_M} ≤ |𝓛_M| ≤ e^{−(β−ε)a_M} eventually for every ε > 0, with α ≥ 0, β > 0, then ξ is irrational and μ(ξ) ≤ 1 + α/β, where μ(ξ) ≤ m means: for every ε > 0, |ξ − p/q| ≥ q^{−(m+ε)} for all p and all large q. (a) For d ≥ 1 and N ≤ min(⌊k/d⌋, ⌊(M+1)/d⌋ + ⌊M/d⌋), Φ_d^N divides B_{M,k} = Q_M(z_k)V_k and A_{M,k} = W_kP_M(z_k) − Q_M(z_k)U_k in ℤ[X], with W, U, V by the recursion of §2 at δ = 1 (W_{i+1} = X^{i+2}W_i, U_{i+1} = W_i − (1 − X^{i+1})U_i, V_{i+1} = −(1 − X^{i+1})V_i), z_k = X^{k+1}, and Q_M, P_M the Padé pair of Lemma P320 at a = 0, Q = X. At δ = 2: for odd d and N ≤ min(⌊(2k + d − 1)/(2d)⌋, ⌊(M+1)/d⌋ + ⌊M/d⌋), Φ_d^N divides B_{M,k} and A_{M,k} built the same way with Q = X², z_i = X^{2i+1} (W_{i+1} = X^{2i+3}W_i, U_{i+1} = W_i − (1 − X^{2i+1})U_i, V_{i+1} = −(1 − X^{2i+1})V_i). (b) for every natural b ≥ 2 and g = ∏_{d∈S} Φ_d^{n_d} (S finite): |log_b |g(b)| − deg g| ≤ C_b Σ n_d, with C_b = Σ_{m≥1} |log_b(1 − b^{−m})| (the m = 0 term of the Lean tsum is log_b 0 = 0; its summability is proved, `summable_log_one_sub`). At a = −q^s (s ≥ 2): the same divisibility for odd d, with b = −X^{s−2} and W_{i+1} = (b − z_{i+1})W_i, the recursion of §2 for a = −q^s.
- **Scope:** (c): the text's limit hypotheses written as eventual bounds for each ε (equivalent, since α ≥ 0 makes log max(1, |q_M|) and log|q_M| interchangeable in the bound); only the upper half of a_M/a_{M−1} → 1 is assumed, so the Lean statement is slightly stronger. (a): only a = 0, at δ = 1 (Euler's product), where ν_d(k) = ⌊k/d⌋, and at δ = 2 (σ*), where ⌊(2k + d − 1)/(2d)⌋ = ⌊k/d + ½⌋ = ν_d(k) for odd d (2k + d is odd, so never a multiple of 2d) and equals #{0 ≤ i < k : d | 2i + 1}; divisibility by Φ_d^N for every N ≤ N_d is the same as by Φ_d^{N_d}. At a = −q^s the Lean statement allows every s ≥ 2 (v239: s ≥ 3). (b) as in v239.
- **Verdict:** matches (parts (b), (c), and (a) in all three cases δ = 1, a = 0; δ = 2, a = 0; δ = 2, a = −q^s).

## v239 Lemma P322

- **Lean:** `MockTheta.V239.natDegree_pA_le`, `lean/MockTheta/IrrMaassDegree.lean` (part (a)); `MockTheta.V239.g0_dvd_AA_BA`, `lean/MockTheta/IrrMaassWindow.lean` (part (b), divisibility); `MockTheta.V239.isCoprime_g0_gM2`, `lean/MockTheta/IrrMaass.lean` (part (b), coprimality). (Reviewed 20 Dec 2026, commit `36af2ee`; the coprimality at commit `e92aa5f`.)
- **Statement:** (a) at Q = X², a = −X^s, s ≥ 3, 0 ≤ m ≤ M: deg p_m ≤ 4M² + 2(s − 1)M − m(m + s − 1). (b) for s ∈ {3, 4}: g_M^{(0)} = ∏_{1≤p≤M, p ≡ s (mod 2)} Φ_{2p}^{n₀(p)}, n₀(p) = max(⌊M/p⌋, ⌊2M/p⌋ − 2), divides A_{M,M} and B_{M,M} in ℤ[X]; and g_M^{(0)} is coprime over ℚ to gM2(M, M) = ∏_{d ≤ M odd} Φ_d^{min(ν_d(M), 2⌊M/d⌋)}.
- **Scope:** (a): the degree bound on p_m, for every s ≥ 3 (v239: s ∈ {3, 4}); the consequence deg B_{M,M}, deg A_{M,M} ≤ D_s(M) is used in the assembly of Theorem 254, not stated separately; the proof differs from v239's (q-adic divisibility plus a mirror symmetry). (b): the divisibility of A_{M,M} and B_{M,M}, which is what Theorem 254 uses; that g_M^{(0)} divides every e_j and p_m is not stated. The coprimality is stated for the odd divisor gM2(M, M) that the Lean proof of Theorem 254 uses, which runs over d ≤ M with exponent min(ν_d(M), 2⌊M/d⌋), a divisor of v239's g_M^{(1)} (d ≤ 2M + 1, exponent min(ν_d, ⌊(M+1)/d⌋ + ⌊M/d⌋)); for coprimality this makes no difference (all indices odd against all even), and the degrees differ by O(M), which does not change the exponent. g_M^{(0)} is v239's: odd r ≤ M for s = 3, even e with 2 ≤ e ≤ M for s = 4, and ⌊2M/p⌋ − 2 truncated at 0 changes nothing inside the max.
- **Verdict:** matches ((a), and in (b) the divisibility of A_{M,M}, B_{M,M} and the coprimality).

## v239 Theorem 254

- **Lean:** `MockTheta.V239.theorem254`, `lean/MockTheta/IrrMaass.lean`. (Reviewed 20 Dec 2026, commit `36af2ee`.)
- **Statement:** for every integer b ≥ 2, W₂(1/b) and L(1/b) are irrational and μ ≤ 54π²/(21π² − 134) for both, where W₂(q) = Σ_{n≥1} (−1; q²)_n (−q)ⁿ/(q; q²)_n and L(q) = Σ_{n≥1} (q²; q²)_{n−1} qⁿ/(−q²; q²)_n (`W2s`, `Ls` in `IrrMaassDefs.lean`, real tsums), and μ(ξ) ≤ m in the sense of `IrrExpLe`.
- **Scope:** as in v239: b ≥ 2 (v243's negative bases are not included here), the definitions of v206 as quoted in v239 §1, and the bound of v239 (v240 later lowers it to 6.5585…, not formalised). (The docstring first printed the value as 3.5807…; corrected to 7.2747… at commit `8307996`.)
- **Verdict:** matches.

## v239 Theorem 252

- **Lean:** `MockTheta.V239.theorem252`, `lean/MockTheta/IrrSigma.lean`. (Reviewed 20 Dec 2026, commit `b0e06dd`.)
- **Statement:** for every integer b with |b| ≥ 2, σ*(1/b) is irrational and μ(σ*(1/b)) ≤ 1025π²/(525π² − 1622), where σ*(q) = 2 Σ_{n≥1} (−1)ⁿ q^{n²}/(q; q²)_n (`sigmaStar` in `IrrSigmaSeries.lean`, a real tsum with (q; q²)_n = ∏_{i<n}(1 − q^{2i+1})), and μ(ξ) ≤ m in the sense of `IrrExpLe`: for every ε > 0, |ξ − p/q| ≥ q^{−(m+ε)} for all integers p and all large natural q.
- **Scope:** v239 states the theorem for b ≥ 2; the negative bases b ≤ −2 are added by v243 (Theorem 261 (f)). The Lean statement covers both, so it is the v239 statement together with its v243 extension. The definition of σ* is that of v239 §1 (and v101); since the conclusion includes irrationality, a non-summable tsum (value 0) could not satisfy it, so the statement is not vacuous.
- **Verdict:** matches (with the extension of v243).

## v239 Theorem 253

- **Lean:** `MockTheta.V239.theorem253`, `lean/MockTheta/IrrEuler.lean`. (Reviewed 20 Dec 2026 at commit `e56e285` for b ≥ 2; updated at commit `d22ee11`, now for every integer b with |b| ≥ 2.)
- **Statement:** for every integer b with |b| ≥ 2 there is a real ξ_E that is the limit of the partial products ∏_{n<N}(1 − b^{−(n+1)}), is irrational, and satisfies μ(ξ_E) ≤ 41π²/(21π² − 30), with μ(ξ) ≤ m in the sense of `IrrExpLe`: for every ε > 0, |ξ − p/q| ≥ q^{−(m+ε)} for all integers p and all large natural q.
- **Scope:** v239 states the theorem for b ≥ 2; the negative bases b ≤ −2 are added by v243 (Theorem 261 (f)), and the Hexagon paper states both signs. The Lean statement covers both, so it is the v239 statement together with its v243 extension. The value (1/b; 1/b)_∞ is given as the limit of the partial products. Only the standard axioms (propext, Classical.choice, Quot.sound).
- **Verdict:** matches (with the extension of v243).

## v239 Lemma P320

- **Lean:** `MockTheta.V239.Gser_func`, `lean/MockTheta/IrrLemmas239.lean` (part (a)); `MockTheta.V239.Sc_eq`, `lean/MockTheta/IrrQBin.lean` (part (b) at a = 0); `MockTheta.V239.rA_eq`, `lean/MockTheta/IrrPadeA.lean` (part (b) for general a). (`Sc_eq` reviewed 20 Dec 2026 at commit `b18afa8`; `rA_eq` at commit `36af2ee`; `Gser_func` at commit `e92aa5f`.)
- **Statement:** `Gser_func`: over any field K with Q ≠ 0 and 1 − aQ^i ≠ 0 for all i, the formal power series G_a(z; Q) = Σ (Q; Q)_n/(a; Q)_n zⁿ satisfies (1 − z)G_a(z; Q) = (1 − a/Q) + (a/Q − Qz)G_a(Qz; Q). `Sc_eq`: in every commutative ring, with e_j = (−1)^j x^{C(j,2)} [M; j]_x (x^{M+2−j}; x)_j, the coefficient Σ_{j≤M} e_j (x; x)_{m−j} of z^m in Q_M(z)G_0(z; x) is 0 for M < m ≤ 2M and equals x^{M(M+1)}(x; x)_{m−M}(x^{m−2M}; x)_M for m ≥ 2M + 1. `rA_eq`: in every commutative ring, for a = Qb and m ≥ M, Σ_{j≤M} ê_j (Q; Q)_{m−j} (aQ^M; Q)_{M−j} (aQ^{m−j}; Q)_j = (b; Q)_M · Sc_M(m), with ê_j the a = 0 coefficient above; the left side is (aQ^M; Q)_{m−M}·r_m, since e_j = ê_j (a; Q)_{2M−j}, c_n = (Q; Q)_n/(a; Q)_n and (a; Q)_{2M−j}(a; Q)_m/((a; Q)_{m−j}(a; Q)_M) = (aQ^M; Q)_{M−j}(aQ^{m−j}; Q)_j.
- **Scope:** with (b; Q)_M = Q^{−1}(Q − a)(a; Q)_{M−1} and (Q^{m−2M}; Q)_M = (Q; Q)_{m−M−1}/(Q; Q)_{m−2M−1} this is v239's r_m of (b), multiplied by (aQ^M; Q)_{m−M} so that it is a statement about polynomials (the division is made where it is used). The proof is by a q-difference equation in b, not by q-Pfaff–Saalschütz. Part (a) is stated over any field where the denominators do not vanish, which contains v239's setting ℚ(a, Q). The coefficients m ≤ M (which define P_M) need no statement of their own.
- **Verdict:** matches (parts (a) and (b)).

## v240 Lemma P323

- **Lean:** `MockTheta.V239.Hser_func` (part "a, the q-difference equation") and `rH_eq` (part "a"), `lean/MockTheta/IrrMockPade.lean`; `natDegree_AH_le` (part "b1, degrees"), `lean/MockTheta/IrrMockDegree.lean`; `irr_of_H` (part "b1"), `lean/MockTheta/IrrMockThm.lean`; `lemmaP323b` (part "b"), `lean/MockTheta/IrrMockThm255.lean`; `AH_BH_eq_zero_quasi` (part "b2"), `lean/MockTheta/IrrMockB2.lean`. (Reviewed 20 Dec 2026, commits `559d4e7`, `568951c`, `7ec699f`.)
- **Statement:** (a) over any commutative ring, (1 − z)H_u(z; Q) = 1 − uzH_u(Qz; Q) as formal power series, and for m > M the coefficient r_m = Σ_{j≤M} e_j (u; Q)_{m−j} of z^m in Q_M H_u is 0 for m ≤ 2M and u^M Q^{M²}(Q^{m−2M}; Q)_M (u; Q)_{m−M} for m ≥ 2M + 1, with e_j = (−1)^j Q^{C(j,2)}[M; j]_Q (uQ^{M+1−j}; Q)_j and p_m = Σ_{j≤m} e_j (u; Q)_{m−j} as in v240. (b) `lemmaP323b`, at Q = q², u₀ = ±q^{u_p}, z₀ = ±q^{z_p}, u_p, z_p ∈ {1, 2}, M ≥ 1: deg A_{M,M}, deg B_{M,M} ≤ D(M) = 5M² + (2u_p + 2z_p − 1)M; for every real x ∈ (0, ½], B ξ − A = W_M R_M(q^{2M}z₀) at q = x with |B| ≤ 4096(M + 1) and x^{E(M)}/64 ≤ |W_M R_M| ≤ 64x^{E(M)}, E(M) = 7M² + (2u_p + 3z_p + 1)M + z_p; and Φ_d^{⌊M/p⌋} divides A_{M,M} and B_{M,M} whenever d | 2p and Φ_d | (z₀; q²)_p. `AH_BH_eq_zero_quasi` is (b2) over any commutative ring (ε^N = 0, ε | Q^p − 1, ε | (z₀; Q)_p, u, z₀ units ⇒ A = B = 0 for N ≤ ⌊M/p⌋), of which the ℤ[q] statement is the case ℤ[q]/(Φ_d^N).
- **Scope:** W, U, V, A, B are those of v240 (W_{i+1} = u₀q^{2i}z₀W_i, U_{i+1} = W_i − (1 − q^{2i}z₀)U_i, V_{i+1} = −(1 − q^{2i}z₀)V_i). The sizes of (b1) are stated with explicit constants, uniformly in x ∈ (0, ½], which is stronger than O_b(M) and Θ_b(b^{−E}) at x = 1/b. `irr_of_H` is the assembly of the irrationality criterion for ξ = H_{u₀}(z₀; q²) with a given family of monic divisors; it is a consequence of (b1) and Lemma P321 (c) of v239, not a statement of the lemma, so its tag "b1" is generous but harmless (the part is carried by `lemmaP323b` and `natDegree_AH_le`).
- **Verdict:** matches ((a), (b1), (b2)).

## v240 Lemma P324

- **Lean:** `MockTheta.V239.g0s_dvd_eA` and `g0s_dvd_pA`, `lean/MockTheta/IrrMaassSharp.lean`. (Reviewed 20 Dec 2026, commit `bb0a23f`.)
- **Statement:** for s ∈ {3, 4}, the sharp window divisor g_M^{(0,♯)} = ∏_{1≤p≤M, p ≡ s (mod 2)} Φ_{2p}^{n₀^♯(p)}, n₀^♯(p) = max(⌊M/p⌋, ⌊2M/p⌋ − 1), divides every e_j (j ≤ M) and every p_m (m ≤ M) of the Padé approximant at Q = X², a = −X^s, in ℤ[X].
- **Scope:** the divisor is v240's (odd r ≤ M for s = 3, even e with 2 ≤ e ≤ M for s = 4). The consequences "hence divides B_{M,M} and A_{M,M}" and "coprime to g_M^{(1)}" are not stated as separate declarations; they are immediate (B, A are combinations of the e_j, p_m with polynomial coefficients; even against odd cyclotomic indices) and are used inside the proof of Theorem 257.
- **Verdict:** matches.

## v240 Theorem 255

- **Lean:** `MockTheta.V239.theorem255`, `lean/MockTheta/IrrMockThm255.lean`. (Reviewed 20 Dec 2026, commit `7ec699f`.)
- **Statement:** for every integer b ≥ 2, the six values ψ(±1/b), φ(±1/b), ν(±1/b) are irrational with μ ≤ 3, where ψ(q) = Σ_{n≥1} q^{n²}/(q; q²)_n, φ(q) = Σ_{n≥0} q^{n²}/(−q²; q²)_n, ν(q) = Σ_{n≥0} q^{n(n+1)}/(−q; q²)_{n+1} (`psi3`, `phi3`, `nu3` in `IrrMockDefs.lean`, real tsums), and μ in the sense of `IrrExpLe`.
- **Scope:** the definitions are those of v240 §1; b ≥ 2 as in v240 (the bases q = ±1/b are both covered, as the theorem states). Since irrationality is part of the conclusion, a non-summable tsum could not satisfy it.
- **Verdict:** matches.

## v240 Theorem 256

- **Lean:** `MockTheta.V239.theorem256`, `lean/MockTheta/IrrMockThm.lean`. (Reviewed 20 Dec 2026, commit `568951c`.)
- **Statement:** for every integer b ≥ 2, Ψ₃(1/b) = Σ_{k≥0} (−1)^k (b^{−k(3k+2)} + b^{−(k+1)(3k+1)}) (`Psi3`) is irrational and μ(Ψ₃(1/b)) ≤ 7/3.
- **Scope:** the first of v240's three forms of Ψ₃ is the definition; the other two are used in the proof. As in v240.
- **Verdict:** matches.

## v240 Theorem 257

- **Lean:** `MockTheta.V239.theorem257`, `lean/MockTheta/IrrMaassSharpThm.lean`. (Reviewed 20 Dec 2026, commit `bb0a23f`.)
- **Statement:** for every integer b ≥ 2, W₂(1/b) and L(1/b) (`W2s`, `Ls`, as in Theorem 254 of v239) are irrational with μ ≤ 18π²/(7(π² − 6)) = 6.5585….
- **Scope:** as in v240; the improvement 6.5038… of v243 (Theorem 261, κ ≠ 1) is not formalised.
- **Verdict:** matches.

## v243 Lemma P328

- **Lean:** `MockTheta.V239.lemmaP328a2` (part "a2"), `lean/MockTheta/IrrV243.lean`; status partial. (Reviewed 20 Dec 2026, commit `dabde84`.)
- **Statement:** (a2) for every integer b with |b| ≥ 2 there is C > 0 with |log_{|b|}|Φ_d(b)| − φ(d)| ≤ C for every d ≥ 1.
- **Scope:** (a2) as in v243. (a1) (the criterion over ℤ[ω₃]), (b), (b1), (b2) and (c) are not formalised.
- **Verdict:** matches (part (a2)).

## v243 Theorem 261

- **Lean:** `MockTheta.V243.theorem261a`–`theorem261d` (`lean/MockTheta/IrrV243Thm261.lean`) and `theorem261e_abs` (`IrrV243MaassNeg.lean`) for the bounds; `kap243_thm261a`–`kap243_thm261e` (`IrrV243Kappa.lean`) for the optimisation over κ; the steps of (e) separately (`mk243_g_dvd`, `mk243_natDegree_BA_le`, `mk243_natDegree_AA_le`, `mk243_WA_RA_bounds`, `mk243_abs_BA_le`, `mk243_irr_of_GA`); `theorem256_neg` for the negative bases of (d). (Reviewed 21 Dec 2026, commit `665609a`.)
- **Statement:** for every integer b with |b| ≥ 2:
  - (a) (1/b; 1/b)_∞ is irrational with μ ≤ 41π²/(21π² − 30);
  - (b) σ*(1/b) with μ ≤ 1025π²/(525π² − 1622);
  - (c) ψ, φ, ν at 1/b with μ ≤ 3;
  - (d) Ψ₃(1/b) with μ ≤ 7/3;
  - (e) W₂(1/b), L(1/b) with μ ≤ 4π²/(5π² + 8 − √((π² + 8)(35π² + 96)/3)).

  In each part, μ(κ) = E(κ)/β(κ) has its unique minimum over {κ > 0, β(κ) > 0} at κ* = 3/2, 3/2, 1, 1 and (−1 + √((35π² + 96)/(3(π² + 8))))/2 respectively, with the stated value there.
- **Scope:** E, D and C are defined as in v243. For C, the Lean side takes the closed forms the addendum derives: C₁(κ) = (3/π²)Σ_{m≥1} min(⌈m/2⌉⁻², κ²m⁻²) (`kap243_C1`, with `kap243_ceil m` = ⌈(m+1)/2⌉), C₂ = (2/π²)Σ x_m⁻², C = min(1, κ)²/3 in (c), and C₀ + C₂ with C₀ = 4/3 − 8/π² in (e). The step from the counts N_d to these series (the density of Σφ(d)) is the addendum's derivation; the Lean statement starts from the series. So the optimality statements are about the same functions μ(κ) as in v243. The irrationality bounds are proved for the constructions at κ*.
- **Verdict:** matches.

## v243 Theorem 262

- **Lean:** `MockTheta.V243.theorem262` (`lean/MockTheta/IrrV243Cor105.lean`), from `theorem262_f_ω` (`IrrV243Thm262.lean`) and `theorem262_χ_ρ` (`IrrV243Thm262Chi.lean`); the steps of the proof are tagged separately: Step 1 (`mtf_eq`, `mtω_eq`, `mtχ_eq`, `mtρ_eq`), the window divisors and their degrees for f, ω (`gF_dvd_apoch`, `gZp_dvd_apoch_w`, `gF_dvd_BF_AF`, `gZp_dvd_BF_AF`, `tendsto_gF`), the divisors and degrees for χ, ρ (`gχ_dvd_BA`, `gρ_dvd_BA`, `tendsto_gχ0`, …, `tendsto_gρ`). (Reviewed 21 Dec 2026, commit `665609a`.)
- **Statement:** for every integer b with |b| ≥ 2, f(1/b), ω(1/b) are irrational with μ ≤ 3, and χ(1/b), ρ(1/b) are irrational with μ ≤ 168/53. The definitions `mtf`, `mtω`, `mtχ`, `mtρ` are v243's four series (`apoch c Q 0 n` = (c; Q)_n); μ in the sense of `IrrExpLe`.
- **Scope:** as in v243; b negative is included, so both ±1/b are covered. The steps:
  - Step 1 is proved for real |q| ≤ ½, where v243 states it for |q| < 1; that is all the theorem uses (q = 1/b).
  - The degree limits are those of v243 (1/24, 1/16, 1/12, 1/8, 5/48, 5/24 for χ, ρ; 1/6 for f).
  - One difference inside the proof: for χ the Lean side uses the approximant with k = M + 1 (`gχ_dvd_BA` divides B_{M,M+1}, A_{M,M+1}), where v243 writes B_{M,M}, A_{M,M}. This does not touch the statement: the exponent 168/53 comes out the same (`theorem262_χ_ρ`).
- **Verdict:** matches.

## v243 Corollary 105

- **Lean:** `MockTheta.V243.corollary105`, `lean/MockTheta/IrrV243Cor105.lean`. (Reviewed 21 Dec 2026, commit `665609a`.)
- **Statement:** for every integer b with |b| ≥ 2, all seven third-order mock theta functions f, φ, ψ, ν, ω, χ, ρ at 1/b are irrational, μ ≤ 3 for f, φ, ψ, ν, ω and μ ≤ 168/53 for χ, ρ (`phi3`, `psi3`, `nu3` as in the v240 Theorem 255 entry).
- **Scope:** as in v243. The comparison with Matala-aho–Väänänen in the addendum is a remark, not part of the statement.
- **Verdict:** matches.

## v249 Theorem 273

- **Lean:** `MockTheta.BlrRoots.theorem273`, `lean/MockTheta/BlrRoots.lean`. (Reviewed 21 Dec 2026, commit `665609a`.)
- **Statement:** for every M ≥ 0, (a) Σ_{n<M} (q)_n(q^{n+1}h_n − q^{−n(n+1)}) = −(q)_M Σ_{j<M} q^{−j(j+1)}H_{M−1−j}(q^{−j}); (b) Σ_{n=1}^{M} (q)_{n−1}(qⁿh_n − q^{−n²}) = 1 − (q)_M Σ_{j≤M} q^{−j²}H_{M−j}(q^{−j}), with H the Rogers–Szegő polynomial (`blc_H`) and h_n = H_n(1).
- **Scope:** in every commutative ring with q·q⁻¹ = 1 (`qi`), which contains ℤ[q, q⁻¹]; (b) with the index shifted n ↦ n + 1. Broader than the addendum's ℤ[q, q⁻¹].
- **Verdict:** matches.

## v249 Corollary 113

- **Lean:** `MockTheta.BlrRoots.corollary113`, `lean/MockTheta/BlrRoots.lean`. (Reviewed 21 Dec 2026, commit `665609a`.)
- **Statement:** (i) for ζ in a field with 2 ≠ 0, ζ^N = 1, N ≥ 1 and every L ≥ N: F₁(ζ⁻¹) = −2P₁(ζ) and F₃(ζ⁻¹) = 2P₃(ζ), all four sums truncated at L, and the truncations do not depend on L ≥ N; (ii) in ℤ[q, q⁻¹], for every M ≤ L, (q)_M divides Σ_{n<L} (q)_n(q^{n+1}h_n − q^{−n(n+1)}) and Σ_{n=1}^{L} (q)_{n−1}(qⁿh_n − q^{−n²}) − 1.
- **Scope:** P₁ = −½Σ(ζ)_nζ^{n+1}h_n(ζ) and P₃ = ½(1 − Σ_{n≥1}(ζ)_{n−1}ζⁿh_n(ζ)) are v249's definitions (§1). ζ need not be primitive. The Habiro-ring form is stated, as the docstring says, through its defining congruences modulo every (q)_M. That is what "equality in the completion" means.
- **Verdict:** matches.

## v250 Lemma P338

- **Lean:** `MockTheta.BlrRoots.lemmaP338`, `lean/MockTheta/BlrRoots.lean`. (Reviewed 21 Dec 2026, commit `665609a`.)
- **Statement:** (1) S₁(0, M) = 1 − (q)_M and S₁(i, M) = (1 − qⁱ)q^{−2i}S₁(i − 1, M) − (q)_M q^{−i}[M; i] for i ≥ 1; (2) S₁(i, M) = (q)_i q^{−i(i+1)} − (q)_M R₁(i, M); (3) S₂(i, M) = qⁱS₁(i, M) + S₁(i − 1, M) = (q)_{i−1}q^{−i²} − (q)_M R₂(i, M) for i ≥ 1; S₁, S₂, R₁, R₂ as in v250.
- **Scope:** in every commutative ring with q·q⁻¹ = 1, and for every i (the addendum's 0 ≤ i ≤ M is not needed: S₁(i, M) = 0 for i ≥ M from [n; i] = 0, which also gives the addendum's convention S₁(M, M) = 0). Broader.
- **Verdict:** matches.

## v250 Theorem 274

- **Lean:** `MockTheta.BlrRoots.theorem274`, `lean/MockTheta/BlrRoots.lean`. (Reviewed 21 Dec 2026, commit `665609a`.)
- **Statement:** (1) the two expansions of Σ_{n<M} (q)_n q^{n+1}H_n(x) and Σ_{n=1}^{M} (q)_{n−1}qⁿH_n(x) with the remainders −(q)_M Σ R₁(i, M)xⁱ and −(q)_M(1 + Σ R₂(i, M)xⁱ), in every commutative ring with q·q⁻¹ = 1 and any x; (2) the two quotient identities in ℤ[T, T⁻¹].
- **Scope:** (1) for every M (the addendum has M ≥ 1; M = 0 is trivial), with the sums over 1 ≤ n, i ≤ M shifted by one; the congruence form "≡ … mod (q)_M" follows from the displayed equality. The specialisation x = 1 of part 2 of the addendum (recovering v249) is `theorem273`, `corollary113`.
- **Verdict:** matches.

## v250 Lemma P339

- **Lean:** `MockTheta.BlrRadial.lemmaP339`, `lean/MockTheta/BlrRadialP339.lean`. (Reviewed 21 Dec 2026, commit `665609a`.)
- **Statement:** for ζ a primitive m-th root of unity, Q = ζe^{−t}: (1) log|(Qⁿ; Q)_∞| ≤ −e^{−mnt}/(m²t) + (1_{m≥2}/c_m)·log(1/(1 − e^{−nt})) for n ≥ 1, t > 0, with c_m = 1 for m ≤ 4 and sin(2π/m) for m ≥ 5; (2) there is t₀ > 0 such that for 0 < t ≤ t₀ the three regimes A, B, C hold with the addendum's bounds and ranges (S₀(t) = (1/(mt))·log(1/(3m²t·log(1/t)))).
- **Scope:** as in v250; (Qⁿ; Q)_∞ is the convergent product `bld_pinf`. Regime C is stated for every natural n > S₀(t), without n ≥ 1; for small t, S₀(t) > 0, so this is the addendum's statement.
- **Verdict:** matches.

## v250 Theorem 275

- **Lean:** `MockTheta.BlrRadial.theorem275` (whole tag since `98a24e3`: the conjunction of the three parts) and `theorem275_1`, `theorem275_2`, `theorem275_3` (parts "1", "2", "3"), `lean/MockTheta/BlrRadialThm275.lean`; status proved. (Reviewed 21 Dec 2026, commits `665609a` and `98a24e3`.)
- **Statement:**
  - (1) for |Q| < 1, |x| ≤ 1: absolute convergence of G₁, G₃; the double sums and the forms with (Q)_∞ in front; G₃(x) = G₁(Qx) + xG₁(x); and for a ≥ 1 the row sums R_a^{(1)}, R_a^{(3)} as single sums and in closed form (the latter for Q ≠ 0).
  - (2) the radial limits at a primitive m-th root for |x| < 1, with both expressions of each limit.
  - (3) at x = 1: the limits 2F₁(ζ⁻¹) and 2F₃(ζ⁻¹); P₁, P₃ → −F₁(ζ⁻¹) = 2P₁^term(ζ) and F₃(ζ⁻¹) = 2P₃^term(ζ); and the two tails.
- **Scope:** as in v250.
  - In (3), P₁, P₃ are the analytic sums of the coefficient series of G₁(1; X), G₃(1; X) in ℤ⟦X⟧, shown to converge to −½G₁(1; Q) and ½(1 − G₃(1; Q)). They are identified with the cone sums `Nminus 3 1`, `Nminus 1 1` of Theorem 103 through `corollary58_b`. This is the addendum's P₁, P₃ (the series of negative coefficients of v201 Theorem 213).
  - The double sums are tsums over ℕ² with a − 1, b − 1 as indices. The proof avoids Euler's identity and the q-binomial theorem (a common recursion, `bld_S_eq_row`), which does not change the statement.
- **Verdict:** matches.

## v137 Lemma P109

- **Lean:** the coefficientwise and truncated parts as before (`kf_lemmaP109a`, `kf_lemmaP109b`, `kf_lemmaP109c`, `kf_lemmaP109d`, `K137T131.lean`), and now the forms with the infinite sums, `kf_lemmaP109a_sum`, `kf_lemmaP109c_sum`, `kf_lemmaP109d_sum` and the whole `kf_lemmaP109` (`lean/MockTheta/K137Series.lean`); status proved.
- **Definitions:** `kf_R`, `kf_S` are R_d = Σ Q^{2a²}[d; 2a]wᵃ and S_d = −Σ Q^{2a²−2a+1}[d; 2a−1]wᵃ; `kf_psi d` = 1/((Qw; Q)_{2d}(1 − z)). `kf_Fs Q j c` = Σ_{d≥0} Q^{cd}wʲR_d/((Qw; Q)_{2d}(1 − z)) as an X-adic sum (`HasSum` of the terms `kf_Ft`), which is F_m/(1 − z) at (j, c) = (m, 2m + 1). `kf_Hs` is the same with S_d, H_m/(1 − z) at (m, 2m + 2).
- **Statement:** (a) the sums converge and their coefficient of zⁱ is K(i, m), resp. J(i, m), for every i (both vanish for i < −m, which is the addendum's Σ_{i≥−m}). (b) as before, with the index of (R) shifted by one. (c) Q·F_m − (1 + Q)F_{m+1} + F_{m+2} = wᵐ(Q − w)(1 − w) + Q^{2m+2}(F_m − H_m) and Q·H_m − (1 + Q)H_{m+1} + H_{m+2} = Q^{2m+3}(H_m − Q·F_{m+1}), all divided by 1 − z: the addendum's two relations rearranged (Q(1 − w/Q) = Q − w). (d) (A) F₁ = F₀ − H₀ − (1 − w), (B) H₁ = (1 + Q)H₀ − Q²F₀, divided by 1 − z.
- **Scope:** Laurent series in z over a field with Q ≠ 0; every relation divided by 1 − z, which is injective, so the relations for F_m, H_m themselves follow.
- **Verdict:** matches (re-reviewed 22 Dec 2026 at `4206ab3`; was "matches in part").

## v137 Lemma P110

- **Lean:** `kf_C1`, `kf_C2`, `kf_C3` (`K137P110.lean`), `kf_C4` and the whole `kf_lemmaP110` (`K139.lean`); status proved.
- **Definitions:** `kf_P Q ε δ M κ` = Σ_{a,d ≤ M} Q^E·[d + ε; 2a + ε]·[M + a + ε + δ; 2d + ε + δ] with E = 2(a² − ad + d²) + (ε − δ)a + (ε + 2δ − κ)d (`kf_E`), [n; k] = 0 outside 0 ≤ k ≤ n (`kf_gb`). The range a, d ≤ M contains every nonzero term (2a ≤ d and 2d ≤ M + a give d ≤ 2M/3), and for M < 0 only a = d = 0 remains, where the second binomial vanishes.
- **Statement:** (C1) for M ≥ −ε − δ, (C2), (C3) with the extra term [M + δ; δ], and (C4) for i ≥ 0, as in v137 §4.
- **Scope:** over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`, which is the case `K = ℚ(Q)`); Lean has (C1) for all integers ε, broader than the addendum's ε ∈ {0, 1}.
- **Verdict:** matches.

## v137 Theorem 131

- **Lean:** `kf_thm131a`, `kf_thm131b`, `kf_thm131c`, `kf_thm131d_all`, `kf_thm131e` and the whole `kf_theorem131`, `lean/MockTheta/K137T131.lean`; status proved.
- **Definitions:** K(i, m) = `kf_P Q 0 0 (i + m) (2i)`, J(i, m) = P − L (`kf_J`, L with [d + 1; 2a]). `kf_seq` is the system of (b), and a, c, b, e are its components with the addendum's initial values (1, 0), (1, −Q²) and (0, 1), (−1, 1 + Q).
- **Statement:** (a) (A) for i ≠ −1, (B) for all i, (a) for i ≥ −m, (b) for all i: the addendum's ranges. (b) for i ≥ 0. (c) a_m = C_m, b_m = C_m − D_m, J(i, 0) = −v_i, the rank-two formula, and the minor K(0, 0)K(1, 1) − K(0, 1)K(1, 0) = 1. (d) K(i, m)(Q) = K(m, i)(Q⁻¹) and the symmetric form. (e).
- **Scope:** over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`, which is the case `K = ℚ(Q)`); "rank exactly 2" is the formula with the nonzero minor (no `Matrix.rank`), which is what the addendum proves.
- **Verdict:** matches.

## v138 Lemma P111

- **Lean:** the coefficientwise and truncated parts as before (`K138.lean`), and now `kf_lemmaP111a_sum`, `kf_lemmaP111b_sum`, `kf_lemmaP111d_sum` and the whole `kf_lemmaP111` (`lean/MockTheta/K137Series.lean`); status proved.
- **Definitions:** ℱ_m/(1 − z), ℋ_m/(1 − z) are the X-adic sums `kf_Fs (m + 1) (2m + 2)`, `kf_Hs (m + 1) (2m + 3)`. `kf_TO` is T_d with the four terms c₁Q^{2d}R_d, c₂wQ^{4d}R_d, c₃Q^{3d}S_d, c₄wQ^{5d}S_d, and `kf_GO e` is G_{e+1} (index shifted by one).
- **Statement:** (a) the sums converge, with coefficients K°(i, m), J°(i, m) for all i. (b) Qℱ_m − (1 + Q)ℱ_{m+1} + ℱ_{m+2} = w^{m+1}(Q − w)(1 − w) + Q^{2m+3}(ℱ_m − ℋ_m) and Qℋ_m − (1 + Q)ℋ_{m+1} + ℋ_{m+2} = Q^{2m+4}(ℋ_m − Qℱ_{m+1}), divided by 1 − z. This is the addendum's system rearranged: ℋ_{m+2} = (1 + Q)ℋ_{m+1} − Q(1 − Q^{2m+3})ℋ_m − Q^{2m+5}ℱ_{m+1} gives Q^{2m+4}ℋ_m − Q^{2m+5}ℱ_{m+1} on the right. The formal statement has the right exponent 2m + 4; The docstring of `kf_lemmaP111b_sum` said Q^{2m+5}(ℋ_m − Q·ℱ_{m+1}), a slip; corrected in `9c24260` at my request. (c) T_{d+1} = G_{d+2} − G_{d+1} for all c₃, c₄. (d) (A°) and (B°) for the infinite sums, with ℱ₀, ℱ₁, ℋ₀, ℋ₁ as `kf_Fs 1 2`, `kf_Fs 2 4`, `kf_Hs 1 3`, `kf_Hs 2 5`; the right sides as in the addendum.
- **Scope:** Laurent series in z over a field with Q ≠ 0; all divided by 1 − z.
- **Verdict:** matches (re-reviewed 22 Dec 2026 at `4206ab3`; was "matches in part"); the docstring exponent is corrected (`9c24260`).

## v138 Theorem 132

- **Lean:** `kf_thm132a` to `kf_thm132d` and the whole `kf_theorem132`, `lean/MockTheta/K138.lean`; status proved.
- **Definitions:** K°(i, m) = `kf_P Q 0 0 (i + m + 1) (2i + 1)`, J° = `kf_J` at the same indices. `kf_seqO` has the recurrences of (b) (Q^{2m+2}, Q^{2m+3}, Q^{2m+6}), and A, c°, B, e° have the initial values (1, 1 + Q − Q²), (0, 1 + Q − Q⁴) and (0, −1), (1, −1 − Q²).
- **Statement:** (a) with (A°), (B°) for i ≠ −1, −2, (a°) for i ≥ −m − 1, (b°) for all i. (b) for i ≥ 0. (c) the four values, the determinant 1, A_m = V₁K°(0, m) − V₀K°(1, m), B_m = K°(1, m) − U₁K°(0, m). (d) the reflection.
- **Scope:** over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`, which is the case `K = ℚ(Q)`); rank as in Theorem 131.
- **Verdict:** matches.

## v139 Lemma P112

- **Lean:** the three coefficientwise parts as before (`K139.lean`) and now the whole `kf_lemmaP112_whole` (`lean/MockTheta/K137Series.lean`); status proved.
- **Statement:** ℋ₋₁/(1 − z) = `kf_Hs Q 0 1` = Σ_{d≥0} Q^dS_d/((Qw; Q)_{2d}(1 − z)) converges, its coefficient of z^N is J°(N, −1), which vanishes for N < 0 (the addendum's Σ_{i≥0}); ℋ₋₁ − ℋ₀ = Q·ℱ₀ + Q(1 − w), divided by 1 − z; and J°(i, −1) = J°(i, 0) + Q·U_i for i ≥ 0.
- **Scope:** over a field `K` with Q ≠ 0 (the addendum: Laurent polynomials in Q, the case K = ℚ(Q)); added hypothesis Q ≠ 1, used in the proof as in the addendum's (division by Q(1 − Q)). An identity for all Q ∉ {0, 1} in every field gives the identity of Laurent polynomials.
- **Verdict:** matches (re-reviewed 22 Dec 2026 at `4206ab3`; was "matches in part").

## v139 Theorem 133

- **Lean:** `kf_thm133a`, `kf_thm133b`, `kf_thm133c` and the whole `kf_theorem133`, `lean/MockTheta/K139.lean`; status proved.
- **Definitions:** g_m = Q^{−m−2}(c_m − c_{m+1}) and h_m likewise (`kf_g`, `kf_h`). g°₀ = 1, h°₀ = 0 and g°_{m+1} = Q^{−m−3}(c°_m − c°_{m+1}) (`kf_go`, `kf_ho`), as in v139.
- **Statement:** (a) (E) and (O) for all integers i, with J°(i, m − 1) = J_{i+m,2i+1}, also at m = 0. (b) for i ≥ 0, with (O₀). (c) the minors at i, m ∈ {0, 1}: P_{0,0}P_{2,2} − P_{1,0}P_{1,2} = Q² (even κ) and P_{0,1}P_{2,3} − P_{1,1}P_{1,3} = 1 (odd κ), for P = P^{(1,0)}. These are the entries (i, m) of the two arrays.
- **Scope:** over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`, which is the case `K = ℚ(Q)`); added hypothesis Q ≠ 1 (through Lemma P112), harmless as above.
- **Verdict:** matches.

## v139 Theorem 134

- **Lean:** `kf_thm134a`, `kf_thm134b`, `kf_thm134c` and the whole `kf_theorem134`, `lean/MockTheta/K139.lean`; status proved.
- **Definitions:** G_n, H_n, G°_n, H°_n are `kf_G`, `kf_H`, `kf_Go`, `kf_Ho` at n′ = n + 1. Checked: Q^{−n−3} = Q^{−n′−2}, g_{n+2} − g_{n+1} = g_{n′+1} − g_{n′}, a_{n+2} = a_{n′+1}; and for the odd case Q^{−n−2} = Q^{−n′−1}, A_{n+1} = A_{n′}.
- **Statement:** (a) (★) for all κ and M ≥ 0. (b) for i ≥ 0, n′ ≥ 0. (c) the minors Q⁴ − Q² − Q and −Q at the right entries.
- **Scope:** over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`, which is the case `K = ℚ(Q)`); Q ≠ 1 for odd κ, through Theorem 133 (b).
- **Verdict:** matches.

## v142 Lemma P114

- **Lean:** `kf_lemmaP114a` to `kf_lemmaP114f` (with `kf_R1` for (c)) and the whole `kf_lemmaP114`, `lean/MockTheta/K142P114.lean`; status proved.
- **Definitions:** Y_L(u, v) = Σᶠ_k Q^{20k²+uk}[L; v − 5k] (`kf_Y`, a finite sum) and X_L(r, s) as in §1 (`kf_X`, with integer division, so it is defined for all L, r, s).
- **Statement:** (a) to (f) as in v142 §1. Where the addendum defines X_L(r, s) only for L ≡ r − s mod 2, that congruence is an explicit hypothesis: in (b) for X_L(−r, −s) and X_L(0, s), in (c), (e), (f), and in (d) for X₀(r, s) = δ_{rs}. The other claims are stated without it, which is broader.
- **Scope:** over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`, which is the case `K = ℚ(Q)`).
- **Verdict:** matches.

## v142 Theorem 137

- **Lean:** `kf_thm137a`, `kf_thm137b`, `kf_thm137d` (`lean/MockTheta/K142T137.lean`) and now `kf_thm137c` (`K142T137c.lean`); status proved.
- **Definitions:** `kf_rho` is ρ₁, …, ρ₄ = 1, 3, 2, 4. `kf_eta` is the table of η_{ℓ,j} of v142 §0, entry by entry. `kf_gab Q ℓ s` is the table (g, α, β) of Theorem 136 (b), which I checked row by row against v141, with n′ = n + 1 for G, H, G°, H°: for example ℓ = 4, s = 2n + 3 gives s/2 = n′ and g = n² + 4n + 6 = n′² + 2n′ + 3, and ℓ = 3, s = 2n + 1 (n ≥ 0) gives G°_n = `kf_Go (s/2 + 1)`. `kf_coef` is coef_{ℓ,j}(s): α, β in the column "even κ" (s + ℓ odd), α + (1 + Q)β, β in the column "odd κ" (s + ℓ even), 0 outside.
- **Statement:** (a), (b), (d) as before. (c) for ℓ, j = 1, …, 4 and every s ≥ 0, (−1)ˢQ^g·coef_{ℓ,j}(s) = η_{ℓ,j}·Q^{(s²−(ℓ−ρ_j)²)/4}·X_s(ℓ, ρ_j) when s ≡ ℓ − ρ_j mod 2, and 0 otherwise. The condition s ≡ ℓ − ρ_j is the column of j (ρ_j odd for j = 1, 2), and on it the exponent is an integer, so the integer division in Lean is exact.
- **Scope:** over a field `K` with Q ≠ 0 (the addendum: Laurent polynomials in Q). The vanishing outside the column is added (true by the definition of coef).
- **Verdict:** matches (re-reviewed 22 Dec 2026 at `4206ab3`; was "matches in part (a, b, d)").

## v142 Corollary 18

- **Lean:** `kf_cor18`, `lean/MockTheta/K142T137.lean`; status proved.
- **Statement:** both first-order relations for i, m ≥ 0, with Q^{2m+1} (even) and Q^{2m+2} (odd).
- **Scope:** over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`, which is the case `K = ℚ(Q)`).
- **Verdict:** matches.

## v154 Lemma P145

- **Lean:** `lemmaP145`, `lean/MockTheta/K154Moments.lean`; status proved.
- **Definitions:** `km_y (n + 1) κ` = 2y^{(n)}_κ = Q^{κ/2}CT[Θ·H_κ·𝓔_n], `km_En m` = E·`km_D m`, ρ_n = (Q)∞·(1/(Q)_n)² (`km_ρ`). H_m(1) = Σ_j[m; j] and h_m = Σ_j[m; j]Qʲ (`km_Hn`, `km_h`).
- **Statement:** (i), (ii), (iii) doubled, with X^{2(2n+1)} = Q^{2n+1} and so on. At κ = 0 the term with κ − 1 carries the factor 1 − Q⁰ = 0. Lean adds the case n = 0, y^{(0)}_κ = Q⁻¹(1 − (Q)∞h_κ), the constant of Step C of the proof.
- **Scope:** in `K[z, z⁻¹][[s]]` (`ZR K`), `Q = s²`; constant terms and moments are doubled to avoid the ½, and infinite sums are `HasSum`s in the coefficientwise topology.
- **Verdict:** matches (one conjunct more than the addendum).

## v154 Lemma P146

- **Lean:** `lemmaP146`, `lean/MockTheta/K154Thm.lean`; status proved.
- **Statement:** (i) s^κ·CT[Θ·H_κ·E·S] = 2v_κ, and v_κ = Σ_l Q^κ(Q)_lQ^{l+1}H_{κ+l}(1) as a `HasSum`. (ii) the recurrence of v_κ.
- **Scope:** in `K[z, z⁻¹][[s]]` (`ZR K`), `Q = s²`; constant terms and moments are doubled to avoid the ½, and infinite sums are `HasSum`s in the coefficientwise topology.
- **Verdict:** matches.

## v154 Lemma P147

- **Lean:** `lemmaP147`, `lean/MockTheta/K154Thm.lean`; status proved.
- **Statement:** v₀ = 2u₀ and v₁ = 2u₋₁ + Q, with u₀ = −P₁, u₋₁ = −Q·P₃ from the cone sums (`uK 0`, `uK 1`). Lemma P80 enters as Theorem 103.
- **Scope:** in `K[[s]]`, `2 ≠ 0`.
- **Verdict:** matches.

## v154 Theorem 149

- **Lean:** `theorem149`, `lean/MockTheta/K154Thm.lean`; status proved.
- **Statement:** ½·s^κ·CT[Θ·H_κ·E·S] = 2u_{−κ} + π_κ for every κ. π_κ (`km_π`) has π₀ = 0, π₁ = Q and the recurrence with Q^{κ+2}(1 + h_κ).
- **Scope:** in `K[z, z⁻¹][[s]]` (`ZR K`), `Q = s²`; constant terms and moments are doubled to avoid the ½, and infinite sums are `HasSum`s in the coefficientwise topology, `2 ≠ 0`.
- **Verdict:** matches.

## v154 Corollary 29

- **Lean:** `corollary29_a`, `corollary29_c` (`K154Cor29.lean`, with the uniqueness from moments `km_unique` in `K154Uniq.lean`), `corollary29_b` (`K154Thm.lean`) and the whole `corollary29`; status proved (whole tag since `10c1614`).
- **Statement:** (a) Σ_κ H_κ·s^{−κ}π_κ/(Q)_κ = E·(S + L(sz) + L(s/z)), with `km_πs κ` = s^{−κ}π_κ. (b) 2u_{−κ} + π_κ = Σ_l Q^κ(Q)_lQ^{l+1}H_{κ+l}(1), and the two sums for −2P₁ (with 1/((Q)_i(Q)_j)) and 1 − 2P₃. (c) E·S = Σ_κ H_κ·s^κ/(Q)_κ·w_κ.
- **Scope:** in `K[z, z⁻¹][[s]]` (`ZR K`), `Q = s²`; constant terms and moments are doubled to avoid the ½, and infinite sums are `HasSum`s in the coefficientwise topology, `2 ≠ 0`.
- **Verdict:** matches.

## v155 Lemma P148

- **Lean:** `lemmaP148`, `lean/MockTheta/K155P148.lean`; status proved.
- **Statement:** for k ≥ 1, 1 ≤ ℓ ≤ k, every integer r and f in the cone: Σ_κ Σ_ρ C_{ℓ,ρ}·Y_κ(r, ρ)·CT[Θ·H_κ·E·f]/(Q)_κ = CT[f·(z^r − z^{−r})·z⁻¹·B_β]. This is the addendum's identity doubled on both sides, with Q^{−κ/2}·Q^{κ/2} cancelled and ½·s^{r−1}⟨f⟩_r = ½·CT[f·θ_r].
- **Scope:** `K[z, z⁻¹][[s]]`, `2 ≠ 0`. "Symmetric series" is `IsCone f` (the coefficient of zᴺ has order ≥ |N| in s), which is the addendum's degree condition; the symmetry z ↦ 1/z is not needed. ⟨f⟩_r is not introduced.
- **Verdict:** matches.

## v158 Lemma P153

- **Lean:** `lemmaP153_i`, `lemmaP153_ii` and the whole `lemmaP153`, `lean/MockTheta/K158P153.lean`; status proved.
- **Definitions:** h(μ) = Σ(−1)ⁿQ^{n(n+1)/2+nμ} (`km_hh`). r_{−μ} = h(μ), and r_m = Q^m·h(m) for m ≥ 1 (`km_rr`), which is the addendum's −Σ_{n≥1}(−1)ⁿQ^{n(n−1)/2+nm} after n ↦ n + 1. T_c = (−1)^cQ^{c(c+1)/2}.
- **Statement:** (i) Q^m r_m + Q·r_{m−1} = Q^m in K((s)), for every integer m. (ii) Σ_c T_c·r_{N−c} = (Q)∞³ for N = 0 and 0 otherwise. Jacobi's identity is taken from the RogersRamanujan library, so nothing is assumed.
- **Scope:** `K` any field, `Q = s²`.
- **Verdict:** matches.

## v158 Lemma P154

- **Lean:** `lemmaP154_i` to `lemmaP154_iv` and the whole `lemmaP154`, `lean/MockTheta/K158P154.lean`, `K158P154iv.lean`; status proved.
- **Definitions:** t_i(n) = (Q)_nQ^{n+1}/((Q)_{n−i}(Q)_{n+i+1}) for n ≥ i, else 0; G_i(n) as in (i), with G_i(i) = 0; σ_i = Σ_n t_i(n); w_i = (−1)ⁱQ^{i(i+1)/2}σ_i; 𝒫_i = Σ_{|m|≤i}(−1)^mQ^{m(3m−1)/2}.
- **Statement:** (i), (ii) (with σ₀ = 1/(Q)∞ − 1), and (iii) multiplied by Q^{3i(i+1)/2} and Q^{i(i+1)}. (iv) the coefficient of z^N of S is s^{|N|}Σ w_iQ^{i|N|}, and S = Σ w_i·(1/(1 − sQⁱz) + 1/(1 − sQⁱ/z) − 1). The latter is the addendum's Σ w_i(1 − Q^{2i+1})/((1 − sQⁱz)(1 − sQⁱ/z)).
- **Scope:** `K` any field, `Q = s²`; (i)–(iii) in `K⟦s⟧`, (iv) in `K[z, z⁻¹][[s]]`.
- **Verdict:** matches.

## v238 Lemma P317

- **Lean:** `lemmaP317_a`, `lemmaP317_b_pt`, `lemmaP317_b`, `lemmaP317_b_ratFunc` (all tagged "b"), `lemmaP317_c` and the whole `lemmaP317`, `lean/MockTheta/G3Shift.lean`, `G3RatFunc.lean`; status proved.
- **Definitions:** N_m = Σ_j (−1)^j x^{3j−2}q^{−(3j+1)j/2}(q^j + x), via c_{j+1} = −c_jq^{−(3j+2)}, and G_m = (1 + x^{3m})⁻¹N_m.
- **Statement:** (a) (−1)^m q^{−3m(m+1)/2} = −1 for primitive q. (b) in K(X), f solves (1.1) ⟺ f = G_m. There is also a pointwise form along orbits, and one in any field with a substitution σ. (c) G_m(x) + G_m(ζ₃x) + G_m(ζ₃²x) = 0, for arbitrary q (broader).
- **Scope:** `q` in a field `K` (the addendum's ℚ(q) is a special case), m ≥ 1.
- **Verdict:** matches.

## v238 Lemma P318

- **Lean:** `lemmaP318_a`, `lemmaP318_b` and the whole `lemmaP318`, `lean/MockTheta/G3Unify.lean`; status proved.
- **Statement:** (a) and (b) as in v238, for nonzero x, q in a field and m ≥ 1. The addendum has indeterminates, the case K = ℚ(x, q).
- **Verdict:** matches.

## v238 Theorem 250

- **Lean:** `theorem250_pt`, `theorem250_ratFunc`, `theorem250_dvd` and the whole `theorem250`, `lean/MockTheta/G3Unify.lean`, `G3RatFunc.lean`; status proved.
- **Statement:** G_m = F^tail = F^Sch = F^fwd in K(X). Pointwise also at every x ≠ 0 with 1 + x^{3m} ≠ 0, and x^m ≠ 1 for F^fwd, whose definition divides by Δ_m. (1 + X^m) divides N_m in K[X]. The "only poles" clause is the reduced form G_m = −T_m^♯/(1 − X^m + X^{2m}) with a polynomial T_m^♯.
- **Scope:** `q` in a field `K` (the addendum's ℚ(q) is a special case), m ≥ 1.
- **Verdict:** matches.

## v238 Corollary 102

- **Lean:** `corollary102_a`, `corollary102_b`, `corollary102_c` and the whole `corollary102`, `lean/MockTheta/G3Cor102.lean`; status proved.
- **Statement:** (a) (3.1) pointwise where 1 + x^{9k} ≠ 0, and in K(X). (b) (∃n, (x; q)_n(q/x; q)_n = 0) ⟺ x^m = 1 for x ≠ 0; (3.3) for every m; (3.2) for m = 3k, where 1 − x^{3k} + x^{6k} = 1. (c) the printed version equals the corrected one at k = 1 for all q, x. At k = 2, q = x = ζ₆, the right side is −1 and the printed left side is −1 − ζ₆ ≠ −1.
- **Scope:** `q` in a field `K` (the addendum's ℚ(q) is a special case) with 2 ≠ 0. (x, q/x; q)_∞ = 0 is read as the vanishing of a finite product, which is the meaning at a root of unity.
- **Verdict:** matches.

## v242 Lemma P326

- **Lean:** `lemmaP326_a` ("a", `G3Fermat.lean`), `lemmaP326_b_11` ("b, identities (1.1)", `G3P326.lean`), `lemmaP326_b_12` ("b, identity (1.2)"), `lemmaP326_b` ("b") and the whole `lemmaP326` (`G3FermatDeriv.lean`); status proved.
- **Statement:** (a) for m ≥ 1, q₀ a primitive m-th root of unity and (x₁, x₂) ∈ (ℂ^×)² with (1 − x₁^m)(1 − x₂^m) = 1: T_m^m·P_m = C_m(q₀)x₁^{m(m−3)/2}x₂^{m(m+1)/2} with C_m(q₀) = (−1)^{m(m+1)/2}q₀^{m(m+1)(2m+1)/6}Π_{i=1}^{m−1}(1 − q₀^i)^i, and |C_m(q₀)| = m^{m/2}: the addendum's formula and constant. (b) (1.1) as reviewed before (S_fwd where Δ_m(X₀Y, X₀⁻¹Y) ≠ 0, the cofinite set where both sides are defined, which is "identically in Y" for rational functions); Δ_m(X₀, X₀⁻¹) = 1 for X₀^m = ½ + σi√3/2; (1.2): the expansion G_m(X₀e^u; q₀) = R/u + C₀ + o(1) exists, and for every such R, C₀ and every A ∈ ℤ, B ∈ ℤ_{>0}, identity (1.2) holds, with Y d/dY(S_fwd + S_tail)|_{Y=1} as `deriv … 1`.
- **Scope:** over ℂ. The addendum writes O(u) for the remainder; Lean quantifies over every expansion with remainder o(1), which determines the same R, C₀. s_A, s_B and D₊ enter only through (1.2), as in the addendum. (a) is proved algebraically (invariance under w ↦ qw on w^m = 1 + z^m and the orders at the two points at infinity), not as in the addendum; the statement is the same.
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; was "matches as a statement of (1.1)").

## v132 Lemma P107

- **Lean:** `MockTheta.Bailey13.lemmaP107`, `lean/MockTheta/Bailey13.lean`; status proved.
- **Definitions:** B_n(γ) = Σ_{j≤n} γ_j[2n; n−j] (`bp_B`). T_n = `bp_S Q γ (n + 1)`. (Lγ)_n = Q^{n²+n}T_n − Q^{n²−n}T_{n−1}, with T_{−1} = 0 (`bp_L`).
- **Statement:** (Lα)₀ = α₀, and B_n(Lα) = Qⁿ·B_n(α) for all n.
- **Scope:** a field with Q ≠ 0 (the addendum: any commutative ring containing ℤ[Q, Q⁻¹]). The lemma is applied only in ℚ(r) and in series rings, which are covered.
- **Verdict:** matches.

## v132 Theorem 127

- **Lean:** `theorem127_i` (`Bailey13.lean`), `theorem127_ii`, `theorem127_iii`, `theorem127_iv` (`Bailey13Series.lean`) and the whole `theorem127`; status proved.
- **Definitions:** α′, u_m, α″ as in (i) (`bp_α₁`, `bp_u`, `bp_α₂`). β_n = (−r; Q)_n/(Q)_{2n}, S_c = Σ Q^{n²+cn}β_n. A, B, C with exponents (7n² − n)/2, (7n² − 5n)/2, (7n² + 3n)/2. Z₁, Z₂, Z₃ as in §0.2 G of the consolidated document; Z₂ is written with t + 1 for t, which gives r^{2t²−2t} and (Q)_{2t−1}.
- **Statement:** (i) B_n(α′) = Qⁿ(−r; Q)_n, B_n(α″) = Q^{2n}(−r; Q)_n; (ii) the three sums; (iii) (Q)∞Z_ℓ = A, B, C; (iv) the three product forms with nome r²⁸.
- **Scope:** (i) over a field in which r is nonzero and not a root of unity; these are polynomial identities in r, so the case ℚ(r) is included. (ii)–(iv) in K⸨X⸩ with r = X, Q = X²; the analytic statement for |Q| < 1 follows by absolute convergence and is not formalised.
- **Verdict:** matches.

## v133 Theorem 128

- **Lean:** `theorem128`, `lean/MockTheta/Bailey13.lean`; status proved.
- **Statement:** Σ_{j≤n} α_j[2n; n−j]_{r²} = (−r; r²)_n with α₀ = 1, α_n = s_n r^{n(3n−1)/2} − s_{n−1}r^{n(3n+1)/2} (`bp_αR`), s_m = (−1)^{⌊m/2⌋}.
- **Scope:** every commutative ring and every r, which is broader than the addendum. It is proved over a field with r generic and transferred through ℤ[X].
- **Verdict:** matches.

## v134 Theorem 129

- **Lean:** `theorem129_i`, `theorem129_ii` (`Bailey13.lean`), `theorem129_iii`, `theorem129_iv` (`Bailey13Series.lean`) and the whole `theorem129`; status proved.
- **Definitions:** η as in v134 (`bp_η`, with `bp_η_spec`); η′ = Lη, η″ = L²η. G_c = Σ Q^{n²+cn}(−Q; Q)_n/(Q)_{2n}. Θ_a = Σ(−1)ʲQ^{7j²+aj}. ζ₁, ζ₂, ζ₃ as in §0.2 G.
- **Statement:** (i) the closed forms, including η″_{2j} = (1 + 2Q − Q^{2j+1} − Q^{1−2j})η_{2j}; (ii) the three pairs; (iii) the three sums; (iv) Rogers' identities of modulus 14, with each Θ_a also as a triple product. In (iv) Lean uses Qζ₁ = (1 + Q)G₁ − G₂ termwise, in place of the function C of v131; the statement is the same.
- **Scope:** (i) for Q ≠ 0; (ii) for Q not a root of unity (polynomial identities); (iii), (iv) in K⸨X⸩ with Q = X.
- **Verdict:** matches.

## v135 Lemma P108

- **Lean:** `lemmaP108`, `lean/MockTheta/Bailey135.lean`; status proved.
- **Definitions:** 1/(Q)_m = 0 for m < 0 (`bp_ι`), as in v135; Π_r, Π_Q; the six summands.
- **Statement:** (D), (V), (H), (S), (E), (K) as `HasSum`s for every integer a, and the two differences H_a − H_{a+1}, K_a − K_{a+1}. Half-integer powers of Q are written as powers of r = X, e.g. Q^{a(a+1)/2} = X^{a(a+1)} and Q⁻¹ = X⁻².
- **Scope:** K⸨X⸩, r = X, Q = X². The q-Gauss sum, an input in the addendum, is proved here (`bp_phi11`), so Lean needs less than the addendum.
- **Verdict:** matches.

## v238 Lemma P319

- **Lean:** `lemmaP319_a_decomp` ("a, (4.3)"), `lemmaP319_a_decay` ("a, (4.5)"), `lemmaP319_b` ("b"), and the combinations `lemmaP319_a`, `lemmaP319` (whole), `lean/MockTheta/G3Radial.lean`, with the estimate in `G3RadialExact.lean`; status proved.
- **Statement:** (4.3) for every t > 0. (4.5) now with the exact rate: there are C, t₀ > 0 with |AL| ≤ C·exp(−(2π²/(k′²Bt))(1/6 − ‖α‖)) for 0 < t ≤ t₀, and AL → 0; the factor e^{K/√t} of the earlier version is gone. ‖α‖ is min(α, 1 − α), as in the addendum. (4.6) the limit of the tail.
- **Scope:** as before: a, A, h ∈ ℤ and b, B, k ∈ ℕ positive, (a, b) = 1, (h, k) = 1, B ∤ A if b = 1, ‖α‖ < 1/6; the definitions checked against §4 of v238; the identity of Jang–Löbrich used in (4.3) is the explicit hypothesis `g3_JL7` (not needed for (4.5)). O(·) as t → 0⁺ is stated with explicit C and t₀. The proof avoids modular transformations (σ = Σ xⁿ/(n(1 − Qⁿ)), Mittag-Leffler, Re Li₂(e(θ)) = π²B₂(θ)); that changes nothing in the statement.
- **Verdict:** matches (re-reviewed 22 Dec 2026 at `4206ab3`; was "matches in part").

## v238 Theorem 251

- **Lean:** `theorem251` = `theorem251_main` ∧ `theorem251_3k`, `lean/MockTheta/G3Radial.lean`; status proved.
- **Statement:** g₃(ζ_b^a q^A, q^B) − M^ε(q) → G_{k′}(X₀; Q₀) as t → 0⁺; G_{k′} = F^tail = F^Sch at (X₀; Q₀), and = F^fwd when α ≠ 0 (at α = 0, Δ_{k′}(X₀) = 0 sits in a denominator of F^fwd, so the addendum's F^fwd there can only mean the value of the reduced rational function, which is the identity of Theorem 250 in K(X)). New: `theorem251_3k`, for k′ = 3ℓ, the same limit equals (1 − X₀^{3ℓ} + X₀^{6ℓ})⁻¹·M_ℓ(X₀; Q₀) with `g3_M` the sum of (3.1) (I compared `g3_M` with (3.1) term by term, with j = i + 1). It is `corollary102_a` at X₀, with 1 + X₀^{9ℓ} ≠ 0 from ‖α‖ < 1/6, as I had suggested.
- **Scope:** as before (‖α‖ < 1/6, the identity of Jang–Löbrich as the hypothesis `g3_JL7`, the modularity of M^ε not part of the statement).
- **Verdict:** matches (re-reviewed 22 Dec 2026 at `8acabf7`; the closing clause is now formalised).

## v238 Corollary 103

- **Lean:** `corollary103` (`g3_corollary103`, `g3_corollary103_G`), `lean/MockTheta/G3Radial.lean`, now tagged `(limits; modularity of M^± cited, not formalised)`; status partial.
- **Statement:** for α ∉ {1/6, 5/6} there is M ∈ {0, M⁺, M⁻}, independent of h, k, with g₃ − M → F^Sch_{k′}(X₀; Q₀), and → G_{k′}(X₀; Q₀) when α ≠ 1/2. Lean's `g3_G` is the unreduced quotient with 1 + x^{3k′} in the denominator, which vanishes at α = 1/2; the addendum's G_{k′} is the rational function, whose value there is F^Sch. So the two statements say the same.
- **Scope:** as before. Jang–Löbrich's eq. (7) and Theorem 2.5 are the hypotheses `g3_JL7` and `g3_JL25`. **Not formalised**, and now said in the tag: that M^± are weakly holomorphic modular forms (Jang–Löbrich Lemma 3.1, cited in the addendum), and the remark on Rhoades' question.
- **Verdict:** matches in part (the limits), as the tag states.

## v135 Theorem 130

- **Lean:** `theorem130`, `lean/MockTheta/Bailey135T130.lean`; status proved (`fc8ed51`).
- **Definitions:** 𝔘, 𝔘°, 𝔙, 𝔙° as in v135 (`bp_U`, `bp_Uo`, `bp_Vs`, `bp_Vo`). Their exponents are written in r = X: r^{i²−2i}, Q^{i(i−1)/2} = X^{i²−i}, r^{i²−4i}, and Q^{(i²−5i)/2} = X^{i²−5i} with i = m + 1, (−Q; Q)_m, (Q)_{2m+1}. a_κ = Q^κ·e_κ and b_κ = Q^{κ−1}·D_κ (`aSeq`, `bSeq` of `SchurForms.lean`, v103). N(ρ, σ) as in v135 (`bp_N`).
- **Statement:** all eight entries of the table, with the prefactors Π_r, Π_Q and the monomials r, Q³, r³, Q⁻¹ in their places.
- **Scope:** K⸨X⸩ over any field, r = X, Q = X². Lemma P82 and the q-Gauss sum are both formalised, so there are no hypotheses; the addendum's |Q| < 1 follows by absolute convergence and is not formalised.
- **Verdict:** matches.

## v63 Proposition B

- **Lean:** `propositionB`, `lean/MockTheta/V63PropB.lean`; status proved.
- **Definitions:** `ve_mu`, `ve_A`, `ve_B` are McIntosh's μ, A, B with the series of v57/v59 (μ(q) = Σ(−1)ⁿq^{n²}(q; q²)_n/(−q²; q²)_n², A(q) = Σ q^{(n+1)²}(−q; q²)_n/(q; q²)²_{n+1}, B(q) = Σ q^{n(n+1)}(−q²; q²)_n/(q; q²)²_{n+1}). `ve_Be q` = B_e(q²) = (B(q) + B(−q))/2 and `ve_Bo q` = B_o(q²) = (B(q) − B(−q))/(2q), so B(q) = B_e(q²) + qB_o(q²), the addendum's definition. `ve_K5` is (K5) with e₈ in the numerator, as corrected in v63 Summary 2.
- **Statement:** with t = q²: μ(t²) + 2t·B_o(t) = ½(−t; t²)⁸∞(t²; t²)∞ + ½(t²; t⁴)⁵∞(t⁴; t⁴)∞ and B_e(t) = (t²; t²)⁵∞/(t; t)⁴∞. The addendum states the second for a variable x; as an identity of power series in t it is the same.
- **Scope:** K⸨X⸩ over a field with 2 ≠ 0, a base q ≠ 0 with v(q) < 1. Hypothesis (K5) at q and at −q; the addendum uses (K5) once and splits it into its even and odd parts, which is the same as using it at ±q (and (K5) at −q is (K5) at q with q ↦ −q, as an identity of power series). The theta identities φ, ψ are proved, not assumed.
- **Verdict:** matches (given (K5), as in the addendum).

## v63 Corollary B

- **Lean:** `corollaryB`, `lean/MockTheta/V63PropB.lean`; status proved.
- **Definitions:** `ve_Omega0 q` = Ω₀ = [μ(t²) − 4A(−t²) − 4tB_o(t)]/(4Π²), the definition in the notation line of v63; Π = (−t; t²)∞ = `(-q ^ 2; (q ^ 2) ^ 2)_∞`. `ve_Andrews q` is μ(q) + 4A(−q) = (q; q²)⁵∞(q²; q²)∞.
- **Statement:** 1. 4tB_o(t) = Π⁸(t²; t²)∞ − μ(t²) + 4A(−t²). 2. Ω₀ = μ(t²)/Π² − ½(t²; t⁴)⁵∞(t⁴; t⁴)∞/Π² − ¼Π⁶(t²; t²)∞. 3. for all s₀, Δ: s₀ + Π(¼μ(−t) − A(t)) − Δ = Ω₀ if and only if s₀ − Δ = μ(t²)/Π² − ½Π·μ(−t) − ½(t²; t⁴)⁵∞(t⁴; t⁴)∞/Π². Item 3 is the equivalence of (I4) (W − Δ = Ω₀) and (I4′) for arbitrary s₀, Δ, which contains the case of the tail series and Δ = S[θ]/(Π(t²; t²)∞) of v59.
- **Scope:** as Proposition B; hypotheses (K5) at ±q and Andrews' relation at t² and at −t, the two places where the addendum's proof uses it.
- **Verdict:** matches (given (K5) and Andrews' relation, as in the addendum).

## v136 Observation M27

- **Lean:** `kf_M27` = (a) `kf_theorem135` ∧ (b) `kf_M27b` ∧ (c) `kf_M27c` ∧ (d) `kf_thm136` (`lean/MockTheta/K136M27.lean`); status proved.
- **Statement:** (a) as Theorem 135 of v140 (entry below). (b) for each parity of κ, every row (T_ℓ[s, κ])_κ is a combination of w, w′ (κ = 2i) or v, v′ (κ = 2i + 1), these four sequences are rows themselves (T₁[0, ·], T₁[2, ·], T₁[1, ·], T₁[3, ·]), and each pair is linearly independent: dimension exactly 2, stated as spanning plus independence. (c) T_ℓ[s, 2i] = A_{ℓ,s}w_i + B_{ℓ,s}w′_i and T_ℓ[s, 2i+1] = A°_{ℓ,s}v_i + B°_{ℓ,s}v′_i with coefficients in K⸨X⸩ (rational functions of Q, explicit in `kf_cor17`, but the statement says only that they exist). (d) is Theorem 136 (c) in the basis 𝔏₁, …, 𝔏₄, which is an invertible change of basis from the sums Σw_iu_{−2i}, Σw′_iu_{−2i}, Σv_iu_{−2i−1}, Σv′_iu_{−2i−1} of the addendum (K(i, 1) = K(i, 0) − J(i, 0), V_i = (V_i − (1 + Q)U_i) + (1 + Q)U_i), with λ_ℓ, λ′_ℓ, μ_ℓ, μ′_ℓ the corresponding combinations of the Λ_{ℓ,j}.
- **Scope:** K⸨X⸩ over any field, Q = X².
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; was "matches in part (a)"; the request of 22 Dec is done).

## v137 Corollary 15

- **Lean:** `kf_cor15`, `lean/MockTheta/K140C17.lean`; status proved.
- **Definitions:** `kf_T ℓ s κ` = T_ℓ[s, κ], the grouped coefficient `Tgen ℓ 0 2 (s + κ) κ` of the rule of v101 for k = 4 (as in Theorem 135). `kf_wt i` = w_i = Q^{i²−i}K(i, 0)/(Q)_{2i}, `kf_wt' i` = w′_i = Q^{i²−i+1}K(i, 1)/((Q)_{2i}(Q)₂). With K(i, m) = P_{i+m,2i} (v137 §0) these are the weights of v136 §0 item 2 (w_i = Q^{i²−i}P_{i,2i}/(Q)_{2i}, w′_i = Q^{i²−i+1}P_{i+1,2i}/((Q)_{2i}(Q)₂)).
- **Statement:** T₁[2m, 2i] = A_m·w_i + B_m·w′_i with A_m = Q^{m²}(2C_m − D_m)/(Q)_{2m}, B_m = Q^{m²−1}(Q)₂(D_m − C_m)/(Q)_{2m}, C_m = K(0, m), D_m = K(1, m), for all i, m ≥ 0.
- **Scope:** K⸨X⸩ over a field, Q = X²; T from the rule itself, so Theorem 135 and Theorem 131 (c) are used, not assumed.
- **Verdict:** matches.

## v138 Corollary 16

- **Lean:** `kf_cor16`, `lean/MockTheta/K140C17.lean`; status proved.
- **Definitions:** `kf_vt i` = v_i = −Q^{i²}U_i/((Q)_{2i+1}(Q)₁), `kf_vt' i` = v′_i = −Q^{i²+2}V_i/((Q)_{2i+1}(Q)₃), U_i = K°(i, 0) = P_{i+1,2i+1}, V_i = K°(i, 1) = P_{i+2,2i+1}, the weights of v136. `kf_A`, `kf_B` are A_m, B_m of Theorem 132 (b), by their recurrences and initial values.
- **Statement:** T₁[2m+1, 2i+1] = A°_m·v_i + B°_m·v′_i with A°_m = Q^{m²+m}(Q)₁A_m/(Q)_{2m+1}, B°_m = Q^{m²+m−2}(Q)₃B_m/(Q)_{2m+1}, for all i, m ≥ 0.
- **Scope:** as Corollary 15.
- **Verdict:** matches.

## v139 Corollary 17

- **Lean:** `kf_cor17`, `lean/MockTheta/K140C17.lean`; status proved.
- **Statement:** for ℓ = 1, …, 4 and every s ≥ 0 there are A, B with T_ℓ[s, 2i] = A·w_i + B·w′_i for all i ≥ 0, and A°, B° with T_ℓ[s, 2i+1] = A°·v_i + B°·v′_i for all i ≥ 0.
- **Scope:** K⸨X⸩, Q = X². The coefficients are elements of K⸨X⸩, existentially quantified; the addendum says "rational functions of Q". The proof constructs them (`kf_even_row`, `kf_odd_row`: the sequences of Theorems 131 to 134, which are Laurent polynomials in Q, times a power of Q and (−1)ˢ/(Q)_s, or 0), so they are rational, but the statement does not say so. The dimension 2 in the closing sentence is cited from Theorems 131 (c), 132 (c), as in the addendum.
- **Verdict:** matches, except that the coefficients are not stated to be rational functions of Q.

## v140 Theorem 135

- **Lean:** `kf_theorem135`, `lean/MockTheta/K140T135.lean`; status proved.
- **Definitions:** `kf_F135` is F of the addendum with χ₁, χ₂, χ₃ = `chi ℓ 0`, `chi ℓ 1`, `chi ℓ 2` = [ℓ > 1], [ℓ > 2], [ℓ > 3], χ = their sum (`kf_chi`). P^{(ℓ)}_{M,κ} is `kf_P Q χ₁ χ₂ M κ` = Σ Q^E·[d + χ₁; 2a + χ₁]·[M + a + χ₁ + χ₂; 2d + χ₁ + χ₂], E = 2(a² − ad + d²) + (χ₁ − χ₂)a + (χ₁ + 2χ₂ − κ)d. I checked that this is the addendum's sum with a = n₁, d = n₁ + n₂: the binomials by [n; k] = [n; n − k] ([n₁ + n₂ + χ₁; n₂ − n₁] = [d + χ₁; 2a + χ₁], and the second likewise), the quadratic part 2n₁² + 2n₁n₂ + 2n₂² = 2(a² − ad + d²), the linear part (2χ₁ + χ₂ − κ)n₁ + (χ₁ + 2χ₂ − κ)n₂ = (χ₁ − χ₂)a + (χ₁ + 2χ₂ − κ)d, and the range 0 ≤ n₁ ≤ n₂, n₁ + 2n₂ ≤ M is where the binomials are nonzero.
- **Statement:** (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Q^F·P^{(ℓ)}_{M,κ} with M = (s + κ − χ)/2 when s + κ − χ is even and ≥ 0, and 0 otherwise.
- **Scope:** K⸨X⸩ over any field, Q = X²; every ℓ (the addendum: 1 ≤ ℓ ≤ 4). T_ℓ[s, κ] is the grouped coefficient of the rule (`Tgen`), as in Observation M29.
- **Verdict:** matches.

## v141 Lemma P113

- **Lean:** `kf_lemmaP113a` ("a"), `kf_lemmaP113b` ("b"), `lean/MockTheta/K141P113.lean`; status proved.
- **Statement:** (a) for ℓ = 1, …, 4, s ≥ 0, with (g, α, β) = `kf_gab` (checked under Theorem 137): v(q^g·α), v(q^g·β) ≤ exp(−e·c) for every integer c with 4c ≤ s² − 4s − 20, that is ord ≥ c for every integer c ≤ s²/4 − s − 5. (b) ord(q^{i²−i}K(i, 0)), ord(q^{i²−i}K(i, 1)) ≥ c for integers c with 3c ≤ i² − 3i, and ord(q^{i²}U_i), ord(q^{i²}V_i) ≥ c for 6c ≤ 2i² − 4i − 1.
- **Scope:** K⸨X⸩ for every base q (v(q) = exp(−e)), which covers ℚ((Q)). "ord ≥ c for every integer c ≤ bound" is ord ≥ ⌊bound⌋; for q = Q the orders are integers, so this is the addendum's bound. (b) is stated without the degree bounds for K(0, m), K(1, m), K°(0, m), K°(1, m) of the addendum's first sentence of (b), from which it argues by the reflections; Lean proves the order bounds from the double sums directly. The degree bounds are the reflected form of the same estimate, and only the order bounds are used (Theorem 136 (c)).
- **Verdict:** matches; the degree bounds in (b) are not stated separately.

## v141 Theorem 136

- **Lean:** `kf_thm136a` ("a"), `kf_thm136b_even`, `kf_thm136b_odd`, `kf_thm136b` ("b"), `kf_thm136c` ("c"), `kf_thm136d` ("d") and the whole `kf_thm136`, which now also contains `kf_thm136c_h` and `kf_thm136d_dim` (`lean/MockTheta/K141T136.lean`, `K141T136d.lean`); status proved.
- **Definitions:** `kf_gab` is the table of (b), checked row by row under Theorem 137. `kf_Lam Q ℓ j` = Λ_{ℓ,j}, `kf_frakL` = 𝔏_j, `ruleB 2 ℓ 1` = R_{4,ℓ}, `kf_hk ℓ κ` = h_κ(ℓ).
- **Statement:** (a) E ≥ 0, summability, R_{4,ℓ} = Σ_{s,κ} T_ℓ[s, κ]u_{−κ}. (b) the two columns of the table, and 0 for the other parity of s. (c) the Λ_{ℓ,j}, 𝔏_j converge and R_{4,ℓ} = Σ_j Λ_{ℓ,j}𝔏_j; and now also R_{4,ℓ} = Σ_κ h_κ(ℓ)u_{−κ} as a `HasSum` (`kf_thm136c_h`). (d) the minors are 1 + O(Q) and −1 + O(Q); and now (`kf_thm136d_dim`) for each parity every h_{2i}(ℓ) (h_{2i+1}(ℓ)) is Λ_{ℓ,1}x_i + Λ_{ℓ,2}y_i (Λ_{ℓ,3}x°_i + Λ_{ℓ,4}y°_i) with x, y independent, and the rows ℓ = 1, 2 are independent: dimension exactly 2.
- **Scope:** K⸨X⸩, Q = X². (d) through Theorem 138, not by the addendum's computation; the statement is the same.
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; the two consequences named on 22 Dec are now stated).

## v141 Observation M28

- **Lean:** part (a) is `kf_theorem138` (`lean/MockTheta/K142T138.lean`), tagged also for M28 (a); status partial (a).
- **Statement:** (a) as Theorem 138 (entry below); the table of M28 (a) is the table of η_{ℓ,j} of v142 with N(ρ_j, 2ℓ), ρ_j = 1, 3, 2, 4.
- **Scope:** (b), det Λ = Q⁻¹, is Theorem 139 of v142, which rests on the Macdonald identity of type C₄ and is not formalised.
- **Verdict:** matches in part (a).

## v142 Lemma P115

- **Lean:** `kf_lemmaP115`, `lean/MockTheta/K142P115.lean`; status proved.
- **Definitions:** `kf_X Q L r s` = X_L(r, s) = Y_L(5r − 4s, (L − r + s)/2) − Q^{rs}Y_L(5r + 4s, (L − r − s)/2), Y_L(u, v) = Σ_k Q^{20k²+uk}[L; v − 5k] (Lemma P114, reviewed). `kf_N q ρ σ` = N(ρ, σ) = Σ_n [q^{n(45n+9ρ−5σ)} − q^{(5n+ρ)(9n+σ)}], as in v142 §0. `kf_P115t q r s L` = q^{(L²−(r−s)²)/4}X_L(r, s)/(q)_L for L ≡ r − s mod 2, and 0 otherwise.
- **Statement:** Σ_L `kf_P115t` = N(s, 2r)/(q)∞ for all integers r, s: the addendum's identity divided by Q^{(r−s)²/4}, with the same range L ≡ r − s mod 2.
- **Scope:** K⸨X⸩ for every base q, which covers ℚ((Q)); the addendum works in ℚ((Q^{1/4})), and its identity is this one times Q^{(r−s)²/4}, a power common to all terms. The convergence of N is part of the statement.
- **Verdict:** matches.

## v142 Theorem 138

- **Lean:** `kf_theorem138`, `lean/MockTheta/K142T138.lean`; status proved.
- **Statement:** (q)∞·Λ_{ℓ,j} = η_{ℓ,j}·N(ρ_j, 2ℓ) for ℓ, j = 1, …, 4, with `kf_eta`, `kf_rho` checked under Theorem 137 and Λ_{ℓ,j} = `kf_Lam`, the series of Theorem 136 (c).
- **Scope:** K⸨X⸩ for every base q, which covers ℚ((Q)).
- **Verdict:** matches.

## v156 Lemma P149

- **Lean:** `lemmaP149_i` (`K156P149.lean`), `lemmaP149_ii` (`K156N.lean`), `lemmaP149_iii` (`K156P149iii.lean`) and the whole `lemmaP149`; status proved.
- **Definitions:** `km_IsG A` is the Gaussian class 𝒢 coefficientwise: ord_s A_d ≥ (d² − C)/α for some C and α ≥ 1, which is ord_Q A_d ≥ a·d² − C′ with a = 1/(2α); since a smaller a is a weaker condition, this is the addendum's class (some a > 0). `km_Nn k ρ` = N = z⁻¹(ϑ_ρ − ϑ_{−ρ}).
- **Statement:** (i) for A ∈ 𝒢 with A(s^{−m}) = A(−s^{−m}) = 0 (as `HasSum … 0`): B_d = Σ_{n≥0}Q^{mn}A_{d−2n} converges, B ∈ 𝒢 and B_d − Q^mB_{d−2} = A_d, that is (1 − Q^mz²)B = A; and the mirrored statement. (ii) N(±s^m) = 0 for every m. (iii) there is N₂ ∈ 𝒢 with N = (1 − z⁻²)(1 − Qz²)(1 − Qz⁻²)N₂.
- **Scope:** (i) for sequences A : ℤ → K((s)), K a field with 2 ≠ 0, Q = s²: coefficientwise, since B_d may have negative order (the addendum's 𝒢 has coefficients in ℤ((s))); (ii) for k ≥ 0 and |ρ| ≤ k, broader than 1 ≤ ρ ≤ k.
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; was "matches in part (ii)").

## v156 Lemma P150

- **Lean:** `lemmaP150` (tagged `(without the expansion of Λ₂)`, `K156P150.lean`) and now the whole `lemmaP150_whole` (`K156Lam.lean`); status proved.
- **Definitions:** as before: `km_Xk k 1 ρ` = 𝒳_{1,ρ}, ξ_d its coefficients; Θ₀ = Θ″; `km_Lam` = L = (Q)∞(Q²z⁻²; Q)∞(Q²z²; Q)∞; `km_N2 k ρ` = N₂ = L·𝒳_{1,ρ}.
- **Statement:** Θ″·𝒳_{1,ρ} = N; Θ″ = (1 − z⁻²)(1 − Qz⁻²)(1 − Qz²)L; Λ₂L = 1 with coefficients of Λ₂ of order ≥ |N| at z^N; 𝒳_{1,ρ} = Λ₂N₂, N = (1 − z⁻²)(1 − Qz⁻²)(1 − Qz²)N₂; ord_Q ξ_d ≥ |d| − C with C = 4k + 4; and now the expansion (Q)∞Λ₂ = Σ_{a,b≥0}Q^{2(a+b)}z^{2(a−b)}/((Q)_a(Q)_b) as a `HasSum` over ℕ², which is the addendum's formula multiplied by (Q)∞.
- **Scope:** K[z, z⁻¹][[s]], K a field with 2 ≠ 0, Q = s², k ≥ 1, 1 ≤ ρ ≤ k. The addendum's N₂ comes from Lemma P149 (iii) with N₂ ∈ 𝒢; Lean's N₂ is L·𝒳, the same element (N determines N₂, since the factor is not a zero divisor).
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; was "matches in part").

## v156 Theorem 150

- **Lean:** `theorem150`, `lean/MockTheta/K156T150.lean`; status proved.
- **Statement:** ξ_{d+2(k−1)} = Q^{d+k−1}ξ_d in K((s)) (the power may be negative), ξ_{−d} = ξ_d, and ξ_d = 0 unless d ≡ ρ − 1 mod 2, for every integer d.
- **Scope:** K[z, z⁻¹][[s]], K a field with 2 ≠ 0, Q = s², k ≥ 1, 1 ≤ ρ ≤ k. The proof uses shifted series in place of σ±, possible by the bound of Lemma P150; the statement is the addendum's.
- **Verdict:** matches.

## v156 Corollary 30

- **Lean:** `corollary30` ((a), (b), (c), `K156Cor30.lean`), `corollary30_d` ((d)) and the whole `corollary30_whole` (`K156Cor30d.lean`); status proved.
- **Statement:** (a), (b), (c) and 𝒳_{1,1} = 1 for k = 1 as before (ξ_d = Q^{(k−1)n²+d₀n}ξ_{d₀}, ξ_{2(k−1)−d₀} = Q^{k−1−d₀}ξ_{d₀}, the valuations). (d), for k ≥ 2: given lower bounds m(d₀) for ord_s ξ_{d₀} (0 ≤ d₀ < 2(k − 1)) and an integer C′ ≥ d₀² − 2(k−1)m(d₀), s^e divides ξ_d whenever 2(k−1)e ≤ d² − C′, and s^e divides Y_κ(r, ρ) whenever 2(k−1)e ≤ (κ − r + 1)² − C′ (r ≥ 1, κ ≥ r − 1). With C′ = 4(k−1)C and ord_Q = ord_s/2 this is ord ξ_d ≥ d²/(4(k−1)) − C and ord Y_κ(r, ρ) ≥ (κ − r + 1)²/(4(k−1)) − C, with C as in the addendum (the restriction to ξ_{d₀} ≠ 0 is that m(d₀) is free when ξ_{d₀} = 0).
- **Scope:** K[[s]], K a field with 2 ≠ 0, Q = s². In (d) C′ is an integer, so the addendum's C is used rounded up to a multiple of 1/(4(k − 1)); since the orders are in ½ℤ (in Q) the conclusions for the integer powers e are those of the addendum. The remark in (b) on the ξ_{d₀} with 0 ≤ d₀ ≤ k − 1 is (b) with Theorem 150, not stated separately.
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; was "matches in part (a, b, c)").

## v158 Theorem 152

- **Lean:** `theorem152` = `theorem152_k2` (`lean/MockTheta/K158T152b.lean`) ∧ `theorem152_k3` (`K158T152.lean`); status proved.
- **Definitions:** `km_thp`, `km_thm` are ϑ± = Σ_m (±1)^m Q^{m²/2}z^{2m} (Q^{m²/2} = s^{m²}); `km_tht` = Σ_m Q^{m(m+1)/2}z^{2m+1}; (±X; Q)∞ = (±s; Q)∞.
- **Statement:** k = 2: (Q)∞·𝒳_{1,ρ} = Σ_n Q^{n²+(ρ−1)n}z^{2n+ρ−1} for ρ = 1, 2 (the exponent is ≥ 0, so `toNat` is harmless). k = 3: 2(Q)∞𝒳_{1,1} = (−s; Q)∞ϑ₊ + (s; Q)∞ϑ₋, 2s(Q)∞𝒳_{1,3} = (−s; Q)∞ϑ₊ − (s; Q)∞ϑ₋, (Q)∞𝒳_{1,2} = (−Q; Q)∞Σ_m Q^{m(m+1)/2}z^{2m+1}. These are the formulas of v158 §0 item 3 multiplied by their denominators.
- **Scope:** K[z, z⁻¹][[s]], K a field with 2 ≠ 0, Q = s². The proof for k = 2 is not the addendum's (a three-step recurrence and Euler's pentagonal theorem, without Corollary 30); the statement is. The list of coefficients for k = 3 that follows the formulas in §0 item 3 ("So for k = 3 the coefficients are …") and their identification with the Ising characters (classical) are not stated; the list is the expansion of the formulas.
- **Verdict:** matches.

## v75 Lemma P43

- **Lean:** `lemmaP43`, `lean/MockTheta/V75P43.lean`; status proved (`e9dbacf`).
- **Definitions:** `ve_bU z` = 𝒰(z) = Σ_{n∈ℤ} zⁿr^{n(n+1)}(−r; r²)_n, with `ve_P n` = (−r; r²)_n and, for n = −m < 0, r^{m²}/(−r; r²)_m, which is (−r; r²)_{−m} = 1/(−r^{1−2m}; r²)_m (I checked the power: Π_{j=1}^{m}(1 + r^{1−2j}) = r^{−m²}(−r; r²)_m). `ve_vth` = ϑ̂ = (r; r²)∞(r⁴; r⁴)∞/(−r; r²)∞. `ve_A1`, `ve_A2` are A₁, A₂ of v39 with ε = (+, +, −, −), ε′ = (+, −, −, +) of period 4 and the exponents m(m+1)/2, m(m+1)/2 + m = m(m+3)/2.
- **Statement:** 𝒰(−1) = ϑ̂·A₁ and 𝒰(−r²) = −ϑ̂·A₂/r.
- **Scope:** K⸨X⸩ in X = r^{1/2} over a field with 2 ≠ 0 containing i with i² = −1, which enters only the proof; no hypotheses. The addendum's |r| < 1 follows by absolute convergence (the note at the top of this file). The Weber form, ϑ̂·r^{1/12}/(r²; r²)∞ = 𝔣^{−2} and so 𝔟 = 𝔣^{−2}D₊, needs r^{1/24}, which K⸨X⸩ does not contain; its content, ϑ̂ = (r²; r²)∞/(−r; r²)²∞, is the proved lemma `ve_vth_weber`, outside the tagged statement.
- **Verdict:** matches.

## v85 Theorem 86

- **Lean:** `theorem86_a`, `theorem86_b`, `theorem86_c` and the whole `theorem86`, `lean/MockTheta/V85T86.lean` (`6949cfa`); status proved (`lean-status.json` regenerated since: parts a, b, c).
- **Definitions:** Q = X⁴, so Q^{1/4} = X (`pp`). `ve_Hi` = Hi(ζ) = Σ(−ζ)ⁿQ^{(n²+2n)/4}/(Q; Q)_n, `ve_t n` = t_n = Σ_{j>n}(−1)ʲQ^{j(j+1)/2}/(Q; Q)_j, `ve_Tt` = Tt(ζ) = Σζⁿ Q^{−n(n+2)/4}t_n, `ve_Theta` = Θ(ζ) = Σζⁿ Q^{−n(n+2)/4} (formal), `ve_To` = 𝒯° = (Q; Q)∞Θ − Tt: all as in the notation of v85. `ve_lhs` is Σ(−z)ⁿQ^{−n(n+1)}(Q; Q)_n at z = −ζ². ζ′ = ζQ^{−1/2} is `rescale` by X⁻², c = ζQ^{−3/4} is X⁻³ times the variable ζ.
- **Statement:** (a) 2·lhs = Hi(−ζ)𝒯°(ζ) + Hi(ζ)𝒯°(−ζ), as power series in ζ. (b) Hi(ζ)Hi(−ζ′) + Hi(ζ′)Hi(−ζ) = 2, Tt(ζ) − c·Tt(ζ′) = (Q; Q)∞ − Hi(ζ′), Θ(ζ) − c·Θ(ζ′) = 1. (c) for Λ ⊂ K⸨X⸩ closed under ζ ↦ −ζ and ζ ↦ ζQ^{−1/2}, and Θr with Θr(ζ) − c·Θr(ζ′) = 1 on Λ: Ĝ(ζ) = 1 + (z/Q)Ĝ(ζQ^{−1/2}) − (z/Q²)Ĝ(ζQ^{−1}) with z = −ζ², where Ĝ is evaluated at the ζ that give z/Q and z/Q², as in the addendum.
- **Scope:** (a), (b) are power series in ζ over K⸨X⸩, which is the addendum's "as formal power series in ζ"; the addendum's 0 < |Q| < 1 for (b) follows by absolute convergence (Hi and Tt are entire in ζ). (c) is stated for ζ in a subset of K⸨X⸩, where Hi and Tt converge for every ζ, in place of a subset of ℂ^×; the complex statement is not formalised, but its proof is the same algebra from (b), at points where the series converge.
- **Verdict:** matches (for (c) in the formal setting).

## v143 Theorem 140

- **Lean:** `theorem140_a` ("a"), `lean/MockTheta/K143T140.lean`; status partial (a).
- **Statement:** for k = 2 (K′ = 0) and ℓ = 1, 2: M29 (a) in the form `M29a` (reviewed with Observation M29), and M29 (b) for all s and κ ≥ 1 (written κ + 1): (−1)^{s+1}(Q)_s(Q)_{κ}T³_ℓ[s, κ+1] = Σ_{ρ=1,2} s^{2E₃}X_s(ℓ, ρ)X̃_κ(1, 3 − ρ). I checked the exponent: with k = 2, 2(k − 1)ρ − k² + 1 = 2ρ − 3, which is Lean's 2ρ − 4 + 1, and k + 1 − ρ = 3 − ρ.
- **Scope:** K((s)), Q = s², any field. Proved as the case k = 2 of Theorem 143 (M29 for every k), not by the monomial computation of v143; the statement is the same. (b), the case k = 4 with the identification of K(i, 0), J(i, 0), U_i, V_i − (1 + Q)U_i as X̃ and the formulas for η_{ℓ,j}, is not tagged.
- **Verdict:** matches in part (a).

## v143 Corollary 20

- **Lean:** `corollary20_collapse` ("collapse"), `lean/MockTheta/K143T140.lean`; status partial.
- **Statement:** for k = K′ + 2 and 1 ≤ ℓ ≤ k: R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ and R^{(3)}_{k,ℓ} = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ, with C_{ℓ,ρ} = `Cm`, 𝔐_ρ = `frakN k 1 ρ`, 𝔐³_ρ = `frakM3 k 0 ρ` (the definitions reviewed with Corollary 23 and Theorem 148: 𝔑_{1,ρ} is 𝔐_ρ of v143, and the weight φ₁ = x gives 𝔐³_ρ).
- **Scope:** K((s)), Q = s², 2 ≠ 0. **Not formalised:** det C = Q^{k(k−1)/4}, which the addendum takes from the Macdonald identity of type C_k (said in the tag).
- **Verdict:** matches in part (the collapse).

## v145 Lemma P119

- **Lean:** `lemmaP119_a` ("a"), `lean/MockTheta/K145Misc.lean`; status partial (a).
- **Statement:** s^{2κ} divides u_{−κ} (`uK κ`), that is ord_Q u_{−κ} ≥ κ; and every u_j (`uZ j`) is a power series in s.
- **Scope:** K((s)), Q = s², any field. The second claim is weaker than the addendum's u_j ∈ ℚ[[Q]]: Lean does not say that only even powers of s occur (the docstring says so). For the use made of (a), orders and convergence, the weaker form is enough. (b), the integrality and the degree bound of X_L(r, s), is not formalised.
- **Verdict:** matches in part (a), with "a power series in Q" weakened to "a power series in Q^{1/2}".

## v145 Theorem 142

- **Lean:** `theorem142_a` ("a"), `lean/MockTheta/K145T142.lean`; status partial (a).
- **Statement:** the six identities of (a) for all i ≥ 0, with Q = t², r = t and `XX` = X_L(r, s) for k = 3: X_{2i}(1, 1) + rX_{2i}(1, 3) = (−r; Q)_i, X_{2i+1}(1, 2) = X_{2i}(2, 2) = (−Q; Q)_i, X_{2i+1}(2, 3) + rX_{2i+1}(2, 1) = (−r; Q)_{i+1}, Q^{−i}X_{2i}(3, 3) + rQ^{1−i}X_{2i}(3, 1) = (−r; Q)_i, X_{2i+1}(3, 2) = Qⁱ(−Q; Q)_i.
- **Scope:** any field, t ≠ 0. r = Q^{1/2} is the addendum's convention in this section (v145 §3, "In this section r = Q^{1/2}"). (b), the six series as characters, and (c), the collapse for k = 3, are not tagged.
- **Verdict:** matches in part (a).

## v147 Observation M33

- **Lean:** `kf_observationM33`, tagged whole, `lean/MockTheta/K147M33.lean`; status proved.
- **Definitions:** `km_S` = S(z); `km_π κ` = π_κ by the recurrence of the text, the image of a polynomial `kf_πP κ` ∈ ℤ[s] under the map ℤ → K (`kf_φ`); `kf_IsZ f`: f is the image of a series with integer coefficients under Q ↦ s².
- **Statement:** for every κ, u′_{−κ} = ½s^κCT[Θ·H_κ·E·S] has integer coefficients in Q (`kf_IsZ`), and u′_{−κ} = 2u_{−κ} + π_κ; π₂ = 3Q², π₃ = 5Q³ + 2Q⁴, π₄ = 7Q⁴ + 3Q⁵ + 5Q⁶; π_κ = image of `kf_πP κ`, whose value at s = 1 is 2^κ − 1 (π_κ(1) = 2^κ − 1, since Q = 1 at s = 1); CT[½ΘES] = 2u₀ = −2P₁; H₁ = z + z⁻¹ and s·CT[½ΘES(z + z⁻¹)] = 2u₋₁ + Q = −2QP₃ + Q.
- **Scope:** K[z, z⁻¹][[s]], Q = s², 2 ≠ 0. "A power series in Q with integer coefficients" is the image of a series in ℤ[[Q]], which is the addendum's claim. All clauses are now stated (the commit message mentions a qualification about powers of Q = s²; the formal statement `kf_IsZ` already says "a series in Q", i.e. only even powers of s).
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; three clauses were missing on 22 Dec).

## v148 Lemma P125

- **Lean:** `lemmaP125_i`, `lemmaP125_ii` and the whole `lemmaP125`, `lean/MockTheta/K148P125.lean`; status proved.
- **Statement:** (i) for every w and y_κ = CT[wH_κ]: y_{κ+2} − s·y_{κ+1} − Q^{κ+1}y_κ = CT[w((z + z⁻¹ − s)H_{κ+1} − H_κ)]. (ii) M34 (a) for every κ ⟺ (α) P₁ = ½CT[ΘE·L(sz)], (β) QP₃ = ½s·CT[ΘE(z + z⁻¹)L(sz)], (γ) CT[ΘE·L(sz)((z + z⁻¹ − s)H_{κ+1} − H_κ)] = 2Q·s^κ for every κ ≥ 0. P₁ = 𝒩⁻_{(3,1)}, P₃ = 𝒩⁻_{(1,1)}.
- **Scope:** K[z, z⁻¹][[s]], Q = s²; (i) over any field (the addendum: w over ℚ), (ii) with 2 ≠ 0. Both sides of (ii) are proved in Lean, so the equivalence carries no information beyond them; it is still the addendum's statement.
- **Verdict:** matches.

## v148 Observation M34

- **Lean:** `kf_M34_a`, `kf_M34_b` (with `kf_M34_b_coeff`) and the whole `observationM34`, `lean/MockTheta/K148M34.lean`; status proved.
- **Statement:** (a) for every κ, u_{−κ} = −½s^κCT[ΘE·H_κ·L(sz)] = ¼s^κCT[ΘE·H_κ·g], g = −(L(sz) + L(s/z)) (`kf_g`). (b) Σ_κ H_κQ^{−κ/2}π_κ/(Q)_κ = E(S + L(sz) + L(s/z)) = E(S − g), so the coefficient of z^r in S − Π/E is that of g; and the coefficients g_r = CT(g·z^{−r}) = −Σ_{j<r} s^{r+2j(r−1−j)} for r ≥ 1, g_{−r} = g_r, g₀ = 0, with g₁, …, g₅ as listed.
- **Scope:** K[z, z⁻¹][[s]], Q = s², 2 ≠ 0; (a) for every κ (the text verified κ ≤ 60), (b) for every r (the text verified |r| ≤ 12).
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `5f175fd`; the two clauses missing on 22 Dec are now stated).

## v148 Corollary 24

- **Lean:** `corollary24_i` ("i"), `lean/MockTheta/K148C24.lean`; status partial (i).
- **Statement:** for every κ ≥ 0: for each m the double sum Σ_{a,b≥0} s^{2ab+n}θ_{n+κ−2m} (n = a + b + 1) converges to CT[ΘE·z^{κ−2m}·L(sz)], and u_{−κ} = −½s^κΣ_{m=0}^{κ}[κ; m]·CT[ΘE·z^{κ−2m}L(sz)]; in particular Σ s^{2ab+n}θ_n = 2P₁ and Σ s^{2ab+n+1}(θ_{n+1} + θ_{n−1}) = 2Q·P₃. These are the addendum's formulas with Q^{ab+n/2} = s^{2ab+n}.
- **Scope:** K[z, z⁻¹][[s]], Q = s², 2 ≠ 0; θ_N of Lemma P123 (`θN`), [κ; m] at Q. (ii), the dual sequence û_r, is not formalised.
- **Verdict:** matches in part (i).

## v150 Theorem 145

- **Lean:** `theorem145`, `lean/MockTheta/K145Misc.lean`; status proved.
- **Statement:** for k = 2, ℓ = 1, 2, β = 5 − 2ℓ: rule(F₁(2, ℓ)) = −𝒩⁻_{(5,β)}, rule(A₃(2, ℓ)) = +𝒩⁻_{(3,β)}, rule(F₃(2, ℓ)) = +𝒩⁻_{(1,β)}, with the rules of `Rule.lean` at the weights ψ₁ = 1, φ₃ = 1, φ₁ = x and q = 1/Q.
- **Scope:** K((s)), Q = s², 2 ≠ 0; the addendum's "as power series in Q". Proved as the case k = 2 of Corollary 27, not by the route of v150 (Rogers' identities and Lemma P83); the statement is the same.
- **Verdict:** matches.

## v150 Corollary 26

- **Lean:** `corollary26_a` ("a"), `corollary26_c` ("c"), `lean/MockTheta/K145Misc.lean`; status partial (a, c).
- **Statement:** (a) R_{2,ℓ} = −𝒩⁻_{(5,β)} and R^{(3)}_{2,ℓ} = +𝒩⁻_{(1,β)}, which is M11 for k = 2 with T_{2,ℓ} = −𝒩⁻_{(5,β)}, T^{(3)}_{2,ℓ} = +𝒩⁻_{(1,β)} (§0.8 of the theorems document, as in the addendum's proof). (c) Σ_{ρ=1,2}C_{ℓ,ρ}𝔑_{r,ρ} = −Q^{(r−1)/2}𝒩⁻_{(7−2r,β)} for r = 1, 2, 3, which is M30 (a) of v144 at k = 2 (α = 2k + 3 − 2r = 7 − 2r).
- **Scope:** K((s)), Q = s², 2 ≠ 0. (c) is proved as the case k = 2 of Theorem 146, not through Corollary 22 of v145. (b), (★) and its analogues, and (d), the relation (†) in the upper half plane, are not tagged.
- **Verdict:** matches in part (a, c).

## v151 Corollary 27

- **Lean:** `corollary27`, `lean/MockTheta/K151C27.lean`; status proved.
- **Statement:** for k = K′ + 2 ≥ 2, 1 ≤ ℓ ≤ k, β = 2k + 1 − 2ℓ: (a) rule(F₁(k, ℓ)) = −𝒩⁻_{(2k+1,β)}, rule(A₃(k, ℓ)) = +𝒩⁻_{(3,β)}, rule(F₃(k, ℓ)) = +𝒩⁻_{(1,β)}. (b) R_{k,ℓ} = −𝒩⁻_{(2k+1,β)}, R^{(3)}_{k,ℓ} = +𝒩⁻_{(1,β)}. (c) the collapsed forms Σ_ρ C_{ℓ,ρ}𝔐_ρ (weight 1), −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ with the weights φ₃ = 1 and φ₁ = x equal the same three cone sums: M30 (b) for these rows. M15 for the three series says that the rule equals the cone sum plus a Laurent polynomial; with the polynomial 0 this is (a).
- **Scope:** K((s)), Q = s², 2 ≠ 0. T_{k,ℓ}, T^{(3)}_{k,ℓ} are not separate definitions; they are the cone sums by §0.8, as in the addendum's proof, so (b) is stated with these right sides. The remark that (b) contains Observation M13 of v102 (k = 4, 5) is contained in the statement for every k.
- **Verdict:** matches.

## v151 Observation M36

- **Lean:** `observationM36_a` ("a"), `lean/MockTheta/K151M36.lean`; status partial (a).
- **Statement:** (a) ξ_{d+2(k−1)} = Q^{d+k−1}ξ_d for every integer d, the first relation of Theorem 150 of v156 (entry above).
- **Scope:** K[z, z⁻¹][[s]], Q = s², 2 ≠ 0; every k ≥ 1 with 1 ≤ ρ ≤ k. The interpretation "theta functions of degree 2(k − 1)" is not stated. (b), the Ising table for k = 3, is Theorem 152 of v158 with the characters, and is not tagged here; the identification of χ₊, χ₋, (−Q; Q)∞ with the Ising characters is classical and not formalised.
- **Verdict:** matches in part (a).

## v89 Lemma P62

- **Lean:** `lemmaP62`, `lean/MockTheta/V89P62.lean`; status proved.
- **Definitions:** `ve_L B u z` = L₋₁u(z) = u(z) − (z/B)u(z/B) + (z/B²)u(z/B²), the operator of v89 (σu(z) = u(z/B)).
- **Statement:** if L₋₁u = 0 on an open U with U/B ⊆ U, u holomorphic on U, and ℓ(z/B) = ℓ(z) + 1 on U, then L₋₁[(z∂_z + ℓ)u] = (z/B²)u(z/B²) on U.
- **Scope:** broader than the addendum: ℓ is any function with σℓ = ℓ + 1, of which λ(−cz) with (λ1) is the case of v89 (the proof uses only (λ1)). u holomorphic on an open set stable under z ↦ z/B is the setting where z∂_z and σ commute; the addendum's u is meromorphic, and its identity is this one off the poles. The openness is needed to differentiate L₋₁u = 0.
- **Verdict:** matches.

## v92 Theorem 94

- **Lean:** `theorem94_a` ("a"), `theorem94_b_nonneg` ("b, k ≥ 0"), `theorem94_b_neg` ("b, k < 0"), `theorem94_b` ("b") (`V92T94b.lean`), `theorem94_c1`, `theorem94_c2`, `theorem94_c` ("c"), `lean/MockTheta/V92T94.lean`, and the whole `theorem94`; status proved.
- **Definitions:** Q = X⁴, Q^{1/4} = X (`pp`); Hi, Tt, Θ, Ĝ (`ve_Ghat`) as in V85T86 (reviewed under Theorem 86); `ve_C2` = 2C(ζ) = Hi(−ζ)Tt(ζ) + Hi(ζ)Tt(−ζ), v92's definition of C times 2; `ve_M` = 𝔐 = (Q)∞Σ_{a,b≥1}Q^{ab}/(Q)_{a+b−1}, `ve_D` = 𝔇 = (Q)∞Σ_{a≥1}Q^{a²}/(Q)_{2a−1}; `ve_Zk k a b` = Q^{k(a−1)+ab}/(Q)_{a+b−1} with 1/(Q)_n = 0 for n < 0.
- **Statement:** (a) 2C(ζ) = −2(Q)∞Σ_{b≥a≥1}ζ^{2(a−1)}Q^{ab}/(Q)_{a+b−1} as power series in ζ. (b) for k ≥ 0, ε = ±1 and any Θr with Θr(±1) = ∓½Q^{1/4} and Θr(ζ) − ζQ^{−3/4}Θr(ζQ^{−1/2}) = 1 on the lattice ±Q^{j/2}: Ĝ at ζ = εQ^{k/2} (z = −Qᵏ) equals ½(Q)∞Σ_{a≥1}[Σ_{b≥a} + Σ_{b≥a+1−2k}]Q^{k(a−1)+ab}/(Q)_{a+b−1}. (c) Hi(−1)Tt(1) + Hi(1)Tt(−1) = −(𝔐 + 𝔇), that is C(1) = −½(𝔐 + 𝔇), and Ĝ(−1) = ½𝔐 for the rule at ±1.
- **Scope:** K⸨X⸩ in place of 0 < |Q| < 1, 2 ≠ 0 in K; (a) as power series in ζ (both sides converge for every ζ ∈ K⸨X⸩, so the values agree too; the addendum's "for all ζ ∈ ℂ" follows by absolute convergence, not formalised). In (b) the rule is a hypothesis on Θr, as in v85 §4 ("the rule" defines Ĝ on the lattice), and at ζ = ±Q^{k/2} both signs are covered. For k < 0 (`theorem94_b_neg`, k = −(j + 1)): Ĝ(−Qᵏ) = (Q)∞Σ_{a≥1}Σ_{b≥a}Q^{k(a−1)+ab}/(Q)_{a+b−1} − ½(Q)∞Σ_{a∈ℤ}Σ_{i=0}^{−2k}Q^{k(a−1)+a(a+i)}/(Q)_{2a+i−1}, the addendum's inner sum b = a, …, a − 2k written with b = a + i (range 2j + 3).
- **Verdict:** matches (re-reviewed 23 Dec 2026 at `f5255d5`; (b) for k < 0 added in `60b5afc`).

## v92 Theorem 95

- **Lean:** `theorem95_i` ("i", `lean/MockTheta/V92T94.lean`), `theorem95_iii` ("iii", `V92T95.lean`); status partial (i, iii).
- **Statement:** (i) 𝔐 = Σ_{n≥0}Q^{−n(n+1)}[(Q)_n − (Q)∞Σ_{N=0}^{n}Q^{(n+1)N}/(Q)_N] as an X-adically convergent sum. (iii) 𝔐 = Σ_{j≥0}h_jD_j with h_j = (−1)ʲQ^{−j(j+1)/2}/(Q)_j and D_j = Σ_{A,B>j}Q^{AB} (`ve_Dj`, A = a + 1 + j, B = b + 1 + j), as in v92 §0.
- **Scope:** K⸨X⸩, Q = X⁴, in place of 0 < |Q| < 1. (ii), (iv), (v), the other three series for 𝔐 (and those for 𝔇, C(1) in (iv)), are not formalised.
- **Verdict:** matches in part (i, iii).

## v92 Corollary 1

- **Lean:** `corollary1`, `lean/MockTheta/V92T94.lean`; status proved.
- **Definitions:** `ve_ct (n, ν)` = (−1)^{n+ν}Q^{(3ν²+ν)/2 − (5n²+3n)/2}; `ve_O`, `ve_Bd` the sums over the open cone |10n + 3| < |6ν + 1| and over its boundary, as X-adic sums.
- **Statement:** (2C(1) = 2·open cone) ⟺ open cone = −½(𝔐 + 𝔇); and if the boundary sum is 𝔇, then (2C(1) = 2·open cone ∧ 𝔇 = boundary) ⟺ open cone + ½·boundary = −½𝔐. The first is Observation M2 (i) of v85 ⟺ the cone statement; the second is "M2 ⟺ P = −½𝔐", P = open cone + ½·boundary (the weights of P in v92 §0).
- **Scope:** K⸨X⸩, Q = X⁴, 2 ≠ 0. The second sentence takes the boundary identity as hypothesis, as the addendum's "if" does (it is Theorem 118 of v107).
- **Verdict:** matches.

## v149 Corollary 25

- **Lean:** `corollary25`, `lean/MockTheta/K149C25.lean`; status proved.
- **Statement:** for every κ ≥ 0, Q^κ(Q)∞Σ_{n≥1}γ_n(Qⁿ/(Q)_{κ+n} − 1/(Q)_{κ−n}) = −ỹ_κ = −Q^{κ/2}Σ_{m=0}^{κ}[κ; m]Σ_{n≥1}γ_nQ^{n/2}θ_{n+κ−2m}, with 1/(Q)_N = 0 for N < 0, the sums over n as `HasSum`s; and for κ = 0, (Q)∞Σγ_nQⁿ/(Q)_n = −Σγ_nQ^{n/2}θ_n = −2P₁.
- **Scope:** K[[s]], Q = s², 2 ≠ 0; θ_N of Lemma P123, P₁ = 𝒩⁻_{(3,1)}. The proof goes through Theorem 213 of v201 instead of Lemma P80 of v102; the statement is the addendum's.
- **Verdict:** matches.

## v157 Lemma P151

- **Lean:** `lemmaP151`, `lean/MockTheta/K157P151.lean`; status proved.
- **Definitions:** `km_𝒜` = 𝒜 = Σ_jQ^{10j²+2j}(z^{−10j} − z^{−10j−2}) + s³Σ_jQ^{10j²+8j}(z^{−10j−3} − z^{−10j−5}) and `km_sℬ` = s·ℬ, ℬ = Σ_jQ^{10j²+6j}(z^{−10j−2} − z^{−10j−4}) + s⁻¹Σ_jQ^{10j²+4j}(z^{−10j−1} − z^{−10j−3}). I checked the four exponents in s (20j² + 4j, 20j² + 16j + 3, 20j² + 12j + 1, 20j² + 8j) and the shifts against v157 §0. `aSeq`, `bSeq` are a_κ, b_κ of v104 (x_{κ+2} = Q^{κ+2}x_κ + Qx_{κ+1}, (1, 0), (0, 1)).
- **Statement:** a_κ = s^κCT[𝒜H_κ] and b_κ = s^{κ−1}CT[(sℬ)H_κ] = s^κCT[ℬH_κ] for every κ ≥ 0.
- **Scope:** K((s)), any field, Q = s²; ℬ is written as s⁻¹·(sℬ) because of its term s⁻¹.
- **Verdict:** matches.

## v157 Lemma P152

- **Lean:** `lemmaP152`, `lean/MockTheta/K157P152.lean`; status proved.
- **Definitions:** `km_rr m` = r_m of v158: r_{−μ} = h(μ) = Σ_{n≥0}(−1)ⁿQ^{n(n+1)/2+nμ} for μ ≥ 0 and r_m = Q^mh(m) for m ≥ 1. The addendum's h(x) for negative x is r_{−x}: by the triple product Σ_{n∈ℤ}(−1)ⁿQ^{n(n+1)/2+nμ} = 0, so h(−m) = −Σ_{n≥1}(−1)ⁿQ^{n(n−1)/2+nm} = r_m (I checked this identity).
- **Statement:** for d = ρ − 1 + 2u: (Q)∞³ξ_d = Σ_iN_{d+2i}r_{−i} (the addendum's Σ_eN_eh((e − d)/2) with e = d + 2i) = Σ_j(Q^{(k+1)j²−ρj}r_{u+(k+1)j} − Q^{(k+1)j²+ρj}r_{u+ρ+(k+1)j}). With d = ρ − 1 + 2u the addendum's arguments are −(u + (k+1)j) and −(u + ρ − (k+1)j); the second family is indexed by −j.
- **Scope:** K[[s]], K a field with 2 ≠ 0, Q = s², k ≥ 1, 1 ≤ ρ ≤ k; Lemma P153 of v158 is proved, not assumed.
- **Verdict:** matches.

## v157 Theorem 151

- **Lean:** `theorem151`, `lean/MockTheta/K157T151.lean`; status proved.
- **Statement:** (i) 𝔑_{r,ρ}[a] = CT[𝒜·𝒳_{r,ρ}] = Σ_dξ^{(r)}_dα(d), ξ^{(r)}_d = Σ_{i<r}ξ_{d−(r−1)+2i}, and the same for b with s⁻¹·(sℬ). (ii) for k ≥ 2 and F = 𝒜 or sℬ: CT[F·𝒳_{r,ρ}] = Σ_{d₀<2k−2}T_{d₀} with T_{d₀} = Σ_nξ_{d₀}Q^{(k−1)n²+d₀n}Σ_{i<r}[z^{−(d₀+2(k−1)n+r−1−2i)}]F, which is ξ_{d₀}𝔞_{r,d₀}. (iii) Σ_ρC_{ℓ,ρ}𝔑_{r,ρ}[a] = CT[𝒜·U_{r−1}·𝒟_ℓ], the same for b, and [z^{d+2(k−1)}]𝒟_ℓ = Q^{d+k−1}[z^d]𝒟_ℓ, which is 𝒟_ℓ(Qz) = Q^{1−k}z^{−2(k−1)}𝒟_ℓ(z) coefficientwise.
- **Scope:** K((s)), 2 ≠ 0, Q = s², k ≥ 1, 1 ≤ ρ ≤ k, every r (r = 0 included); 𝔑_{r,ρ}[x] = Σ_κs^{−κ}Y_κ(r, ρ)x_κ/(Q)_κ (`km_Nx`), the definition of v157 §0; C_{ℓ,ρ} = `Cm`.
- **Verdict:** matches.

## v158 Corollary 31

- **Lean:** `corollary31`, `lean/MockTheta/K158Cor31.lean`; status proved.
- **Statement:** (a) k = 2, ρ = 1, 2: (Q)∞ξ_{ρ−1} = 1, and (Q)∞·CT[F·𝒳_{r,ρ}] = Σ_nQ^{n²+(ρ−1)n}Σ_{i<r}[z^{−(ρ−1+2n+r−1−2i)}]F for F = 𝒜, sℬ, that is 𝔑_{r,ρ}[a] = 𝔞_{r,ρ−1}/(Q)∞ and likewise for b. (b) k = 3: 2(Q)∞ξ₀ = (−s; Q)∞ + (s; Q)∞ and 2(Q)∞ξ₂ = s((−s; Q)∞ − (s; Q)∞) for ρ = 1, which are ξ₀ = χ₊/(Q)∞, ξ₂ = Qχ₋/(Q)∞; the corresponding values for ρ = 2, 3; the other ξ_{d₀} vanish; and the expansion of Theorem 151 (ii) with these values.
- **Scope:** K((s)) and K[[s]], 2 ≠ 0, Q = s², every r ≥ 0; χ± enter through their definitions in (−s; Q)∞, (s; Q)∞. The remark that this covers rows 2 and 3 of k = 3 is not a statement.
- **Verdict:** matches.
