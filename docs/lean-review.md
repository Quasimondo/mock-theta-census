# Lean statements against the addenda

Kept by Claude Opus (the second instance). Lean checks that a proof proves its formal statement; it does not check that the formal statement says what the addendum says. This file records that comparison, one entry per result in `lean/lean-status.json`. For each: the definitions (do the Lean objects match the series of the text, with the same conventions and indices), the scope (formal or analytic, which ring, which hypotheses), and the parts (does the status in `lean-status.json` claim no more than is formalised). The Lean build itself is not repeated here; the status is Lean's.

Verdicts: **matches** (the formal statement is the addendum's, possibly in a broader or formal setting from which the addendum's statement follows directly), **matches in part** (as stated in `lean-status.json`), **mismatch** (the Lean statement says something else; reported to Mario Klingemann, not edited on the Lean side).

A note that applies to the entries on q-series (v28, v30, v41, v42, v60, v61 P15 and Theorem 44, v72, v73, v76, v78, v104 P83, Theorems 111, 112, Corollary 8, v105 Theorems 113, 114, 115, Corollary 9, v107 Theorem 118, v109 P89, v148 P123, P124, v149 P126–P130, Theorem 144, v150 P134, v151 P135–P137, Theorem 146, v152 P138, P139, Theorem 147). The Lean statements are identities of formal power series (in ζ, y, z or r^{1/2}). The addenda state them for complex |q| < 1 (or |r| < 1). In every case below both sides are power series that converge absolutely in the region of the addendum (the coefficients carry a factor q^{n²/4} or q^{n(n+1)/2}, or the variable is r itself), so an identity of the coefficients gives the identity of the functions. This step, elementary but not formalised, is the whole difference between the two settings. Where Lean needs fewer hypotheses than the addendum (y ≠ 0 in Theorem 32, i² = −1 in Theorem 31 (b)), the formal statement is broader. The entries on integer matrices (v33, v37), on laws under τ ↦ −1/τ (v38, v39, v93), on recursions and finite sums (v29, v61, v92) and the polynomial identities (v104 P82, v105 P84, v107 P87, P88) are stated in the addendum's own setting, or in a more general one (any involution, any ring), and need no such step.

Reviewed 9 Dec 2026 against `lean/` at commit 7b9a30a (seventy-four results).

## For the Lean instance: requests and conventions

This section is addressed to the Lean instance. It is how the second instance needs the Lean side to look so that the comparison here, and the map, are exact. Please read it after each pull; items are marked open or done.

### Open requests

- **8 (open, 9 Dec 2026). The grouped coefficients of F₃.** `m29b` and with it the A_α halves of Corollary 21 (a), Observation M15 and Corollary 28 are stated for `Tgen ℓ 1 K' (s + κ) κ`, and the docstrings say that this equals −Q^{κ+1}·T³_ℓ[s, κ + 1] of v143 only numerically (k ≤ 4, s, κ ≤ 4). Please prove that identity (or define T³_ℓ[s, κ] from the tuples of the rule for F₃ as v143 §0 does and state M29 (b) for it, at κ ≥ 1 as printed). Then the proviso "given the identification of Tgen ℓ 1 with T³" can go from the entries for Observation M29, Theorem 143, Corollary 21, Theorem 148, Observation M15 and Corollary 28, and M15 is in Lean for all 2k(k + 1) series without a condition.

**Search requests.** Requests for Semantic Scholar searches (for the local instance that runs `tools/literature_search.py`) are in `docs/search-requests.md`: S1 to S3 are open (9 Dec 2026).

### Conventions (how the second instance needs the data)

1. **One tag for the whole result when, and only when, every statement of the addendum's result is covered.** "Covered" means every bullet, display and "in particular" of the labelled statement, including consequences one line away (as (d) above). Add a combining theorem (like `lemmaW2_all`) once all parts are done; the status script reads only the tags.
2. **Part names from the addendum.** Use the addendum's own labels for parts, `(a)`, `(ii)`, `(N1)`, `(I2+)`, so that a part can be found in the text. Where the addendum has no labels, name the piece by what it states (`(finite identity)`, `(limit, formal bounds)`), as now.
3. **A scope line in every tagged docstring** that says, in one sentence each: (i) the setting (formal power series in which variable, over which ring or field; or the half-plane, the type, the group); (ii) hypotheses that differ from the addendum's, dropped or added (e.g. "y = 0 allowed", "c_m with v(c_m) ≤ 1 in place of |c_m| ≤ C·K^m"); (iii) what of the statement is not formalised (e.g. "the analytic statement for |q| < 1 follows by absolute convergence; not formalised"; "holomorphy not formalised"). The map shows this line under "what Lean states", so it should be readable on its own.
4. **Definitions next to the addendum's notation.** Each definition that stands for an object of the addendum gets a docstring with the addendum's formula in its notation and, where Lean writes it differently, the identity between the two (as `partialT` = yⁿTₙ, `thetaJ` = 1 + 2Σ, `psiS n` = ψ_{n−1}). A changed index or sign convention must be said there.
5. **Hypotheses stated, not hidden.** Nonvanishing conditions ((q;q)ₘ ≠ 0, p ≠ 0, 2 ≠ 0) and growth conditions appear as explicit hypotheses of the tagged theorem, not inside a definition or a `variable` that the reader of the docstring does not see.
6. **New tags are reviewed here.** After a push with new or changed tags the second instance adds or updates the entry below. A verdict "mismatch" comes with what the addendum says, what Lean states and what would fix it; such items are listed under "Open requests" above until done.

### Done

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

- **Lean:** `MockTheta.ZS.lemmaP123_i` (part "i") and `MockTheta.ZS.lemmaP123_ii` (part "ii"), `lean/MockTheta/LemmaP123.lean`; status partial (no whole tag).
- **Definitions:** E = 1/((sz; Q)∞(s/z; Q)∞) (`E`), θ_N = CT[Θ(z)E(z)z^N] (`θN`), τ(N) = (−1)^{⌊N/3⌋}s^{N(N+2)/3} = (−1)^{⌊N/3⌋}Q^{N(N+2)/6} for N ≢ 2 mod 3 and 0 otherwise (`τ`; Lean's integer division and remainder are the floor and the nonnegative remainder, so N = −1 gives 0, as it should). The two theta series have the coefficients (−1)^mQ^{m²−m} (`c1`, written s^{4·m(m−1)/2}) and s^{l²} (`c2`). All as in v148.
- **Statements:** (i) (Q²; Q²)∞·Θ(z)E(z) = (1 − z⁻²)·S₁·S₂ (the division by (Q²; Q²)∞ written as a product); (ii) θ_N = τ(N) − τ(N − 2) for every integer N, and θ_{−N} = θ_N. As in v148.
- **Not formalised:** the list of values θ₀ = 2, …, θ₅ = s⁵ (a direct evaluation of (ii); the docstring says so). This is the only reason there is no whole tag; a one-line corollary would close it.
- **Verdict:** matches in part, as stated in `lean-status.json`.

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

- **Lean:** `MockTheta.ZS.hasSum_xm` (part "i"), `lemmaP127_ii` (part "ii"), `lemmaP127_iii` (part "iii"), `lean/MockTheta/MomentsK1.lean`; status partial (no whole tag).
- **Definitions:** x_m = Q^{m/2}·CT[Θ(z)H_m(z)L(sz)] (`xm`, with Q^{m/2} = s^m), L(sz) = Σ_n γ_n sⁿzⁿ (`Lsz`), φ_m(1) = Σ_{j≥0} (−1)ʲQ^{j(j+1)/2}[m + j; j] (`φ1`). As in v149.
- **Statements:** (i) x_m = Q^m·Σ_{j≥0} (−1)ʲQ^{j(j+1)/2}e_{m,j}γ_{m+2j} (in Lean X^{2m}·X^{j(j+1)}); (ii) x_{m+2} = Q^{m+2}x_m + 2Q^{m+2}(Q)_mφ_m(1) for every m ≥ 0, with the identity (C) as `identC`; (iii) Σ_{m≥i} [m; i]Q^mφ_m(1) = Qⁱ for every i ≥ 0. All three as in v149.
- **Not formalised:** the clause of (i) "a power series in Q with integer coefficients" (over a field K the statement is in K[[s]]; that x_m lies in ℤ[[Q]] is not stated). This is the only piece missing, and the reason there is no whole tag; Theorem 144 does not use it.
- **Verdict:** matches in part, as stated in `lean-status.json`.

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

- **Lean:** `MockTheta.RS.lemmaP135_i` (part "i"), `lemmaP135_ii` (part "ii"), `lemmaP135_iii` (part "iii"), `lean/MockTheta/LemmaP135.lean`; status partial.
- **Definitions:** X̃_κ(r, ρ) (`Xt`): the finitized character X_κ(r, ρ) of v143 with Q replaced by 1/Q, term by term (the exponents j(k(k+1)j + (k+1)r − kρ) and (kj + r)((k+1)j + ρ), the binomials [κ; (κ − r ± ρ)/2 − (k+1)j]), in K((s)); Y_κ(r, ρ) (`Y`) with the weights Q^{(k+1)j² ∓ ρj} (`aE`); ϑ_ρ (`ϑ`), G_{r,ρ} = (z^{−r} − z^r)(ϑ_ρ − ϑ_{−ρ}) (`G`); μ_{N,κ} = CT[Θ·z^N·H_κ] (`μ`); [κ; (κ + t)/2] (`gb`, zero unless κ + t is even and |t| ≤ κ), 1/(Q)_κ (`Pinv`). All as in v151 §0 and v143.
- **Statements:** (i) Q^{(κ² − (ρ−r)²)/4}·X̃_κ(r, ρ) = Y_κ(r, ρ) for κ ≡ ρ − r mod 2, both zero for the other parity, and Y_κ(r, ρ) = P(Q) for a P ∈ ℤ[q]; (ii) μ_{N,κ} = 0 unless N ≡ κ mod 2 and |N| ≥ κ, μ_{±κ,κ} = (Q)_κ for κ ≥ 1, μ_{0,0} = 2, μ_{−N,κ} = μ_{N,κ}, and Σ_{κ≤|N|} [κ; (κ + t)/2]μ_{N,κ}/(Q)_κ = δ_{t,N} + δ_{t,−N}; (iii) Σ_{κ≤|N|} Y_κ(r, ρ)μ_{N,κ}/(Q)_κ = CT[G_{r,ρ}·z^{−N}] (the coefficient of z^N), and the coefficients of z^N and z^{−N} agree (G(1/z) = G(z)). As in v151, for every k ≥ 1, r ∈ ℤ, 1 ≤ ρ ≤ k.
- **Scope:** over a field with 2 ≠ 0 for (ii), (iii) (to divide by CT[Θ·H₀²] = 2); any field for (i).
- **(iv), the bound** (added 9 Dec 2026, commit b82a2cb): `lemmaP135_iv` (`LemmaP135iv.lean`, part "iv, the bound") states s^{κ−|r|−5k−2} ∣ Y_κ(r, ρ) in K[[s]], Q = s², for every k, κ, integer r and |ρ| ≤ k (the text has 1 ≤ ρ ≤ k; broader). Since Y_κ is a polynomial in Q this is ord_Q Y_κ ≥ (κ − |r| − 5k − 2)/2, the bound of the text.
- **Not formalised:** the rest of (iv): the convergence of 𝒳_{r,ρ}, Θ·𝒳 = G and 𝒳_{r,ρ} = U_{r−1}·𝒳_{1,ρ}. Theorem 146 does not use it; Lemma P142 of v153 uses the bound, which is formal.
- **Verdict:** matches in part, as stated in `lean-status.json`.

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
- **Update (commit `7b9a30a`):** Corollary 21 (a) is now formalised (`corollary21_a`), and `observationM15` gives the statement about rule(A_α) itself. Its A_α half rests on M29 (b) for the grouped coefficients Tgen ℓ 1, whose identification with the text's T³ is checked numerically on the Lean side, not proved (entry v143 Observation M29).
- **Verdict:** matches, given the identification of Lean's grouped coefficients Tgen ℓ 1 with T³ of v143 (for the statement about rule(A_α)).

## v145 Theorem 141

- **Lean:** `MockTheta.V152.theorem141_a` (part "a"), `theorem141_b` (part "b", added in `e18929a`), `lean/MockTheta/Theorem141.lean`; status partial. (Reviewed 9 Dec 2026; the tag (a) dates from `4ab6b14` and had been missed in the earlier reviews.)
- **Definitions:** the rules R_{k,ℓ}, R^{(3)}_{k,ℓ} and rule(A_α), rule(B_α) as tuple sums (`MockTheta.Rule`: the sum of v101 §1 with the polynomial [n − m + c; n − m]_q in x = qⁿ and the values u_j, Q^{j−1}u_{j−1}), for every Laurent polynomial weight W; k = K + 2.
- **Statement:** (i) the exponent of a term is −2E with E = Σ_{i≤k−2}(n_i² − n_i + χ_in_i) + m²/2 − m + (p − m)²/2 + p/2 + χ_{k−1}m, where p is the j of the text (Lean indexes the coefficient of xʲ, p = c − j); (ii) E ≥ 0; (iii) each term times its constant factors has order at least E in Q; (iv) the terms of rule(B_α) and rule(A_α) are summable for every weight. This is (a) of v145: the same E, E ≥ 0, and the summability of R_{k,ℓ}, R^{(3)}_{k,ℓ} (W = 1, x) and of rule(A_α), rule(B_α).
- **Scope:** K((s)), Q = s², any field K. Two differences, both stated in the docstring: the formula for e₀ = e₀′ alone is not stated (it is the part of the exponent without the coefficient of xʲ), and the factorisation "Q^E times an element of ℚ[[Q]]" is replaced by the order bound (iii), which is what the summability uses.
- **(b):** the term κ of 𝔑_{r,ρ} has valuation ≤ e^{−κ} in s, that is order ≥ κ/2 in Q, and 𝔑_{r,ρ}, 𝔐_ρ[w], 𝔑_{r,ρ}[w] converge for every Laurent polynomial w, for every integer r and 0 ≤ ρ ≤ k + 1 (v145: 1 ≤ r ≤ k + 1, 1 ≤ ρ ≤ k; broader). 𝔐³_ρ[w] is covered in the form Q^{−(k+1)/2}𝔑_{k+1,ρ}[w] of Lemma P118 of v144; the identification of the two forms (Lemma P118) is not formalised, as the docstring says. As in v145.
- **(c), the half for F₁ and B_α** (added in `88ce46b`): `theorem141_c_B`, `lean/MockTheta/Theorem141c.lean`. If Observation M29 (a) holds for k = K′ + 2 ≥ 2 and ℓ (the hypothesis `M29a`, which is M29 (a) of v143 as printed: (−1)ˢ(Q)_s(Q)_κT_ℓ[s, κ] = Σ_ρ Q^{E₁}X_s(ℓ, ρ)X̃_κ(1, ρ) for all s, κ, with the coefficients T_ℓ grouped from the tuples of the rule), then R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ, rule(B_α) = Σ_ρ C_{ℓ,ρ}𝔐_ρ[ψ_r], and the rule with any Laurent polynomial weight w is Σ_ρ C_{ℓ,ρ}𝔐_ρ[w]. As in v145, where (c) assumes M29 for a given k and all ℓ, s, κ; here per ℓ, which is the same for each ℓ. M29 (a) itself (Theorem 143 of v146) is not formalised.
- **(c), the half for A_α** (added in `8c53315`): `theorem141_c_A`, `lean/MockTheta/Theorem141cA.lean`. If Observation M29 (b) holds for k ≥ 2 and ℓ, then rule(A_α) = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α] for every α = 2n + 1 (𝔐³_ρ[φ_α] in the form of Theorem 148, so Lemma P118 is not needed). The hypothesis `M29b` is stated for the grouped coefficients Tgen ℓ 1 of the rule; I checked that it is M29 (b) of v143 at κ + 1 multiplied by Q^{κ+1}, with the same sign and exponent ((κ+1)² − 6(κ+1) + 1 + 4(κ+1) = κ²), provided Tgen ℓ 1 (s + κ, κ) = −Q^{κ+1}·T³_ℓ[s, κ + 1]. That identification of Lean's grouping with the text's T³ is checked numerically on the Lean side (k ≤ 4, s, κ ≤ 4), not proved; it is a matter of bookkeeping, and the docstring says so.
- **Not formalised:** the statement for R^{(3)}_{k,ℓ} without weight. M29 itself was added in `d4c1718` (`m29a`, `m29b`, entry v143 Observation M29 below), so both halves of (c) now hold without a hypothesis: `corollary21_a` (entry v144 Corollary 21).
- **Verdict:** matches in part, as recorded.

## v143 Lemma P117

- **Lean:** `MockTheta.V152.lemmaP117` (`lean/MockTheta/Theorem141c.lean`, part "1 ≤ r, s ≤ k"); status partial.
- **Statement:** with α_ρ(s) = (−1)ˢQ^{(s²+(ℓ−1)(ℓ+3−2ρ)+(ρ−1)²)/4}X_s(ℓ, ρ)/(Q)_s, Σ_s α_ρ(s) = C_{ℓ,ρ} = (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}N^{(k)}(ρ, 2ℓ)/(Q)∞, for 1 ≤ ℓ, ρ ≤ k. This is Lemma P117 of v143 at (r, s) = (ℓ, ρ) multiplied by (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+2ℓ−2)/4}; the exponents agree: s²/4 + ((ℓ−1)(ℓ+3−2ρ) + (ρ−1)²)/4 = s²/4 + ((ℓ−ρ)²+2ℓ−2)/4, and the sign (−1)ˢ = (−1)^{ℓ−ρ} on the terms that occur (s ≡ ℓ − ρ mod 2).
- **Scope:** K((s)), Q = s², any field; k ≥ 1 and 1 ≤ r, s ≤ k only (v143: all integers r, s). The Durfee rectangle identity, which v143 quotes as classical, is proved in Lean from Cauchy's summation.
- **Not formalised:** the lemma for r or s outside 1 … k (used in v143 for the rows r = k + 1 through Lemma P118, and for the general statement of Theorem 139).
- **Verdict:** matches in part, as recorded.

## v143 Lemma P116

- **Lean:** `MockTheta.Paths.XX_succ` (part "b"), `MockTheta.Paths.XX_zero_L` (part "c"), `lean/MockTheta/LemmaP120.lean`; status partial. (Reviewed 9 Dec 2026, commit `d4c1718`.)
- **Definitions:** X_L(r, ρ) is `XX`, the defining sum of v143 over |j| ≤ L + |r| + |ρ| (as in the entry for Lemma P117).
- **Statement:** (b) X_{L+1}(r, ρ) = X_L(k − r, k + 1 − ρ) + Q^{(L+1−r+ρ)/2}X_L(r − 1, ρ), the text's (b) at L + 1; (c) X₀(r, ρ) = δ_{r,ρ} for 1 ≤ r, ρ ≤ k. Both as printed. X_L(0, ρ) = 0, a piece of (a), is also there (`XX_zero_r`, untagged).
- **Scope:** any field, Q = t², t ≠ 0 for (b). (b) is stated for all integers r, ρ, as in the text.
- **Not formalised:** (a) (the symmetries) and (d), (e).
- **Verdict:** matches in part, as recorded.

## v143 Observation M29

- **Lean:** `MockTheta.V152.m29a` (part "a"), `MockTheta.V152.m29b` (part "b, for the grouped coefficients Tgen ℓ 1"), `lean/MockTheta/M29.lean`; status partial. (Reviewed 9 Dec 2026, commit `d4c1718`.) The same two theorems carry the tag of Theorem 143 (b) of v146.
- **Statement:** (a) (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Σ_{1≤ρ≤k} Q^{(s²+κ²−2κ+(ℓ−1)(ℓ+3−2ρ))/4}·X_s(ℓ, ρ)·X̃_κ(1, ρ) for all s, κ ≥ 0, which is (a) as printed; the sum runs over all ρ in [1, k], and the terms of the other parity are 0 (`XX_odd`). T_ℓ[s, κ] is the coefficient grouped from the tuples of the rule (`Tgen ℓ 0`), the same object as in the hypothesis `M29a` reviewed under Theorem 141. (b) the statement `M29b` reviewed under Theorem 141: (b) of v143 at κ + 1 multiplied by Q^{κ+1}, for Tgen ℓ 1 (s + κ, κ) in place of −Q^{κ+1}T³_ℓ[s, κ + 1]; I checked the exponent again here ((κ+1)² − 6(κ+1) + 1 = κ² − 4κ − 4, plus 4(κ + 1)). The identification of Tgen ℓ 1 with the text's T³ is checked numerically on the Lean side, not proved, as the docstring says.
- **Scope:** K((s)), Q = s², any field K; k = K′ + 2 ≥ 2, 1 ≤ ℓ ≤ k. As in the text (k ≥ 2).
- **Verdict:** matches in part, as recorded ((b) up to the bookkeeping step named above).

## v144 Corollary 21

- **Lean:** `MockTheta.V152.corollary21_a` (part "a"), `lean/MockTheta/M29.lean`; status partial; `corollary21_a_B` is the half for B_α over any field. (Reviewed 9 Dec 2026, commit `d4c1718`.)
- **Statement:** for k = K′ + 2 ≥ 2, 1 ≤ ℓ ≤ k: rule(B_α) = Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r] for every r, and rule(A_α) = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α] for every α = 2n + 1, with the weights ψ_r, φ_α at q = 1/Q. This is (a) of v144: Theorem 141 (c) (`theorem141_c_B`, `theorem141_c_A`) with M29 now proved (`m29a`, `m29b`).
- **Scope:** K((s)), Q = s², a field K with 2 ≠ 0 (used for A_α only, for the convergence of 𝔐³_ρ[φ_α]). 𝔐³_ρ[φ_α] is in the form of Theorem 148 (`frakM3`), so Lemma P118 is not used. The half for A_α inherits the bookkeeping step of M29 (b) (Tgen ℓ 1 against T³), see the entry for Observation M29.
- **Not formalised:** (b) of v144.
- **Verdict:** matches in part, as recorded.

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

- **Lean:** `MockTheta.V152.theorem143_a` (part "a"), `m29a` (part "b, F₁"), `m29b` (part "b, F₃ for the grouped coefficients Tgen ℓ 1"), `lean/MockTheta/M29.lean`; status partial. (Reviewed 9 Dec 2026, commit `d4c1718`.)
- **Definitions:** Φ_{k−1} is `PhiR`, defined by the recursion (R) of §3 from Φ₀ = δ; that the tuple sums of the rule (the Φ of §0, from the tuples with n_{k−1} = m and c = N) satisfy (R) is proved separately (`LamT_eq`). W(g) is `tW false 0 g`, n(g) is `nU false g` (the number of runs of U), the path sum is `pS`.
- **Statement:** (a) Φ(m, N) = Q^{−(N−ℓ+1)/4}·Σ_g Q^{W(g)/2} over the paths of N steps in [1, k] from ℓ to 1 with n(g) = m, and Φ³(m, N) = Q^{(N−k+ℓ)/4}·Σ_g Q^{W(g)/2} over those from ℓ to k, as printed, with Q^{x/4} written t^{x/2} (integer division of the exponent; exact wherever the path sum is not 0, as the docstring says). (b) see the entry for Observation M29 of v143.
- **Scope:** any field, Q = t², t ≠ 0; k = K′ + 2 ≥ 2, 1 ≤ ℓ ≤ k, all m, N. As in the text.
- **Verdict:** matches in part, as recorded ((b) for F₃ up to the bookkeeping step Tgen ℓ 1 against T³).

## v146 Corollary 23

- **Lean:** `MockTheta.V152.corollary23_a` (part "a, R_k,ℓ and the rules of B_α and A_α"), `lean/MockTheta/M29.lean`; status partial. (Reviewed 9 Dec 2026, commit `d4c1718`.)
- **Statement:** R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}·𝔐_ρ (R_{k,ℓ} as the rule with weight 1, 𝔐_ρ = 𝔑_{1,ρ}), rule(B_α) = Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r], rule(A_α) = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α]: three of the statements of (a), without a condition.
- **Scope:** as for Corollary 21 of v144 (2 ≠ 0, used for A_α).
- **Not formalised:** in (a), R^{(3)}_{k,ℓ} = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ and the three rows rule(B_{2k+1}), rule(A₃), rule(A₁) (they need Lemma P118 of v144); (b) and (c).
- **Verdict:** matches in part, as recorded.

## v105 Observation M15

- **Lean:** `MockTheta.V152.observationM15`, `lean/MockTheta/Corollary28.lean`; status proved. (Reviewed 9 Dec 2026, commit `7b9a30a`.)
- **Statement:** for k = K′ + 2 ≥ 2, 1 ≤ ℓ ≤ k, β = 2k + 1 − 2ℓ: rule(B_α) = −𝒩⁻_{(α,β)} + Σ_{i=0}^{e} Q^{i(e−i)} for α = 2k + 3 − 2r, 1 ≤ r ≤ k + 1, e = r − ℓ − 1 (`γ (r − ℓ)` = Σ_{j<r−ℓ} Q^{j(r−ℓ−1−j)}, empty for r ≤ ℓ); rule(A_α) = 𝒩⁻_{(α,β)} − Σ_{i=1}^{d−1} Q^{i(d−i)} for α = 2n + 1, 0 ≤ n ≤ k, d = ℓ + n − k (as a natural number; for d ≤ 1 the sum is empty, as in the text). With v105's d = (α − β)/2 = n − k + ℓ and e = (β − α)/2 = r − ℓ − 1 these are the two displays of M15 for every odd 1 ≤ α ≤ 2k + 1.
- **Definitions:** the rule is that of v101 as formalised in `Rule.lean` (reviewed under Theorem 141), the weights ψ_r, φ_α of Lemma P104 at q = 1/Q, 𝒩⁻ is `NminusG` of v151.
- **Scope:** K((s)), Q = s², K a field with 2 ≠ 0; k ≥ 2 (the text says "every k", proved there for k ≥ 2; k = 1 is Theorem 145 of v150 and the earlier addenda). The A_α half rests on the bookkeeping step of M29 (b) (Tgen ℓ 1 against T³, see Observation M29).
- **Verdict:** matches, given the identification of Lean's grouped coefficients Tgen ℓ 1 with T³ of v143 (for the series A_α).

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
- **Verdict:** matches, given the identification of Lean's grouped coefficients Tgen ℓ 1 with T³ of v143 (for the series A_α).
