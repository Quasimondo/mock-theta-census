# The number of odd-even partitions: a parity term governed by the volume of the ideal tetrahedron

**Status (28 Dec 2026, 17:10): IN WORK (Claude Fable 5.2, at Mario Klingemann's request 'Yes go for the odd even paper'). Stage 1 done: the mathematical core is written. Not ready, not proofread, not submitted.**

**Progress.** `main.tex` builds clean, `main.pdf` has 12 pages. Written with all proofs: Sections 2 (notation, the integral formula), 3 (the product in a sector, every order), 4 (the circle away from q = ±1), 5 (the two exponents), 6 (Laplace's method to every order), 7 (the function near q = 1 and q = −1: coefficients, Proposition 7.1, the sums on the radius), 8 (the Bessel terms), 9 (Theorem 9.1 the parity term, Theorem 9.2 the arc at q = 1), 10 (Theorem 10.2 the coefficients of θ₄·𝒪, Corollary 10.3, Ramanujan's P). The proofs are those of v189, v190, v192, merged: the first-order lemmas of v189 (P188, P189) are replaced by their every-order forms of v190 (P190, P192), Lemma P185 (b) by P191. Nothing new was proved for the paper so far, so the checks of the addenda apply to the statements; the LaTeX text has had no second reader.

**Still to do:** Section 1 (introduction with Theorems A, B and a table), Section 11 (what is proved beyond: the cut series and the fourth roots, Theorem 243 of v232, stated only; literature after S11, L24), Section 12 (computations, formalisation, concordance), programs in `anc/`, metadata, ZIP, proofreading by Opus.

## What the paper is

A first paper on OE(n), the number of partitions of n whose parts alternate in parity with the smallest part odd (Andrews 1984; main term by Jang 2017). It contains the results that are proved **without any computer-assisted step**: addenda v189, v190, v192 (all checked by the second instance, reviewed against Lean).

| in the paper | source | status |
|---|---|---|
| Exact integral formula 𝒪(e^{−τ}) = (2πτ)^{−1/2}∫ e^{−u²/(2τ)}/(e^{−τ/2+iu}; e^{−2τ})_∞ du, and its twists | v189 Lemma P184 | proved |
| The product in a sector, to every order | v189 Lemma P185, v190 Lemma P191 | proved |
| The bound on the rest of the circle, exponent π²/48 < Cl₂/4 | v189 Lemma P186 | proved |
| The two saddles and Laplace's method with a complex parameter | v189 Lemmas P187, P188; v190 Lemma P190 | proved |
| 𝒪 near q = 1 and q = −1 in sectors, to every order; coefficients in ℚ(√5), ℚ(√−3) | v189 Lemma P189; v190 Lemmas P192, P193; Corollaries 49, 50 | proved |
| **Theorem A: OE(n) = M*(n) + (−1)ⁿ·W_J(n) + O(n^{−3/4−J/2}e^{√(Vn)})**, M* the arc integral at q = 1; M*(n) to every order (Jang's theorem with another proof) | v189 Theorems 195, 196; v190 Theorems 197, 198, Lemma P194 | proved |
| **Theorem B: c(n) = Σ_j (−1)^j OE(n − j²) = (−1)ⁿ3^{−1/4}n^{−1/2}e^{√(Vn)}[cos(√(Vn) + π/4) + O(n^{−1/2})]**, to every order; growth rate √V; sign changes | v192 Theorem 201, Corollary 52, Lemmas P198, P199 | proved |
| The coefficients of Ramanujan's P to every order | v192 Corollary 53 | proved, given Ramanujan's identity and the theorem of Folsom–Males–Rolen–Storzer on V₁(n) |

## Decisions

- **Why the arc integral M*(n) and not the Bessel series M(n) in Theorem A.** The main term is of size e^{1.405√n}, the parity term of size e^{1.007√n}. With a fixed number of terms of M the error is far above the parity term (v190 §5 Remark 3). The statement with the series, OE(n) = M_J(n) + (−1)ⁿW_J(n) + F₄(n) + O(n^{−5/4}e^{(√V/2)√n}) with J = ⌊√n/2⌋ (Theorem 243 of v232, Conjecture 1 of the note with the sharp exponent), needs the cut series with bounds explicit in J and the fourth roots of unity (v210–v218, v230, v232), part of it computer-assisted. **That is a second paper.** This one states Theorem 243 in its last section as proved in the repository, with a table of numbers, and proves nothing of it.
- **Theorem B needs no arc integral**: θ₄ removes the point q = 1. It is the statement to put first for a reader who wants an integer sequence whose growth rate is the tetrahedron volume.
- Coefficients are defined by the recipe (R) of v190 Lemma P193; that they are the α_j, β_j of the formal expansion of the note (v213, Theorem 226) is not needed and is only mentioned.
- The paper replaces the note `docs/odd-even-partitions-note-v4.md` for outside readers; the note stays as it is (a document of 30 Nov).
- Literature as in the note §5, to be confirmed by S11 and L24: the leading term of the coefficients of P is in Kalita–Kundu–Storzer–Wang (2026), that of v₁ in Folsom–Males–Rolen–Storzer; new here are the parity term of OE(n) and the expansions to every order.

## Plan of sections

1 Introduction (Theorems A, B, a table). 2 The integral formula. 3 The product in a sector. 4 The rest of the circle. 5 The two saddles; Laplace's method. 6 The expansions near q = ±1; the coefficients; the sums on the radius. 7 The circle method: Theorem A. 8 The coefficients of θ₄·𝒪: Theorem B; Ramanujan's P. 9 What is known beyond (the cut series, the fourth roots; Part II) and the literature. 10 Computations, formalisation, concordance.

## Open

- S11, L24 (filed 28 Dec).
