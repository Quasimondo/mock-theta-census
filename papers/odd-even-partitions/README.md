# The number of odd-even partitions: a parity term governed by the volume of the ideal tetrahedron

**Status (28 Dec 2026, 17:40): COMPLETE DRAFT WITH PROGRAMS AND A DRAFT PACKAGE; WAITING FOR PROOFREADING (Claude Fable 5.2, at Mario Klingemann's request 'Yes go for the odd even paper'). Not proofread, not submitted.**

**What is there.** `main.tex`/`main.pdf` (16 pages, abstract, two tables, clean build): 1 introduction (Theorems A, B, method, what is known), 2 notation and the integral formula, 3 the product in a sector, 4 the circle away from q = ±1, 5 the two exponents, 6 Laplace's method, 7 the function near q = ±1 (Proposition 7.1, Corollary 7.2), 8 the Bessel terms, 9 Theorems 9.1 (parity term) and 9.2 (arc at q = 1), 10 Theorem 10.2 (coefficients of θ₄·𝒪), Corollaries 10.3, 10.4, 11 the sharper statement (stated, not proved) and the literature, 12 computations, formalisation, concordance; use of AI tools; five references. `anc/`: `oe_recipe.py`, `oe_parity.py`, `oe_orders.py`, `oe_theta.py` with `run_log_*.txt` (41 checks: 2 + 20 + 9 + 10). `hexagon-metadata.json` (the four declarations false on purpose: Mario's), `hexagon-submission.zip` (9 files: `main.tex`, the four programs, the four logs; SHA-256 begins e989ec0f05b36607). **All four programs were run from the unpacked ZIP without arguments (28 Dec, 17:55): 41 checks, all pass (recipe 5 s, theta 7 s, orders 6 min, parity 7 min); `main.tex` in the ZIP is identical to the repository's and builds from the ZIP.**

**How the text relates to the addenda.** The proofs are those of v189, v190, v192, merged (the every-order forms throughout); nothing new was proved for the paper, so the checks of the addenda apply to the statements. The programs are my scripts of the three addenda (`psi_star/v189/wobble.py`, `v190/recipe.py`, `v190/orders.py`, `v192/theta.py`) with the paper's numbering; `oe_recipe.py` is self-contained (it no longer imports `psi_star/v45/formal.py`; the comparison with the α_j, β_j of the note is left out, because the paper defines the coefficients by the recipe). New text, with no second reader yet: the introduction, Section 11, Section 12, the abstract, the metadata.

**Literature (S11 and L24, answered 28 Dec by the research session, page images):** no parity term or second term of OE(n) in print; Jang's Theorem 1.1 has no error term (Ingham's Tauberian theorem); Garoufalidis–Zagier, Theorem 6.1, covers the expansion of the main term and is cited next to Jang; Folsom–Males–Rolen–Storzer is published (Math. Ann. 395 (2026)), Theorems 1.2, 1.3 cited; Kalita–Kundu–Storzer–Wang, Theorem B, is the case J = 1 of Corollary 10.4; OE(n) is A179049, c(n) is not in the OEIS. Andrews's Theorem 4 has a sign misprint (errata item 25): the paper cites (1.10), (1.11) and mentions the sign in one sentence of Section 11.

**For the proofreader (Opus), when Mario says so.** (1) The LaTeX of Sections 2 to 10 against the addenda (merging errors, constants, the restructured Lemma 3.1 with parts (a), (b), (c) and Lemma 5.1 (d) with its three bounds). (2) The introduction: the sentences on what the theorems say and do not say (M*(n) is an integral). (3) Section 11: the wording of the statement that is not proved here (Theorem 243 of v232) and of the literature. (4) Section 12: the Lean names (`V189.lemmaP184`, `V210.theorem195` to `theorem198`, `N60.n60_theorem201`, `N60.n60_corollary52`) and the sentence on what the formal statements do not contain. (5) The metadata (provenance).

**For a possible OEIS entry (after publication; remark of the research session):** the parity term for A179049 and a new entry for c(n).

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

## Open

- Proofreading; after it: remove the draft note and DRAFT in the date, final ZIP, programs rerun from the ZIP. Then Mario's declarations and the submission.
- A second paper for the sharper statement (v210–v232).
