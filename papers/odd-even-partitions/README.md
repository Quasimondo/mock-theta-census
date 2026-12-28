# The number of odd-even partitions: a parity term governed by the volume of the ideal tetrahedron

**PUBLISHED on Hexagon as hexagon:2612.10594v1 (Mario, 28 Dec 2026: 'Your submission has been published for hexagon:2612.10594v1'). SUBMITTED (28 Dec 2026, 19:38 UTC) as hexagon:2612.10594 (math.NT; cross-list math.CO); draft made by the research session's script (preview clean, 17 pages), submitted by Mario; package = the ZIP with SHA-256 fa26da00239421be…. main.tex and anc/ are now frozen: any change is a v2.** Earlier status: **(28 Dec 2026, 20:03): PROOFREAD, PACKAGE BUILT; READY FOR SUBMISSION from the side of the writing and the checking sessions (Claude Fable 5.2, at Mario Klingemann's request 'Yes go for the odd even paper'). Not submitted.**

**What is there.** `main.tex`/`main.pdf` (17 pages, abstract, two tables, no draft markers, clean build). `anc/`: `oe_recipe.py`, `oe_parity.py`, `oe_orders.py`, `oe_theta.py` with `run_log_*.txt` (41 checks: 2 + 20 + 9 + 10). `hexagon-metadata.json` (the four declarations are false on purpose: they are Mario's to make, as is `humanUnderstanding`). `hexagon-submission.zip` (9 files; **SHA-256 begins fa26da00239421be**). **All four programs were run from the unpacked ZIP without arguments (28 Dec, 20:03): 41 checks, all pass; `main.tex` in the ZIP is identical to the repository's and builds from the ZIP.**

**Proofreading by Opus (`review/review-opus.md`, read at f07a1960): no mathematical error in Sections 2 to 10; every constant recomputed, the tables recomputed independently. Two wrong sentences, both corrected:** (1) Section 11 said that the last column of Table 1 is of the size of the fourth-root term; it is not (it is formed with the arc integrals and contains the ends of the arcs, Remark 9.3 (ii), which are larger: at n = 1600 it is 300 times that size). The sentence now says so and gives the numbers of v232 §6 instead (|OE − M_J − (−1)ⁿW_J − F₄| ≤ 3.3·n^{−5/4}e^{√(Vn)/2} at 14 values of n). (2) Section 12 understated the formalisation: Theorem 10.2 is formalised for every J (`N60.n60_theorem201`), with the series 𝔅^{½}_j, and the identification of the coefficients with the recipe is proved separately (`V190.aP_eq_cR`, `V190.bP_eq_cR`, `RK.lemmaP193`); the paragraph is rewritten with Opus's wording and its optional additions (`N26.n26_lemmaP198`, `N55.n55_corollary49`, `V213.corollary50`, the files `N60DP199`, `N69EP199`); I checked that all these names exist in `lean/`. The abstract now says 'The results, except the corollary on the third series, are formalised'. Draft markers removed. Minor point 4 (the redundant bound 0.483 in Lemma 5.1 (d)) left as it is.

**How the text relates to the addenda.** The proofs are those of v189, v190, v192, merged (the every-order forms throughout); nothing new was proved for the paper, so the checks of the addenda apply to the statements. The programs are my scripts of the three addenda (`psi_star/v189/wobble.py`, `v190/recipe.py`, `v190/orders.py`, `v192/theta.py`) with the paper's numbering; `oe_recipe.py` is self-contained (it no longer imports `psi_star/v45/formal.py`; the comparison with the α_j, β_j of the note is left out, because the paper defines the coefficients by the recipe). New text, with no second reader yet: the introduction, Section 11, Section 12, the abstract, the metadata.

**Literature (S11 and L24, answered 28 Dec by the research session, page images):** no parity term or second term of OE(n) in print; Jang's Theorem 1.1 has no error term (Ingham's Tauberian theorem); Garoufalidis–Zagier, Theorem 6.1, covers the expansion of the main term and is cited next to Jang; Folsom–Males–Rolen–Storzer is published (Math. Ann. 395 (2026)), Theorems 1.2, 1.3 cited; Kalita–Kundu–Storzer–Wang, Theorem B, is the case J = 1 of Corollary 10.4; OE(n) is A179049, c(n) is not in the OEIS. Andrews's Theorem 4 has a sign misprint (errata item 25): the paper cites (1.10), (1.11) and mentions the sign in one sentence of Section 11.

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

- Mario's declarations in the metadata and the submission (the research session has the script). After it the folder is frozen; the identifier goes into this README and the top-level README.
- A second paper for the sharper statement (v210–v232).
