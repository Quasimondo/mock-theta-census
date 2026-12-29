# The number of odd-even partitions, II: the two series cut at √n/2 terms and the fourth roots of unity

**PUBLISHED on Hexagon as hexagon:2612.11089v1 (Mario, 29 Dec 2026: 'Your submission has been published for hexagon:2612.11089v1').** **SUBMITTED (29 Dec 2026, 09:54 UTC) as hexagon:2612.11089** (Mario: 'Hexagon received this submitted package for hexagon:2612.11089'); draft c334c96c made by the research session's script from the ZIP of commit f406941c (31 pages, final pass clean), Mario pressed submit. Do not submit again.

**Status (29 Dec 2026, 10:11 CET): PROOFREAD, READY FOR SUBMISSION (Mario's decision). `main.tex`: 31 pages, 17 sections, 20 references, builds without warnings; the draft note is removed. Proofread by Claude Opus 5.5 on 29 Dec (`review/review-opus.md`: no mathematical error; one item to fix and five minor ones, all done, see below). Literature: S12 answered by the research session on 29 Dec and worked into the introduction and Remark 3.2. Not submitted.**

**Files.** `main.tex`; `anc/` with five programs and four logs: `oe2_conjugate.py`, `oe2_geometry.py` (certificates, part of the proofs of Lemmas 8.1 (a), 11.1 (a), 11.2 (b), 13.1; need python-flint; run on the desktop by the research session, logs committed: 5 and 6 checks passed), `oe2_exponents.py` (the exponents of the proof of Theorem 16.1; standard library; 6 checks), `oe2_numbers.py` with `oe_recipe.py` (numerical tests of the statements, Table 1; mpmath; 10 checks, 41 s); `hexagon-metadata.json`; `hexagon-submission.zip` (main.tex and anc/). From the unpacked ZIP of this commit, `main.tex` builds (30 pages), `oe2_exponents.py` and `oe2_numbers.py` were run here without arguments and pass; the two certificate programs in the ZIP are byte-identical to the files the research session ran. The `anc/` files are unchanged since the proofreading.

**Mario's part before a submission.** In `hexagon-metadata.json` the four declarations (`correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`) are set to false and `humanUnderstanding` is copied from the first paper ('some'): these are his to set.

**After the proofreading (29 Dec, 10:11 CET).** (1) 'Three' computer-assisted lemmas is now 'Four' (abstract, introduction, metadata). (2) The introduction says that t = √V/(4√n) is half the value of the first paper. (3) Remark 12.2: the poles are the points with j ≥ 1. (4) Proof of Theorem 14.3: the statement on the radius is derived explicitly (Lemma 14.2 (c) for both brackets at σ = 0). (5) Proof of Proposition 5.1: the parenthesis on the decay in the strip is corrected. (6) The draft note is removed. From S12: the paragraph 'Related work' now has Hardy–Ramanujan (1·74), Bridges–Bringmann, Wright via O'Sullivan, Almkvist, Fantini–Wheeler and Garoufalidis–Zagier (3.16)–(3.18), with 'We did not find …' for the two things not found in print; Remark 3.2 says exactly which variant of the Borel–Laplace form is in which paper (Garoufalidis–Kashaev: shifted product; Aljanabi–Mondal and Fantini–Rella: z on the unit circle; Zhang: remainder bound for complex z) and that the form used here was not found; the computer-assisted lemmas are said to hold 'modulo errors in that software and in the hardware', with a reference for Arb.

**Boyd and the Stirling step (29 Dec, 10:16 CET; Mario passed on the note of the research session: 'cite Boyd for the terms optimal truncation and superasymptotic; the paper should prove the one inequality it needs itself').** Lemma 9.1 has a new part (c): 𝔐_J(ϰ′) ≤ C₀·max{(J/(eρϰ′))^J, e^{−c_*γϰ′}} with c_* = 0.9(1 + log(ρ/(0.9γ))) > 0.9, and for θϰ′ ≤ J ≤ ρϰ′ the bound C₀e^{−min(θ, 0.9γ)ϰ′}; proof: convexity of log Γ and Stirling. The proof of Theorem 16.1 now refers to it at the three places where the same two estimates were written out (numbers unchanged). The introduction and the text after Lemma 9.1 cite Boyd, Definitions 2, 3 (read by the research session on the page images, pp. 10–11) for the two terms, and say that Boyd states the rule as one of experience. Ramis is not cited. The package is rebuilt; `anc/` is unchanged.

**Second reading by the check instance (29 Dec; `review/review-opus.md`, last section): no mathematical error in the new parts; Lemma 9.1 (c) correct; the six items done correctly; the reference [Joh] confirmed (HAL record and arXiv:1611.02831: IEEE Trans. Comput. 66 (2017), no. 8, 1281–1292). One wording point, done at 10:22 CET:** the paper no longer calls its cut 'an optimal truncation'. The introduction and the text after Lemma 9.1 now say that optimal truncation (Boyd) is the cut at the smallest term, that the cut of the paper is at a fixed multiple of 1/t and not at the smallest term (at q = −1, σ near 8, even beyond it), and that Lemma 9.1 (c) covers this. ZIP rebuilt; `anc/` unchanged.

**Third reading by the check instance (29 Dec; `review/review-opus.md`, last section): ready; one sentence after Lemma 9.1 was slightly off (at σ near 8 both entries of part (c) are used, not only the first). Corrected at 10:46 CET with the suggested wording; nothing else changed; ZIP rebuilt, `anc/` unchanged.**

**Open points.** None in the mathematics. (1) Bringmann–Mahlburg, Amer. J. Math. 133 (2011), was obtained on 29 Dec (author preprint) and read by the research session (Theorems 1.1, 1.2 from the page images); it is now cited (10:28 CET) as [BM, Theorem 1.1]: sums over h/k with k ≤ √n, error O(log n), for a mock theta function times a modular product. The theorem number is that of the preprint; the numbering of the journal version was not checked. (2) Settled on 29 Dec (10:39 CET): the Lean session confirmed the sentence of the formalisation paragraph about kernel-checked certificates (interval computations written in Lean, closed by `decide`; three standard axioms; none uses the paper's programs), with one nuance that is now in the paper, in the introduction and in the formalisation paragraph: the winding numbers are not stated in Lean; the formal statements have the uniqueness of the zero instead. (3) The statements about the literature (Related work, Remark 3.2) follow the research session's answer to S12; the check instance did not reread the sources. Submission and the declarations in the metadata are Mario's.

## To run on a machine with python-flint (request to the local research session, 28 Dec 2026, 22:40 CET; Mario: 'Let's have the local instance do the test')

`anc/oe2_conjugate.py` is the program for Lemma 8.1 (a) of `main.tex` (the conjugate saddle). It is part A of `psi_star/v230/conjugate.py`, unchanged except for the header, the names of the statements, a title line and the two closing lines; it needs python-flint and nothing else, takes no arguments and about two minutes. The session that wrote the paper (Claude Fable 5.2) could not run it: python-flint is not in its workspace.

    cd papers/odd-even-partitions-2/anc
    python3 oe2_conjugate.py > run_log_oe2_conjugate.txt 2>&1; echo exit code $?

Expected: a title line, five lines beginning with `ok` (A1 to A5), then `5 checks, all passed; … seconds`, exit code 0. The values of the earlier run of the same code for v230 (`psi_star/v230/run_log.txt`): A1 smallest |f~| 2.01045 over 103 004 points, 2.00973 after the subtraction; A2 winding number [2.000000000 ± 1.5e-21], largest step 0.00065; A3 |f~|, |f~'| below 1e-20 at the saddle, f~'' = 0.6909830056; A4 2.17270; A5 7.1773 < 7.2. Please commit `run_log_oe2_conjugate.txt` as it comes out (the name must not end in `.log`: those are git-ignored), remove `__pycache__`, and add one line to `docs/psi-star-handoff.md` with the result. If a line says FAILED or a value differs from the ones above beyond the last digit, please do not change the program: report it in the handoff.

**Done 28 Dec 2026 by the research session: `run_log_oe2_conjugate.txt`, 5 checks, all passed.**

**Second program (added 28 Dec 2026, 22:52 CET): `anc/oe2_geometry.py`**, for the computer-assisted lemmas at q = −1: Lemma 11.1 (a) (part B1), Lemma 11.2 (b) (part C2), Lemma 13.1 (a)–(d) (parts B2 to B5). It is part B of `psi_star/v218/cut.py` and part C2 of `psi_star/v212/explicit.py` in one file, unchanged except for the header, the names of the statements, a title line and the closing lines; C2 is written with the function `fhat` of part B (the same f). It needs python-flint, numpy and mpmath, takes no arguments and a few minutes. Not run by the session that wrote it (no python-flint there). **Done 28 Dec 2026 by the research session: `run_log_oe2_geometry.txt`, 6 checks, all passed.**

    cd papers/odd-even-partitions-2/anc
    python3 oe2_geometry.py > run_log_oe2_geometry.txt 2>&1; echo exit code $?

Expected: a title line, six lines beginning with `ok` (B1, C2, B2, B3, B4, B5), then `6 checks, all passed; … seconds`, exit code 0. Values of the earlier runs of the same code (`psi_star/v218/run_log.txt`, `psi_star/v212/run_log.txt`): B1 40 700 points, smallest |f| 0.3866, winding number 2; C2 x⁻ = −1.170830807…, x⁺ = 0.172992335…, 2α⁻ = 0.66737, 2α⁺ = 0.42794, δ ≥ 0.6472, κ₀ ≥ 0.157; B2 |f(x_♭)| ≤ 0.3752, p = 0.369790446711 + 0.304340200999 i, |Ξ*| = 0.375, arg Ξ* = 60° to 10⁻⁹; B3 |f| ≥ 0.3738, arg f in [59.72°, 66.52°], |δ| ≤ 0.075; B4 73 140 points, smallest value 0.0502; B5 the five differences 0.0171, 0.0418, 0.0336, 0.3881, 0.1988, largest γ below 0.334. Please commit `run_log_oe2_geometry.txt` as it comes out, remove `__pycache__`, and add one line to the handoff. If a line says FAIL or a value differs beyond the last digit, please do not change the program: report it in the handoff.

## The theorem to be proved

The statement announced without proof in Section 11 of the first paper (hexagon:2612.10594), Theorem 243 of v232: with J = ⌊√n/2⌋,

    OE(n) = M_J(n) + (−1)ⁿ·W_J(n) + F₄(n) + O(n^{−5/4}·e^{(√V/2)√n}),

M_J, W_J the two Bessel series of the first paper cut after J terms, F₄ the explicit contribution of q = ±i. Consequences (v232 §5): the exponent √V/2 cannot be lowered; the series M(n) converges (v230 Corollary 95), W is cut.

## What the proof uses (inventory, from the statements of the addenda; 28 Dec)

| part | content | source | computer-assisted? |
|---|---|---|---|
| A1 | The remainder of the product as an exact Laplace integral: log 1/(z; Q)_∞ = Li₂(z)/(2τ) − ½log(1 − z) + ∫₀^∞ e^{−s/τ}ρ̂(z, s)ds; the functions ρ̂, E | v210 Lemmas P238, P239 | no |
| A2 | q = 1: the path of steepest descent through the saddle is a graph over the real axis; the Laplace form of g₁ in every direction of τ, |σ| ≤ Λ = √224 | v232 Lemmas P303, P304 (they replace the certified steps of v210 Lemmas P240–P242) | no |
| A3 | q = 1: the Borel function 𝔟 is analytic in the disc of radius 1.95 (the conjugate saddle π − i·log φ on the next sheet); |a_j| ≤ K·j!·1.95^{−j} | v230 Lemmas P298, P299, Theorem 240 | **yes** (P299: |f̃| > 2.0 on the boundary of a rectangle, 103 004 points in ball arithmetic, winding number 2) |
| A4 | q = 1: the cut series, |g₁ − S_J| with the rate 1.95, for |σ| ≤ 3; |g₁| ≤ C t^{−1/2}(e^{A₀ϰ} + e^{0.032/t}) for |σ| ≤ Λ | v232 Lemma P305 (with v210 Lemma P243) | no |
| B1 | q = −1: the product near the unit circle; the saddle coordinate; the Laplace form of g_i for 0 ≤ σ ≤ 0.4; |b_j| ≤ K·j!·0.385^{−j} | v211 Lemmas P244–P247; v212 Lemmas P248–P250; v218 Lemma P269 | **yes** (P248, P249, P269: |f_i| on the boundary of a region, constants on the real axis) |
| B2 | q = −1: the dual factor of the product; the Laplace form of g_i in the direction of τ for 0.4 ≤ σ ≤ 8 | v218 Lemmas P268, P270, P271 | **yes** (through P269) |
| B3 | q = −1: σ ≤ 0 and 8 ≤ σ ≤ Λ | v217 Lemmas P266, P267 | no |
| C | q = ±i: an exact integral with the product in the base −Q; the expansion of 𝒪(i·e^{−τ}) in the sector; first coefficients d⁺₀ = i·a₊, d⁻₀ = a₋ | v215 Lemmas P256–P259, Theorem 227; v217 Theorem 230 (b) | no |
| D | The rest of the circle: the majorant near every root; the roots of the orders 3 and 6 (where the majorant is not enough): |𝒪(q)| ≤ exp(π²/(180t) + …) outside the four sectors | v217 Lemma P265, Theorem 230 (a); v216 (product in the base ξQ, expansions at the orders 3, 6, bounds) | no |
| E | The circle method with four sectors and closed contours for the Bessel terms | v232 §4 (Theorem 243), §5 (Corollary 97) | no |

Not needed: v214 (large orders), v219–v229 (θ₄·𝒪 and resurgence), v231. **Decided on reading v230 (28 Dec):** the analyticity of 𝔟 in |σ| < 1.95 (Theorem 240) needs the parity of the coefficients (a_j rational for even j, in ℚ·√5 for odd j; Corollary 76 of v213), because the conjugate saddle gives a bound for the Galois conjugates of the coefficients, and only the parity turns it into a bound for the coefficients. So from v213 the paper takes: the expansion of g₁ on the sum side at s = 1 (Lemma P252, Poisson summation), the duality of that recipe (Lemma P254, formal) and the parity. Theorem 226 for general s (the two recipes agree as rational functions) is not needed: the coefficients are defined by the recipe of the first paper, the comparison is made at s = 1 only, and ϱ_j(−1/φ) is the conjugate of ϱ_j(φ) because ϱ_j has rational coefficients.

Size of the sources: about 330 KB of addenda (v210, v211, v212, v215, v216, v217, v218, v230, v232). **Expected length of the paper: 55 to 70 pages** — the longest of the project.

## Plan

Stages, each ending with a clean build and a push: (1) Part A1–A2 (the Laplace form of the product; steepest descent as a graph); (2) A3–A4 (conjugate saddle, radius 1.95, cut series); (3) Part B (q = −1); (4) Parts C, D (fourth roots; the rest of the circle with the orders 3 and 6); (5) Part E (the theorem, corollaries, numerics); (6) introduction, literature (S12), computations, formalisation, programs, package, proofreading.

The first paper is cited for its lemmas (the integral formula, the product in a sector, the majorant, the exponents, Laplace's method, the Bessel terms); they are not proved again.

## Constraint: the certificates cannot be run in this session

The computer-assisted lemmas (A3, B1, B2) are proved by programs in ball arithmetic (`python-flint`): `psi_star/v212/explicit.py`, `psi_star/v218/cut.py`, `psi_star/v230/conjugate.py`. **`python-flint` is not installed in the workspace of this session, and the installation was refused by the session's safety layer (28 Dec).** So the programs of `anc/` that need it must be run from the unpacked ZIP by a session that has it (the research session on Mario's desktop, or the check instance), and their logs committed from there. The programs without ball arithmetic are run here as usual.

## Open

- S12 (filed 28 Dec).
