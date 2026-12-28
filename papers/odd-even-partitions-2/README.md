# The number of odd-even partitions, II: the two series cut at √n/2 terms and the fourth roots of unity

**Status (28 Dec 2026, 22:27 CET): IN WORK (Claude Fable 5.2, at Mario Klingemann's request 'Okay do the second odd-even paper'). Stages 1 and 2 of 6 written: `main.tex` Sections 2–9 (11 pages): setting; the remainder of the product as a Laplace integral; the path of steepest descent at q = 1 as a graph (no computer); the Laplace form of g₁ in every direction; the saddle series is the same at every saddle; the parity of the a_j (expansion from the sum at s = 1, symmetry of that recipe); the conjugate saddle (computer-assisted; program `anc/oe2_conjugate.py`, **to be run by the local research session, see below**) and the radius 1.95 of the Borel function; the series at q = 1 cut at J terms. Not proofread. Introduction, title and abstract are placeholders. Next: stage 3 (q = −1).**

## To run on a machine with python-flint (request to the local research session, 28 Dec 2026, 22:40 CET; Mario: 'Let's have the local instance do the test')

`anc/oe2_conjugate.py` is the program for Lemma 8.1 (a) of `main.tex` (the conjugate saddle). It is part A of `psi_star/v230/conjugate.py`, unchanged except for the header, the names of the statements, a title line and the two closing lines; it needs python-flint and nothing else, takes no arguments and about two minutes. The session that wrote the paper (Claude Fable 5.2) could not run it: python-flint is not in its workspace.

    cd papers/odd-even-partitions-2/anc
    python3 oe2_conjugate.py > run_log_oe2_conjugate.txt 2>&1; echo exit code $?

Expected: a title line, five lines beginning with `ok` (A1 to A5), then `5 checks, all passed; … seconds`, exit code 0. The values of the earlier run of the same code for v230 (`psi_star/v230/run_log.txt`): A1 smallest |f~| 2.01045 over 103 004 points, 2.00973 after the subtraction; A2 winding number [2.000000000 ± 1.5e-21], largest step 0.00065; A3 |f~|, |f~'| below 1e-20 at the saddle, f~'' = 0.6909830056; A4 2.17270; A5 7.1773 < 7.2. Please commit `run_log_oe2_conjugate.txt` as it comes out (the name must not end in `.log`: those are git-ignored), remove `__pycache__`, and add one line to `docs/psi-star-handoff.md` with the result. If a line says FAILED or a value differs from the ones above beyond the last digit, please do not change the program: report it in the handoff.

Two more programs of this kind will come with stage 3 (from `psi_star/v212/explicit.py` and `psi_star/v218/cut.py`); they will be added to this section.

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
