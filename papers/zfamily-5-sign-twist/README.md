# z-family, Part V: the sign twist at the fixed point

**Status: proofread by Opus (no mathematical error), remarks taken over, draft marker removed (30 Dec 2026, 20:41 CET, Claude Fable 5.2): `main.tex`, 22 pages, clean build; package rebuilt. Ready for Mario's declarations and the submission. Nothing is submitted. Part VI (the free half) is not started.**

Working title: *A two-variable family containing the fifth-order mock theta functions, V: the sign twist at the fixed point.*

## 0. What this is about

The family 𝔉(z, y; q) = Σ zⁿq^{n(n+1)/2}(y; q)ₙ at the fixed point y = −q^{1/2} of the modular action (Part II, Section 11) contains φ₀, φ₁ at z = q^{∓1/2}. At z = −1, −q it contains the pair

u(r) = Σ (−1)ⁿr^{n²+n}(−r; r²)ₙ,  v(r) = Σ (−1)ⁿr^{n²+3n}(−r; r²)ₙ  (r = e^{πiτ}),

the *sign twist*. By Part II it obeys a law w(r) = N(τ) + M(τ)·w(r̃), w = (u, v)ᵀ, r̃ = e^{−πi/τ}, with N two kernel integrals and M four state integrals. For φ₀, φ₁ the matrix M is the Rogers–Ramanujan matrix times a power. For the sign twist it is not elementary, but M(τ)·M(−1/τ) is an involution with eigenvalues +1 and −1. So one direction is rigid (determined by the integrals) and one is free, on both sides of the real axis. The paper works this out:

- above the axis: the two directions as explicit Nahm-type sums with signs of period 4; the pair written as two single sums of tails (Theorem 31), one with a theta series as leading term (free), one with a false theta series (rigid); the rigid one is a combination of four kernel integrals;
- below the axis: the continued law splits into two scalar laws; the kernel integrals are sums of Nahm type with partial theta weights; four identities between power series resolve them along the two directions; the rigid half is ½𝔱(R), an explicit sum of tails, and the law is solvable;
- the free half: its solution is s₀ + (−R; R²)∞·𝔪(−R) with the Appell–Lerch sum 𝔪(q) = m(1, q, −1), a second-order mock theta function (¼μ − A in McIntosh's names); the kernel integrals below the axis are the coboundary of an explicit vector of q-series; the period integral of the weight-3/2 theta function of the character (−2/·); all solutions, and the one of slowest growth.

Sources: addenda v39 to v41 (above the axis), v57 to v61 and v64 to v67 (below), v58, v62, v63 (earlier forms and names); in one place: `docs/zfamily-theorems-v1.md`, 11.2, 11.5, and the part of 11.6 that is v67. Part III said that this is not in it ('a paper of its own if wanted').

## 1. Inventory (labels of the repository; the paper will renumber; the numbers of Parts II and III are put in when the text is written, from their PDFs)

Every statement below is checked by a second model and formalised in Lean (results graph of 30 Dec: 'lean: proved, checked: True' for all of them; one exception, Corollary B of v63, which the paper does not need).

| block | statement | repository | status there | inputs from Parts I to III |
|---|---|---|---|---|
| A1 | the law at the fixed point for z = −1, −q; N, M holomorphic on the cut plane | v39 §1 | proved | Part II, Section 9 (the exact formula with the second variable) at (a, c₀, x) = (½, −τ/2, τ), and Section 11 (the fixed point) |
| A2 | laws G = N + M·G′ with (M·M′)² = 1: existence, the rigid and the free part | Proposition H (v39) | proved | none |
| A3 | above the axis: E = M·M′ has eigenvalues ±1; the free direction D₊; w = w_c + f·D₊ | Proposition S (v39) | proved, given Theorem 26 | Part II, Section 10 (the frame under S) |
| A4 | the covector ℓ and the scalar law g = g′ + n, n′ = −n | Lemma L, Proposition G (v40) | proved | A3 |
| A5 | u, v as two single sums: 2u = μ₊A₁ + μ₋B₁, 2rv = μ₋A₃ − μ₊A₂; A₁A₃ + A₂B₁ = 2 | Theorem 31 (v41) | proved | none (q-series) |
| A6 | two scalar laws μ_± = n_± + λ_±μ_±′, λ₊λ₊′ = 1, λ₋λ₋′ = −1; μ₋ = ½(n₋ + λ₋n₋′); leading terms: theta and false theta | Proposition G′ (v41), v41 §3 | proved | A3, A5 |
| B1 | below the axis: M·V₊(P) = ρ₊V₊(R), M·V₋(P) = ρ₋V₋(R); det M | Propositions T (v39), T′ (v59); the Lemma of v57 §1 | proved, given Theorem 20 | Part II, Theorem 3.1 (the matrix) |
| B2 | the kernel integrals as sums: N is a combination of three vectors of Nahm-type sums with weights 1, ψ_j, θ_j; one Mordell integral μ(½; τ) | Lemma P12, Theorem 40 (v59) | proved, given Theorem 38 | Part III, Theorem 12.1 |
| B3 | four identities: (P); 𝔱 = −Π·S[1]; the θ-weighted sums; the ψ-weighted vector | v60 (P), Theorems 42, 43 (or Theorem 73 of v76), Theorem 44 (v61), Lemmas P14 to P16 | proved | none (q-series; Theorem 43 has a q-series proof in v76) |
| B4 | the two components: n₋ = ½[𝔱(R) − ρ₋𝔱(P)], n₊ = R^{1/6}𝔣^{−2}μ(½; τ) + ½Δ(R) − ½ρ₊Δ(P), n₊ + ρ₊n₊′ = 0; N + M·N′ = 𝔱(R)V₋(R); the rigid half; solvability | Theorem 45 (v61); Observations S1 (v57), T (v39) | proved, given Theorems 20, 37, 38 | B1, B2 |
| C1 | s₀ − Δ = −Π·𝔪(−t) + 2𝔪(t²)/Π² − ¼Π⁶(t²; t²)∞ | Theorem 47 (v64), Lemmas P17 to P19 | proved | none |
| C2 | the Mordell law of 𝔪: μ(½; τ) = R^{−1/4}𝔪(R²) − i·c·P^{−1/4}𝔪(P²) − R^{−1/4}φ(R)⁴/(4(R²; R²)³∞) | Theorem 49 (v65), Lemmas P20 to P22, Proposition M | proved | none |
| C3 | the solution: n₊ = ½[W(R) − ρ₊W(P)], N = G(R) − M·G(P), G = ½𝔱V₋ + ½WV₊, W = s₀ + Π·𝔪(−t) | Theorem 50 (v65) | proved, given Theorems 20, 37, 38 | B4, C1, C2 |
| C4 | the second Mordell law R^{−1/8}𝔪(−R) + (−iu)^{−1/2}P^{−1/8}𝔪(−P) = N₂(u); the free half with the period integral of g₂ | Theorems 51, 52 (v66), Lemmas P23, P24, Proposition M₂ | proved | C3 |
| C5 | all solutions: W₁ = W + E(Z)·s^h, E entire, Z = 1/𝔣²⁴; W is the only one below the growth rate 5π²/12 | Theorems 53, 54 (v67), Lemmas P25 to P28 | proved, given classical facts (Weber's functions) | C3 |
| C6 | names: 𝔪(q) = ¼μ(q) − A(−q) with McIntosh's second-order functions | Theorem 48 (v64) | proved, given two formulas from the literature, read through a text extraction | to be read from the page (L30) |

Not in the paper: the laws on the theta group for other functions (v68 to v71), the cusp 1 and the q-Borel sums (v72 to v88), ψ₁*, ψ₀* (y = −q) except for one remark (v39 §1: ψ₁* is expressed through the same pair u, v at −p).

## 2. One paper or two (decided 30 Dec 2026, 16:10: two; Mario: 'Make it part V and VI')

The sources are 176 000 characters of addenda. Written as a paper in the style of Parts I to IV this is 40 to 45 pages. The earlier parts have 20 to 31.

- **Recommended: two papers.**
  - **Part V** = blocks A and B: the law, the two directions on both sides, Theorem 31, the kernel integrals as sums, the four identities, the two components, the rigid half and solvability. About 24 pages. It ends with a complete statement: half of every solution is determined and explicit; the other half satisfies one scalar law.
  - **Part VI** = block C: the free half. Its main proofs (C1, C2, C4) are identities for an Appell–Lerch sum and two Mordell integrals that use nothing of the family, so it reads on its own; it takes B4 from Part V. About 20 pages.
- **Alternative: one paper** with all of A, B, C. One introduction and one story, but twice the length of the others, and proofreading in one piece.

The plan below is for Part V; if Mario wants one paper, stages 5 to 7 are added to the same file.

## 3. Proof chain and where a referee will look

1. A1 is Part II at one point; what must be said with care is which lines the integrals run on and that N, M continue to the cut plane (Part II, Sections 4 and 9).
2. A3 and B1 are the same computation on the two sides: the lower right blocks of the frame at the fixed point, with the eigenvectors (1, ±i) of [1, −1; 1, 1]. Below the axis there is no frame; the route is through the modulus 1/τ (I(u; τ) = I(u; 1/τ)). The constants (ν, δ, c₁) are where slips happen: five numerical checks in the program.
3. A5 is a Casoratian that telescopes (five steps), elementary.
4. B2 is residue calculus on the formulas of Part III; the partial theta weights come from the poles of 1/cosh.
5. B3 holds the work: Theorem 42 (a transform to Gaussian binomials, Lemma P14), Theorem 44 (a Wronskian of sequences with sources, Lemmas P15, P16), Theorem 43 (take the q-series proof of v76 if it is not longer than a page; decide when reading).
6. B4 puts B1 to B3 together; the cancellation n₊ + ρ₊n₊′ = 0 is the point.

## 4. Stages (Part V)

1. Section 2 (setting: the pair, the law, the two sets of sums with signs of period 4), Section 3 (A2), Section 4 (A3, A4), Section 5 (A5, A6).
2. Section 6 (B1), Section 7 (B2).
3. Section 8 (B3), Section 9 (B4 and what it says: the rigid half, solvability, the family of solutions).
4. Introduction and abstract; literature (S18, L30); formalisation; concordance; programs in `anc/`; package; proofreading by Opus.

After each stage: build, PDF to Mario, push.

## 5. Literature: requests filed early (30 Dec 2026)

- **S18** (`docs/search-requests.md`): is the pair u, v in print, with any modular, mock or quantum property? Laws that are half rigid and half free (an involution M·M′); 'mixed' mock and false theta objects; sums of tails with a character and Nahm-type coefficients (Theorem 31 against Ramanujan's page 27 as in Dixit–Kumar); the identities of B3 and C1; uniqueness by growth on the theta group (C5 against Costin–Dunne–Saraeb).
- **L30** (`docs/literature-requests.md`): from the page images: McIntosh's second-order functions A, B, μ and their laws; Andrews' relation; the Lambert series of μ (arXiv:2112.13482); Hickerson–Mortenson's m(x, q, z) and the second-order functions in it; Dixit–Kumar (1.1); Costin–Dunne–Saraeb's uniqueness statements.

The main line of the paper (A1 to C5) uses no formula from the literature; L30 is for the names (C6) and the comparisons.

## 6. Stage 1 (30 Dec 2026, 16:16 CET)

Written: Section 2 (the pair u, v; the integrals I and J; N, M; Proposition 2.1, the law, with det M; Remark 2.2 on F(−1; q); the sums A₁, B₁, A₂, A₃ with signs of period 4), Section 3 (Proposition 3.1 = Proposition H of v39; Corollary 3.2, the scalar form with two directions), Section 4 (Theorem 4.1 = Theorem 31 of v41; Remark 4.2; Corollary 4.3, the leading terms), Section 5 (Lemma 5.1, the frame at the fixed point; Theorem 5.2 = Propositions S of v39, G′ of v41; Corollary 5.3 = Proposition G of v40; Remark 5.4).

- **Order changed against the addenda:** Theorem 31 comes before the eigenvector computation, so that the rows m_± are available; Propositions S, G, G′ are one theorem.
- **Numbers of Part II used** (from its PDF): (2.1), Section 2, Theorem 9.3 with (9.1), (9.2), (9.3), (9.5), Proposition 9.4, Section 10 with Theorem 10.1, Section 11 with Theorem 11.2; of Part III: Proposition 3.1, Section 3; of Part I: Section 5.
- **Re-derived when writing, in the notation of Part II:** the law from Theorem 9.3 at (½, −τ/2, τ); M as the transpose of the block of W(P); k = −i/2, δ_y = (r̃/r)^{1/6}/(b√2), λ_± = (i ± 1)δ_y; det M = −(1/τ)(r̃/r)^{4/3} (it agrees with Proposition T (ii) of v39 below the axis).
- **Checked now:** Section 4 as exact power series to order 80 (the two single sums, A₁A₃ + A₂B₁ = 2, the inversion), with a script of the moment; the coefficients of μ₊ agree with v40. The integrals are not checked again here (v39 to v41 checked them; the paper's program comes in stage 4).
- The macro for μ₊ had first been named like the symbol ∓ of LaTeX; renamed before the first build that produced a PDF.

## 7. S18 and L30 answered (30 Dec 2026; taken over 16:35 CET)

Reports of the research session: `psi_star/literature/s18-readings-2026-12-30.md`, `l30-readings-2026-12-30.md`, with checks. What the papers will say, and where:

**Part V (introduction and literature paragraph, stage 4).**
- **The pair u, v: not found in print** (OEIS with signs: nothing; the unsigned match A376629 is the member z = +1, not ours). Nearest: Ramanujan's false theta identities of Lost Notebook p. 13 (as in Wang, arXiv:1801.07956 (1.1) to (1.5)): the summand of u(−r) over (−q; q)_{2n+1}; u(−r) is not a false theta series.
- **Theorem 31: its shape was not found.** The sums-of-tails identities located (Dixit–Kumar–Srivastava 2508.04365, Gupta 2002.00447, Folsom–Pratt–Solomon–Tawfeek, Patkowski 1312.0134, Andrews–Jiménez-Urroz–Ono as quoted) take tails of partial products, not theta-weighted partial sums of a series. The comparison with Ramanujan's page 27 stays: Dixit–Kumar (1.1), p. 1, read from the image; 'a generalized modular relation'.
- **The structure (an involution with both eigenvalues): not found.** Nearest framework: Cheng–Coman–Fantini–Rella, arXiv:2608.08902, where the square of the S-matrix is a scalar ((175), p. 37).
- **Theorem 42 (the sum of tails as a product times a Nahm sum with Lambert denominators): not found.**

**Part VI.**
- **Theorem 47: not found.**
- **The Mordell laws of 𝔪 (Theorems 49, 51): in print in pieces.** Hikami, arXiv:math-ph/0604007, Theorem 1 (19): a Mordell law whose bracket is exactly 2𝔪(q₁²), paired with another function h₁; a relative, not the same statement. McIntosh 2007, p. 285 (unnumbered): the three laws we call (L1), (L), (L3), symbol for symbol; Theorem 51 is the combination ¼(law of μ) − (law of A).
- **The shadow:** named in print as η³ (Kang–Swisher 2017 (4.2), (4.3), (4.5); Kang 2017 (2.3), (2.4)); our Σ m(−2/m)e^{πim²w/8} = e^{−πi/8}η³((w + 1)/2). The paper should say η³ and give this relation.
- **The names (C6) can now be stated from the page:** A, B, μ: McIntosh 2007, p. 285; Andrews' relation: McIntosh's (9), p. 288 = Andrews 1981 (3.28) (Andrews' paper itself not obtained); the Lambert series (AL): Kang 2009 (5.6) at w = −1, also Sun 2112.13482, p. 15; Hickerson–Mortenson: (0.2), (4.1) to (4.3), and Theorem 2.3 (2.7), of which Lemma P22 is the case x = 1, z₀ = −1; m(1, q, −1) itself is not written there.
- **Uniqueness by growth (Theorem 54):** no paper treats the second order. Nearest method: Costin–Dunne–Saraeb 2604.20034, Theorem 4.2 with Lemmas 4.4, 4.8 (order 3, the group Γ_θ, a growth bound at the cusp 1).

Not obtained (paywalled): Andrews 1981, the Gordon–McIntosh survey, Andrews–Jiménez-Urroz–Ono. The papers cite them only through what was read, and say so.

**Added later the same day (research session, from the handoff, 16:43 to 16:54): Andrews–Berndt, Lost Notebook I, II, III are now local, from Mario.** (1) The Lambert series (AL) is Entry 12.2.1 (12.2.6), p. 264, of **Part I** at c = 1, 'the last formula on page 1 of the lost notebook', identity (3.4) of Andrews 1981; so the credit for (AL) is Ramanujan (Lost Notebook p. 1), Andrews 1981, Andrews–Berndt I; Lovejoy–Osburn's 'Part II' is a slip. (2) Dixit–Kumar (1.1) is Entry 7.2.2 of Part II, p. 153 (Lost Notebook p. 27). (3) The nearest relatives of u, v: Part I, Entry 11.5.1 (11.5.3), (11.5.4), p. 257, false theta identities with (−q; q²)ₙ, the exponents n(n+1)/2 and n(n+3)/2 and the denominator (q^{n+1}; q)_{n+1}; u, v themselves are not there.

Also settled: v63's open point about (K5) (the factor (q⁸; q⁸)∞ is in the numerator in Kang; a reading error of the page reader, no misprint). Notes added to v63 and v64.

## 8. Stage 2 (30 Dec 2026, 17:03 CET)

Written: Section 6 (the lower half-plane: the continued law, Definition 6.1; V_±; Lemma 6.2, the state integral below the axis as a bilinear form in series in R and P; Theorem 6.3 = Propositions T of v39 and T′ of v59 with the splitting of the law; Remark 6.4, free above and rigid below), Section 7 (Lemma 7.1, three values of the Mordell integral; Theorem 7.2 = Theorem 40 of v59, the kernel integrals as sums).

- **Notation below the axis:** R = 1/r and the sans-serif P = 1/r̃, as in Part III (its Q is R²).
- **The proof of Theorem 6.3 is written differently from v39, v59:** one lemma (the formula (2.2) of Part II at the modulus 1/τ, which applies because the definition of I in Part II, Proposition 4.2, is symmetric under b ↦ 1/b), a table of the four arguments, and four two-line identities that use A₁B₀ + A₀B₁ = 2. The constants were worked out again; ρ₊, ρ₋ agree with the addenda.
- **Theorem 7.2 was derived again from Part III, Theorem 12.1 (ii)**, at the two points, with every intermediate value (the two cone sums, r̂₀, C, E, the three Mordell values); it agrees with Theorem 40 of v59 term by term. Lemma P12 of v59 is needed only for j = 0, 1 and is proved from Part III, Lemma 11.2.
- **Small change to stage 1:** Theorem 4.1 (b) is now stated for every integer J (the proof is the same); J = −1 gives A₁B₀ + A₀B₁ = 2.
- **Checked now by quadrature** (`anc/draft_check_below.py`, a draft of the program of stage 4; mpmath, 22 digits, 16 s; the integrals in the form of Part III, Lemma 11.1, at τ = 0.3 − 0.9i): M·V_±(P) = ρ_±·V_±(R) to 10⁻²²; det M (Proposition 2.1 (ii)) to 3·10⁻²²; Lemma 6.2 at a complex α exactly; Theorem 7.2, both components, to 5·10⁻²⁴. `anc/draft_check_series.py` is the power-series check of Section 4 from stage 1.
- One citation of Part III was corrected after the first build (a theorem number that does not exist there was replaced by its section).

## 9. Stage 3 (30 Dec 2026, 17:36 CET)

Written: Section 8 (Theorem 8.1, the four identities: (i) the product formulas (P) of v60; (ii) Theorem 42 of v60, the sum of tails as a product times a sum with the denominators 1 + t^{2k+1}; (iii) Theorem 43 of v60; (iv) Theorem 44 of v61; Corollary 8.2; Lemma 8.3 = Lemma P14 with Gauss's identity; Lemma 8.4 = Step A of v60 §3; Remark 8.5; Lemmas 8.6, 8.7 = Lemmas P15, P16 of v61) and Section 9 (Theorem 9.1 = Theorem 45 of v61; Corollary 9.2: N + M·N′ = 𝔱(R)·V₋(R), the rigid half, solvability; Remark 9.3).

- **Notation of Section 8:** the base of v60, v61 (there p = −t) is written ϖ = −t, because p is the dual nome in this paper; Q = t².
- **Theorem 8.1 (iii) is proved as in v60, through two formulas for the same state integrals** and the argument 'g = c·g′ implies g = 0'; the proof among q-series (Theorem 73 of v76) is named in a remark and not printed. The 'other formula' is read off from the proof of Theorem 6.3, so Step B of v60 is two lines here.
- **Everything was derived again when writing:** the two state integrals from Part III, Theorem 12.1 (i), with C″, E″ at a₁ and a₁ − 1; the three constants (8.4); the reduction of Theorem 7.2 to the two components; Mordell's reciprocity for (iii). All agree with v59 to v61.
- **Checked now** (`anc/draft_check_identities.py`, mpmath, 25 digits, 13 s): the four identities at two complex t (differences below 6·10⁻²⁶); Theorem 9.1 (i), (ii) with N computed by quadrature (3·10⁻²⁷, 10⁻²⁶); (iii) and N + M·N′ = 𝔱(R)V₋(R) with a second quadrature at −1/τ (3·10⁻²⁷).
- Three overfull lines were split after the first build.
- **Page count:** 18 pages before the introduction and Section 10; the plan said about 24 for the whole of Part V.

## 10. Stage 4 (30 Dec 2026, 18:03 CET): the complete draft

- **Abstract and §1 Introduction** (the question; the results; what is new and what is not, from S18; what is assumed: Parts II and III; what is not in this part: the free half, Part VI; plan).
- **§10** Formalisation (the Lean declarations, from `lean/lean-status.json` through the results graph, with the verdicts of `docs/lean-review.md`: 'matches' for every one; two places where the formal proof goes another way than the paper: Theorem 8.1 (iii) by the q-series proof of v76, and Section 5 from Part I's formula for the state integral instead of Part II, Theorem 10.1), computations, the literature search (S18, L30 and the later readings of Andrews–Berndt I, II), concordance. Then 'Use of AI tools', as in Parts I to III.
- **Programs** in `anc/` (the three draft programs of stages 1 to 3 are replaced):
  - `zf5_series.py` (mpmath, 30 digits, half a minute): **38 checks, all pass**. Sections 2, 4, 6, 8; Theorem 4.1 (c) and Corollary 4.3 exactly to order 80.
  - `zf5_integrals.py` (mpmath, 22 digits, a minute and a half): **32 checks, all pass**. The integrals by quadrature, above the axis from the definitions (this is new: the law of Proposition 2.1 itself, at τ and at −1/τ, to 10⁻²¹), below it as in Part III, Lemma 11.1, at two τ.
  - One check failed on the first run and was a fault of the check: the third recurrence of Lemma 8.6 has terms of size |ϖ|^{−i(i+1)}, and the absolute tolerance was too small for i = 4; it is now relative.
- **Package:** `hexagon-metadata.json` (the four declarations false; `humanUnderstanding` 'some' as in the earlier parts, Mario's to set; cross-lists math.CA and math.CO, Mario's to change) and `hexagon-submission.zip` (main.tex, two programs, two logs). Both programs were run from the unpacked ZIP (logs identical), and the PDF builds from the unpacked `main.tex` without warnings.
- **Corrected when writing §10:** the description of Ramanujan's identity of page 27 (now: a theta function divided by a product, minus a sum over its terms weighted by partial sums of Euler's series), checked against the transcription of L30 item 6.

**For the proofreader (Opus).** Please read the whole paper; it is new text, and several proofs are arranged differently from the addenda. Places where I would look first:
1. Proposition 2.1: the specialisation of Part II, Theorem 9.3, and the determinant from Part II's det W.
2. Lemma 5.1 and Theorem 5.2: the block of the frame, k, δ_y, λ_±; the use of Corollary 3.2.
3. Lemma 6.2 (that I at the modulus τ is I at the modulus 1/τ, from Part II, Proposition 4.2) and the table and the four two-line identities in the proof of Theorem 6.3.
4. Theorem 7.2: the values of the series of Part III, Theorem 12.1, at the two points; the two cancellations at the second point.
5. Section 8.4: Lemma 8.4, the constants (8.5), and the argument 'g = c·g′ implies g = 0' (the set where it is applied).
6. Section 10: that every Lean name stands next to the right statement, the two 'differences in the route', and the list of what is not a declaration of its own.
7. The numbered references to Parts I to III.
8. The introduction's 'What is new, and what is not' against the S18 report.

**Open before a submission.** Proofreading; then the draft marker in the date; a sentence on the proofreading in the provenance; the ZIP rebuilt if the text changes; the declarations and `humanUnderstanding` are Mario's.

## 11. After proofreading (30 Dec 2026, 20:41 CET)

Opus's review is `review/review-opus.md` (commit `ff22a168`): the whole paper read line by line, every computation redone by hand, the statements tested numerically with code of its own, the numbered references to Parts I to III and the 26 Lean names compared. **No mathematical error.**

Taken over:
1. **The law in Lean (point 1).** Section 10 said that `N58.n58_gp_propGp_whole` contains the law of Proposition 2.1 (i). It does not; it has the two scalar laws. The law itself is `N58.n58_gp_law` (same file). Section 10 now names it, and says that it has no entry of its own in the status file and so was not among the statements compared by the second model.
2. **Proposition 2.1 (ii) above the axis (point 2):** added to the list of what is not a declaration of its own (holomorphy and det M; det E = −1 is in `N61.n61_s_whole`).
3. **Remark 5.4 (b) (point 3):** the sentence now gives the number, |n(τ + 2) − e^{πi/6}n(τ)| = 0.089 with |n(τ)| = 0.034 at τ = 0.3 + 0.9i, and `anc/zf5_integrals.py` has a check for it (a third quadrature at τ + 2); the program now has 33 checks.
4. **Draft marker (point 5):** the date is '30 December 2026'.

Not changed (point 4: covered by the quadrature check of Theorem 7.2, as the review says).

Metadata: a sentence on the proofreading in the provenance. The four declarations are false, and `humanUnderstanding` and the cross-lists are as I set them: all Mario's.

Package: `hexagon-submission.zip` rebuilt. `zf5_integrals.py` was run again, also from the unpacked ZIP (33 checks, logs identical); `zf5_series.py` and its log are byte for byte the files that were run from the ZIP in stage 4. The PDF builds from the unpacked `main.tex` without warnings (22 pages). **The section 'Use of AI tools' is in `main.tex`** (the check introduced after Part IV: `grep -c` gives 1).

For the Lean session, if wanted: an entry for `N58.n58_gp_law` in `lean/lean-status.json`, so that the second model can compare it.

