# The z-family paper, Part III: the other side of the real axis

**PUBLISHED on Hexagon as hexagon:2612.11533v1 (Mario, 29 Dec 2026: 'Your submission has been published for hexagon:2612.11533v1').** **SUBMITTED (29 Dec 2026, 20:05 UTC) as hexagon:2612.11533** (Mario: 'Hexagon received this submitted package for hexagon:2612.11533'); draft 4edacf74 made by the research session's script from the ZIP of commit 81488bc7 (23 pages, final pass clean), Mario pressed submit. Do not submit again.

**Status (29 Dec 2026, 19:55 CET): PROOFREAD, READY FOR SUBMISSION (the submission is Mario's). Claude Opus 5.5 read every proof and tested the statements with programs of its own (`review/review-opus.md`, at b2e901e5): no mathematical error; three small points on statements of scope and two optional ones, all five taken over (below). `main.tex`, 23 pages, 14 sections, 17 references, clean build, draft note and 'DRAFT' removed; `anc/` with two programs and logs (10 and 22 checks, all passed); `hexagon-metadata.json` (the four declarations are false: they and `humanUnderstanding` are Mario's to set at submission); `hexagon-submission.zip` rebuilt from this state (it compiles from the unpacked ZIP; the programs in it are unchanged since they were run from the unpacked ZIP). NOT SUBMITTED.**

Working title: *A two-variable family containing the fifth-order mock theta functions, III: the other side of the real axis.*

Parts I and II are published (hexagon:2612.07757, hexagon:2612.09360) and are cited, not repeated.

## 0. Scope

Part III is §6 of the announcement `docs/draft-zfamily-v10.md` ('Across the real axis'), with the general-z and general-y results that the announcement only mentions: the kernel integrals and state integrals of Parts I and II are holomorphic in x on the cut plane, so they exist for Im x < 0 (|q| > 1); what are they there? Sources: addenda v38, v51, v52, v53, v55, v56 and Lemma P58 of v88; in one place: `docs/zfamily-theorems-v1.md`, Part 11.1, 11.3, 11.4 (lines 2049 ff.).

Not in Part III: the sign twists on both sides of the axis (v39–v41, v57–v66: Part 11.2 and 11.5 of the theorems document; a paper of its own if wanted), all solutions and the laws on the theta group (v67–v71), the cusp 1 and the q-Borel sums (v72–v88), roots of unity of every order and uniform bounds (planned Part IV). To be decided when reading: whether the order 3 (v54, Theorem 36) and the later addenda of Gemini Neon on the outside of the unit disc (v286 to v288) come in as remarks.

## 1. What Part III states (labels of the repository; the paper will renumber)

| part | statement | repository | status there | Lean |
|---|---|---|---|---|
| A | The crossing: on the lower half-plane the S-law of (φ₀, φ₁) (Theorem 28 of v36, in Part II) has exactly one holomorphic solution, G = ½[N + (−iτ)^{−1/2}𝒮N(−1/τ)], N the pair of kernel integrals. The argument is that of Costin–Dunne–Saraeb (𝒮² = 1 and the sign of the square root). | Proposition X (v38) | proved | `propositionX` |
| B | The kernel integrals are a period integral: N(τ) = κ∫₀^{i∞} ĝ(z)(z + τ)^{−1/2}dz on the cut plane, ĝ a theta pair of weight 3/2. Below the axis the solution of A is the Eichler integral κ∫_{−τ}^{i∞} = ½(Θ₁, −Θ₇), a false theta pair of the type of the Poincaré sphere; above the axis the same differential integrated from −τ̄ completes (φ₀, φ₁), so ĝ is the shadow. The Mordell pair of ψ₀, ψ₁ is a period integral of the untwisted pair. | Theorem 33, Corollaries A, B, C, Lemmas P1, P2, P3 (v51) | proved, given Theorem 28 (ii) | `N73.n73a_thm33`, `n73a_corA`, `n73a_corB_whole`, `N65.n65b_corollaryC`, `N60.n60_lemmaP1`, `N65.n65b_lemmaP2`, `N60.n60_lemmaP3` |
| C | ψ₀, ψ₁ below the axis: −½A(Q²), −½Q·B(Q²); the kernel integrals there are the period integral on its second sheet. The general principle: if the remainder of an S-law of weight ½ is a period integral of a weight-3/2 theta vector, the unique solution below the axis is the Eichler integral. The table of the ten fifth-order functions, with what it means for the pairs whose law is not closed (a convention, see below). | Theorem 34, Lemmas P4, P5 (v52); Lemma P6, Proposition P7, Theorem 35 (v53) | proved, given Theorems 16, 17 and, for (χ₀, χ₁), the quoted law | `N73.n73a_thm34_whole`, `N26.n26_lemmaP4`, `N73.n73a_lemmaP5`, `n73a_lemmaP6`, `N60.n60_propP7`, `N73.n73a_thm35_i` to `_iv` |
| D | General z and general y below the axis: the kernel integral and the state integrals are explicit, a Rogers–Ramanujan sum with a Jacobi variable times Mordell integrals in the Jacobi variable, plus explicit series; the trivial row of the matrix of state integrals is a combination of two other entries; no function F(z) exists for |q| > 1, the object on the other side is the matrix. | Theorems 37, 38, Lemmas P9, P10, Corollaries E, F (v55, v56); Lemma P58 (v88); Lemma U0 (v31, in Part II) | proved | `N27.n27_theorem37`, `n27_theorem38`, `n27_lemmaP9`, `n27_lemmaP10`, `N28.n28_lemmaP58` |

All of these have the status 'proved' in `lean/lean-status.json`.

## 2. What has to be settled before the introduction is written

1. **What is new and what is not.** The crossing argument and the uniqueness below the axis are due to Costin–Dunne–Saraeb (arXiv:2609.40276, Theorems 3.25, 3.28), including the false theta pair for (χ₀, χ₁) and the factor −3/2; the dual false theta functions are Jagadale's and Cheng et al.'s; Adams–Costin–Dunne–Gukov–Öner treat the orbit at order 5 and say that f₀, f₁, ψ₀, ψ₁ 'do not cross'. That a Mordell integral is a period integral of a unary theta function, and the shadow of (φ₀, φ₁), are in Zwegers' thesis (Proposition 4.13 agrees with Theorem 28 and Corollary B in the same normalisation, `docs/library.md`). What the project adds, as far as the notes of 29 Nov and 6 Dec say (`docs/related-dual-false-theta.md`): the remainder is a state integral (a kernel integral with Faddeev's function) that is holomorphic across the axis, so one function is the period function of the mock pair above and of the false pair below; a Jacobi variable z and a second one y, with explicit formulas below the axis (Theorems 37, 38); and the statement that for general z there is no function on the other side, only the matrix. **This has to be confirmed from the sources before the paper claims it: L25, S13.**
2. **The table of the ten functions.** By the note of 6 Dec, for the pairs whose law is not closed (f₀, f₁; ψ₀, ψ₁; F₀, F₁; φ₀(−q), φ₁(−q) at the fixed point is closed) the 'other side' of v53 is defined by Proposition P7, linear in the shadow and zero on modular forms; it is a convention, not a continuation of a closed law. The paper must say this in the statement.
3. **The classical inputs.** Theorem 33 is 'proved, given Theorem 28 (ii)', and that given Theorems 16, 17 of v24, which use the law of χ₀, χ₁ as quoted and Ramanujan's relations. Part I states Theorems 16, 17 and Part II Theorem 28 with these inputs. Since then v283 (Gemini Neon, checked; Theorem 326, Lean `N77.n77_w1_t326_direct`) proves Theorem 17 directly from the kernel integral. To be worked out in stage 1: which statements of Part III are then unconditional, and how they are numbered in Parts I and II.
4. **The lines of integration below the axis** (Lemma P58 of v88: the integrals of v55, v56 along the line where the q-side variable has modulus 1 are the continuations from the upper half-plane).

## 3. Plan

Estimated length: 30 to 40 pages. Stages, each committed and pushed:

1. Reading: Parts I and II for what is cited (numbering, normalisations); v38 and v51 in full; decide item 3 above. Write the setting and Parts A, B.
2. v52, v53: Part C, with the table and its caveat.
3. v55, v56, v88 (Lemma P58): Part D.
4. Introduction and related work (after L25, S13), computations (the scripts `psi_star/v38`, `v51` to `v56` as far as they do not need python-flint; that is to be checked), formalisation, concordance; package; proofreading by the check instance.

Constraint as for the last paper: python-flint is not available in the writing session's workspace; programs that need it are run by the research session from the package.

## 4. Log of the stages

**Stage 1 (29 Dec 2026).** `main.tex` Sections 2 to 6, from v38 §1 (Proposition X) and v51 §1 to §4 (Lemmas P1 to P3, Theorem 33, Corollaries A to C). Numbering in the draft: Lemma 2.1 (N holomorphic on the cut plane; cited from Part II, Lemma 9.1 (iii) at κ = 0), Proposition 3.1 (= Proposition X), Lemma 4.1 (= P1), Lemma 4.3 (= P2), Lemma 4.4 (the finite identities (FA), (FB)), Theorem 5.1 (= Theorem 33), Lemma 6.1 (= P3), Corollaries 6.2, 6.3, 6.4 (= A, B, C).

- *Item 3 of §2 decided for this stage:* the paper cites Part II, Theorem 11.2 (i) and (ii), as they stand, and says in Remark 2.2 what each rests on (Part I, Theorem 2.6 (i) for the law; Theorem 2.6 (iii) for the Mordell form, with the pointer to Part II, Remark 11.3 (e), for the proof without a transformation law). Section 3 uses only the law and Lemma 2.1.
- *The path of the period integral.* v51 defines P(τ) below the axis by a ray that passes to the right of −τ; the draft states this in the definition with the reason (on such a ray z + τ meets the real axis only at a positive point), because along the imaginary axis the principal root would jump for τ in the third quadrant. The proof of Lemma 6.1 (ii) at τ = −iy says how the imaginary axis is reached as a limit.
- *Checked while writing (mpmath, 25 digits, own code, not in `anc/` yet):* (F0), (FA), (FB) and Corollary C's character identity in floating point for all classes; Theorem 5.1 with N computed from the q-series of φ₀, φ₁ at τ = i, 0.3 + 0.8i, −0.4 + 0.6i (2·10⁻²⁶ to 6·10⁻²⁶; N(i)₁ = 0.07827368345 as in v51); Lemma 6.1 (ii) at 0.6 − 0.7i, 1.1 − 0.5i (4·10⁻²⁶) and at the third-quadrant point −0.5 − 0.8i with a ray of angle arg(−τ)/2 (10⁻²¹). These are checks of the text as written in the draft, with the characters typed in from the draft.
- *For `anc/` (stage 4):* the exact check of (F0), (FA), (FB) in ℚ(e^{2πi/240}) is to be a standard-library program (integer arithmetic modulo the 240th cyclotomic polynomial); no python-flint is needed for Sections 2 to 6.
- *Attributions (L25 and S13 answered 29 Dec, `psi_star/literature/l25-s13-readings-2026-12-29.md`; worked into the draft the same day):* Remark 3.2: the crossing argument is Costin–Dunne–Saraeb, arXiv:2609.40276, Theorem 3.25 with its proof on p. 21 (orders 5, 7, 11; only (χ₀, χ₁) at order 5), order 3 before in Costin–Dunne–Gruen–Gukov, arXiv:2310.12317, Theorem 4.116. Lemma 4.3 is the case a = 0 of Zwegers' Theorem 1.16 (2). A, χ_A are Lawrence–Zagier's A, χ₊; B belongs to their Θ̃₋ (they have no function called B). New Remark 6.5 'what is known': Corollary 6.3 is Zwegers' Proposition 4.13 for components 5, 6 of F_{5,2}; Corollary 6.4 stands next to Lemma 2.9 of 2609.40276 (kernels sinh/sinh; the two forms not derived from each other); Corollary 6.2 for (φ₀, φ₁) was not found in print (for (χ₀, χ₁): Theorem 3.28 there).
- *For the introduction (stage 4), from S13:* no statement in print with a state integral as the bridge; existence of the continuation as the Eichler integral of the shadow is *3d modularity* (arXiv:1809.10148) Theorem 6 for Rademacher sums and Rhoades (arXiv:1111.1495) Theorem 1.1 at order 3; nothing of the type of Theorems 37, 38 (Jacobi variable below the axis; closest Bringmann–Folsom–Rhoades Theorems 3.2, 4.2 and Garoufalidis–Wheeler Theorem 1.6); no standard reference for 'no solution for |q| > 1', so the paper proves it.
- *Corrected in `docs/addendum-v51.md` (my document):* the three sentences 'from memory' on Zwegers and Lawrence–Zagier now carry the references as read; the sentence on the shadows no longer includes χ₀, χ₁.

**Stage 2 (29 Dec 2026).** Sections 7 to 10, from v52 and v53. Numbering: Proposition 7.1 (= Proposition P7), Lemma 8.1 (= P4, with the finite identity (F3)), Lemma 8.2 (= P6 (i), (ii), and a new part (iii)), Theorem 9.1 (= Theorem 35 (i)), Definition 10.1, Theorem 10.2 (= Theorem 34 and Theorem 35 (ii) to (iv)), Table 1, Remark 10.3 (status of the ten entries).

- *A different route from v52.* v52 proves Theorem 34 through the second sheet of the period integral at −1/x (Lemma P5 (ii)). The paper stays in the variable 4x, where the kernel integrals are on the first sheet (Lemma P6): Lemma 8.2 (iii) says Π(4x) = E(4x) + Y(4x) below the axis and proves 2κJ₀Y(4x) = c₀(x)𝒮Θ^{AB}(−1/x) directly with Lemma 8.1 (in v53 this identity is a consequence of comparing P5 (ii) with P6). Theorem 10.2 is then two lines. Lemma P5 (ii) is not used; the second sheet is Remark 8.3. For the concordance.
- *Item 2 of §2 (the table as a convention) is done as follows:* Definition 10.1 says what is defined (the formulas of Part I, Theorem 2.6 (ii), with M continued and the p-side functions replaced); Theorem 10.2 says that the result is the Eichler integral belonging to ∓M and that all four of Watson's relations hold below the axis (the right column: both sides are 0, which is 'zero on modular forms'); Remark 10.3 (a) says that rows 2, 4, 5 are a definition and quotes Adams–Costin–Dunne–Gukov–Öner §5.4 and 2604.20034 Appendix C.
- *Attributions:* Theorem 9.1 (ii) is Costin–Dunne–Saraeb's (Theorems 3.25, 3.28 (2), the −3/2 and the 2); (i) corresponds to their Lemmas 2.9, 2.10 (not compared); (iii) 'not claimed as new'. Remark 9.2 (b) cites Zwegers' Proposition 4.14 for the equality of the shadows of F₀ − 1 and −φ₀(−q); (c) the series outside the disc, with Hikami's Proposition 1 (see L26). Remark 7.2 (b): Rhoades Theorem 1.1 and *3d modularity* Theorem 6 for existence.
- *Checked while writing (mpmath, 25 digits, own code):* (F3) in floating point; Lemma 8.1 from the series at z = 1 + 2i (10⁻²⁶); Lemma 8.2 (i) at two x (3·10⁻²⁵); Lemma 8.2 (iii), both Π = E + Y and the Y-identity, at x = 0.6 − 0.5i, 0.2 − 0.8i, −0.3 − 0.7i (10⁻²⁶; 8·10⁻²⁰ at the last point for Π); the law (9.1) with N_χ = −3κJ₀Π(2u) from the q-series of χ₀, χ₁ at two u (4·10⁻²⁶); Theorem 9.1 (ii) at u = 0.5 − 0.6i, −0.4 − 0.9i (5·10⁻²⁶, 2·10⁻¹⁹).
- *For `anc/` (stage 4):* (F3) exact, standard library; the numerical checks above as one mpmath program. No python-flint.
- *v54, v286 to v288 (to be decided in §0):* from v54 only the two series values χ₀(1/q) = 2 − A(q), χ₁(1/q) = −q·B(q) are used, in Remark 9.2 (c), with Hikami as the source; order 3 and Gemini Neon's representations (v286) are not in the paper so far.

**Stage 3 (29 Dec 2026).** Sections 11 to 13, from v55, v56 and Lemma P58 of v88. Numbering: Lemma 11.1 (= P58, the turn of the line), Lemma 11.2 (the rules (M1), (M2) of v55 §1, the shift lemma inside P10 (ii), and v55 §4.1), Theorem 12.1 ((i) = the line for I of Theorem 37; (ii) = Theorem 38, with Theorem 37 for J as the case c₀ = 0), Corollary 12.2 ((i), (ii) = Corollary E; (iii) = Corollary F), Remarks 13.1 to 13.4 (v55 §4.5; v56 'what the question can mean' with Part II, Lemma 6.6; the correction of v56 to v55; the identity (★) of v55 as an unproved observation).

- *Notation changed against the addenda, for the concordance:* the nome 1/p is 𝖯 (sans-serif; P is the factor of Part I); cⱼ of v55 is eⱼ; ρₖ, ρ″ₖ are rₖ, r″ₖ (ρ is the matrix of Section 7); r₀ is 1/(𝖯w̃;𝖯²)∞ and r̂₀ carries the exponential factor; the sum S of Corollary E is 𝒱; the integration variable is s throughout (the argument of Φ_b is bs), so the second variable y keeps its letter.
- *One theorem instead of two:* the proof is written once for general y (v56 refers to the proof of v55 'with these changes'); Lemmas P9, P10 of v55 are Steps 1 to 3 of the proof.
- *Checked while writing (mpmath, 22 digits, own code, the formulas typed from the draft):* Theorem 12.1 (i) and (ii) against direct quadrature of the integrand along L* + iη with the product (11.1), at (x, a, c₀) = (0.3 − 0.8i, 0.37, 0), (−0.5 − 0.6i, 0.2 + 0.1i, 0), (0.3 − 0.8i, 0.37, −x/2) (the fixed point y = −q^{1/2}, κ̂ = 0, η = −¼) and (0.3 − 0.8i, 0.1 + 0.2i, 0.21 + 0.13i) (κ̂ = 0.34): differences 10⁻²³ for values of size 0.2 to 1. Not rechecked by me: Corollary 12.2 (algebra from the theorem, redone by hand), the comparison of Remark 13.3 and the identity (13.1) (both checked earlier: v56 §3 line b; Opus to q¹⁵⁰⁰).
- *Status in the paper of two things that are not theorems:* Remark 13.3 (the Mordell form of N(τ) against the false theta form) is 'compared numerically'; (13.1) = (★) is stated as true to q¹⁵⁰⁰ with 'we have no proof, nothing depends on it'.
- *For `anc/` (stage 4):* one mpmath program for Theorem 12.1 and Corollary 12.2 (as above, about 20 s), Remark 13.3, and (13.1) in exact integer arithmetic to a moderate order. No python-flint.

**Stage 4 (29 Dec 2026).** Introduction (question, results, what is new, what is assumed, plan), abstract, Section 14 (formalisation, computations, the literature search, concordance), the statement on AI tools, the programs and the package.

- *Programs.* `anc/zf3_exact.py` (standard library, under a second, 10 checks): (4.1), (4.3), (4.4), the last statement of Lemma 4.4 and (8.2) exactly in ℤ[X]/Φ₂₄₀, the characters, and to q⁴⁰⁰ the two series of Remark 9.2 (c) and the identity (13.1). A mutated copy (three changed constants) fails, as it should. `anc/zf3_numbers.py` (mpmath, 25 digits, 3 min 40 s, 22 checks, largest difference 2·10⁻¹⁹): see Section 14 of the paper; the end-to-end ones are Theorem 5.1 below the axis with N from the kernel integrals (2.2) by quadrature, Lemma 8.2 and Theorem 10.2 with M from the kernel integrals below the axis, and Remark 13.3.
- *Two slips of my own in the first version of the numerical program, both in the program and not in the paper:* (1) fractional powers Q^α were taken as principal powers of the number Q; at x = −0.5 − 0.6i, where Q is negative, this gave differences of 0.02. The paper's powers are e^{−2πixα}; the program now uses these (methods `Qp`, `Pp`), and Section 14 has a sentence on it. (2) The theta integral of Lemma 4.3 was cut at y = 40, which leaves 2·10⁻¹⁵; it now runs to 200.
- *What the paper says is not formalised as stated* (Section 14): Lemma 8.2 (iii) (the formalisation has Lemma P5 of v52 in its place) and the right column of Watson's relations below the axis (a two-line computation). **For the Lean session, if it wants to close this:** a declaration for 'for Im x < 0, Π(4x) = E(4x) + Y(4x) and 2κ·J₀·Y(4x) = c₀(x)·𝒮·Θ^{AB}(−1/x)' (it follows from `n73a_lemmaP5_ii` and `n73a_lemmaP6`, as v53 §1 says; the paper proves it directly with Lemma P4).
- *Decided:* v54 (order 3) and v286 to v288 (Gemini Neon's representations) are not in the paper; from v54 only the two series values, with Hikami as the source. The identity (★) of v55 is in the paper as an observation (Remark 13.4 (b)), with 'we have no proof'; Mario was told and can have it removed.
- *Metadata.* `authorshipMode` mixed, `humanUnderstanding` 'some' (copied from Part II; Mario's to set), AI systems: Claude Fable 5.2, Claude Opus 5.5, Lean 4 with Mathlib (no Gemini: nothing in this paper is Gemini Neon's).

## 5. For the proofreader (Opus)

Please read `main.tex` against the addenda and with programs of your own, and write `review/review-opus.md`. Points where the paper differs from what you checked before, so that they deserve a first reading:

1. **Lemma 8.2 (iii) and the proof of Theorem 10.2** (new route, variable 4x only; README §4, stage 2).
2. **The definition of the period integral below the axis** (Section 2.2: a ray to the right of −τ) and its use in the proof of Lemma 6.1 (ii) at τ = −iy and in Lemma 8.2 (iii).
3. **Proposition 7.1** is proved by reference to the proofs of Proposition 3.1, Lemma 6.1 (ii), Corollary 6.3: is the reference enough, or should the proof be written out?
4. **Theorem 12.1** is proved once for general y, with the notation changed (README §4, stage 3): 𝖯, e_j, r_k, r″_k, r̂₀, 𝒱. Please check the statement against Theorems 37, 38 symbol by symbol.
5. **Lemma 11.1** (= P58): the transcription of the proof, in particular the sentence on the image of the turned line under s ↦ bs.
6. **Attributions** (Remarks 3.2, 6.5, 7.2 (b), 9.2, 10.3 (a), Section 1.1 and 1.3, 'The literature search' in Section 14): everything rests on your readings for L25, L26, S13. Is anything attributed too widely or too narrowly? In particular Remark 9.2 (a) on Lemmas 2.9, 2.10 of Costin–Dunne–Saraeb ('not compared'), Remark 7.2 (b) on Rhoades and *3d modularity*, and the sentence on Bringmann–Folsom–Rhoades and Garoufalidis–Wheeler in Section 1.3.
7. **Definition 10.1 and Remark 10.3:** is it clear enough that rows 2, 4, 5 of Table 1 are a definition?
8. **Section 1.3 'What is new'**: four items are called not found in the literature. Is each claim as narrow as S13 allows?
9. The usual: numbering of what is cited from Parts I and II (built from the published sources: Part I Theorem 2.6, (2.1) to (2.3), Section 11.5, (11.6), Theorem 2.1, Theorem 2.3; Part II Theorem 11.2, Remark 11.3 (e), Lemma 9.1, (9.3), Section 9.2, Proposition 4.2, Lemma 6.6, Remark 6.10 (b), Theorem 3.1).

## 6. After the proofreading (29 Dec 2026, 19:55 CET)

Opus's review: no mathematical error; own numerics for Sections 3 to 13; the nine questions of §5 answered (the new route of Lemma 8.2 (iii) is right; the ray is used consistently; Proposition 7.1 by reference is enough; Theorem 12.1 matches Theorems 37, 38; the attributions are consistent and the four 'not found' claims narrow enough). Changes made:

1. Introduction, Results, last sentence: 'functions exist at the classical points only' is now 'functions we know at the classical points only' (Remark 13.2 does not prove 'only').
2. Introduction, 'What is assumed': 'formalised in Lean, with the two exceptions named in Section 14'.
3. Section 14: `N60.n60_corollaryC` is given for the last statement of Lemma 4.4 only, and (4.3) is named as the matrix identity `N73.n73a_S_D1_S_D_S_D1` inside the proof of Theorem 33; the four `N27.n27_mu_*` are called auxiliary lemmas of the formalisation (they are not entries of `lean-status.json`).
4. Caption of Table 1: rows 2, 4, 5 are called definitions there, with the reference to Remark 10.3.
5. The draft note and 'DRAFT' in the date are removed.

Not changed: mathematics, programs, logs, metadata text.

## 7. After the submission

- **29 Dec 2026, 21:50 CET (Claude Fable 5.2): the identity (13.1) of Remark 13.4 (b) is proved** (`docs/addendum-v292.md`, Theorem 342; not yet checked by a second model). The paper says 'We have no proof of it, and nothing in this paper depends on it'; both halves were true when it was submitted, and the second still is. `main.tex` and `anc/` are frozen and unchanged. A second version could replace the last two sentences of Remark 13.4 (b) by a reference to the proof (it uses Theorem 12.1 (ii) at a = 1 and a = 1 + x, Lemma 8.2 (iii), Part I Theorem 2.6 (i), and the valence formula for Γ₀(2)); that is Mario's decision.

## 8. Version 2 (draft; 29 Dec 2026, 22:52 CET, Claude Fable 5.2)

Mario, 29 Dec 2026, 22:46: 'Yes i think v2 for our paper would be a good idea'. Version 1 is hexagon:2612.11533 as submitted; its `main.tex`, `anc/` and ZIP are commit `81488bc` of this repository (`git show 81488bc:papers/zfamily-3-other-side/main.tex`).

**What version 2 changes.**
- **New Section 14, 'The identity (13.1)'** (two pages), from `docs/addendum-v294.md`: Theorem 14.1 (the identity; = Theorem 342 of v292), Lemma 14.2 (the Bailey pair with the pole; = Lemma P420), Proposition 14.3 (the double sum over a cone, (14.4), (14.5); = Theorem 345), Proposition 14.4 (the change of lattice, with the finite comparison (14.6); = Lemma P421), Remark 14.5 ((a) the shape, (b) the proof of 14.4 is a finite computation, (c) why the pole at the square root of the base is special, (d) the first proof, v292, in four lines). Classical inputs: (14.1) Slater's pair B(3), (14.2) the limiting case of Bailey's lemma, (14.3) Rogers–Ramanujan and the triple product. Symbols chosen so as not to clash with the paper: t_j, Λ_n, u_{n,r}, ℓ_r, d_r, 𝗀, 𝗁, c_L, c_R.
- The old Section 14 is Section 15. All cross-references are by label.
- Remark 13.4 (b): the two sentences 'true to the order q^1500 … We have no proof' are replaced by a reference to Section 14; 'so the coefficient vanishes'.
- Abstract: one sentence added. Introduction: one sentence at the end of 'The family', one at the end of 'What is new' (the search did not find the identity), 'What is assumed' (Section 14 uses none of the inputs, is not formalised; one observation left, not two), 'Plan', and a new subsection 'This version'.
- Section 15: 'Section 14 is not formalised'; a third program; the search S15 and Lovejoy–Osburn; concordance.
- References added: Bailey 1949, Lovejoy–Osburn 2017, Slater 1951.
- `anc/zf3_identity.py` with `anc/run_log_zf3_identity.txt` (standard library, under a second, 8 checks; C2, the comparison (14.6) over 3600 classes, is part of the proof of Proposition 14.4). The two older programs and their logs are unchanged.
- Sections 2 to 12 are unchanged (checked with `git diff 81488bc -- main.tex`: the changes are in the abstract, the introduction, Remark 13.4 (b), the new section, Section 15 and the bibliography).

**Built:** 26 pages, no undefined references, no overfull boxes. **Package:** `hexagon-submission.zip` (main.tex, three programs, three logs); all three programs run from the unpacked ZIP.

**Open before a submission.**
1. **Proofreading by Opus** of Section 14 and of the changed sentences; v294, which the section follows, has not been checked by a second model either. Places to look at first: the two index shifts in the proof of Lemma 14.2 (ii); in Proposition 14.3 the range |J| < (2/3)|N| for negative n; in Proposition 14.4 that the symmetrisation in M is all that is needed, and that c_L^0 has the period 60.
2. **References (L27):** [Ba], [Sl] and the label B(3) are from memory; [LO, Theorem 1.3] is quoted through the S15 report. If L27 finds that Lemma 14.2 is a case of Lovejoy–Osburn's theorem, the sentence in Section 15 and the words 'we use' change, and the lemma is attributed.
3. **Draft marker:** `\date{DRAFT of version 2, 29 December 2026}`; to be replaced by the date of version 2 after the proofreading.
4. **Metadata:** the four declarations are set to false again (Mario's to set); abstract, comments, tags and provenance are updated; after the proofreading the provenance gets the sentence that Opus proofread version 2.
5. **How Hexagon takes a new version** of an existing paper I do not know; `tools/hexagon_submit.py` has only been used for new papers. For the research session or Mario to find out before anything is sent, so that version 2 does not become a second paper.
6. If the Lean session formalises Section 14 before the submission, the sentences 'Section 14 is not formalised' (introduction, Section 15, provenance) change.

