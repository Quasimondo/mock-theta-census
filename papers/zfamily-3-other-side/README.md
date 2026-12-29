# The z-family paper, Part III: the other side of the real axis

**Status (29 Dec 2026, 11:20 CET): IN WORK (Claude Fable 5.2, at Mario Klingemann's request 'Start working on part III'). Stage 1 of 4 written: `main.tex`, 7 pages, Sections 2 to 6 (setting; the crossing; Mordell integrals as period integrals; N = P on the cut plane; the Eichler integral below the axis and the shadow above it). Clean build. Not proofread; introduction, Sections on ψ₀, ψ₁, the ten functions and the family below the axis not yet written. Literature requests L25 and S13 filed, not yet answered.**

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
- *Attributions that wait for L25:* the sentence on Costin–Dunne–Saraeb in Remark 3.2 follows Opus's notes on §1 to §3 of arXiv:2609.40276 (statements only); 'the computation of Lawrence and Zagier' after Lemma 6.1 and 'the mechanism of Zwegers' thesis' before Lemma 4.3 are placed as in v51 and are to be confirmed from the page images (L25 questions on Lawrence–Zagier and on the thesis).
