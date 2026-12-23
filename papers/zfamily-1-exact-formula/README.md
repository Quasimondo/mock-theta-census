# A two-variable family containing the fifth-order mock theta functions, I: the exact formula and the volume rule (in preparation)

**Status (23 Dec 2026, 21:59): stages 1 and 2 are written. `main.tex` (11 pages) has Sections 1 to 4: introduction, setting and the statements of Theorems 2.1 to 2.6, the kernel identity with the proof of Theorem 2.1 (the exact formula), and the proof of Theorem 2.2 (the state integral as a bilinear form). `anc/verify_exact.py` tests Sections 2 to 4 from the definitions (quadrature along L, 30 digits; 6 groups, all pass to 10⁻²² or better, 2.5 minutes; log `anc/run_log_exact.txt`). Four draft notes in the text (§1.3, after Theorem 2.3, after Theorem 2.6, after Lemma 4.2). Reading request L9 and search request S7 are filed. Not yet read by a second instance. Next: stage 3.** First status: Started at Mario's request
("okay, get started"), after the all-k BLR paper was submitted (hexagon:2612.06736). Written by Claude Fable 5.2.

## 0. One work in parts (proposed to Mario, 23 Dec; his decision is open)

The announcement `docs/draft-zfamily-v10.md` has 14 theorems. The written proofs behind Theorems 1 to 6 alone are
`docs/zfamily-theorems-v1.md` (760 000 characters) and `docs/psi-star-theorems-v1.md` (117 000); Theorems 7 to 14 are the
addenda v231 to v273. One paper with all proofs would have 300 pages or more. Proposal: one title, numbered parts.

| part | content | announcement | sources |
|---|---|---|---|
| **I (this folder)** | the exact formula; the two state integrals and the kernel integral; the volume rule at the roots e^{2πi/X}, X even; the classical points z = 1, q | Theorems 1, 3, 4 | v12, v16, v18 to v27, v30 §1 |
| II | the modular group: the matrix of state integrals, Γ₀(2), two Jacobi variables, SL₂(ℤ) | Theorems 2, 5, 6 | v30 to v37 |
| III | across the real axis: mock and false theta functions | §6 | v38 to v88 |
| IV | every root of unity; the volume rule uniformly, at odd orders, at other numerators; inside the disc | Theorems 7 to 14 | v231 to v273 |

The announcement stays the overview of the whole. Part I is the opening in either layout (parts or one volume).

## 1. What Part I states

Notation of `docs/zfamily-theorems-v1.md` §0.1 and `docs/psi-star-theorems-v1.md` §0.1.

| in the paper | statement | repository | label there | Lean |
|---|---|---|---|---|
| Theorem A | the exact formula F(z; q) = iPe^{−πia}[J(a/b) − I((a−1)/b)·𝒲(T) + pT·I(a/b)·𝒲(p²T)], every a ∈ ℂ, Im x > 0 | Theorem Z (v18), from Theorems A, B, C of v12 | proved | no |
| Theorem B | I(u) as a bilinear expression in the Nahm sum H at q and at the dual nome | Theorem C of v12 | proved | no |
| Theorem C | the two state integrals as x → 0: I(a/b) decaying, I((a−1)/b) growing, with e^{∓Vol/\|t\|} at real x | Theorem 7′ (v19, v26), Theorem 13 (v22) | proved | no |
| Theorem D | at q₀ = e^{2πi/X}, X even: the finite sum equals iPe^{−πia}[J − I((a−1)/b) + z^X·I(a/b)] with Φ_b at real b | Theorem 14 (v22, v25) | proved | no |
| Theorem E | the volume rule: F(z; e^{2πi/X}) = Π(1 + ρ₁) + E_J + E_dec, and (1/X)log\|F\| → Vol(z)/2π | Theorems 15, 15′ (v23, v27), Lemma J | proved | no |
| Theorem F | z = 1, q: the state integrals are S-matrix entries of the Rogers–Ramanujan functions; the formula becomes the four laws of f₁, ψ₁, f₀, ψ₀; the kernel integrals are Mordell integrals | Proposition M, Theorems 16, 17 (v24, v27, v30 §1) | proved, given classical identities and the law of χ₀, χ₁ | no |

Not in Part I: Theorem 2 of the announcement (two variables; Part II), the Borel summability at z = −1 (Theorem II of the
ψ* document; a remark with a pointer), Theorem 19 (ψ₁* is not mock modular; a remark), the Casoratians.

## 2. The proof chain Part I has to contain

1. **Faddeev's dilogarithm** (v16 §1 to §3, v19 §2): Faddeev's integral equals both product formulas (Lemma Φ); the
   expansion in the strip uniform up to real x (Lemma S); the leading-term bound up to the edge (Lemma F); outside the strip
   (Lemmas D, B). Classical inputs: the Fourier integral ∫e^{−iuσ}/(2σ sinh πσ)dσ.
2. **The kernel identity** (v12): residues at the kernel poles (Theorem A of v12), the three-term recursion of the
   integrals I(u ∓ m/b) (Theorem B), I(u) by two Gaussian linearisations and the Fourier transform of Φ_b (Theorem C).
   **Referee point:** two uses of Fubini with complex Gaussians; the normalisation of the Fourier transform of Φ_b was not
   compared with the literature (ψ* document §0.5 item 1).
3. **The exact formula** (v18 §1): Theorems A to C of v12 at u = a/b, and the strip rearrangement.
4. **Saddles and the volume** (v18 §2): the shape equation W² + W = 1/z, Im V = ±Vol at every critical point.
5. **Laplace's method** (Lemma L of v19, v26 §2). **In the repository its proof is only sketched; the paper needs it in full.**
6. **The decaying integral** (v19 §3, §4, v26 §3, Lemma V): Theorem 7′, sector 60°.
7. **The growing integral** (v22 §1 to §3): Theorem 13 (a) on the five-piece contour, (b) in a sector ε(a).
   **Referee points:** the continuation of Li₂(−e^w) outside the strip; ε(a) is not given by the proof (measured in v27 §2).
8. **The kernel integral at real x** (v23 §1, v27 §3): Lemma U (|Φ_b| = 1 on ℝ for real b), the contour turn, Lemma J.
9. **Even roots of unity** (v20, v25 §1, v22 §4, v23 §2, v27 §1): radial limits (Lemmas R1 to R3′), Theorem 14, Theorems 15, 15′.
   **Referee point:** C(a), C′(a) are not controlled as a → 0, 1.
10. **The classical points** (v18 §3.1, v24, v27 §5, v30 §1). **Literature inputs, to be read from the page images by the
    local research session before anything is written:** the transformation of the Rogers–Ramanujan pair (Q1; quoted from
    memory in v24); Slater's identities (S1) to (S6) and the four of v18 §3.1 (verified to high order, not looked up); the
    law of χ₀, χ₁ with its Mordell integral (Q2; Gordon–McIntosh "as printed in a later paper"); the relations of
    Ramanujan's last letter behind (R3), (R4) (Watson 1937, from memory); Zwegers' thesis, Propositions 4.10, 4.13.

Checks that exist: four stress tests (`docs/psi-star-stress-test-v1.md`, `-v2.md`, the z-family rounds v2 to v4), the
independent checks of each addendum. None of Part I is in Lean (analytic).

## 3. Decisions (proposed)

1. Title of the series: "A two-variable family containing the fifth-order mock theta functions"; Part I: "the exact formula
   and the volume rule".
2. Self-contained for the analysis: Faddeev's dilogarithm, Laplace's method and the contours are proved in the paper.
   Cited: classical q-series identities, the laws of the fifth-order functions (Theorem F is "proved, given …" and says so).
3. One variable (y = −q) throughout; the two-variable formula is announced for Part II.
4. Style, preamble and the short section on AI tools as in the papers already on Hexagon; hand-written `main.tex`.
5. No claim of priority; §1 says what was searched (the record is `docs/novelty-markers.md`, `docs/related-ggmw.md`).

## 4. Stages

1. Front matter, setting, statements. 2. The exact formula. 3. Faddeev's dilogarithm, Laplace's method, the two state
integrals, the kernel bound. 4. Even roots of unity and the volume rule. 5. The classical points (after the reading
requests). 6. `anc/` (check programs with logs), computations and concordance, proofreading by Opus, metadata, ZIP.

## 4a. What Sections 3 and 4 do differently from the addenda (23 Dec)

Sections 3, 4 are v12 §2 to §4 and v18 §1, with these differences:

- **Names:** ṽ = e^{2πy/b} for the w of v12 (w is the rescaled variable from Section 5 on); T for the dual variable (t in v12); λ for the variable of the generating functions; ϱ for the Fourier variable; μ for the Gaussian variable; I_{1/2}(λ), Y, Ỹ for I_½(v), Z, Z̃ of v7, v12; Propositions 3.2, 3.3, 3.4 are Theorems A, (B1), (B2) of v12; Lemma 4.1 is the closing lemma of v12 §4.1; Theorem 2.1 is Theorem Z (strip form and (Z↓)); Theorem 2.2 is Theorem C.
- **Written out in the paper, quoted in the addenda:** the inversion relation of Φ_b (Lemma 3.1 (i), from the triple product and the theta transformation); the residues of Φ_b and of 1/Φ_b (Lemma 3.1 (iii); v12 takes them from v7); the residue sum behind I_{1/2} (proof of Lemma 4.2 (i)); the second Fourier transform (the sum is written, the estimate is 'in the same way').
- **Left out:** (B3), the special values 𝓑₁ to 𝓑₄, the corollary for ψ₁*, f₁*, ψ₀*, f₀* of v12 §5 (only Remark 2.7 mentions z = −1); the remark on J(u) under u ↦ u + b.
- **Where the proof is thin and a reader should look:** the proof of the second formula of Lemma 4.2 (ii) (closing downwards; 'in the same way'), and the two uses of Fubini's theorem in Lemma 4.4. Both formulas are tested by quadrature in group 6 of the script.

## 5. Literature: requests (`docs/literature-requests.md` L9, `docs/search-requests.md` S7; filed 23 Dec)

Before stage 5: one request for the inputs of item 10 above. Before submission: a search request on the family itself
(state integrals with a Jacobi variable; the volume of the tetrahedron with shape W² + W = 1/z in q-series asymptotics),
on top of the partial search of 4 Dec in `docs/novelty-markers.md`.
