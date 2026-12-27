# The z-family paper, Part II: the modular group

**Change of 27 Dec 2026, 14:59 (Fable): COROLLARY 10.9 ON THE WHOLE DOMAIN.** The Lean session went one step further at 14:23 (`N77.n77_y2_cor109_cocycle`): the cocycle law for all signs holds exactly at every x where the three matrices are defined (x in D_{g2} and D_{g1g2}, g2·x in D_{g1}), with no connectivity condition. The paper now states this: the statement names that domain; the proof says 'let x be non-real' (the argument is the same in both half-planes: the formula of the corollary holds on D_g, Theorem 10.8 (ii) on the upper half-plane and on the lower one) and reaches the real points of the domain by continuity; Section 12 and the metadata cite the new declaration; the introduction (C) says 'for all signs'. The paper has 31 pages now (metadata corrected). PDF and ZIP rebuilt, clean build also from the ZIP; anc/ unchanged since the run of 13:30. **Not proofread by the check instance: the last sentence of Corollary 10.9 and the second half of its proof, in this form.** This supersedes the entry below.

**Change of 27 Dec 2026, 14:21 (Fable), after two commits of the afternoon: COROLLARY 10.9 SHARPENED TO THE STATEMENT THAT IS NOW FORMAL, and the check instance's reading of Remark 11.3 (e) applied.** (1) The Lean session formalised the last sentence of Corollary 10.9 (`N77.n77_y1_cor109_cocycle`, 14:11): the cocycle law holds for all signs EXACTLY (the rational matrices at the end point cancel), for Im x < 0 and on every connected open set that meets the lower half-plane and on which the three matrices are holomorphic. The paper said 'up to rational matrices M at the end point' with no domain and 'not formalised'. Now: the corollary states the exact law with this domain; its proof has the cancellation (the two factors M belong to the same lattice shift, whose exponents are unique for non-real x; I rederived it by hand from (10.1), the rule for M and Theorem 10.8 (ii)); Section 12 cites the declaration; the introduction (C) says 'for all signs'. Not claimed, as in Lean: the law on the upper half-plane where the common domain does not meet the real line. (2) Review of Remark 11.3 (e) by the check instance (`review/review-opus.md`, 13:44; facts right, four suggestions, two withdrawn): applied 2 ('the formal proof of the identity does not depend ...') and 4 ('was also obtained by Gemini Neon'); NOT applied 1 (it says `n77_w1_c152_one_direct` is the laws of chi_0, chi_1 only; the declaration's statement begins with the four laws of f_1, psi_1, f_0, psi_0, so 'for the laws' stays). (3) `hexagon-metadata.json`: provenance (Corollary 10.9 formalised; Opus checked v275 independently, its own suggestion of 26 Dec), the new declaration in `comments`. PDF (30 pages, clean build) and ZIP rebuilt; the 14 files of anc/ are byte-identical to those run at 13:30 today (38 groups pass). **Not proofread by the check instance: the new last sentence of Corollary 10.9 and the second half of its proof.** No program tests the mixed-sign law numerically; it rests on the proof and on the Lean declaration.

**Third and last correction of the remark's last sentence (27 Dec, 13:23):** the Lean session formalised the direct proof at 12:46 (`N77.n77_w1_t326_direct`, `N77.n77_w1_c152_one_direct`; a dependency scan in the file header excludes the old route; re-reviewed by the check instance, 'matches; whole'). The sentence now reads: 'It was checked by a second model and is formalised in Lean by the same route (declarations …); the formal proof does not depend on the transformation laws that are proved elsewhere in the formalisation.' One sentence on the remark added to `provenance` in `hexagon-metadata.json`. PDF and ZIP rebuilt; all seven programs rerun from the unpacked ZIP (result in the handoff entry of this time).

**Change of 27 Dec 2026, 11:38 (Fable; Mario: 'Fix the paper since we haven't submitted it yet anyway'): Remark 11.3 (e) added, after addendum v283 (Gemini Neon; checked by Opus, no gap).** SECOND CORRECTION OF THE REMARK'S LAST SENTENCE (27 Dec, 11:55): it now reads 'It was checked by a second model. In Lean its lemmas are formalised, but not its last step: the identity itself is proved there as in Part I, from the laws of f_0, f_1.' The Lean declarations for Theorem 326 of v283 (`N77.n77_v1_t326_re`, `n77_v2_t326`) prove the statement through `N21.n21_thm17` (Zwegers' method) and the identity theorem, as their own docstrings say; my wording of an hour before ('formalised ... with the argument of the addendum') followed the review file and was wrong. The remark does not use the range of Theorem 326 that turned out to be false (90° < arg t < 180°, corrected in v283 the same day). PDF and ZIP rebuilt again, same tests. It says that Theorem 2.6 (iii) of Part I, on which Theorem 11.2 (ii) rests, now has a proof from the integrals themselves, without a transformation law of a mock theta function, and gives the outline in six sentences; it states that this proof is not part of the paper and that no statement depends on it. With it: one sentence in the concordance (Theorem 326, Corollary 152 of v283), one sentence in 'Use of AI tools', a new reference [1] (Andrews, Trans. Amer. Math. Soc. 293 (1986)), date line 27 December 2026. No statement, proof or program changed; still 30 pages. Built with `-halt-on-error` (no error, no overfull box, no undefined reference); `hexagon-submission.zip` rebuilt (15 files, ZIP date 2026-12-27; the 14 files of anc/ byte-identical to those run on 25 Dec; main.tex from the ZIP builds in a clean folder; `verify_zero.py` rerun from the unpacked ZIP as a spot check, pass). `hexagon-metadata.json` unchanged (title, abstract, 30 pages, AI systems all still right). **Not proofread by the check instance: the new remark (e) and the three sentences that go with it.**

**Status (26 Dec 2026, 06:44): READY FOR SUBMISSION from the side of the writing and the checking sessions; not submitted. 30 pages, twelve sections, no draft note left, date line 26 December 2026. The check instance proofread the whole paper (review/review-opus.md, points 1 to 10, 'no gap that affects a statement'); all ten points are applied: 7 (`\Q` was undefined: the PDF had lost the ℚ in two places and a strict build would have stopped; now defined, and the paper is built with `pdflatex -halt-on-error`), 8 (date line; the draft note of Section 12 replaced by the declarations the check instance named: `N58.n58_c_lemmaC_uv` for the general form of Lemma 7.4, the last clause of `N58.n58_theorem30` for Theorem 7.5 (i), `N58.n58_y_thm29_ii` for Theorem 10.1 (iii)), 9 (five leftover letters T for the matrix), 10 (the proof of Theorem 10.1 (iii) now argues with the order of the pole of ν). PACKAGE: `hexagon-metadata.json` and `hexagon-submission.zip` (main.tex, seven programs, seven logs). The seven programs were run from the unpacked ZIP on 25 Dec (38 groups pass); since then only main.tex changed, the files of anc/ in the ZIP are byte-identical to those that were run, and main.tex from the new ZIP builds with `-halt-on-error` in a clean folder. NOT FORMALISED, and said so in the paper: the last sentence of Corollary 10.9. The declarations on the Hexagon form are the author's. After submission: record the identifier here and in the results viewer (`paper-zfamily2` in tools/results_graph.py), and do not change main.tex or anc/ without a note (a change is a v2).** Part I is published (hexagon:2612.07757) and is cited, not repeated.

Working title: *A two-variable family containing the fifth-order mock theta functions, II: the modular group.*

## 0. Scope

Part II is Theorems 2, 5, 6 of the announcement `docs/draft-zfamily-v10.md`: the six state integrals of Part I as a 3 × 3 matrix, the action of Γ₀(2) on the frame (1, F(z), F(zq)) with a cocycle of state integrals, its exact domain, the second Jacobi variable y, and the full modular group. Sources: addenda v29 (Casoratians, as far as used), v30 to v37; in one place: `docs/zfamily-theorems-v1.md`, Parts 9 and 10 (lines 1161 to 2049, about 100 000 characters). Estimated length: 35 to 45 pages.

Not in Part II: the other side of the real axis (v38 and later; planned Part III), roots of unity of every order and uniform bounds (planned Part IV).

## 1. What Part II states (labels of the repository; the paper will renumber)

| paper | statement | repository | status there | Lean |
|---|---|---|---|---|
| Theorem A | 𝐉̃·𝐒 = Δ·𝐉: the six state integrals at a and a + x as one matrix identity between a frame of q-series and a frame of p-series; det 𝐒; the converse of the exact formula; 𝐒 holomorphic for x ∉ (−∞, 0] | Theorem 20, Proposition E, Lemma E (v30) | proved | `N27.n27_theorem20`, `N33.n33_propE`, `N73.n73g_lemmaE` |
| Theorem B | 𝐉(a; x+1) = C_T·𝐉; for γ = (1 0; 2 1): 𝐉(γ(a, x)) = Λ·𝐉·Ω_γ with Ω_γ = 𝐒(a, x)⁻¹·𝐒(γ(a, x)); Ω_γ holomorphic on ℂ \ (−∞, −½], x = 0 included, by the one formula Ω_γ = 𝐒(a, x+1)⁻¹·𝐒ᶜ(a′, x′−1) | Theorems 21, 22, 23 (v30 to v32); Lemmas U, U0, Propositions 1, 2 (v31) as far as needed | proved | `N69.n69_b_theorem21`, `N54.n54_f_theorem22`, `n54_f_theorem23` |
| Theorem C | every g ∈ Γ₀(2): product formula for Ω_g along a Euclid word, holomorphic on cx + d ∉ (−∞, 0]; cocycle property and multiplicativity of Λ_g | Theorems 24, 30; Lemmas W (v33), Σ, C (v37) | proved | `N58.n58_theorem24`, `N58.n58_theorem30` |
| Theorem D | exact domain: 𝐒 has no continuation across the negative real axis holomorphic jointly in a | Theorem 25, Lemma B (v33) | proved | `N58.n58_theorem25` |
| Proposition | the divergent perturbative series of F at x = 0 transforms under γ by the convergent Taylor series of Ω_γ | Proposition T (v33) | proved | `N62.n62_t_propT` |
| Theorem E | the exact formula with the second variable y = −q·e^{2πic₀}: 𝔉(z, y; q) = ν·[kernel integral − w̃·I·𝔉(dual) + …], every y | Theorems Y, Y′; Lemma L, Proposition M (v34, v35) | proved | `N37.n37_thmY`, `N54.n54_y_thmYp` |
| Theorem F | one frame 𝐉(P), P = (a, c₀, x), with S and T acting; S linear in (a₀, κ, x); the inverse of the matrix of state integrals; cocycle Ω_g for every g ∈ SL₂(ℤ) | Theorems 26, 27, 29; Lemma W2 | proved | `N37.n37_thm26`, `N54.n54_y_thm27`, `N58.n58_y_thm29` |
| Theorem G | at the fixed point y = −q^{1/2}: the family of φ₀, φ₁; they transform into themselves with the Rogers–Ramanujan S-matrix; the remainder is a pair of kernel integrals and a combination of Mordell integrals | Theorem 28 (v36), given Part I Theorem 2.6 | proved, given classical laws | `N73.n73a_thm28` |

Everything in the table is formalised in Lean (status file of 25 Dec). As in Part I, the paper says which declaration states what, after Opus's comparison.

## 2. Proof chain and where a referee will look

1. **The frames** (v30 §2.1): Lemma W (the Casoratian of H, already Lemma 11.1 of Part I), 𝐉, 𝐉̃, Δ, the determinants.
2. **Theorem 20**: rows 2, 3 are Theorem 2.2 of Part I at a, a − 1, a + x; row 1 is Theorem 2.1 at a and a + x. Pure algebra once Part I is cited.
3. **Continuation in x** (Lemma E, Proposition E): bounds on the line for x in the cut plane. Overlaps Lemma 10.3 of Part I (continuity at real x); here holomorphy in (u, x) on ℂ × (ℂ \ (−∞, 0]). The piece near the positive real axis is the delicate one.
4. **Theorem 21**: T and γ; the elementary factor λ.
5. **Across (−½, 0)** (v31, v32): the conjugate matrix 𝐒ᶜ, the one formula of Theorem 23, the uniqueness lemma for |q| > 1. This is the part with the most new content, and the one to write most carefully.
6. **Words in Γ₀(2)** (v33): Lemma W (Euclid word), Lemma Σ, the product formula; the cocycle property (Theorem 30 of v37 uses Lemma U and Lemma C).
7. **Exact domain** (Theorem 25, Lemma B): monodromy argument.
8. **Proposition T**: perturbative series.
9. **The second variable** (v34, v35): Theorems Y, Y′ with the kernel integral J(v; w); Lemma L and Proposition M of v35 (lines not through 0).
10. **SL₂(ℤ)** (v34, v35, v37): Theorems 26, 27, 29; Lemma W2.
11. **The fixed point** (v36): Theorem 28.

## 3. Decisions

- One paper for Theorems A to G, as planned in Part I's README §0. If it grows beyond about 45 pages, the natural cut is after item 8 (Γ₀(2), one variable) with items 9 to 11 as a further part. To be decided when Sections 1 to 8 are written.
- Part I is cited for the exact formula, the bilinear form, the bounds on L and the classical points; nothing of it is proved again.
- Name clashes of the repository (two Lemmas U, two Lemmas B, two Lemmas W) disappear with the paper's own numbering.
- Terminology: 'matrix-valued holomorphic quantum modular form with a Jacobi variable', not 'quantum Jacobi form' (which means something else in the literature; `docs/related-work.md`).

## 4. Stages

1. Front matter, setting, the frames, statements (Theorems A to G).
2. Sections on Theorem A (the matrix, continuation in x) and the first half of Theorem B (T and γ).
3. Across (−½, 0): Theorems 22, 23; the uniqueness lemma.
4. Γ₀(2): words, cocycle, exact domain, perturbative series.
5. The second variable: Theorems Y, Y′.
6. SL₂(ℤ) and the fixed point.
7. Formalisation, computations, concordance; check programs in `anc/`; proofreading by Opus; metadata and ZIP, with every program run from the unpacked ZIP.

## 5. Literature: requests filed early

- **L14** (`docs/literature-requests.md`): Garoufalidis–Zagier (definition and domain of a holomorphic quantum modular form, the cocycle of 4₁, the perturbative series under the cocycle), An–Garoufalidis–Li, Garoufalidis–Wheeler, Wheeler's thesis, GGMW (83), Bringmann–Folsom's definition, and where the law of φ₀, φ₁ with Mordell integrals is printed.
- **S8** (`docs/search-requests.md`): has a cocycle of state integrals on Γ₀(2) or SL₂(ℤ) with a Jacobi variable, or with mock theta functions in the frame, appeared?
