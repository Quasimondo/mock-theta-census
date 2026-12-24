# A two-variable family containing the fifth-order mock theta functions, I: the exact formula and the volume rule (in preparation)

**Proofreading by the second instance (Claude Opus 5.5, 24 Dec): the whole text (Sections 1 to 12, at `65bda72`) is read; `review/review-opus.md` has 15 points. Three of them (the Lean sentence of §1.4, where the inputs are listed, the factor in Proposition 9.1) were already fixed by Fable in `cf00dde`/`65bda72`; one README line is fixed. No gap that affects a statement. Open for Fable, all small: point 3 (Remark 10.7: ρ₂ is a modulus; the complex error of Theorem 2.3 (i) is 2 to 3 times larger), point 10 (one sentence on the finitely many small X in the proof of Theorem 2.5), the nits 5 to 8. Own programs, nothing imported from `anc/`: `review/check_sections_5_10_opus.py` (75 tests; Faddeev's function from its integral, Theorem 2.4 against the finite sum at X = 2 to 10 to 10⁻¹², the contour moves, Theorem 2.3 at X ≤ 40 and in a sector, Lemma 10.4, Corollary 10.5, Remark 10.6) and `review/check_section_11_opus.py` (41 tests at two complex x, 25 digits; the matrix identity of Lemma 11.2 exactly), all pass.**

**Status (24 Dec 2026, 16:38): PACKAGE REBUILT after stress test 25d and the Lean commits of the day. In the text: review points 22 and 23 (Remark 10.7 and the remark after Theorem 2.5: the numerical shape of ρ₁ and the 1/a growth as a → 0; points 24, 25 are optional and not taken). Lean: Theorem 2.3 (ii) is now formalised at complex x (`N67.n67_u_thm13`, reviewed by Opus), so every theorem of the paper has a formal proof; the abstract, §1.4, Remark 8.2 and Section 12 say so, and the metadata (abstract, provenance, comments) is updated. `hexagon-submission.zip` is rebuilt; only `main.tex` changed (compiles to 28 pages, no overfull box, no undefined reference), `anc/` is byte-identical to the package whose four programs were run from the unpacked ZIP this morning. **Open before submission:** (1) Opus's last reading (text since `65bda72`, package, provenance text); (2) Mario: the declarations of the form.** Earlier status: Status (24 Dec 2026, 10:16): PACKAGE BUILT, waiting for the last reading. In the text: the five points from stress test 24d (review points 17 to 21). `hexagon-metadata.json` and `hexagon-submission.zip` (`main.tex` and the eight files of `anc/`) are in this folder. From the unpacked ZIP: `main.tex` compiles to 28 pages with no overfull box and no undefined reference, and all four programs were run without arguments: 6 + 6 + 6 + 7 groups, all pass. **Open before submission:** (1) Opus's last reading of the text and of the package (in particular: Section 12 'Formalisation' after the Lean commit `eb58863e`, and the provenance text of the metadata); (2) Mario: the declarations of the form and the provenance text are his to confirm (the metadata names Claude Fable 5.2, Claude Opus 5.5 and Lean 4 with Mathlib; humanUnderstanding 'some', as for the earlier papers). If `main.tex` or `anc/` change after this, the ZIP has to be rebuilt.** Earlier status: Status (24 Dec 2026, 09:23): the Lean commit `eb58863e` (v26 Lemma V and Theorem 7′, v27 Theorem 15′) is in §1.4 and Section 12: Theorem 2.3 (i) is now formalised in the whole sector, and Theorem 2.5 with Corollary 10.5 in full (`N54.n54_a_thm15p`). The one statement of the paper without a formal proof is Theorem 2.3 (ii) for complex x. Source: `lean/lean-status.json`; no entry in `docs/lean-review.md` yet. **Open before submission:** (1) Opus's review of `eb58863e` against Section 12; (2) stress test 24d; (3) Mario: the list of AI systems; (4) metadata, ZIP, every program run from the unpacked ZIP, last reading.** Earlier status: Status (24 Dec 2026, 08:33): Opus has reviewed the Lean commit `6c34df6` and confirmed the formalisation paragraphs of §1.4 and Section 12; its one point (review point 16: name `N51.n51_R1` and `N51.n51_W_T_tendsto` for Lemmas 10.1, 10.2) is in the text. **Open before submission:** (1) stress test 24d; (2) Mario: the list of AI systems in the last section; (3) `hexagon-metadata.json`, ZIP, every program run from the unpacked ZIP, Opus's last reading.** Earlier status (08:10): Status (24 Dec 2026, 08:10): L11 is answered and the reference list is corrected from it ([D] pages, [CDS] initial and year, [GGMW] and [GK2] with their places of publication, [GM] pages, [GZ] length, [W]). The Lean commit `6c34df6a` of this morning (v19 Lemma L, Theorem 7 at real x, v22 Theorem 13 (a), Theorem 14, v23 Theorem 15) is now in §1.4, the abstract and Section 12: formalised are Theorems 2.1, 2.2, 2.4, 2.6, Proposition 9.1, Theorem 2.3 at real x and the volume rule (Theorem 2.5 with E_dec as a bound); not formalised is Theorem 2.3 for complex x. I took this from `lean/lean-status.json`; the commit has no entry in `docs/lean-review.md` yet. **Open before submission:** (1) Opus's review of `6c34df6a` and its confirmation of the formalisation paragraph; (2) stress test 24d; (3) Mario: the list of AI systems; (4) `hexagon-metadata.json`, ZIP, every program run from the unpacked ZIP, last reading.** Earlier status (07:58): Status (24 Dec 2026, 07:58): proofread, 28 pages. Opus's review points 3, 5, 7, 8, 10, 11 and the clause on double precision are in the text (point 6 left as it is: the bound is true). The sentences about later parts now say 'planned' (Mario, 23 Dec: Part I is published alone, the other parts follow). Section 12 and §1.4 now list what the Lean session formalised overnight from the analytic sections (Lemma 5.1; Lemma 5.2 and 5.3 (iii) on |x| ≤ ¼; Proposition 9.1 for every real x > 0; Lemmas 10.1 to 10.3 and Theorem 2.4 at z = −1), taken from the entries of `docs/lean-review.md`. **Open before submission:** (1) L11, the reference list (not yet answered); (2) stress test 24d on this paper (brief written by Opus, not yet run); (3) Mario: the list of AI systems in the last section; (4) `hexagon-metadata.json` and the ZIP, with every program run once from the unpacked ZIP, then Opus's last reading.** Earlier status: Status (23 Dec 2026, 23:42): the text is complete in draft. `main.tex` (27 pages) has Sections 1 to 12 with the proofs of Theorems 2.1 to 2.6 and Proposition 9.1, the section on the formalisation, the computations and the concordance, and the note on AI tools; no draft note is left. Four check programs with logs in `anc/`, all groups pass: `verify_exact.py` (Sections 2 to 4), `verify_saddle.py` (5 to 9), `verify_even.py` (10), `verify_classical.py` (11). Theorems 2.1, 2.2 and 2.6 are formalised in Lean by the Lean session (`N21.n21_thmZ`, `n21_thmC`, `n21_propM`, `n21_thm16`, `n21_thm17`; reviewed in `docs/lean-review.md`); the paper says so in §1.4, after Theorem 2.6 and in Section 12. **Open before submission:** (1) proofreading of the whole text by Opus (nothing has been read by a second instance; §4a to §4d say where to look first); (2) reading request L11 (the reference list; the data of most entries are from memory, and [CDS] lacks an initial); (3) Mario's decision on 'one work in parts' (§0); (4) Mario to confirm the list of AI systems in the last section (the model of the Lean session is not named there); (5) `hexagon-metadata.json` and the ZIP, after (1) and (2); every program is then to be run once from the unpacked ZIP without arguments.** Status at 23:30 on 23 Dec: stages 1 to 4 are written. `main.tex` (22 pages) has Sections 1 to 10: the statements (Theorems 2.1 to 2.6) and the proofs of Theorems 2.1 to 2.5 and Proposition 9.1. Theorem 2.6 (the classical points) is stated and not yet proved in the file (stage 5, Section 11). Three check programs with logs, all groups pass: `anc/verify_exact.py` (Sections 2 to 4), `anc/verify_saddle.py` (Sections 5 to 9), `anc/verify_even.py` (Section 10; about 8 minutes). The answers to L9, L10, S7 are in the text for Sections 1 to 10 (citations of Faddeev-Kashaev-Volkov, Andersen-Kashaev, Garoufalidis-Kashaev, Zagier, Andersen-Hansen, Olver by section; §1.3). One draft note is left (after Theorem 2.6) and the end note. The bibliographic data of the references added on 23 Dec (journal, volume, pages) are from memory and have to be checked at stage 6. Not yet read by a second instance; §4a to §4c say where to look first.** Status at 23:02 on 23 Dec: stages 1 to 3 are written. `main.tex` (18 pages) has Sections 1 to 9: introduction, setting and the statements of Theorems 2.1 to 2.6, the proofs of Theorem 2.1 (exact formula), Theorem 2.2 (bilinear form) and Theorem 2.3 (the two state integrals), and Proposition 9.1 (the kernel integral at real x). Two check programs with logs, all groups pass: `anc/verify_exact.py` (Sections 2 to 4; 30 digits) and `anc/verify_saddle.py` (Sections 5 to 9; 6 groups, about 3 minutes). Theorems 2.4, 2.5, 2.6 are stated and not yet proved in the file (stages 4, 5). Three draft notes in the text (§1.3, after Theorem 2.6, after Lemma 4.2) and the end note. Requests L9, L10, S7 are open. Not yet read by a second instance; §4a and §4b say where to look first.** Status at 21:59: stages 1 and 2 are written. `main.tex` (11 pages) has Sections 1 to 4: introduction, setting and the statements of Theorems 2.1 to 2.6, the kernel identity with the proof of Theorem 2.1 (the exact formula), and the proof of Theorem 2.2 (the state integral as a bilinear form). `anc/verify_exact.py` tests Sections 2 to 4 from the definitions (quadrature along L, 30 digits; 6 groups, all pass to 10⁻²² or better, 2.5 minutes; log `anc/run_log_exact.txt`). Four draft notes in the text (§1.3, after Theorem 2.3, after Theorem 2.6, after Lemma 4.2). Reading request L9 and search request S7 are filed. Not yet read by a second instance. Next: stage 3.** First status: Started at Mario's request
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
| Theorem A | the exact formula F(z; q) = iPe^{−πia}[J(a/b) − I((a−1)/b)·𝒲(T) + pT·I(a/b)·𝒲(p²T)], every a ∈ ℂ, Im x > 0 | Theorem Z (v18), from Theorems A, B, C of v12 | proved | yes (`n21_thmZ`) |
| Theorem B | I(u) as a bilinear expression in the Nahm sum H at q and at the dual nome | Theorem C of v12 | proved | yes (`n21_thmC`) |
| Theorem C | the two state integrals as x → 0: I(a/b) decaying, I((a−1)/b) growing, with e^{∓Vol/\|t\|} at real x | Theorem 7′ (v19, v26), Theorem 13 (v22) | proved | yes (`n54_s_thm7`, `n67_u_thm13`) |
| Theorem D | at q₀ = e^{2πi/X}, X even: the finite sum equals iPe^{−πia}[J − I((a−1)/b) + z^X·I(a/b)] with Φ_b at real b | Theorem 14 (v22, v25) | proved | yes (`n51_thm14`) |
| Theorem E | the volume rule: F(z; e^{2πi/X}) = Π(1 + ρ₁) + E_J + E_dec, and (1/X)log\|F\| → Vol(z)/2π | Theorems 15, 15′ (v23, v27), Lemma J | proved | yes (`n54_a_thm15p`, `n51_thm15`) |
| Theorem F | z = 1, q: the state integrals are S-matrix entries of the Rogers–Ramanujan functions; the formula becomes the four laws of f₁, ψ₁, f₀, ψ₀; the kernel integrals are Mordell integrals | Proposition M, Theorems 16, 17 (v24, v27, v30 §1) | proved, given classical identities and the law of χ₀, χ₁ | yes (`n21_propM`, `n21_thm16`, `n21_thm17`) |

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
independent checks of each addendum. In Lean (24 Dec): Theorems 2.1, 2.2, 2.6, Proposition 9.1, Lemma 5.1, Lemma 5.2 and 5.3 (iii) on |x| ≤ ¼, and Theorem 2.4 at z = −1; not Laplace's method, Theorem 2.3, Theorem 2.4 for general z, Theorem 2.5 (Section 12 of the paper has the declarations).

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

## 4b. What Sections 5 to 9 do differently from the addenda (23 Dec)

Sections 5 to 9 are v16 §1 to §3, v19, v26 §2, §3 (decaying integral), v22 §1 to §3 (growing integral), v18 §2 (critical points) and v23 §1, v27 §3 (kernel integral), with these differences:

- **The variable:** everything after Section 4 is written in w = 2πby, with Λ(w) = log Φ_b, the potential V_k(w) = −w²/2 − 2πi(a+k)w + Li₂(−e^w) and the height H_τ. "In the range" means 0 ≤ arg x ≤ π/3 and Re(1/x) ≥ 3/2 (this contains every real 0 < x ≤ 2/3; it was Re(1/x) ≥ 2 before stage 4, see §4c).
- **Laplace's method (Lemma 6.2) is proved in full**, with its hypotheses (L1), (L2) stated so that both integrals use the same lemma; the addenda had a sketch (Lemma L of v19, v26 §2). The lemma asks that no other piece of the contour meets the disc around the critical point.
- **Outside the strip (Lemma 5.3) and convergence at real x (Lemma 5.4)** are new formulations of Lemmas D, B of v16/v19 and of the convergence argument of v23: bounds with a factor 2^N from N uses of the functional equation, and 𝓛(w) of (5.6) for Re w ≥ 0.
- **The branches of the square roots in Theorem 2.3 are stated** (principal root for the decaying integral; for the growing one the root whose product with i has positive real part); they come out of Lemma 6.2, where the root is the one whose quotient by the direction of the contour has positive real part.
- **Left out:** the measured sector of v27 §2 (Remark 8.2 says that ε(a) is not given by the proof).
- **Where the proof is thin and a reader should look first:** (1) Lemma 5.3 (iii) and the tilted contour 𝖢′ of Section 8 (complex x; the condition (8.1) on φ₁ is crude and the estimate on the tilted pieces is short); (2) Lemma 5.2 (i), (iii) at the edge Im w = ±π, where the constant must not depend on x; (3) Lemma 5.4, independence of δ at real x; (4) Lemma 8.1 (iv), the monotonicity of Im V on the vertical piece through w₀.
- **What the program tests and what it does not:** `verify_saddle.py` tests the statements at real x (and Lemma 5.2 also at complex x). Theorem 2.3 at complex x (the sector) is not tested numerically in this folder; the earlier tests are those of v22, v26, v27.

## 4c. What Section 10 does differently from the addenda (23 Dec)

Section 10 is v20 §1 (Lemmas R1, R2, R3), v25 §1 (Lemma R3′), v22 §4 (Theorem 14), v23 §2 and v27 §1 (Theorems 15, 15′), with these differences:

- **The range** is now 0 ≤ arg x ≤ π/3 and Re(1/x) ≥ 3/2 (it was Re(1/x) ≥ 2 in the first version of Section 5), so that it contains a neighbourhood of every 1/X, X ≥ 2, in the closed sector; X = 2 needs no separate lemma. The one place in Section 5 that uses the bound (Lemma 5.2 (i)) was checked for 3/2 and the estimate is now written there.
- **Lemma 10.2** (dual series at p → 1) is stated uniformly in |T| ≤ 1/|p|; the bound for (2k−1)!!/(2k)^k is derived from the standard two-sided bound for n! (constant e/√π in place of √2).
- **Lemma 10.3** (continuity of the integrals at real x) proves its dominating bounds for complex x near the real axis on the rays through 0: on the right ray the factor |p|^{M²} from the functional equation cancels exactly against e^{iπM²/x} from 𝓛(w + 2πiM). v20 took the bounds from Lemmas F, D.
- **Lemma 10.4 is new:** the identity −iPe^{−πia}·A·e^{V/t}/(2πb) = Π·e^{t/6} with the branches (the arguments differ by exactly 2π; A is the principal root at real x). In v23 the branch was "verified".
- **Remark 10.6** quotes Andersen–Hansen, Theorem 1, as read by the research session (L10), and states |F(−1; e^{2πi/X})| ∼ (2/X)·⟨4₁⟩_{X/2}.
- **Left out:** the measured K(a) and the table of the sector (v27); Remark 10.7 says what is not proved.
- **Where the proof is thin and a reader should look first:** (1) Lemma 10.3, the pointwise convergence (joint continuity of Φ_b in (b, y) through the functional equations, two sentences) and the claim that the zeros stay away from L; (2) the proof of Theorem 2.5 uses Theorem 2.3 'at real x' with constants for X ≥ X₀(a) and enlarges C(a) for the finitely many smaller X without saying so; (3) Lemma 10.1, the sum over B > B₁.
- **What the program tests:** `verify_even.py` group 3 tests Theorem 2.4 at X = 2, 4, 6 from the definition (integrals over L, 10⁻¹¹) and at X = 10, 16 with the state integrals over the contours of Sections 7, 8 (10⁻¹² for a = 0.5, 0.3, 0.75; 2·10⁻⁷ at a = 0.1, where the cut-off of the contours limits the accuracy). Group 5: X·|ρ₁| is 1.60, 1.45, 1.19 at a = 0.5, 0.3, 0.75 (X = 128), X·|ρ₂| about 0.2.

## 4d. Sections 11 and 12, and what changed in the statement of Theorem 2.6 (23 Dec)

Section 11 is v18 §3.1, v24 §1 to §4 and v30 §1, with these differences:

- **Theorem 2.6 now states everything explicitly** (the four values, the four laws with c±, the Mordell integrals), and the paragraph after it gives the status of each part: (i), (ii) given Slater 20, 16, 79, 94, 99, 96 and (Q1); (iii) given in addition Watson's relations and the law of χ₀, χ₁; all three also formalised in Lean without these givens.
- **(R5) is no longer quoted:** Lemma 11.1 proves H(1)H(−Q^{1/2}) + H(−1)H(Q^{1/2}) = 2 by the invariance of a Casoratian (the argument of the Lean file `N21M1.lean`), which is the combination G(r)H(−r) + G(−r)H(r) that the collapse needs.
- **The laws are derived from (2.5) at a = 1 and a = x + 1** (so that J(1/b), J(b + 1/b) appear at once) and from (2.6) at a = 0 and a = x with J(u) + J(u + 1/b) = I(u); v24 used the second form of Theorem Z.
- **The matrix identity** T·S·T²·S in the proof of Lemma 11.2 is stated as a computation in Q(ω), ω = e^{2πi/60}; `verify_classical.py` checks it exactly (polynomials modulo the 60th cyclotomic polynomial).
- **Sources as read by the research session (L9):** Slater's numbers and forms from Sills' Appendix A (Slater 1952 and Rogers not seen); (Q1) in projective form from Duke (4.10), the vector form 'follows from (4.7) to (4.9) and η'; Watson's relations from Andrews–Garvan (2.12)R to (2.19)R and Watson 1937; the χ-law from arXiv:2604.20034 (5), (6a), (6b), which quotes Gordon–McIntosh p. 118 (**not seen at first hand**; the paper says so).
- **What the paper says about Zwegers:** that the matrix of the coefficients is his (Propositions 4.10, 4.13) and that he states the laws for the completed vectors. It does not say that he prints the laws with L(r, α).
- **Where a reader should look first:** (1) the paragraph after Theorem 2.6 and Remark 11.6 (a): do they describe the Lean proof correctly (I read the headers of `N19Law.lean`, `N19P306.lean`, `N21Thm17.lean` and `docs/lean-review.md`, not the proofs); (2) the vector form of (Q1) is quoted with a one-line indication, not proved; (3) Section 12, 'Formalisation': the list of declarations against `lean/lean-status.json`; (4) the sentence of §1.4 'checked by a second one with programs of its own' is true of the addenda and becomes true of this text only with Opus's proofreading.

## 5. Literature: requests (`docs/literature-requests.md` L9, `docs/search-requests.md` S7; filed 23 Dec)

Before stage 5: one request for the inputs of item 10 above. Before submission: a search request on the family itself
(state integrals with a Jacobi variable; the volume of the tetrahedron with shape W² + W = 1/z in q-series asymptotics),
on top of the partial search of 4 Dec in `docs/novelty-markers.md`.
