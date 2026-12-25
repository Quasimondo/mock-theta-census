# The negative coefficients of the q-hypergeometric Maass forms of Bringmann, Lovejoy and Rolen, for every k (submitted)

**Published on Hexagon as [hexagon:2612.06736v1](https://hexagonmath.org/2612.06736v1)** (submitted by Mario Klingemann on 23 Dec 2026, 21:36 CET; published the same night). What was uploaded is `hexagon-submission.zip` of this folder at commit `94433be` (`main.tex`, 44 pages, and the 14 files of `anc/`), with the fields of `hexagon-metadata.json`. Do not submit again, and do not change `main.tex` or `anc/` without a note here: a change after this point is a new version. The public address is to be added here when the paper is published.

**Status (23 Dec 2026, 21:20: ready to submit).** *Final check by Opus (23 Dec, evening): all seven programs of `anc/` rerun as a referee would, without arguments. `verify_weights.py` failed two groups with its default T = 24 ("below Q^-2"), while its log and Section 11 use T = 44. The default is now 44, it passes, and the ZIP is rebuilt. The other six pass with their defaults. The PDF compiles without undefined references; every citation has an entry and every entry is cited; the ZIP matches the folder; and the abstract and the metadata agree with the text ("Maass cusp forms" is [BLR, Theorem 1.1] for the F_j).* S6 is answered (local research session): the formula of Proposition 5.6 was not found in print; the nearest are Berkovich–Paule I (3.19), II (4.6) and Berkovich–Dhar, arXiv:2609.07490v2, (3.3), which is now cited in §1.4 and in Remark 5.7 (b) (reference [BD]). The last draft note is gone, and the macro for draft notes is removed from the file. 44 pages. **`hexagon-submission.zip`** = `main.tex` and `anc/` (seven programs, seven logs), as for the k = 1 paper; **`hexagon-metadata.json`** = the fields of the form, with the declarations set as for the earlier papers, which are Mario's to confirm. After any change of `main.tex`: compile twice with pdflatex and rebuild the ZIP (the list of files is `main.tex` and every file of `anc/`). Mario submits. The earlier status lines follow. **Status (23 Dec 2026, stage 7 begun): every section, 1 to 11, has been proofread by Opus (no gap; its points 17 and 18 are done: the letters Ξ, Ξ_n, ξ_n in the proof of Lemma 10.1 (iii), and no letter M in the proof of Proposition 2.9). `hexagon-metadata.json` is written as a draft: the five declarations in it (authorship mode, human understanding, and the three confirmations with the rights) are set as for the earlier papers and are Mario's to confirm. The date line of the paper is corrected. NOT yet done: the ZIP. It waits for the one draft note left in the text (§1.4, search request S6), because the uploaded file must not contain a draft note.** The earlier status lines follow. **Status (23 Dec 2026, stage 6 done): the paper is complete in draft, 44 pages. Section 11 (formalisation: the Lean declarations for the main statements and what is not formalised; computations: the seven programs of `anc/` with their ranges; concordance with the labels of the repository) and the section on the use of AI tools are written. The note after Theorem 2.7 is replaced by text. Every program in `anc/` has a log now (`run_log_paper.txt`, `run_log_rule.txt`, `run_log_literature.txt` are new), and the equation numbers quoted in the docstrings are those of the present text. One draft note is left: §1.4, which waits for search request S6. Section 10 was proofread by Opus on 23 Dec, evening (follow-up in `review/review-sections-1-5-opus.md`; `review/check_section_10_opus.py`, 14 tests, all pass, among them Theorem 2.8 from the definition of the rule for k ≤ 3; no gap; two cosmetic points 17, 18: T(y), T_n(y) in the proof of Lemma 10.1 (iii) next to the series T_r, and M₂ next to the level M = 4k + 3). Section 11 and the section on AI tools were read by Opus the same evening: the declarations, files, versions, program ranges and logs agree with the repository; one correction in the concordance (Lemma P140 is in v152, not v153; P220 to P222 are in v202, P223 in v203). The whole draft is now read by a second instance. Stage 7 is next: the proofreading, then `hexagon-metadata.json` and the ZIP.** The earlier status lines follow. **Status (23 Dec 2026, after Section 10): all theorems of Section 2 are proved in the paper. Section 10 = the rule of the series T_r (10.1), Lemma 10.1 (the weights ω̃_r: closed form, recurrence, value γ̃_r at 1), Lemma 10.2 (multiplication by the weights), the proof of Theorem 2.8, Remark 10.3, and the proof of Proposition 2.9 (the cone sums of the second family as the two halves of Maass forms, for every pair). 42 pages. `anc/verify_second.py` has 15 groups (Sections 8 to 10). The two cosmetic points 15, 16 of the second reading are done. Section 10 is not yet read by a second instance. Still to write: the last section (computations, formalisation, concordance), then stage 7. Draft notes left: §1.4 (search S6), after Theorem 2.7 (the wording on Cohen's formula), the end note.** The earlier status lines follow. **Status (23 Dec 2026, after Section 9): Theorem 2.7 (the second family, F₂ and F₄, every k) is proved in the paper, together with the two Hecke-type formulas for σ(−Q) and σ*(Q²) (Corollary 9.8). Section 9 = Theorem 9.1 (the lattice values of the second family as constant terms), Lemmas 9.2 to 9.4, Proposition 9.5, Lemma 9.6 (the folding), Theorem 9.7 (all rows), 39 pages. `anc/verify_second.py` now has 10 groups for Sections 8 and 9 (all pass, k ≤ 3 below Q⁴⁰; log `anc/run_log_second.txt`). Sections 8 and 9 were proofread by Opus on 23 Dec, evening (follow-up in `review/review-sections-1-5-opus.md`; `review/check_sections_8_9_opus.py`, 20 tests, all pass; no gap; two cosmetic points: letters reused between the proof of Lemma 8.2 (ii) and Section 9, and a forward reference for the summability claimed after (2.11)). Still to write: the proofs of Theorem 2.8 and Proposition 2.9 (v202 to v204, with the answers to L6, L7), and the last section (computations, formalisation, concordance).** The earlier status lines follow. **Status (23 Dec 2026, after Section 8): stage 5 has begun. Section 8 (the lattice values of the second family: Lemmas 8.1, 8.2, Corollary 8.3, and the rule of F₂, F₄ in the form (8.4)) is written, 35 pages; `anc/verify_second.py` checks it and, numerically, Theorem 2.7 and all rows for k ≤ 3 below Q⁴⁰ (5 groups, 42 s; log `anc/run_log_second.txt`). Not yet read by a second instance. Still to write: Section 9 (the constant terms of the second family, proofs of Theorems 2.7, 2.8 and Proposition 2.9) and Section 10.** The earlier status lines follow. **Status (23 Dec 2026, after Section 7): stages 1 to 4 done: Theorem 2.1 and Theorem 2.6 (the first family, all components, every k) are proved in the paper, given Lemma 3.1 of Bringmann–Lovejoy–Rolen and Theorem 2.2 (cited from the k = 1 paper). Section 7 (the weights: Lemmas 7.1 to 7.3, Proposition 7.4, Lemmas 7.5 to 7.8, proof of Theorem 2.6) is written, 31 pages; `anc/verify_weights.py` checks every lemma of it (8 groups, k ≤ 3 below Q¹⁸ in 25 s, log `anc/run_log_weights.txt`). Section 7 was proofread by Opus on 23 Dec, evening (follow-up in `review/review-sections-1-5-opus.md`; `review/check_section_7_opus.py`, 23 tests, all pass; no gap; the changes after the reading requests L2 to L6 read too; one cosmetic point: the letter M used three times). Sections 8 to 10 (the second family, computations and concordance) are not written.** The description of the earlier state follows. `main.tex` has the front matter, the introduction, Section 2 (setting and statements), Section 3 (proof of Theorem 2.1), Section 4 (the lattice values, the polynomials R_n, the exponent, the proof of Proposition 2.4), Section 5 (the collapse: Lemmas 5.1 to 5.5, Proposition 5.6) and Section 6 (the matrix C, the moments, the product of two theta series, the folding: Lemmas 6.1, 6.2, Proposition 6.3, Lemmas 6.4 to 6.7, Theorem 6.8, Corollary 6.9), 25 pages. With Corollary 6.9 the paper contains a complete proof of Theorem 2.6 for F₁, A₃ and F₃, that is for the forms of Bringmann, Lovejoy and Rolen themselves, given Theorem 2.2 (cited from the k = 1 paper). Sections 7 to 10 are not written; nothing is submitted.** Draft notes in the text are set in slanted type in square brackets. Scripts in `anc/`: `verify_paper.py` (Section 3 and Theorem 2.1, 9 checks); `verify_rule.py` (Section 4 and, from Definition 2.3 alone, **Theorem 2.6 for k ≤ 3 to Q²⁴**, 6 checks, 4 s); `verify_collapse.py` (Section 5, exact, both families, k ≤ 4, 4 checks, under a second); `verify_rows.py` (Section 6: every lemma, Theorem 6.8 from the lattice values of (2.5), (2.6), the quoted second statement of Theorem 2.2, and Proposition 6.3 for every component against the right sides of Theorem 2.6; 8 checks, k ≤ 3 below Q⁴⁰ in 70 s, `verify_rows.py 2 24` in 6 s; log `anc/run_log_rows.txt`); `check_literature.py` (two quoted statements). Theorems 2.7, 2.8 are not yet checked by a script of this folder. **Sections 1 to 5 are proofread by Opus** (`review/review-sections-1-5-opus.md`, two scripts of its own, 36 tests; no gap in any proof; four corrections made by Opus in the text; its suggestions 5 to 10 were carried out by Fable on 23 Dec: the constant C′ removed from the proof of Proposition 2.4, the unsupported sentence of Remark 3.7 (b) dropped, (q²; q) written out in Section 3, the wording of §1.1 on Andrews–Dyson–Hickerson and Cohen and of §1.2 on the Laurent polynomial, the draft note of Proposition 2.9 moved behind the statement). Section 6 was proofread by Opus the same evening (follow-up in the same review file; `review/check_section_6_opus.py`, 10 tests, all pass; no gap; two new suggestions: the letter s is used both for Q^{1/2} and as an index; the discriminant remark after Lemma 6.7) Both suggestions (12, 13) were carried out by Fable the same day: Q^{1/2} is written out in Section 6, so that s is the summation index only, and the sentence on the discriminant is corrected.. A correction made on the way: the polynomials R_n have coefficients in ℤ((Q)), not in ℤ[Q, 1/Q] (Section 2 said the latter). Started by Claude Fable 5.2 at Mario's request
("please start the preparation of the all-k paper"). The companion for k = 1 is published: hexagon:2612.04997v1
(`papers/blr-negative-coefficients-k1/`). The announcement that this paper replaces is `docs/draft-blr-negative-coefficients-v9.md`
(Theorems A to E).

## 1. What the paper will state

Notation of the draft v9, §1 (the series F₁, F₃, F₂, F₄ of [BLR], the components (α, β), the cone sums 𝒩⁺, 𝒩⁻).

| in the paper | in the draft | in the repository | Lean (lean-status.json, 23 Dec) |
|---|---|---|---|
| Theorem 1: two q-series for the positive coefficients of every component | Theorem A | Theorem 113, Corollary 9 (v105); weights: Lemma P104 (v128) | whole (given Lemma 3.1 of [BLR] as in the text) |
| Definition: the rule; it gives formal power series | §3 | v101 §1, v105; Lemmas P118, P119, Theorem 141 (v144, v145) | whole |
| Theorem 2: the rule applied to the series of Theorem 1 gives the negative coefficients, every k | Theorem C | Corollary 28 = Theorems 147, 148 (v152, v153); for the forms of [BLR]: Corollary 27, Theorem 146 (v151) | whole |
| Theorem 3: the same for F₂, F₄ | Theorem D | Corollary 63 (v200), with v195, v196, v198 | whole |
| Theorem 4: the other rows of the second family | Theorem E | Theorem 214 (v202), weights v203 | whole |
| Proposition: the cone sums of the second family are the two halves of the Maass forms of [BLR] | §5 | Corollary 67 (v204) | not formalised (uses Proposition 3.2 of [BLR]) |
| k = 1 (the input): the lattice values as moments, the two double sums | Theorem B | Theorem 144 (v149), Corollary 29 (v154), Theorem 213 (v201) | whole; **proved in the k = 1 paper, to be cited, not reproved** |

Left out on purpose (a remark with pointers at most): the material special to k = 2, 3 (characters of M(5,7), the theta kernel,
Theorems 111 to 136, 150 to 152), the asymptotic statements, the state integrals.

## 2. The proof chain the paper has to contain (from `docs/blr-components-theorems-v1.md` §0.3, reduced)

1. **Theorem 1.** Theorem 113 and Corollary 9 (v105): the two Bailey pairs of [BLR] (its Lemma 3.1, cited), Bailey's lemma in two
   limits, the specialisations ρ₁ = q^{1+j} by continuation, the comparison of the Hecke form with the cone (the boundary!).
   Lemma P104 (v128): the weights φ_α, ψ_m.
2. **The rule is defined.** Lemma P118 (v144), Lemma P119 and Theorem 141 (v145): the exponent of a term is ≥ 0 and tends to ∞.
3. **The collapse.** Lemmas P116, P117 (v143), P120 to P122, Theorem 143, Corollary 23 (v146), Corollary 21 (v144): the rule on a
   multiple sum becomes a finite matrix C_{ℓ,ρ} against the lattice values of k = 1. Outside: the Durfee rectangle identity,
   the generating function of partitions in a box.
4. **The input from k = 1** (cited from the k = 1 paper): Lemmas P123 to P130, Theorem 144.
5. **Row sums and folding.** Lemma P134 (v150), Lemmas P135 to P137, Theorem 146, Corollary 27 (v151). Outside: the triple product.
6. **The weights at 1/Q.** Lemmas P138, P139, Theorem 147 (v152); Lemmas P140 to P144, Theorem 148, Corollary 28 (v153).
   Outside: Kronecker's identity (as in the k = 1 paper).
7. **The second family.** v195 (Lemmas P202 to P207, Theorem 205), v196 (Lemmas P208, P209, Theorem 206, Corollary 57),
   v198 (Corollary 59), v200 (Lemmas P214, P215, Corollary 63), v202 (Theorem 214), v203, v204 (Corollary 67).

All of 1 to 7 except Corollary 67 is formalised in Lean and reviewed (`docs/lean-review.md`). Source text: about 480 000 characters
of addenda (v105, v128, v143 to v154, v195 to v204). Expected length of the paper: 40 to 50 pages.

## 3. Decisions (proposed; Mario to confirm or change)

- **Setting:** formal Laurent series over a field with 2 ≠ 0, as in the Lean files and in the k = 1 paper; one remark on
  convergence for |q| < 1.
- **k = 1 is cited** from hexagon:2612.04997 (statements repeated, no proofs). *Confirmed by Mario, 23 Dec.*
- **Lemma 3.1 of [BLR] and Zwegers' theorem are cited**, with the exact places; the paper says plainly that the identification
  with Maass forms rests on them.
- **One notation**, that of the k = 1 paper where the two overlap; a concordance of labels (paper ↔ repository ↔ Lean) as the
  last section.
- **`anc/verify_paper.py`:** every displayed identity checked from the definitions for small k (as for the k = 1 paper).
- **A section "Computations and formalisation"** naming the Lean declarations of each theorem.

## 3b. Literature state on 23 Dec, evening (all in `docs/library.md`)

In hand and read where the paper needs them: Bringmann–Lovejoy–Rolen (full), Andrews–Dyson–Hickerson (part), Cohen (full),
Andrews–Baxter–Forrester (Theorem 2.3.1, Lemma 2.6.1), Foda–Welsh (full), Warnaar q-alg/9601012 (Theorem 5 from the page;
the rest from the text layer). `anc/check_literature.py` checks Warnaar's Theorem 5 and (1.3) of Bringmann–Lovejoy–Rolen.
**A question this raises for Section 5 (the collapse), to be settled in stage 3 before anything is called new there:** by (1.3)
of [BLR], H_n at 1/Q is a finitized Andrews–Gordon generating function, which has known bosonic forms (Warnaar's Theorem 6
with q-multinomials; Date–Jimbo–Kuniba–Miwa–Okado with q-binomials). Compare our collapsed form with both. *Done for Warnaar on 23 Dec (`docs/addendum-v271.md`): not the same formula. The terms of the rule are the pieces of H_n at 1/Q by the number of parts of the partitions, and the collapse is a formula for those pieces (Corollary 138). Section 5 of the paper should say what H_n at 1/Q counts and cite (1.3) of [BLR] and Warnaar's Theorem 5. Date et al. still to be compared; further places to look are listed in §3 of the addendum.* ***Berkovich and Paule, arXiv:math/0102073, read the same afternoon: it has the mechanism of the collapse (a tilted sum is a bilinear form, one factor at 1/q), for the whole Andrews–Gordon sums; our terms are the part m_ν = 0 of their sums (Lemma P368 of v271). DECISION FOR THE PAPER: the collapse is a lemma with our proof, cited to Berkovich–Paule (and Garrett–Ismail–Stanton, Andrews–Knopfmacher–Paule) for the mechanism, not claimed as new. arXiv:math/0104053 read later the same day (v271 §3b): it treats Warnaar's finitization (the one of H_n) with a linear term in the number of parts, has our Lemma P367 as its (3.1) and a bilinear formula (4.6). Cite both papers in Section 5.*** ***Evening (v271 §3c): the collapse derived in a few lines from their three steps (shift, cut at 0, reflect) applied to Bressoud's paths without horizontal steps, plus Theorem 2.3.1 of Andrews–Baxter–Forrester; the exponent E₁ comes out exactly. PLAN FOR SECTION 5: (i) the tuples are paths in a strip; (ii) shift, cut, reflect [Berkovich–Paule]; (iii) the formula for the pieces [ABF]. About two pages; no novelty claim.***
Still wanted: one page of Gasper–Rahman (Appendix II); Date, Jimbo, Kuniba, Miwa, Okado, Nucl. Phys. B 290 (1987) 231–273 (*23 Dec: a file with this title was uploaded, but its content is another paper, V. P. Spiridonov, Theta hypergeometric integrals, St. Petersburg Math. J. 15 (2004) 929–967, which only cites it; nothing in it bears on this project; the paper of Date et al. is still not read*);
the list of papers citing [BLR].

## 3a. What Section 3 does differently from the addenda (stage 2, 23 Dec)

- No continuation in ρ₁ (detail (D1) of v105): the unit sums are stated directly at ρ₁ = q^{1+j} (Lemma 3.2) and follow from the
  ₁φ₁ summation at b = q^B, c = q^C, so the section is formal. **The number (II.5) of Gasper–Rahman is from memory**; a draft
  note in the text says so. The book page has to be compared (page image) before submission.
- The weights (Lemma 3.4 = Lemma P104 of v128) are proved as two identities by induction; the uniqueness argument (Step 3 there,
  (D2) of v105) is not needed and is a remark.
- The comparison with the cone (Corollary 9 of v105) is done for the coset (α, β) itself, not for (−α, β); a ≠ b comes out of
  the case distinction α > β or α ≤ β, so (D4) (p, p′ coprime) is not needed.
- Lemma 3.1 of [BLR] is stated without the words Bailey pair as two expansions of H_n, and is the only statement not proved.
  Checked in `anc/verify_paper.py` for k ≤ 4, n ≤ 5.

## 3c. What Section 5 does (stage 3, 23 Dec, night)

Section 5 is addendum v146 (Lemmas P120, P121, P122, Theorem 143; checked by Opus, formalised in Lean) transcribed, with these differences:

- **No novelty claim.** The section says in its first paragraph that nothing in it is claimed as new, and names the sources of the three steps: the contraction is the 𝓑-transform of Foda and Welsh read backwards; shifting, cutting and reading one piece at 1/Q is the argument of Berkovich and Paule; the pieces are the finitized characters of Andrews, Baxter and Forrester. Remark 5.7 states the relation to Warnaar's finite Andrews–Gordon sums and to Berkovich–Paule (3.19) (Lemmas P366 to P368 of v271). The proofs are our own and complete, because Observation M112 of v271 (the tuples with m_ν = 0 are the Bressoud paths without horizontal steps) is verified only, not proved; Lemma 5.5 (the tuples are paths in a strip) is the proved statement that replaces it.
- **One index for both families.** The addenda use κ = c − s for F₁ and κ = c − s + 1 for F₃ (T³_ℓ[s, κ]). The paper uses κ = c − s for both: N^{(b)}(s, κ) = Q^{s(s+1)/2}Σ_μ Q^{−μs}Φ^{(b)}(μ, s + κ). So (5.8) of the paper is Theorem 143 (b) for F₃ with κ + 1 in place of κ and without the factor Q^{−κ}: exponent (s² + κ² + ℓ² + 2ℓ − 2ℓρ + 2(k−1)ρ − k²)/4, factor X̃_κ(1, k + 1 − ρ), ρ ≡ κ + k (mod 2). The rule is then (5.3), (5.4): rule(B_α) = Σ (−1)ˢN⁰(s, κ)/((Q)_s(Q)_κ)·Λ[x^{−κ}ψ_m^∨], rule(A_α) = −Σ (−1)ˢN¹(s, κ)/((Q)_s(Q)_κ)·Λ′[x^{1−κ}φ_α^∨].
- Lemma 5.1 (recurrence of X_L) is proved in the text (v146 quoted it from v143).
- Open inside the section: the draft note in Remark 5.7 (compare its two statements with the page images once more; Andrews–Knopfmacher–Paule and Garrett–Ismail–Stanton are cited from Berkovich–Paule and have not been read).

## 3d. What Section 6 does (first half of stage 4, 23 Dec)

Section 6 is Lemma P117 and Corollary 20 of v143, Lemma P118 and Corollary 21 of v144, Lemma P134 of v150 and Lemmas P135 (i) to (iii), P136, P137, Theorem 146, Corollary 27 of v151, with these differences:

- *Notation in this list:* s = Q^{1/2}; the paper itself writes Q^{1/2} out (since Opus's suggestion 12).
- **K = k + 1** is written for the p of v143 and v151, because p = 2k + 3 and p′ = 2k + 1 are taken in the paper; P of v150, v151 is p′.
- **The polynomials V_κ(r, ρ)** (the Y_κ(r, ρ) of v151; the letter Y is taken by the paths with a tail of Section 5) are used from the start: the single sums are 𝔐_ρ[w] = Σ_κ s^{−κ}V_κ(1, ρ)Λ[x^{−κ}w^∨]/(Q)_κ, 𝔐′_ρ[w] = s^{−ρ}Σ_κ V_κ(1, k+1−ρ)Λ′[x^{1−κ}w^∨]/(Q)_κ and 𝔑_{r,ρ} = Σ_κ s^{−κ}V_κ(r, ρ)u_{−κ}/(Q)_κ. 𝔐′_ρ[w] is the 𝔐³_ρ[w] of v143, v144 (with the index κ of the paper, which is one less than that of the addenda); the fractional powers of Q of the addenda are absorbed.
- **Summability of the family indexed by (s, κ, ρ)** is proved in the text from the path forms of Lemma 5.2: X_s(ℓ, ρ) has order ≥ −(ℓ−ρ)(ℓ−ρ+1)/4, and V_κ(1, ρ) has order ≥ (κ − ρ + 1)/4 (Lemma 6.2 (iv), new in this form; the addenda use Theorem 141 of v145 and Lemma P135 (iv)).
- **The Durfee rectangle identity** is given with its one-line proof instead of a citation.
- Lemma P135 (iv) (the kernel 𝒳_{r,ρ}) is left out; Section 7 will show whether it is needed for the weights.
- Convention added in Section 5: X_L(r, s) = 0 for L ≢ r − s (mod 2).

## 3e. What Section 7 does (second half of stage 4, 23 Dec)

Section 7 is v152 (Lemmas P138, P139, Theorem 147) and v153 (Lemmas P140 to P144, Theorem 148), with these differences:

- **𝔮 = Q^{1/2}** is the letter of this section (the s of the addenda; s is a summation index in Sections 5, 6).
- **Λ₋** is the functional with Λ₋[x^e] = u_{−e} (the Λ of v152, v153; the Λ of the paper has Λ[x^j] = u_j, because the paper writes the rule with w^∨(x) = w̃(1/x)). Only the lattice values u are used, not a general solution v.
- Names: Γ_m for the P_r of v152; φ*_j for the m_j of v152; τ′, M′, 𝐙′ for τ″, M″, 𝐙″; 𝒜(a), 𝒲(a) for 𝒰(a), 𝒲(a) of v153; b̄(m) for c(m); ψ is indexed by m = (p − α)/2 (the r of v152).
- The recurrences of the coefficients of the weights are taken from the proof of Lemma 3.4 of the paper (they are Step 4 of Lemma P104 of v128).
- **Summability in Lemma 7.7** uses Lemma 6.2 (iv) (ord V_κ(1, ρ) ≥ (κ − ρ + 1)/4) instead of Lemma P135 (iv) of v151; the estimate is ¼(n + |i|) − const instead of ½.
- The ring for the substitutions z → 𝔮^{±1}z is named: ℚ[z, 1/z]((𝔮)), a domain; the cancellation of 1 − 𝔮/z happens there.
- **k = 1** of Theorem 2.6 is done by hand at the end of the section (four series); the main argument assumes k ≥ 2 as in the addenda.
- Proposition 6.3 with Theorem 2.6 for every component was already tested numerically in `anc/verify_rows.py` (check 8) and Theorem 2.6 from the definition in `anc/verify_rule.py` (check 4).

## 3f. What Section 8 does (stage 5, first part, 23 Dec)

Section 8 is Lemma P208, Theorem 206 (a) at x = 1 and (c), Lemma P209 and Corollary 57 (a) of v196, with Lemma P204 of v195 for the even indices; the pieces of v195 that are in the k = 1 paper (Ω, its relation, Σ[1 − (Qⁱ)∞] = 𝔇) are cited from there. Differences:

- **The paper defines V_j by (2.11)** (V₀ = −½σ*(Q²), V₋₁ = −½Q·σ(−Q) and the relation with two terms); the addenda define V_j = ½Q^{−j}𝒜_j by the windows and prove the two values. Corollary 8.3 is the bridge: the 𝒜_j of (8.2) satisfy the relation and have the two values, so V_j = ½Q^{−j}𝒜_j.
- **One statement for the size:** 𝒜_{−κ} = −κ + 2𝔇(Q²) + O(Q^κ) for every κ ≥ 1 (v195 has the even κ in base Q², v196 the odd κ); the proof treats both parities at once.
- **Ω** is the Ω of the k = 1 paper (the Ω′ of v195, v196), and the relation Ω(M) = Q^M(Ω(M − 2) + 2) is quoted from there.
- **Subsection 8.2 fixes what R_n means for the second family** (Section 2 says "as before"): R_n is (4.2) with ψ = 1 for both b, so that H_n(k, ℓ; b; 1/Q) = Σ R_n(Qⁿ); for b = 1 it is minus the polynomial (4.3) of φ₁ = x. With this, rule(F₂) = Σ_ρ C_{ℓ,ρ}𝔑_{1,ρ}[V] and rule(F₄) = −2Q^{−k/2}Σ_ρ C_{ℓ,ρ}𝔑_{k+1,ρ}[V] ((8.4)); checked from the tuples for k = 2 (check 4 of the script).
- The sum-of-tails identities of Ramanujan, Andrews and of Andrews–Jiménez-Urroz–Ono that v195, v196 mention in remarks are not used and not mentioned in the paper.
- **Equation numbers:** the docstrings of the older scripts in `anc/` quote some numbers of Section 2 that have moved since (the lattice values are (2.8), (2.9) now, the cone sums (2.3), (2.4)); to be made uniform in stage 6.

## 3g. What Section 9 does (stage 5, second part, 23 Dec)

Section 9 is v199 (Lemmas P212, P213, Theorem 209), v200 (Lemmas P214, P215, Theorems 210, 211, Corollaries 62, 63) and v198 (Lemma P211, Theorem 208), with these differences:

- **What is cited from the k = 1 paper** instead of proved again: the moments e_{m,j} (Lemma 4.1 there), Σ[m; i]Q^mφ_m = Qⁱ (Lemma 4.2 (iii)), the passage between the ỹ_κ and the G̃_i (Lemma 4.4 and the proof of Proposition 4.6, which use nothing of L), the coefficients E_i (Lemma 6.1 (i)), the two sums of (2.5) there.
- **Names:** a⁺(N), a⁻(N) for φ(N), ψ(N) of v200 (φ, ψ are the weights in the paper); 𝔯 for R; θ = Q^m, ξ = Qʲ and π(ξ) for M, X, S(X) in the proof of the recurrence of x̃_m; the functions c(ξ), d(ξ) are those of v199 divided by θ, and (P1), (P2) are written accordingly (checked on a grid of rational points in the script, group 6).
- **Theorem 9.1 is proved with the error O(Q^κ)** on both sides (v200 has O(Q^{κ−1}) for the lattice values; Lemma 8.2 (iii) gives O(Q^κ)).
- **Corollary 9.8** (the two Hecke-type formulas of k = 1) comes out of Theorem 2.7 at k = 1; a paragraph after it says why this is not circular. The draft note after Theorem 2.7 now points to it.
- Lemma P210 of v198 (the Euler transform between the lattice values of the two families) is not used and not in the paper.

## 3h. What Section 10 does (stage 5, last part, 23 Dec)

Section 10 is v202 (Lemmas P220 to P222, Theorem 214), v203 (Lemma P223) and v204 (Lemma P225), with these differences:

- **Names:** T_r and ω_r for B²_r and ψ_r of v202 (ψ is taken by the first family); Λ_{2,−}, M₂, Γ̃_r for Λ_v, M_v, P̃_r; the lemmas are stated for the lattice values V only, not for every solution of the relation.
- **Order of the argument for the weights:** the paper defines ω_r by the closed form (the statement of Theorem 2.8) and proves the recurrence from it (Lemma 10.1 (ii)); v202 defines the weights by the recurrence and v203 proves the closed form. The computation is the same identity of Gaussian binomials.
- **k = 1, r = 2** is done directly: (1 + Q)V₁ = 1 + Q⁻¹V₋₁ is the relation (2.11) at j = 1.
- **Not in the paper:** Corollary 65 of v203 (the weights are those of the formal Bailey transform) is mentioned in Remark 10.3 (b) without proof and is not used; Observation M81 (homogeneous solutions) and Observation M82 of v204 (the behaviour under τ ↦ −1/τ) are not in the paper.
- **Proposition 2.9** is now a statement with a proof (§10.5): the cones and the absence of edge points (Lemma P225 (i), (ii)), the hypotheses of [BLR, Theorem 1.2] in its second alternative for every pair (Lemma P225 (iii)), Φ_{a*,b*} = Φ_{a,b} term by term, and the two positive halves from [BLR, Proposition 3.2] by n ↦ −n − 1 and n ↦ −n. What is taken from the page images read by the local research session (requests L6, L7): the data M, a, b of F₂, F₄, the vectors c₁, c₂ and c₁^⊥, c₂^⊥, the two lines of (3.8), the wording of Theorem 1.2 and that its proof gives 2Φ̂_{a,b} = Φ_{a,b} + Φ_{a*,b*} in the second alternative.
- **Remark 10.3 (c)** states two computed facts (the row r = k + 2 for k ≤ 3; k = 1, r = 4, 5), tested in group 15 of the script; they are labelled as computed.

## 3i. What Section 11 says, and where each claim comes from (stage 6, 23 Dec)

- **Formalisation.** The declaration names, files and scopes are taken from `docs/lean-review.md` (entries v105 Theorem 113 and Corollary 9, v128 Lemma P104, v145 Theorem 141, v146 Theorem 143, v144 Corollary 21, v151 Theorem 146, v152 Theorem 147, v153 Corollary 28, v200 Theorem 211 and Corollary 63, v202 Theorem 214, v271 Lemmas P366, P367 and Observation M112) and from the column Lean of `docs/status-table-v1.md`; the Lean version from `lean/lean-toolchain`. I did not build the Lean project in this session.
- **Computations.** The ranges are those printed in the logs of `anc/`. The sentence on Q³⁰⁰ and Q¹⁰⁰ is the header of Observation M15 of v105 as the status table quotes it.
- **Concordance.** From §2 and §3a to §3h of this file.
- **To check in the proofreading (stage 7):** that each Lean declaration named in Section 11 states what the paper's statement says (the review compared them with the addenda, not with the paper; the paper differs in names and, for the series A_α, in the index κ); whether the programs of `review/` should go into `anc/` as in the k = 1 paper.

## 4. Stages

1. Front matter, setting, statements (Sections 1, 2). 2. Theorem 1. 3. The rule, summability, the collapse. 4. Row sums, folding,
weights: Theorem 2. 5. The second family: Theorems 3, 4 and the proposition. 6. `anc/`, the Lean section, the concordance.
7. Proofreading by Opus (a brief as for the k = 1 paper), then `hexagon-metadata.json` and the ZIP. Mario submits.

## 5. Literature: what is in hand and what is needed

**Since 23 Dec 2026 (agreed with Mario): reading needs of this paper go to `docs/literature-requests.md` (answered by the local research session, which has the PDFs in `papers/` and reads page images), searches to `docs/search-requests.md`. No uploads are asked for any more. Open for this paper: S6 only (is the collapse printed anywhere). All eight reading requests are answered. L7 (Zwegers' theorem): the sentence of §2.2 now cites [Zw, Theorems 2.4, 2.6; Definition 2.1] and [BLR, Theorem 1.2, Proposition 2.6] and says where the weight ½ comes from and that a general component is a Maass form, not necessarily a cusp form. L8 (related work): §1.4 is written from it. The first six: L4: the citation of Gasper–Rahman (II.5) is correct, the draft note after Lemma 3.2 is removed. L5: Andrews–Knopfmacher–Paule and Garrett–Ismail–Stanton are read by the local session; Remark 5.7 (b) now cites Proposition 1 of the first (the finite formula) and (3.5) of the second (its limit), and its draft note is removed. Answered and in the draft note after Theorem 2.7: L3 (Cohen (8): both lines verified; our formula for σ*(Q²) is not an elementary rewriting of them, so it needs its own proof or citation in stage 5). Answered on 23 Dec and taken into the text: L2 (Remark 5.7: confirmed from the page images; the remark now states Warnaar's partitions exactly, names the range of n in which his Theorem 5 applies, and cites the sentence before (3.1) of Berkovich–Paule II), L6 (Bringmann–Lovejoy–Rolen, Proposition 3.2 and the data of F₂, F₄: in the draft note of Proposition 2.9, for stage 5).** The list below is the earlier state.

Read in full already (see `docs/library.md`): Zwegers (arXiv:1002.1175v1), Li–Ngo–Rhoades (arXiv:1311.3043, 1311.3044),
Krauel–Rolen–Woodbury (arXiv:1512.04452), Hikami–Lovejoy (Torus knots and quantum modular forms), Lovejoy (Bailey pairs and
indefinite quadratic forms I, II; Quantum q-series identities), Agarwal–Andrews–Bressoud (The Bailey lattice).

Needed before the paper can cite them properly:

- *Done 23 Dec 2026: [BLR] arXiv:1603.01783v3 read in full (PDF from Mario); notes in `docs/library.md`. Its (1.4) has no misprint (errata item 6 withdrawn). New from it: (1.3) links H_n at 1/q to Gordon-type partitions with bounded parts, so **S. O. Warnaar, The Andrews–Gordon identities and q-multinomial coefficients, Comm. Math. Phys. 184 (1997) 203–232** is now on the list of papers to read for Section 5 (the collapse).* The original request was:
- **[BLR] arXiv:1603.01783, the latest version, in full.** So far only parts were read (the definitions, Theorem 1.2, Theorem 2.5,
  Proposition 2.6, Lemma 3.1). Needed in full: Section 3 (F₂, F₄, Proposition 3.2) and Section 4 (the questions). If the
  published version (Int. Math. Res. Not.) differs in numbering, that one too.
- *23 Dec: Andrews–Dyson–Hickerson received (scan) and read in part from page images; notes in `docs/library.md`. It has σ, its Hecke-type forms and the series of S\*, but not the name σ\* and not the relation at roots of unity; those need Cohen.* *Cohen, Invent. Math. 91 (1988) 409–422, received the same day and read in full from page images: σ\* is his (2); the relation at roots of unity is his Corollary 4.2 with the proof of Corollary 4.3 (not printed as one formula). Notes in `docs/library.md`. Both papers are done.* The original request was for **Andrews–Dyson–Hickerson**, Invent. Math. 91 (1988) 391–407, and **Cohen**: the relation
  σ(q) = −σ\*(1/q) at roots of unity is quoted from memory in the draft.
- *Corrected 23 Dec: **Foda–Welsh, arXiv:math/9811156, was already in the library** (read in full by Opus on 6 Dec for v146, compared by `psi_star/v146/compare_fw.py`); it should not have been on this list. Read again by Fable on 23 Dec; what the paper cites from it is in its row of `docs/library.md`. Also in hand from the same reading: Foda–Lee–Pugai–Welsh arXiv:q-alg/9810043, Foda–Lee–Welsh arXiv:q-alg/9710025, Warnaar arXiv:hep-th/9508079 (parts).* Still needed:
- *23 Dec: Andrews–Baxter–Forrester received and read where the paper needs it (Theorem 2.3.1, Lemma 2.6.1, from page images; verified as read); notes in `docs/library.md`. Done.* The original entry: **Andrews–Baxter–Forrester**, J. Stat. Phys. 35 (1984) 193–266 (Theorem 2.3.1, which Foda–Welsh quote for their (3), (4)); it was listed together with Foda–Welsh: the finitized characters
  and path generating functions that Lemmas P135, P121, P122 resemble are named from memory.
- **Zwegers, published version** (Q. J. Math. 63 (2012) 753–770), only if its numbering differs from the preprint.
- **A list of the papers that cite [BLR]** (and of those that cite Zwegers' paper since 2023), titles and abstracts; the search of
  9 and 10 Dec read titles and abstracts only. From the list the closest ones are then read in full.
- **A search for the rule itself** under other names: negative coefficients / q → 1/q / "antiquantum" / renormalisation of
  divergent q-hypergeometric sums for Maass waveforms; and for Theorem 146 and Lemmas P135, P139, P141 to P143 (finitized
  characters paired with theta functions; cone sums folded to a fundamental domain).
