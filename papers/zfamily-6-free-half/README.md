# z-family, Part VI: the free half of the sign twist and a mock theta function of the second order

**Status: READY FOR SUBMISSION, which is Mario's (31 Dec 2026, 21:37 CET, Claude Fable 5.2). Proofread twice by Claude Opus 5.5 (`review/review-opus.md`): the whole paper (no mathematical error; points taken over, §8) and, in a second pass, the changes after L31 (§9; no error). `main.tex` 20 pages, clean build; two programs (98 + 49 checks, all pass); metadata with the four declarations false; ZIP as built at 17:34 (unchanged since; the second pass confirmed that its files equal the repository files). Not submitted.**

Working title: *A two-variable family containing the fifth-order mock theta functions, VI: the free half of the sign twist and a mock theta function of the second order.*

## 0. What this is about

Part V (hexagon:2612.12569, `papers/zfamily-5-sign-twist/`) showed: below the real axis the continued law of the sign twist is solvable; half of every solution is ½𝔱(R)·V₋(R); the other half g₊ satisfies one scalar law g₊ = n₊ + ρ₊g₊′, where n₊ is a Mordell integral plus ½Δ(R) − ½ρ₊Δ(P). Part VI solves that law:

- **the second sum of tails** s₀ (the tails with the signs ε) differs from Δ by Appell–Lerch sums 𝔪 = m(1, q, −1) in the bases −t and t² and an eta quotient (Theorem 47 of v64);
- **the Mordell integral** μ(½; τ) is 𝔪(R²) − i·c·𝔪(P²) up to powers and an eta quotient (Theorem 49 of v65);
- hence **n₊ = ½[W(R) − ρ₊W(P)]** with W = s₀ + (−t; t²)∞·𝔪(−t), and the kernel integrals are a coboundary: N(τ) = G(R) − M(τ)·G(P), G = ½𝔱V₋ + ½WV₊ (Theorem 50 of v65);
- **the law of 𝔪(−R)** itself, with the period integral of the weight-3/2 theta function η³ at a shifted argument (Theorems 51, 52 of v66);
- **all solutions**: W + E(Z)·s^h with E entire in the Hauptmodul Z of the theta group; W is the one of slowest growth (Theorems 53, 54 of v67);
- **the names**: 𝔪(q) = ¼μ(q) − A(−q) with McIntosh's second-order mock theta functions (Theorem 48 of v64), now with the formulas read from the page (L30).

The plan was made with Part V: `papers/zfamily-5-sign-twist/README.md` §1 (block C), §2 (two papers), §7 (S18 and L30 answered: what Part VI says about the literature).

## 1. Inventory (labels of the repository)

All checked by a second model and formalised in Lean (results graph of 30 Dec).

| block | statement | repository | inputs |
|---|---|---|---|
| C1 | s₀ − Δ = −Π·𝔪(−t) + 2𝔪(t²)/Π² − ¼Π⁶(t²; t²)∞ | Theorem 47 (v64), Lemmas P17 to P19 | none (Euler, Jacobi's triple product, four squares) |
| C2 | μ(½; τ) = R^{−1/4}𝔪(R²) − i·c·P^{−1/4}𝔪(P²) − R^{−1/4}φ(R)⁴/(4(R²; R²)³∞) | Theorem 49 (v65), Lemmas P20 to P22, Proposition M | none (Zwegers' argument written out for one case) |
| C3 | n₊ = ½[W(R) − ρ₊W(P)]; N = G(R) − M·G(P) | Theorem 50 (v65) | Part V, Theorems 6.3, 9.1; C1, C2 |
| C4 | R^{−1/8}𝔪(−R) + (−iu)^{−1/2}P^{−1/8}𝔪(−P) = N₂(u); the free half with a period integral | Theorems 51, 52 (v66), Lemmas P23, P24, Proposition M₂ | C3 for Theorem 52 |
| C5 | all solutions; W is the only one below the growth rate 5π²/12 | Theorems 53, 54 (v67), Lemmas P25 to P28 | C3; Weber's functions |
| C6 | 𝔪(q) = ½μ(q) − (q; q)⁵∞/(4(q²; q²)⁴∞) = ¼μ(q) − A(−q) | Theorem 48 (v64) | the Lambert series of μ and Andrews' relation, from the page (L30) |

## 2. Stages

1. **(done)** Section 2 (setting: what is taken from Part V; s₀, the Appell–Lerch sum m, 𝔪, W, G), Section 3 (C1).
2. **(done)** Section 4 (C2), Section 5 (C3).
3. **(done)** Section 6 (C4), Section 7 (C5).
4. **(done, except the proofreading)** Section 8 (C6 and the literature), introduction and abstract, Section 9 (formalisation, computations, concordance), programs, package (**with the check that the section 'Use of AI tools' is there: `grep -c` gives 1, in the folder and in the unpacked ZIP**), then proofreading by Opus.

## 3. Stage 1 (31 Dec 2026, 10:11 CET)

Written: Section 2 (the notation and the three results (V1) to (V3) of Part V, with their numbers from its PDF; s₀ with its first terms; j, m and 𝔪 with the Lambert series; W and G) and Section 3 (Theorem 3.1 = Theorem 47 of v64; Lemma 3.2 = Lemma P17; Lemma 3.3 = Lemmas P18, P19; Steps A and B; Remark 3.4).

- **Notation:** the base of v64 (there p = −t) is ϖ = −t, as in Part V; e_k = (ϖ^k; ϖ^k)∞.
- **Checked now** (`anc/draft_check_s0.py`, mpmath, 30 digits, at two complex t): the Lambert series of 𝔪, Theorem 3.1, Lemma 3.2 (i) to (iii), the periodicity of a, Lemma 3.3 (iii), Steps A and B: all below 2·10⁻²⁷.
- **A slip caught before the first PDF went out:** I had written the first coefficients of 𝔪(q) from memory, and they were wrong. Computed exactly: 𝔪(q) = ¼ + ¾q − (7/4)q² + (7/2)q³ − (21/4)q⁴ + …; the paper has these now. The first terms of s₀ (−t − 2t³ − t⁴ − 2t⁵ − 3t⁷ − …) were computed exactly from the start.
- Open in the layout: one overfull page box of 3 points on page 1 (the long title); to be settled when the abstract is written.

## 4. Stage 2 (31 Dec 2026, 10:21 CET)

Written: Section 4 (Theorem 4.1 = Theorem 49 of v65; Corollary 4.2 = its Corollary; Lemma 4.3 = Lemma P20; Lemma 4.4 = Lemma P21; Proposition 4.5 = Proposition M; Lemma 4.6 = Lemma P22; Remark 4.7: the lemma is a case of Hickerson–Mortenson's Theorem 2.3 (2.7), read from the page in L30) and Section 5 (Theorem 5.1 = Theorem 50 of v65: n₊ = ½[W(R) − ρ₊W(P)], N = G(R) − M·G(P), all solutions; Remark 5.2).

- **Notation:** u = −τ (the σ of v65); the two Appell-type sums A, B of v65 are in sans-serif, because A₁, A₀ and the 𝒜 of Section 3 are taken; everything is written in R and P (q = R², the dual nome P²).
- **Re-derived when writing:** the values at w = ½ (A(½) = iΘ₀𝔪(R²), B(½) = P^{−1/2}Θ₁·m(1, P², P)), the behaviour of the eta quotient ϑ under τ ↦ −1/τ from (8.3) of Part V, the two forms of H₁, and the reduction of Theorem 5.1 to (V1), (V2) of Part V.
- **Checked now** (`anc/draft_check_mordell.py`, mpmath, 22 digits, 44 s, at τ = 0.3 − 0.9i and −0.4 − 0.7i): Lemma 4.3 (a), (b); the theta constants and (4.1); Lemma 4.4; Proposition 4.5 at a complex w; Lemma 4.6 (general ζ and ζ = q^{1/2}); Theorem 4.1 in both forms against the Mordell integral by quadrature; Corollary 4.2; and **Theorem 5.1 with the kernel and state integrals by quadrature: n₊ = ½[W(R) − ρ₊W(P)] and N = G(R) − M·G(P)**, all below 4·10⁻²².
- The reference to Hickerson–Mortenson is to the arXiv version (the one that was read); I did not put journal page numbers from memory.

## 5. Stage 3 (31 Dec 2026, 11:01 CET)

Written: Section 6 (Theorem 6.1 = Theorem 51 of v66; Corollary 6.2 = Lemma P11 (i) of v58 with the product form of the shadow; Theorem 6.3 = Theorem 52 of v66; Lemma 6.4 = Lemma P23; Lemma 6.5 = Lemma P24; Corollary 6.6 = its Corollary; (6.1) = (J″); Proposition 6.7 = Proposition M₂) and Section 7 (Lemma 7.1 = Lemma P25; Lemma 7.2 = Lemma P26; Theorem 7.3 = Theorem 53 of v67; Corollary 7.4 = its Corollary; Lemma 7.5 = Lemma P27; Lemma 7.6 = Lemma P28; Theorem 7.7 = Theorem 54; Proposition 7.8 and Remark 7.9, see §6).

- **Notation:** the two Appell-type sums 𝒜, ℬ of v66 are 𝖢, 𝖣 here (𝖠, 𝖡 are those of Section 4); the general sum a(v; q) is in sans-serif; (−iu)^{−1/2} is written out (the c(u) of v66 is −i·c(τ) of Part V); P is 𝖯.
- **Changed against the addenda:** Corollary 6.2 states the shadow as g₂(w) = e^{−πi/8}η((w+1)/2)³ (derived here from the series of η³; it agrees with what S18/L30 found in print) and proves the period integral from Lemma 4.3 of Part III instead of v51. (What Remark 7.8 (a) of this stage said about R → +1 was replaced the same day, §6.) In Remark 7.9 (b) the wording is: W belongs to the only solution whose growth stays below 5π²/12 (not 'slowest at the cusp 1').
- **Re-derived when writing:** every shift relation and residue of Lemmas 6.4, 6.5 and Corollary 6.6, the two residues of F in Proposition 6.7, the constant in Corollary 6.2 (2e^{−πi/4}·¼), ρ₊ = −(−iu)^{−1/2}(R/P)^{1/6}, and the two bounds of Lemma 7.5.
- **Checked now** (`anc/draft_check_second.py`, mpmath, 22 and 25 digits, 55 s). Section 6 at τ = 0.3 − 0.9i and −0.4 − 0.7i: Lemma 6.4 (a), (b) and the theta function of (c); Lemma 6.5 (i)–(iii) and its residues (iv); Corollary 6.6 with residues; (6.1) and the product and eta forms; Proposition 6.7 at two w; Theorem 6.1 against the integral; g₂ against η³ and N₂ against the period integral; **Theorem 6.3 with n₊ from the kernel integrals by quadrature**: all below 10⁻¹⁷ (residues, by a difference quotient: below 10⁻¹⁵). Section 7 at three u: (W), s^h in Weber's functions, s^h(R) = ρ₊s^h(P), Z(R) = Z(P), E(Z)s^h for two E: below 10⁻²³; X(i) = 64, s^h(i) = 0; the first coefficients of s^h and Z; Lemma 7.6 at four w (ratio to the lower bound between 2.09 and 3.10); Lemma 7.5 at 24 points (largest ratio to the bound 0.052).
- **Not tested numerically** (proved only): the 'only if' of Theorem 7.3 and Theorem 7.7 (b), (c), which are statements about all solutions.
- New reference [III] (Part III, for the period integral). The hard-coded 'Section 6/7' of stages 1, 2 are now \ref's; the overfull box on page 1 is gone.

## 6. The radius to R = +1, added to stage 3 (31 Dec 2026, 11:15 CET)

Mario asked why the true rate of W at R → +1 was only pointed at (addendum v71). It is now proved in the paper.

- **Proposition 7.8** (new): (a) W(R) = ρ₊·(−P;P²)∞𝔪(−P) + s₀(R) + R^{1/8}(−R;R²)∞N₂(u) and |N₂| ≤ 1 (= Lemma P35 (i), (iii) of v71); (b) W(e^{−ε}) = ¼ρ₊(1 + δ), |δ| ≤ C₀e^{−π²/ε} + (16/ε²)e^{−π²/(12ε)} + 4e^{−(π²/6 − ½)/ε} for 0 < ε ≤ 1; (c) W₁(e^{−ε})/ρ₊ → ¼ + E(0) for every solution (= Theorem 62 (f) of v71).
- **Different from v71:** Theorem 62 (b) there has |δ| ≤ C·e^{−1.1/ε}, from the sharp bound s₀ = O(ε^{−κ}e^{π²/(20ε)}) of Lemma P34. Here s₀ is bounded by the crude (4/ε²)e^{π²/(12ε)} (three lines, from the proof of Lemma 7.5), which gives every κ < π²/12 = 0.82 instead of 1.1. Lemma P34 is not needed. The statement of the paper is weaker than v71's and self-contained.
- **Remark 7.9 (a)** rewritten: the exponent 2 of Theorem 7.7 (a) cannot go below π²/6; solutions with E(0) = −¼ are smaller than W on the radius to +1 (W − ¼s^h = O(ε^{−2}e^{π²/(12ε)})), so **W is not the slowest solution at every boundary point**; it is singled out at the cusp 1. Still only pointed at, and said so: the exact rate π²/20 of W on the radius to −1 (Theorem 62 (a) of v71; it needs Lemma P34 and is not used).
- **Checked** (`anc/draft_check_second.py`, last block, 30 digits): (a) at two complex u (10⁻³¹); the integral 1/√2; at ε = 1, 0.5, 0.3, 0.2, 0.15: the formula for ρ₊, δ = −0.27, −0.017, 0.0014, 0.00021, 0.000011 (the bound of (b) is true but crude: it is above 1 for these ε), |s₀| at most 0.06 of its bound, and (W − ¼s^h)/ρ₊ → 0. W(0.95) = −1.64·10¹⁴, as in v67.

## 7. Stage 4 (31 Dec 2026, 11:38 CET)

Written: the abstract and the introduction; Section 8 (the names: Proposition 8.1 = Theorem 48 (1) of v64, given (AL) and (AR); 'What is known'; 'What was not found'); Section 9 (formalisation, computations, the literature search, concordance); 'Use of AI tools'; the bibliography (12 entries). Section 7 is now called 'All solutions, and their growth'.

**A finding of this stage: Theorem 4.1 is Hikami's theorem.** With Hikami's h₁(q) = Σ (−q;q)_{2n}qⁿ/(q;q²)²_{n+1}: **m(1, q², q) = −2q·h₁(q)** (30 digits at three q; check F6 of `zf6_series.py`; **verified, not proved**). Given this and Proposition 8.1, Hikami's Theorem 1 (19) (arXiv:math-ph/0604007) is the first form of Theorem 4.1 at τ = −iπ/α. The S18 report had compared (19) with Theorem 51 only. The paper says so in the introduction and in Section 8, with the reservation; a note is in `docs/addendum-v65.md`; **request L31** asks for the printed (14) of Hikami, the range of α, his method, and bibliographic data. Nothing in the proofs depends on the answer; the wording of two paragraphs and the bibliography may change.

**What the paper now says is known / not found** (Section 8, introduction):
- Known: Theorem 4.1 (Hikami, as above); Theorem 6.1 (it follows from McIntosh's second transformation formula, p. 285, which he takes from Andrews 1981, and Proposition 8.1: derived in Section 8, checks E1 to E3 of `zf6_integrals.py`); the shadow η³ (Kang–Swisher (4.2), (4.3)); the method of uniqueness by growth on the theta group (Costin–Dunne–Saraeb, order 3).
- Not found: s₀, 𝔱 and Theorem 3.1; the coboundary N = G(R) − M·G(P); a second-order function in a law continued to the other side; for the second order, all solutions and the rates.
- Not obtained: Andrews 1981, the Gordon–McIntosh survey; McIntosh 2018 not read. The second Costin–Dunne–Saraeb paper is cited by its arXiv number only, because `docs/library.md` and the L30 report give its title differently.

**A wording of Part V that Part VI corrects.** Part V (published, not changed) announces this part with 'the one of slowest growth'. By Proposition 7.8 that holds at the cusp 1 only; the introduction of Part VI says so in one sentence.

**Programs** (replace the three draft checks, which are removed):
- `anc/zf6_series.py`, 30 digits, 45 s, 92 checks: Sections 2, 3, the parts of Sections 4, 6, 7 without integrals, Section 8.
- `anc/zf6_integrals.py`, 22 digits, 55 s, 49 checks: everything with Mordell, kernel or state integrals, by quadrature; McIntosh's and Hikami's formulas as printed and in the notation of the paper.
- Logs `anc/run_log_zf6_*.txt`. Both were run from the unpacked ZIP without arguments; outputs identical to the logs except the time.

**Formalisation section:** the declarations are from `lean/lean-status.json`, the verdicts from `docs/lean-review.md` ('matches' for each; `N55.n55b_propositionM2` has no entry of its own and is named as not compared). Named differences: Lemma 3.3 (other proof), Lemma 6.4 (through Mordell's h; another theta function in (c)), Proposition 7.8 (b) (formal statement stronger, constants not named; the explicit inequality is not formal), the product form of g₂ and (8.1) not formal.

**Metadata:** `correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed` are false (Mario's); `humanUnderstanding` 'some' and the cross-list math.CA are proposals (Mario's). The provenance has no proofreading sentence yet.

**For the proofreader, where I would look first:** (1) Section 8 'What is known': the two reductions (McIntosh's formula to Theorem 6.1; Hikami's (19) to Theorem 4.1) and whether the wording claims too much or too little; (2) Proposition 7.8 and Remark 7.9 (a), written today and not in an addendum in this form; (3) Corollary 6.2, the constant 2e^{−πi/4}·¼ and the use of Lemma 4.3 of Part III; (4) the list of formal declarations against `lean/`; (5) the introduction against the theorems.

## 8. After the proofreading (31 Dec 2026, 17:00 CET)

Opus read `main.tex` at `353342a3` line by line, redid the computations by hand and tested the statements with its own code: **no mathematical error**. Its three points, all taken over:

1. Section 9: 'verdict matches in every case' now adds '(for Lemma P11 of v58 and Theorem 62 of v71, of the parts used here)', because those two entries of `docs/lean-review.md` read 'matches the stated part(s)'.
2. Section 8: the sentence on (8.1) now says that the proofreading session confirmed the identity with a program of its own at two further points. Status unchanged: verified, not proved.
3. The date line is `31 December 2026` (no DRAFT); the provenance in `hexagon-metadata.json` has the proofreading sentence.

Package: `main.tex` changed in these three places only; the two programs and their logs in the ZIP are byte-identical to those that were run from the unpacked ZIP in stage 4, so they were not run again. `grep -c 'Use of AI tools'` gives 1 in the folder and in the ZIP.

**L31 is not answered yet.** The paper says about (8.1): verified numerically, not proved, not compared with the Lambert-series form that Hikami prints. If the answer shows that (8.1) is his (14), two sentences (introduction and Section 8) and the bibliography entry [Hi] would be sharpened; no proof changes. Submitting before the answer means that such a change would be a version 2. The four declarations, `humanUnderstanding` and the cross-list are Mario's.

## 9. L31 taken over (31 Dec 2026, 17:34 CET) — after the proofreading

The research session read Hikami's paper from the page images (`psi_star/literature/l31-readings-2026-12-31.md`):

- **(8.1) is no longer an unproved identity.** Hikami's Theorem 1 defines h₁, h₂ by the Lerch-type sums (14), (15). (14) is −m(1, q², q)/(2q) term by term, with (−q;q)∞/(q;q)∞ = 1/j(q;q²); (15) minus the eta quotient is 2𝔪(q) by (2.4). His theorem is stated for Re α > 0, which is Im τ < 0 under τ = −iπ/α. **So the first formula of Theorem 4.1 is Hikami's Theorem 1, on the same domain, without a reservation and without Proposition 8.1.**
- His proof (contour integral of π/sin(πz) times the summand of h₁, α > 0 and continuation) is different from Section 4 (two functional equations, after Zwegers).

Changed in `main.tex` (all after Opus's proofreading; **not proofread**):
1. Theorem 4.1 has the attribution '[the first formula is Hikami's [Hi, Theorem 1]]' in its header.
2. Section 8, the paragraph on Theorem 4.1, rewritten: Hikami's formula with his h₂, his definitions (14), (15), (8.1) as the two rewritings, the domain, his method, and 'we found this agreement only when this section was written'. The sentence about the proofreading session's numerical confirmation of (8.1) went with the old paragraph (that confirmation is in the review file).
3. Introduction, 'What is new': 'The first formula of Theorem 4.1 is, in another notation, a theorem of Hikami, with a different proof' (the parenthesis about a numerical identity is gone).
4. Section 9: '(8.1) (which is not proved at all)' removed from the list of what is not formal; the computations paragraph (98 checks; (8.1) with h₁, h₂ as printed and as series); the literature search names L31.
5. Bibliography: [Hi] with Lett. Math. Phys. 75 (2006), 93–98; [HM] with pages 382–422; new [CDS2] with its title as printed.

Program: `anc/zf6_series.py` has checks F7, F8 (h₁, h₂ as printed in (14), (15)) and a new label for F6; 98 checks, all pass, run again from the unpacked ZIP. `zf6_integrals.py` unchanged. Metadata: the provenance says what was found, and that these changes were not proofread again; declarations still false.

Not located in print (L31, item 5): the Lambert series of φ(−q)² used in Proposition 8.1; the paper derives it from the partial fractions of 1/j, so nothing depends on it.

## 10. After the second proofreading pass (31 Dec 2026, 21:37 CET)

Opus read the whole diff since the first pass (introduction, header of Theorem 4.1, the paragraph of Section 8, Section 9, bibliography, program and log) and tested Hikami's (19) with his h₁, h₂ as printed at two complex α with Re α > 0: **no error**. Its one point is taken over: the provenance in `hexagon-metadata.json` now says that the changes after L31 were proofread in a second pass (it had said 'not proofread again'). `main.tex`, the programs, the logs and the ZIP are unchanged. Its second point (the label of (8.1) now covers two identities) needs no change.

