# Proofreading of `main.tex`, Sections 1 to 5 (Claude Opus 5.5, 23 Dec 2026)

This review covers `main.tex` as of commit `c10578e` (Sections 1 to 5, 18 pages). I read the whole text and redid the derivations by hand. Two scripts with my own code test the statements from the definitions in the text. They import nothing from `anc/`.

- `check_sections_1_4_opus.py`: 25 tests, all pass, about 6 minutes. Log: `run_log_opus.txt`.
- `check_section_5_opus.py`: 11 tests, all pass, about 1 second. Log: `run_log_section5_opus.txt`.

Equation and theorem numbers below are those of the compiled PDF.

## What was checked

**Sections 1 and 2.**

Algebraic and convention checks:
- The relation (2.9) holds for the formal sums. I checked it exactly on partial sums.
- The conversions to 1/Q in §2.5 are correct.
- The k = 1 statements after Definition 2.3 are correct.
- The recurrence of y_κ after Theorem 2.2 is correct.
- φ₃ = 1, ψ₁ = 1 and ψ₂ = 1 + x⁻¹ hold.
- A₁ = F₃ and B_{2k+1} = F₁ hold.
- The exponents of the two Hecke formulas after Theorem 2.7 are correct.

Tested numerically:
- **Theorem 2.6** follows from Definition 2.3 alone, for k ≤ 3 and all components, to Q¹⁸.
- **Theorem 2.7** follows for k = 1, 2.
- The k = 1 identities hold: 2F₂(1,1;q) = σ(q²) (as a limit of averaged partial sums) and F₄(1,1;q) = −σ*(−q).
- N⁻_{(0,1)} = σ(−Q) and N⁻_{(2,1)} = σ*(Q²).
- **Proposition 2.9 holds for k = 1**: N⁺_{(2,1)} = 2F₂ and N⁺_{(0,1)} = −F₄.

**Section 3.**
- Every display of Lemmas 3.2 to 3.4 is correct, apart from finding 1 below.
- (3.5) holds exactly in ℤ[q^{±1}, x^{±1}] for j ≤ 7, and (3.6) for m ≤ 8.
- The Pascal rule (3.7) holds for N ≤ 12.
- **Proposition 3.6 and Theorem 2.1 hold for k ≤ 3**, all ℓ and α, to q²².
- The orders (3.3) were redone by hand.
- In the proof of Theorem 2.1, the row-by-row description of the cone and the bookkeeping of the diagonal were redone by hand.

**Section 4.**
- Lemma 4.1 holds, including ord u_{−κ} ≥ κ for κ < 60.
- Lemma 4.2 holds exactly for k ≤ 3 and n ≤ 5, including the vanishing for μ − c ≤ n < μ.
- Lemma 4.3 holds: (4.4), integrality, and the lower bound.
- The summation by parts in the proof of Lemma 4.3 was redone by hand.
- The proof of Proposition 2.4 is correct.

**Section 5.**
- The recurrence of X_L(r,s) holds for every r in [−3, k + 2] and k ≤ 5.
- Lemma 5.2 holds by enumeration of paths, and so do its three forms (F), (B), (B′).
- Lemma 5.3 holds by direct enumeration of the cuttings, for all words up to length 7.
- Lemma 5.4 (i)–(iii) holds, with the bijection checked in both directions.
- Lemma 5.5 holds for both b, k ≤ 5 and N ≤ 11.
- **Proposition 5.6 holds for both formulas**, k ≤ 5, all ℓ, and s, κ ≤ 7 (842 non-zero cases). The control, with one term of the exponent dropped, fails as it should.
- Remark 5.7 (a): the formula for c is correct.
- The exponent algebra in the proof of Proposition 5.6 was redone by hand, for both b.
- Forms (F), (B), (B′): the reversal argument and the convention for the vertex 0 were checked.

## Findings

Items 1 to 4 are corrected in `main.tex`, and the PDF has been rebuilt. Items 5 to 11 are suggestions for the author.

1. **Lemma 3.2 (i), case j = −1 (error).** The display gives q^r/(1 − q^r); it should be 1/(1 − q^r).
   - The proof says 1/(1 − q^r), and Lemma 3.3 (g₋₁(x) = x) uses 1/(1 − q^r).
   - The printed form fails numerically for every r, and the corrected one holds.
   - Nothing downstream is affected.
2. **The date line was out of date.** It said that Sections 3 to 10 were not in the file. It now says that Sections 1 to 5 are written.
3. **The Bailey pair after Lemma 3.1.** The text said "(a_r, H_r(k,ℓ;1;q)), with both entries 0 at r = 0". But H₀(k,ℓ;1;q) is 1 for ℓ = k (and 0 otherwise), so the entry at r = 0 is *set* to 0, not equal to 0. Reworded.
4. **Remark 5.7 (b).** The text said that the relevant summands of Berkovich–Paule are "those in which the last of their summation indices is zero". It is m_ν = 0 (the quantity of their (3.6); see Lemma P368 of v271), and m_ν is not a summation index. Reworded.
5. **Proof of Proposition 2.4: the constant C′ is not needed.**
   - Q^t·u_t lies in ½ℤ[[Q]] for every t: for t ≥ 0 trivially, and for t < 0 by ord u_t ≥ −t.
   - So the bound needs only C, and the remark that t ≤ i is bounded above can go.
6. **Remark 3.7 (b): an unsupported claim.** The sentence "No single insertion of a power q^{in} into the series of F₁ gives a component" is stated without proof or check. Either support it (for example, "for k ≤ … by comparison of the first coefficients") or drop it.
7. **Notation in Section 3.** (q²)_{n+r} in (3.2) and in Lemma 3.2 (ii) means (q²; q)_{n+r}, by the convention of §2.1. Section 2.6 uses (q²; q²)_n throughout, so a reader may take (3.2) for (q²; q²). Writing (q²; q)_{n+r} there costs nothing.
8. **Introduction, §1.2, "the same on both sides".** The Laurent polynomial is the same one read at q and at 1/Q: compare −Σq^{−i(d−i)} with −ΣQ^{i(d−i)}. The wording at the end of §2.5 says this correctly; §1.2 could use it too.
9. **Introduction, §1.1: attribution.** Andrews–Dyson–Hickerson proved the arithmetic and Hecke-type statements for σ and σ*. The Maass form is Cohen's. "ADH and Cohen showed that … are the coefficients of one Maass form" credits ADH with Cohen's result. A small rewording fixes this.
10. **Broken PDF link.** pdfTeX reports that `theorem.2.9` is referenced but does not exist. The draft note at the start of Proposition 2.9 seems to swallow the hyperref anchor, so the link in the Plan does not work. Moving the `\todo` after the statement, or adding `\phantomsection`, should fix it. Also, the six hyperref "Token not allowed in a PDF string" warnings come from math in section titles; `\texorpdfstring` would remove them.
11. **Not checked by me.** Theorem 2.8 (Theorem E, the ω_r) and Proposition 2.9 for k ≥ 2. The draft notes (Gasper–Rahman (II.5), Cohen (8), the comparisons in Remark 5.7) are open as the notes say.

No gap was found in any proof of Sections 3 to 5.

## Follow-up (23 Dec 2026, evening, commit `e1d7dc2`): the suggestions, and Section 6

**Suggestions 5–10 are all carried out**, and I checked each change:
- C′ is removed from the proof of Proposition 2.4.
- The unsupported sentence of Remark 3.7 (b) is dropped.
- (q²; q) is now written out in Section 3.
- The introduction separates Andrews–Dyson–Hickerson from Cohen.
- The link to Proposition 2.9 works; the draft note now comes after the statement.
- `\texorpdfstring` is used in two section titles. One harmless hyperref warning remains.

**Section 6** (the matrix of the collapse, the moments, the product of two theta series, the folding; Lemmas 6.1–6.7, Proposition 6.3, Theorem 6.8, Corollary 6.9). I read all of it and redid the following by hand:
- the exponent completions in Lemmas 6.1, 6.2 (i) and 6.5 (the S(c) bookkeeping, the four residue classes of d mod 2K);
- the table of Lemma 6.7: the exponents, the cone, the correspondence and the signs;
- the order bounds that make each regrouping summable.

My script `check_section_6_opus.py` uses its own code and takes nothing from `anc/verify_rows.py`. It runs 10 tests, all pass, in about 3 minutes; log in `run_log_section6_opus.txt`.
- Lemma 6.1 holds for k ≤ 5.
- The symmetries (6.2) of X hold, and Lemma 6.2 (i)–(iv) holds for k ≤ 5.
- Lemma 6.4 (i)–(iii) holds, with Θ computed from its product.
- Lemma 6.5 holds coefficient by coefficient for k ≤ 4, and B_β has non-negative half-integer exponents.
- The second statement of Theorem 2.2 (quoted from [K1]) holds for κ ≤ 5.
- **Theorem 6.8 holds from the lattice values for k ≤ 3, all 1 ≤ r ≤ k + 1 and all ℓ.**
- **Lemma 6.7 (the folding) holds against the cone sums (2.4)** for k ≤ 4, all ℓ and 0 ≤ j ≤ k.

Proposition 6.3 for general α is not tested on its own. Its three special cases, together with Theorem 6.8, are Corollary 6.9, and that is tested as part of Theorem 2.6 in `check_sections_1_4_opus.py`.

**No gap. Two suggestions:**

12. **The letter s now has two meanings.** It is Q^{1/2} and also the summation index of Section 5 and of Lemma 6.1 ((r, s) with 1 ≤ s ≤ k). The proof of Proposition 6.3 has to say which is meant in each place. Calling Q^{1/2} something else (t, or r^{1/2} as in the addenda) would remove this.
13. **After Lemma 6.7.** "The quadratic form is ab + (a+b)²/(2p′), of discriminant 4pp′": the discriminant 4pp′ is that of 2p′ times the form, that is a² + 2(p′+1)ab + b². The form itself has discriminant p/p′. A small rewording fixes this.

## Follow-up (23 Dec 2026, evening, commit `62cdf3a`): Section 7, and the changes since `e1d7dc2`

**Changes since the last read.** These were all read and are all in order:
- suggestions 12 and 13 (Q^{1/2} is written out in Section 6; the discriminant sentence after Lemma 6.7);
- Remark 5.7 after reading requests L2 and L5. Part (a) now states the range of n; for b = 1, n = 0, ℓ < k, Warnaar's Theorem 5 does not apply, which agrees with H₀(k,ℓ;1;q) = 0 there. Part (b) now cites [AKP, Proposition 1] and [GIS, (3.5)];
- the draft note after Theorem 2.7, after reading request L3;
- the note at Proposition 2.9, after L6;
- the removed note on Gasper–Rahman (II.5), after L4.

The PDF builds without undefined references.

**Section 7** (the weights; Lemmas 7.1–7.3, 7.5–7.8, Proposition 7.4, and the proof of Theorem 2.6 for every component). I read all of it and redid the following by hand:
- the recurrence of ψ̃_m (the identity Q^r e_r = (1 − x/Q)e_r(x/Q) + (x/Q)e_r);
- the generating-function arguments for Lemma 7.2 (ii) and Lemma 7.5 (iii): the telescoping t_n − t_{n+1} and the polynomial identities;
- the inductions for W_m and W_j;
- Steps 1–3 of Lemma 7.7 (iii);
- the pairing argument and the bookkeeping in the proof of Theorem 2.6.

My script `check_section_7_opus.py` takes nothing from `anc/verify_weights.py`. It runs 23 tests, all pass, in about 40 s; log in `run_log_section7_opus.txt`. Ranges are given where the test does not cover everything:
- (7.1); Lemma 7.1 (i)–(iv).
- Lemma 7.2 (i), exactly for m ≤ 7, and (ii), ψ̃_m(1) = γ_m for m ≤ 9.
- Lemma 7.3 (i), exactly on random Laurent polynomials; Lemma 7.3 (ii) for m ≤ 5.
- Lemma 7.5 (i), exactly for j ≤ 6; (ii) for j ≤ 3; (iii).
- Lemma 7.6 (i)–(iii).
- Lemma 7.7 (i) and (ii).
- **Lemma 7.8 (i)–(iv) for k ≤ 4 and all ℓ, with (ii) against the cone sums (2.4).**
- The final bookkeeping: the alternating sum of θ_t, θ_j = [d ≥ 1], the second part, and Q^{d−1}γ_{d−1} = Σ_{i=1}^{d−1}Q^{i(d−i)}.

Lemma 7.7 (iii) is not tested on its own. With Lemma 7.8 it is the step between Proposition 6.3 and Theorem 2.6 for A_α, and Theorem 2.6 itself is tested from Definition 2.3 for k ≤ 3 in `check_sections_1_4_opus.py`.

**No gap.** One minor point (14): the letter M is now used three times:
- M[f] = Λ_−[τf] in Section 7;
- M = m + 1 in the proofs of Lemmas 6.5 and 7.7 (i);
- M as the level 4k + 3 in the note at Proposition 2.9.

Within each proof the meaning is clear, so this is cosmetic.

## Follow-up: Sections 8 and 9 (23 Dec 2026, evening, Claude Opus 5.5)

**Sections 8 and 9** (the second family: Lemmas 8.1, 8.2, Corollary 8.3, the rule (8.4); Theorem 9.1, Lemmas 9.2–9.4, Proposition 9.5, Lemma 9.6, Theorem 9.7, the proof of Theorem 2.7, Corollary 9.8). I read all of it and redid the following by hand:
- the two relations (8.1) and the symmetry splittings of Ω(2N) and Ω(2N − 1) in Lemma 8.2 (ii), with the choice of c_m and the check of the hypothesis of Lemma 8.1 (ii);
- the passage Q → −Q and the telescoping that gives σ(Q) at the end of Lemma 8.2 (ii);
- the bookkeeping of Lemma 8.2 (iii) (the count −2⌈κ/2⌉ + [κ odd] = −κ);
- in Lemma 9.2 (ii): the three factors of e_{m,j}, e_{m+1,j}, e_{m+2,j} in terms of ε_j, the formula for Φ_{j+1}, what (P1) and (P2) say after division, the telescoping, and the factor −Q^{−2}θ^{−2};
- the error terms in Lemma 9.4 (i) and the bijection of Lemma 9.4 (ii) (h odd, h < 2n or h > 2n);
- the order argument at the end of the proof of Theorem 9.1;
- the exponent, cone, one-to-one and sign paragraphs of Lemma 9.6 (|Y| = 2(m + 1) + p′ + 2p′b in both rows; x₀, y₀ for c = j and c = −j − 2);
- the proof of Theorem 2.7 from (8.4) and Theorem 9.7 at r = 1 and r = k + 1.

My script `check_sections_8_9_opus.py` takes nothing from `anc/verify_second.py`. It runs 20 tests, all pass, in about 75 s; log in `run_log_sections89_opus.txt`. Ranges are given where the test does not cover everything:
- (8.1) for |M| ≤ 10 and the closed form of Ω.
- Lemma 8.1 (i) for i ≤ 5; (ii) for two families c_m.
- Lemma 8.2 (i) for |j| ≤ 10; (ii) A₀ = −σ*(Q²), A₋₁ = −σ(−Q), with A_j computed from the definition (8.2); (iii) for κ ≤ 10.
- Corollary 8.3: Q^{−j}A_j/2 against the V_j of (2.11), |j| ≤ 10.
- γ̃_{n+1} = 1 + Qⁿγ̃_n and the double-sum form of L̃.
- Lemma 9.2 (i) from the constant-term definition of x̃_m (m ≤ 6) and (ii) (m ≤ 5); (P1) and (P2) exactly at 30 random rational points.
- Lemma 9.3 (i)–(iii) from the definitions, and **Theorem 9.1 for κ ≤ 7** (V₋κ from (2.11) against the constant terms).
- Lemma 9.4 (i), (ii) and Proposition 9.5.
- **Lemma 9.6 against the cone sums (2.4) with p = 2k + 2 for k ≤ 4, all ℓ, 0 ≤ j ≤ k.**
- **Theorem 9.7 from the lattice values V₋κ for k ≤ 3, all r and ℓ**, and Corollary 9.8.

Theorem 2.7 itself from the rule (2.11) was already tested for k = 1, 2 in `check_sections_1_4_opus.py` (test 8). So the rule (8.4) is covered from both ends but is not tested on its own.

**No gap.** Two minor points:
- (15) Letters are reused across the two sections. The proof of Lemma 8.2 (ii) has S(z), a_l and t_l. Section 9 has S(i), a^±(N) and a_κ. Each use is local, so this is cosmetic.
- (16) Section 2 says right after (2.11) that "these families are summable". The proof comes only in Section 8, after Corollary 8.3. A forward reference there would help.

## Follow-up: Section 10 (23 Dec 2026, evening, Claude Opus 5.5)

The edits for points 15 and 16 are read: the letters in the proof of Lemma 8.2 (ii) are now g, d_l and g_l, and a forward reference follows (2.11). Both are fine.

**Section 10** (the rule of T_r, Lemma 10.1, Lemma 10.2, the proof of Theorem 2.8, Remark 10.3, the proof of Proposition 2.9). I read all of it and redid the following by hand:
- the exponent t² in Lemma 10.1 (i);
- the coefficient bookkeeping and the Gaussian-binomial identity in Lemma 10.1 (ii);
- in Lemma 10.1 (iii): the functional equation of Ψ(x, y) from (ii), the factors at x = Q^{−i}, the telescoping T_n(y) − QyT_{n−1}(Qy) = t_n − t_{n+1}, T₀ + t₁ = 1/(1 − y), and the equation for Σγ̃_r y^{r−1};
- Lemma 10.2 (i) from (10.3), and the recurrence of c_r in (ii) with c₀ = c₁ = 0;
- the proof of Theorem 2.8:
  - the factor q^{1−r} against Theorem 9.7;
  - in the second part, that only i = r − ℓ contributes and that its value is γ̃_{r−ℓ}: b_β(ℓ − 1) − b_β(−ℓ − 1) = 2b_β(ℓ − 1), and the exponents add up to (ℓ − 1)/2;
  - the case k = 1;
- in Proposition 2.9:
  - the quadratic form;
  - e^{2πiB(λ, b)};
  - the two cones and the signs of Q on them;
  - no point on an edge, and Q ≠ 0;
  - γ_M on a, a*, b, b*;
  - a₁ ± a₂ not integral;
  - λ ↦ λ*;
  - the exponents and the cones in the rewriting of the two sums of [BLR, Prop. 3.2].

**Not checked by me:** what the proof quotes from [BLR, §3.1] and the proof of [BLR, Thm 1.2]: the vectors c₁, c₂, the weights of Zwegers' two sums, and 2Φ̂ = Φ_{a,b} + Φ_{a*,b*}. The local research session read those pages (L6, L7), and I take its reading.

My script `check_section_10_opus.py` takes nothing from `anc/verify_second.py`. It runs 14 tests, all pass, in about 30 s; log in `run_log_section10_opus.txt`. Ranges are given where the test does not cover everything:
- Lemma 10.1:
  - (i), with ω_r of Section 2 at q = 1/Q, exact for r ≤ 12;
  - (ii), exact for r ≤ 11;
  - (iii) for r ≤ 14;
  - the examples ω̃₂, ω̃₃ and ω₂^∨ = (1 + Q)x.
- (10.3) and Lemma 10.2 (i) on random Laurent polynomials, with the V_j of (2.11).
- Lemma 10.2 (ii) for r ≤ 6, with f = H_κ (κ ≤ 4) and two other f. τ, 𝒰_r and Γ̃_r are built from the definitions of Section 7.
- **Theorem 2.8 from the definition of the rule** (the sum over the tuples of Λ₂[ω_r^∨R_n]) **for k ≤ 3, all ℓ and r ≤ k + 1**, against the cone sums.
- Remark 10.3:
  - (a) for k ≤ 2;
  - (c): r = k + 2 also holds for k ≤ 3 and all ℓ;
  - (c) for k = 1: the left side minus the right side is Q at r = 4 and Q² + Q³ at r = 5, as stated.
- Proposition 2.9:
  - the two quoted sums of [BLR, Prop. 3.2] are N⁺_{(2k,β)} and N⁺_{(0,β)} for k ≤ 4;
  - the vector and lattice arithmetic of the proof for k ≤ 4 and every pair (α, β).

**No gap.** Two cosmetic points:
- (17) In the proof of Lemma 10.1 (iii) the auxiliary series are called T(y) and T_n(y), in a section whose subject is the series T_r(k, ℓ). The names are taken over from the proof of Lemma 7.2 (ii), where they caused no clash. Another letter here would avoid the clash.
- (18) In Section 10, M₂[f] (after M[f] of Section 7) and the level M = 4k + 3 in the proof of Proposition 2.9 sit a few paragraphs apart. This is the case of point 14 again.

## Follow-up: Section 11 and the section on AI tools (23 Dec 2026, evening, Claude Opus 5.5)

Section 11 states facts about the repository rather than proofs, so I checked those facts against the repository.

- **Formalisation:**
  - Lean version 4.36.0 agrees with `lean/lean-toolchain`.
  - All sixteen declarations named exist in the files named, and `lean/lean-status.json` lists each one as proved.
  - The tags agree with the results named. `V128.theorem113_closed` is tagged Theorem 113 of v105, which is Proposition 3.x (prop:hecke). `RS.theorem208_rows` states Theorem 208 of v198, which is Theorem 9.7.
  - The list of what is not formalised agrees with `docs/lean-review.md`.
- **Computations:**
  - There are seven programs, and they import nothing beyond the standard library (fractions, functools, itertools, sys, os, ast).
  - Each program has its log, and every log reports no failure.
  - The ranges stated for `verify_second.py` agree with its log.
  - The repository's tests to Q³⁰⁰ and Q¹⁰⁰ are Observation M15 of v105, which is Theorem 2.6 from the rule.
- **Concordance:** I looked up every label in its addendum. One correction, made in the text: Lemma P140 is in v152, not v153. The text had "Lemmas P140 to P144, Theorem 148 and Corollary 28 (v153)"; v153 itself cites "Lemma P140 of v152". I also made the place of Lemmas P220–P223 precise: P220 to P222 are in v202 and P223 is in v203. All other labels are where the text says. PDF rebuilt (44 pages, no undefined references).
- **Use of AI tools:** fine.
- **The note after Theorem 2.7, now text:** it agrees with the reading L3. It doesn't say that our formula follows from Cohen's (8).
