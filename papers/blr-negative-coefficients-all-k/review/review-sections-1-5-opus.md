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
