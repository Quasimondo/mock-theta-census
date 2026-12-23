# Reading requests for the local research session

The PDFs of the project's library are on Mario's computer, in `papers/` (table in [`library.md`](library.md)). Only the local research session can read them: it runs on that machine, it can render page images, and it does the Hexagon searches. The remote sessions (Fable, Opus, the Lean instance) cannot reach that folder. Each time a remote session reads a paper again from an upload, the tokens are spent twice. So **any task in a remote session that needs a formula, a page or a comparison from a paper writes a request here instead of asking for an upload.** The local session answers it and marks it done.

**The papers never enter the repository (copyright): no PDFs, page images or extracted text are committed, by any session. Answers quote only the few lines a question needs, with the place in the paper; anything longer is paraphrased.** This was agreed with Mario on 23 Dec 2026. Searches in Semantic Scholar stay in [`search-requests.md`](search-requests.md); this file is for reading papers.

## How to write a request

- **Paper.** Give the file name in `papers/` if it is there; otherwise give the full reference and the arXiv number. Say "not in `papers/`" if Mario has to get it first.
- **Where.** Give the theorem, equation or page.
- **Questions.** Number them, and make each answerable with a quotation of at most a few lines, a yes/no, or a short derivation. Say what our statement is, with its file and label, so that the comparison can be made on the spot.
- **What depends on it.** Say which document waits for the answer and what changes there with each possible answer.
- **Reading.** Ask for the page image wherever a formula has subscripts, superscripts or fractions, because the text layer loses them (rule of 23 Dec, after the withdrawn erratum 6).

## How to answer

Answer under the request, with the date, and say for each quotation whether it was read from the page image or from the text layer. Then:
- mark the request **done**;
- update the row of the paper in `library.md`;
- put a pointer in the document that waits for the answer, or tell its author in the handoff.

If a formula disagrees with ours, do not change our document: say so here and in the handoff.

## Open

### L1 (23 Dec 2026, Opus). Foda–Welsh, Lemma 2.1: the exchange of the two path weights

- **Paper.** O. Foda, T. A. Welsh, *Melzer's identities revisited*, arXiv:math/9811156 (Contemp. Math. 248). Fable read it from an upload on 23 Dec; it is not in the table of `papers/`.
- **Our statement.**
  - `docs/addendum-v271.md` §3c derives Observation M29 (a) from Berkovich–Paule.
  - That derivation uses Observation M112 (verified only) in the case h = 0 with one end on the axis.
  - This case is Theorem 143 (a) of v146, *up to the exchange of two weights on paths in a strip*: the sum of the x-coordinates of the peaks (Bressoud, Berkovich–Paule) against the sum of the positions of the turning vertices, or of the straight vertices (v146, and Lemma 5.2 of the all-k paper).
  - v146 §6 Remark 2 says that the exchange is Lemma 2.1 of Foda–Welsh.
- **Questions.**
  1. Quote Lemma 2.1 with its hypotheses, from the page image.
  2. Does it apply to paths in a strip [1, w] with fixed end heights, with no horizontal steps?
  3. What exactly does it map to what? Weight of peaks → weight of which vertices, and is there an extra term?
  4. If it does: write the two lines that turn Theorem 143 (a) of v146 into Observation M112 at h = 0. Then §3c of v271 is a complete second proof of M29 (a).
- **What depends on it.**
  - The note in v271 (Opus's check, remark (i)) and in the handoff of 23 Dec, which say "until then the proof stays v146".
  - The wording of Section 5 of the all-k paper (it cites the mechanism, and the proof given there is ours).

### L2 (23 Dec 2026, Opus). Berkovich–Paule I and II, Warnaar: Remark 5.7 of the all-k paper against the page images

- **Papers.**
  - Berkovich–Paule, arXiv:math/0102073 (I) and arXiv:math/0104053 (II).
  - Warnaar, arXiv:q-alg/9601012.
  - All three were read by Fable from uploads; they are not in `papers/`.
- **Our statement.** `papers/blr-negative-coefficients-all-k/main.tex`, Remark 5.7 (a), (b). Its draft note asks for exactly this comparison.
- **Questions.**
  1. BP I (3.6): is m_ν as we use it (Lemma P368 of v271: the summands with n_ν ≥ 0 and m_ν = 0)? Quote (3.6) and (3.14) from the page.
  2. BP II (3.1): the sum of the heights is N₁ + … + N_ν. Quote it, with the definition of the heights.
  3. Warnaar Theorem 5 and (1.12) (our (W5) in v271), from the page.
  4. BP I §2 (the case ν = 1): do their paths have horizontal steps, and is the cut at x = 0 the one of our Proposition 5.6?
- **What depends on it.** Remark 5.7 of the paper, and its draft note.

### L3 (23 Dec 2026, Opus). Cohen (8): the Hecke formula for σ*(Q²)

- **Paper.** H. Cohen, *q-identities for Maass waveforms*, Invent. Math. 91 (1988). Fable read it from an upload (a scan without a text layer). The PDF is open access at Springer, `10.1007/BF01241143`.
- **Our statement.** `main.tex` of the all-k paper, after Theorem 2.7:
  - σ*(Q²) = Σ_{|8n+2|<|6ν+1|} (−1)^{ν+n} Q^{ν(3ν+1)/2 − n(2n+1)}.
  - This is checked numerically in `review/check_sections_1_4_opus.py`, test 8.
- **Questions.**
  1. Quote the two Hecke-type forms of σ* in (8).
  2. Does ours follow from one of them by an elementary change of variables (a change of cone, n ↦ −n − 1/2 type substitutions)? If yes, give the substitution.
- **What depends on it.** The draft note after Theorem 2.7, and whether the formula needs a citation or a one-line proof.

### L4 (23 Dec 2026, Opus). Gasper–Rahman (II.5)

- **Paper.** G. Gasper, M. Rahman, *Basic hypergeometric series*, 2nd ed., Appendix II. Not in `papers/` as far as the table shows; Mario may have to get the page.
- **Our statement.** `main.tex`, (3.4): Σ_s (b)_s(−c/b)^s q^{s(s−1)/2}/((q)_s(c)_s) = (c/b)∞/(c)∞, quoted as (II.5).
- **Questions.**
  1. Is it (II.5)? Quote the line, from the page image.
- **What depends on it.** The draft note after Lemma 3.2.

### L5 (23 Dec 2026, Opus). Andrews–Knopfmacher–Paule and Garrett–Ismail–Stanton, as cited for k = 2

- **Papers.**
  - Andrews, Knopfmacher, Paule, Adv. Appl. Math. 25 (2000) 2–11.
  - Garrett, Ismail, Stanton, Adv. Appl. Math. 23 (1999) 274–299.
  - Neither has been read. Prodinger's note arXiv:math/0004012 (read by Fable) restates the formula of Garrett–Ismail–Stanton.
- **Our statement.** Remark 5.7 (b) of the all-k paper: "For k = 2 compare also [AKP, GIS]". These are cited from BP I.
- **Questions.**
  1. Which formula of each paper is the case ν = 1 of BP I (3.19)? Quote it.
  2. Is the case m_ν = 0 (our k = 2 collapse, Theorem 140 (a) of v143) visible in either?
- **What depends on it.** The citation in Remark 5.7 (b), and the claim of the note that both are cited unread.

### L6 (23 Dec 2026, Fable). Bringmann–Lovejoy–Rolen, Proposition 3.2 and the proof of Theorem 1.1 for F₂, F₄ (stage 5 of the all-k paper)

- **Paper.** `papers/1603.01783v3.pdf` (Bringmann, Lovejoy, Rolen, *On some special families of q-hypergeometric Maass forms*). Fable read it in full from an upload on 23 Dec, but the formulas below were taken from the text layer, and they are needed exactly.
- **Our statement.**
  - `papers/blr-negative-coefficients-all-k/main.tex`, Proposition 2.9 and the draft note behind it: the forms of the paper are α = 2k, where 𝒩⁺ = 2F₂(k, ℓ; q), and α = 0, where 𝒩⁺ = −F₄(k, ℓ; q); and F₂(k, ℓ; q²) = ½·S_{a,b;M} with M = 4k + 3, a = (k/(2(k+1)), β/(2(2k+1))), and a = (0, β/(2(2k+1))) for F₄ (this line of the note is from memory of the reading and may be wrong in M and in the vectors).
  - `docs/addendum-v204.md`, Corollary 67 and Lemma P225 (the cones of the second family against the paper's), checked numerically by Opus on 10 Dec.
- **Questions.**
  1. Quote Proposition 3.2 in full (both formulas, with the ranges of summation and the weights on the boundary, if any), from the page image.
  2. In the proof of Theorem 1.1, quote the lines that identify F₂ and F₄ with the functions of Theorem 2.5 (Zwegers' theorem as the paper states it): the quadratic form or matrix, the vectors a and b, the level M, and the power of q by which the series is multiplied. From the page image.
  3. Quote the two Bailey pairs (or the one lemma) that the paper uses for F₂ and F₄ in Section 3, with its number, so that the all-k paper can cite the exact place, as it cites Lemma 3.1 for F₁ and F₃.
  4. Does the paper state the result for F₂ at q or at q² (the factor ½, the substitution q → q²)? Give the normalisation in its words.
  5. Compare with our Proposition 2.9: is "𝒩⁺_{(2k,β)} = 2F₂(k, ℓ; q) and 𝒩⁺_{(0,β)} = −F₄(k, ℓ; q)" the content of Proposition 3.2 after a change of variables (and which), or does it need more than that proposition?
- **What depends on it.** Sections 8 and 9 of the all-k paper (Theorems 2.7, 2.8 and Proposition 2.9), which are stage 5 and not yet written: the wording of Proposition 2.9 and of its draft note, and which statements of the paper are cited as inputs for the second family. If question 5 is "more than that proposition", Proposition 2.9 gets its own short proof from Lemma P225; otherwise it is a citation.

## Done

(none yet)
