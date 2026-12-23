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

### L1 — **done 23 Dec 2026 (answer below)** — (23 Dec 2026, Opus). Foda–Welsh, Lemma 2.1: the exchange of the two path weights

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

- **Answer (23 Dec 2026, research session, Claude Opus 5.5).** The file is `papers/9811156v1.pdf`, which is local now. Pages 4–8 were read **from the page images** (200 dpi). Everything below was checked by computation with the definitions as printed: `psi_star/literature/check_foda_welsh_image.py` (two parts, `fw` and `ours`, under a minute each; all pass except the sign of (3), see 5).
  1. **Lemma 2.1 (p. 7), as printed:** "(8) x^{p′}_L(a, b, c; q) = q^{¼L(L+1)} X^{p′}_L(a, b, c; q^{−1})."
     - The lemma states no hypotheses of its own. They are those of the definition of 𝒫^{p′}_{a,b,c}(L) (p. 5): "1 ≤ a, b, c ≤ p′ − 1 with c = b ± 1 and L ≥ 0 is such that L + a − b is even". Paths are h₀ = a, …, h_L = b, h_{L+1} = c, with NE and SE steps in [1, p′ − 1].
     - Weights (p. 5–6): wt^III(h) = Σ_{i=1}^{L} i·c^III(h_{i−1}, h_i, h_{i+1}), with c^III = ½ at the two straight vertices and 0 at the two turning vertices (1). wt^II is the same with the values exchanged, ½ at the peak and at the valley (6). X = Σ q^{wt^III} (2), x = Σ q^{wt^II} (7).
     - Proof as printed: "for each i, one of c^II(h_{i−1}, h_i, h_{i+1}) and c^III(h_{i−1}, h_i, h_{i+1}) is 1/2 and the other is 0", so wt^II + wt^III = Σ i/2 = L(L+1)/4.
     - Verified: p′ ≤ 7, L ≤ 10, all a, b, c, 670 cases.
  2. **Does it apply to our paths?** Yes, to paths in a strip [1, w] (p′ = w + 1) with fixed end heights and steps ±1. There are two conditions of form:
     - one must fix an extra point c = b ± 1, because vertex L is weighted and judged with c;
     - vertex 0 is never weighted (the sum starts at i = 1).
  3. **What it maps.**
     - It maps ½ × (sum of the positions of the turning vertices, peaks and valleys alike) to ½ × (sum of the positions of the straight vertices). The only extra term is q^{L(L+1)/4}: it is the complement within 1, …, L.
     - **It does not involve Bressoud's weight**, which is the full position of the peaks alone, without valleys and without ½. Their other reweighting, (9)–(10) with Lemma 2.3, puts x at peaks and y at valleys, which is not Bressoud's either.
     - So the wording "the exchange of the two weights (peaks against straight vertices, Lemma 2.1 of Foda and Welsh)" in v271 (remark (i) of the check, and "Where they come from" in §3c) is not literally right. One more step is needed, a summation by parts, and that step is not in Lemma 2.1. Both missing lines are this step:
  4. **The two lines.** Steps s_v = ±1, peaks P and valleys V.
     - (A) **Theorem 143 (a) of v146 → the path form used in §3c.**
       - Let g be a word of N steps in [1, k] from ℓ to 1, with the conventions of v146: vertex 0 is judged after a virtual down-step s₀ = −1, and the last vertex is not judged.
       - Let p be g reversed and lowered by 1. This is a Bressoud path without horizontal steps from (0, 0) to (N, ℓ − 1) in [0, ν], ν = k − 1. A peak of p at x is a turning vertex v = N − x of g with g_v = U, g_{v+1} = D. Since g ends with D, p has n(g) peaks.
       - Summation by parts gives Σ_{v=0}^{N−1} v(s_v − s_{v+1})/2 = Σ_P v − Σ_V v = ½(Σ_{v=1}^{N} s_v − N s_N) = (N + 1 − ℓ)/2. With Σ_P v + Σ_V v = W(g), Bressoud's weight is **w(p) = N·n(g) − W(g)/2 − (N + 1 − ℓ)/4** (verified: k ≤ 6, N ≤ 12, all ℓ, 1617 paths).
       - Hence Σ_m Q^{−sm}Φ(m, N) = Q^{−(N−ℓ+1)/4}Σ_g Q^{W(g)/2 − s·n(g)} = Q^{−(c−ℓ+1)/2}·Σ_p (1/Q)^{w(p) − κ·(number of peaks of p)} = Q^{−(c−ℓ+1)/2}·D_{−κ,s}(0, ℓ − 1; 1/Q), with c = N = s + κ.
       - With the cut identity of §3c, D_{−κ,s}(0, ℓ − 1) = Σ_h D_{0,κ}(h, 0; 1/q)·D_{0,s}(h, ℓ − 1; q) at q = 1/Q, and (T) of v146 this is **Observation M113 (b)**. Verified from the path side of Theorem 143 (a) against D by enumeration: k ≤ 5, all ℓ, s, κ ≤ 6, 627 cases.
     - (B) **Lemma P120 of v146 → Observation M113 (a).**
       - Let p go from (0, h) to (L, a) in [0, ν], and g = p + 1 with the tail U of Lemma P120 (r = a + 1, ρ = h + 1).
       - Then Σ_{u=1}^{L} u(s_u − s_{u+1})/2 = ½((r − ρ) − L) with s_{L+1} = +1, and Σ_P u + Σ_V u = L(L+1)/2 − S(g). Vertex L is never a peak with the tail U.
       - So **w(p) = (L² + r − ρ)/4 − S(g)/2** and D_{0,L}(h, a; q) = q^{(L²+r−ρ)/4}Y_L(r, ρ; 1/q) = q^{(L²−(a−h)²)/4}X_L(a + 1, h + 1; 1/q). This is M113 (a) (verified: k ≤ 6, L ≤ 12, all h, a, 525 cases). This line is the exchange of Lemma 2.1 (S against the turning vertices) plus the summation by parts.
     - **What this makes of §3c.**
       - With (A) and (B), §3c is a complete proof of M29 (a): Theorem 143 (a), (A), the cut, (B), and the exponent computation of §3c.
       - **Caution:** this route no longer goes through Observation M112 or Lemma P368, and it starts from Theorem 143 (a). It is therefore **not independent of v146**: it is v146's proof of (b) (cut at the vertex s), written in Bressoud's peak weight instead of the straight-vertex weight.
       - A proof of M29 (a) that is independent of v146 would still need Observation M112 itself, from the side of the sums F̃ of Berkovich and Paule (Bressoud's bijection, *In the land of OZ*, not read).
       - M112 (b) at h = 0, s = ν, b = k − ℓ follows from Lemma P368 together with (A) and Theorem 143 (a). That is again a consequence of v146, not a second route.
       - So the sentence "until then the proof stays v146" can become: "§3c, completed by (A) and (B) above, is v146's argument in the language of Berkovich and Paule; the proof is v146 either way".
  5. **Side finding (not asked; from the page image, p. 6): the sign in (3).**
     - Printed: "(3) X^{p′}_L(a, b, c) = q^{−¼(a−b)(a−c)}χ^{p′−1,p′}_{a,b,c}(L)", with χ given by (4) as printed: r = (b + c − 1)/2, first sum q^{λ((p′−1)(λp′−a)+p′r)}[L; (L+a−b)/2 − p′λ], second −q^{(λp′−λ+r)(λp′+a)}[L; (L+a−b)/2 − p′λ − a].
     - With their own (1), (2), (4) as printed, (3) holds **only with the sign +**: 670 cases, all pass. With the printed sign − it fails in 306 of 670, exactly those with (a − b)(a − c) ≠ 0.
     - Their own Lemma 2.4 (p. 8), which they derive from (3) with Lemmas 2.1 and 2.3, **holds as printed** in all 670 cases. It is consistent only with the + sign. Lemma 2.3 (11) also holds as printed (670).
     - So the minus sign in (3) is a misprint inside the paper (its own later lemma uses the other sign), not a different convention. This confirms, now from the page images, what v146 (comparison of 6 Dec, item (ii)) said from the text layer.
     - It is not in `docs/errata.md`. Whether it is worth reporting (an arXiv v1 of 1998, a formula quoted from Andrews–Baxter–Forrester) is Fable's and Mario's call.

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

### L6 — **done 23 Dec 2026 (answer below)** — (23 Dec 2026, Fable). Bringmann–Lovejoy–Rolen, Proposition 3.2 and the proof of Theorem 1.1 for F₂, F₄ (stage 5 of the all-k paper)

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

- **Answer (23 Dec 2026, research session, Claude Opus 5.5).** Everything below was read **from the page images** of `papers/1603.01783v3.pdf` (220 dpi; pp. 2–4, 8–11, 13–17), not from the text layer. Each formula was then checked by computation: `psi_star/literature/check_blr_prop32_image.py` (exact series to q⁹⁰; run with `k1`, `k2`, `k3`, `rest` in parallel, about a minute; all pass).
  1. **Proposition 3.2 (p. 15), eq. (3.8)**, the two lines asked for, as printed:
     - F₂(k, ℓ; q) = ½ Σ_{n≥0} Σ_{|ν|≤n} (−1)^{n+ν} q^{(k+1)n² + kn − ½((2k+1)ν² + (2k−(2ℓ−1))ν)} (1 − q^{2n+1}),
     - F₄(k, ℓ; q) = −2 Σ_{n≥1} Σ_{ν=−n}^{n−1} (−1)^{n+ν} q^{(k+1)n² − ½((2k+1)ν² + (2k−(2ℓ−1))ν)}.
     - No weights on any boundary; the ranges are exactly as written. Note 2k − (2ℓ − 1) = β.
     - The F₁ line is the F₂ line with the extra exponent \binom{n+1}{2} and no ½. The F₃ line is −Σ_{n≥1} Σ_{ν=−n}^{n−1} (−1)^{n+ν} q^{(k+1)n² + \binom{n}{2} − ½(…)} (1 + qⁿ).
     - Proof as printed: "The first two identities follow upon using the Bailey pair in (3.1) and (3.2) in equations (2.2) and (2.3), while the second two use (3.3) and (3.4) in equations (2.4) and (2.5)."
     - Checks: (3.8) for F₄ equals the definition (1.4) for k ≤ 3, all ℓ. (3.8) for F₁ equals (1.4) for k ≤ 3, as a control. At k = 1, 2F₂ from (3.8) = σ(q²) and F₄ from (3.8) = −σ*(−q), which are BLR (1.5), (1.6). (F₂ itself has no formal q-expansion from (1.4), so it is checked through k = 1 and question 5.)
  2. **Proof of Theorem 1.1 (pp. 16–17).** The data are given in the words of the paper.
     - *F₂:* "In the case of F₂, we find in the same manner that F₂(k, ℓ; q²) is equal (up to a rational power of q) to ½ S_{a,b;M}, where M = 4k + 3, a = (k/(2(k+1)), (2k−2ℓ+1)/(2(2k+1)))ᵀ, and b = (1/(8(k+1)), 1/(4(2k+1)))ᵀ." Then γ_M a + (2ℓ−4k−1)(1,1)ᵀ = a*, γ_M a* + (2ℓ−1)(1,1)ᵀ = a, γ_M b − (1,1)ᵀ = b*, γ_M b* = b, 0 < a₁ ± a₂ < 1, and B(a, (−1,−1)ᵀ) = −2ℓ + 1.
     - *F₄ (p. 17):* "Finally, for F₄, we have M = 4k + 3, a = (0, (2k−2ℓ+1)/(2(2k+1)))ᵀ, b = (1/(8(k+1)), 1/(4(2k+1)))ᵀ". Also 0 < a₁ + a₂ < 1, −1 < a₁ − a₂ < 0, γ_M a + (2ℓ−2k−1)(1,1)ᵀ = a, γ_M b* = b, γ_M b − (1,1)ᵀ = b*, and B(a, (−1,−1)ᵀ) = 2k − 2ℓ + 1. **For F₄ the paper states no factor and no power of q.**
     - The quadratic form is that of (1.14) and §3.1: Q(x, y) = ½((M+1)x² − (M−1)y²), A = diag(M+1, 1−M), and S_{a,b;M} = (Σ_{n±ν ≥ −⌊a₁±a₂⌋} + Σ_{n±ν < −⌊a₁±a₂⌋}) e((M+1)b₁n − (M−1)b₂ν) q^{½((M+1)(n+a₁)² − (M−1)(ν+a₂)²)}.
     - With these b the character is e(n/2 − ν/2), i.e. the sign (−1)^{n+ν}.
     - So the draft note's line from memory, "F₂(k, ℓ; q²) = ½S_{a,b;M} with M = 4k + 3, a = (k/(2(k+1)), β/(2(2k+1))), and a = (0, β/(2(2k+1))) for F₄", **is right in M and in both vectors**. It only lacks b and the "up to a rational power of q".
     - Our check: the exponent of S equals (summand exponent of (3.8) at q²) + 2c, with 2c = 2(α²/(8p) − β²/(8p′)) of the all-k paper (p = 2k + 2, p′ = 2k + 1, α = 2k for F₂, α = 0 for F₄). This holds for k ≤ 5 and all ℓ. **The rational power is therefore q^{2c}.**
  3. **The Bailey pairs.** There are no separate pairs for F₂ and F₄. Lemma 3.1 (p. 14) is the only lemma, and Proposition 3.2 uses it for all four series:
     - F₁, F₂ use the pair relative to q, (3.3) α_n = ((1 − q^{2n+1})/(1 − q)) q^{(k+1)n²+kn} Σ_{ν=−n}^{n} (−1)^ν q^{−½(2k+1)ν² − ½(2k−(2ℓ−1))ν} and (3.4) β_n = H_n(k, ℓ; 0; q).
     - F₃, F₄ use the pair relative to 1, (3.1) and (3.2) β_n = H_n(k, ℓ; 1; q)·χ_{n≠0}.
     - **Wording of the proof of Proposition 3.2 (checked against Lemma 2.1, p. 6, from the image).** The sentence pairs each Bailey pair with the right limit of Bailey's lemma:
       - (3.1), (3.2) are relative to 1 and go into (2.2), (2.3), which are Lemma 2.1 for pairs relative to 1. Their left sides are Σ(−1)ⁿ(q)_{n−1}q^{\binom{n+1}{2}}β_n (the F₃ shape) and Σ(q²; q²)_{n−1}(−q)ⁿβ_n (the F₄ shape).
       - (3.3), (3.4) are relative to q and go into (2.4), (2.5), the F₁ and F₂ shapes.
       - Only the words 'the first two identities' / 'the second two' are reversed against the order F₁, F₂, F₃, F₄ of (3.8). **This is an ordering slip in one sentence, with no mathematical content. Not an erratum; nothing to report.**
     - Lemma 2.1 (p. 6), for the record: (2.3) Σ_{n≥1}(q²; q²)_{n−1}(−q)ⁿβ_n = Σ_{n≥1}((−q)ⁿ/(1 − q^{2n}))α_n, and (2.5) Σ_{n≥0}(q²; q²)_n(−1)ⁿβ_n = ((1 − q)/2)Σ_{n≥0}(−1)ⁿα_n. Proof: a = 1, d/dρ₁ at ρ₁ = 1, ρ₂ → ∞ or ρ₂ = −1; a = q, ρ₁ = q, ρ₂ → ∞ or ρ₂ = −q.
     - The all-k paper can cite "[BLR, Lemma 3.1, (3.1)–(3.2)]" for F₄ and "(3.3)–(3.4)" for F₂, as it does now for F₃, F₁.
  4. **Normalisation.**
     - Theorem 1.1 (p. 4), in its words: "there exists a Maass cusp form G_{j,k,ℓ} with eigenvalue 1/4 for some congruence subgroup of SL₂(ℤ), such that G⁺_{j,k,ℓ}(τ) = q^α F_j(k, ℓ; q^d) for some α ∈ ℚ, where d = 1 if j ∈ {1, 3} and d = 2 if j ∈ {2, 4}".
     - So the statement is at q², with an unspecified power q^α. The factor ½ appears only in the proof, for F₂: "F₂(k, ℓ; q²) is equal (up to a rational power of q) to ½S_{a,b;M}".
     - The definition (1.4) (p. 2) has F₂ = Σ_{n≥0} (q²; q²)_n (−1)ⁿ H_n(k, ℓ; 0; q) and F₄ = Σ_{n≥1} (−1)_n (q)_{n−1} (−q)ⁿ H_n(k, ℓ; 1; q). Footnote 1: "F₂(k, ℓ; q) has a convergence issue, which we overcome by averaging over the even and odd partial sums with respect to n."
  5. **Comparison with Proposition 2.9: an elementary change of variables, nothing more.**
     - *F₂:* split (3.8) at (1 − q^{2n+1}) and put n ↦ −n − 1 in the second half. This is what BLR do for F₁ on p. 16. The exponent (k+1)n² + kn is invariant and the sign comes out as (−1)^{n+ν}. Hence 2F₂ = Σ over {n ≥ |ν|} ∪ {n ≤ −1 − |ν|} of (−1)^{n+ν} q^{(k+1)n² + kn − ½((2k+1)ν² + βν)}.
       - With X = 4(k+1)n + 2k and Y = 2(2k+1)ν + β: X²/(8p) − Y²/(8p′) − c is exactly this exponent.
       - p′|X| > p|Y| ⇔ |n + a₁| > |ν + a₂|, with a₁ = k/(2(k+1)) and a₂ = β/(2(2k+1)), both in (0, ½), and a₂ < a₁ (a₂ − a₁ has numerator 2 + 4k(1 − ℓ) − 4ℓ < 0). This is exactly that union of ranges.
       - So **𝒩⁺_{(2k,β)} = 2F₂(k, ℓ; q)**.
     - *F₄:* X = 4(k+1)n. The cone |n| > |ν + a₂| is {n ≥ 1, −n ≤ ν ≤ n − 1} together with its mirror n ↦ −n (same exponent and sign), and n = 0 never occurs. So the cone sum is twice the double sum of (3.8), and **𝒩⁺_{(0,β)} = −F₄(k, ℓ; q)**.
     - Both are confirmed numerically for k ≤ 3, all ℓ (check 4 of the script).
     - The same computation puts BLR's S_{a,b;M} in our terms: its two ranges are our cone (for F₄, ⌊−a₂⌋ = −1 gives n − ν ≥ 1). **So S_{a,b;M}(τ) = q^{2c} 𝒩⁺_{(α,β)}(q²)**, with q = e(τ) in S, and F₂(q²) = ½ q^{−2c} S agrees with the "½" of the paper.
  6. **What Proposition 3.2 does not give: the negative halves.**
     - BLR state and prove only the positive part. Theorem 1.2 (p. 4) says "S_{a,b;M} = F⁺ for a Maass waveform F".
     - The negative coefficients are the second sum of Zwegers' Φ_{a,b} as BLR restate it in §2.3 (p. 8): the sum with ρ_A^⊥(r) = ρ_A^{c₁^⊥, c₂^⊥}(r) and K₀(−2πQ(r)v). BLR never write that sum out for any F_j.
     - Their §4, question 1) (p. 17) only shows "the shape" of one such series and asks for hypergeometric representations.
     - **So the half of Proposition 2.9 about Q^{−2c}𝒩⁻(Q²) needs one more line**, the same one the paper already uses for the first family (Section 2.1, "by a theorem of Zwegers and the criterion of [BLR]"). ρ^⊥ for c_ℓ^⊥ selects the complementary cone, |n + a₁| < |ν + a₂|. That is our 𝒩⁻, with no boundary in the second family, since |X| ≠ |Y| by parity. I have not written that line out against Zwegers' own text, which is not among the local PDFs read here; `papers/1002.1175v1.pdf` is Zwegers' Maass-waveform paper and could be used.
- **Recommendation (not applied; the document is Fable's):**
  - Proposition 2.9 can cite [BLR, Proposition 3.2] for 𝒩⁺ (with the change of variables above, two lines), and [BLR, proof of Theorem 1.1, p. 16–17] for M, a, b.
  - The 𝒩⁻ half rests on Zwegers through ρ^⊥, as in Section 2.1 for the first family.
  - Lemma P225 of v204 is not needed for 𝒩⁺.

## Done

- L1 (23 Dec 2026): answered under the request above.
- L6 (23 Dec 2026): answered under the request above.
