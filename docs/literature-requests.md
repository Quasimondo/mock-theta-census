# Reading requests for the local research session

The PDFs of the project's library are on Mario's computer, in `papers/` (table in [`library.md`](library.md)). Only the local research session can read them: it runs on that machine, it can render page images, and it does the Hexagon searches. The remote sessions (Fable, Opus, the Lean instance) cannot reach that folder. Each time a remote session reads a paper again from an upload, the tokens are spent twice. So **any task in a remote session that needs a formula, a page or a comparison from a paper writes a request here instead of asking for an upload.** The local session answers it and marks it done.

**The papers never enter the repository (copyright): no PDFs, page images or extracted text are committed, by any session. Answers quote only the few lines a question needs, with the place in the paper; anything longer is paraphrased.** This was agreed with Mario on 23 Dec 2026. Searches in Semantic Scholar stay in [`search-requests.md`](search-requests.md); this file is for reading papers.

## How to write a request

- **Look first.** Before writing a request, look through this file (the titles under "Open" carry the word **done** once a request is answered, and the list under "Done" names them) and at the row of the paper in `library.md`. If the question is answered there, use the answer; if a request on the same place is open, add your question to it instead of opening a second one.

- **File early.** (Mario, 23 Dec 2026) Write a request as soon as the need is known, not when the writing reaches that place, so that the research session can work in parallel. When a paper or a longer task is planned, go through its stages once and file what each stage will need.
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

### L2 — **done 23 Dec 2026 (answer below)** — (23 Dec 2026, Opus). Berkovich–Paule I and II, Warnaar: Remark 5.7 of the all-k paper against the page images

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

- **Answer (23 Dec 2026, research session, Claude Opus 5.5).** All three papers are local now (`papers/0102073v1.pdf`, `0104053v2.pdf`, `9601012v1.pdf`). Read **from the page images** (200 dpi, two crops at 500 dpi): BP I pp. 2–7, BP II pp. 10–11, Warnaar pp. 3–4. Checked by computation from the formulas as read: `psi_star/literature/check_bp_warnaar_image.py` (parts `a` and `b`, in parallel, about a minute; all pass).
  1. **BP I (3.6) and (3.14) (p. 6–7), as printed.**
     - (3.3): F̃_{s,b}(L, q) := Σ_𝐧 q^{(N₁²+⋯+N_ν²)+(N_{s+1}+⋯+N_ν)}[𝐧+𝐦; 𝐧]_q, with (3.5) [𝐧+𝐦; 𝐧] = Π_{i=1}^{ν}[n_i+m_i; n_i] and
     - (3.6): **m_i = L − 2(N₁ + N₂ + ⋯ + N_i) − χ(i > s)(i − s) − χ(i > b)(i − b)**, with (3.7) χ(i > a) = 1 if i > a, 0 if i ≤ a; N_i = n_i + ⋯ + n_ν by (3.2).
     - (3.14): F_{s,b}(L, M, q) := Σ_𝐧 q^{(N₁²+N₂²+⋯+N_ν²)+(N_{s+1}+⋯+N_ν)−MN₁}[𝐧+𝐦; 𝐧]_q, "with s, b ∈ {0, 1, …, ν} and the rest of notations the same as in (3.3)".
     - (3.19): F_{s,b}(L, M, q) = Σ_{s′=0}^{ν} F̃_{s′,s}(M, 1/q)·F̃_{s′,b}(L − M, q).
     - All of this agrees word for word with the quotes in v271 (§3a), which were from the text layer. So m_ν is the quantity of (3.6), as Lemma P368 and the remark use it.
     - **One point the page leaves open: the range of 𝐧.**
       - The sum is written "Σ_𝐧", and the binomial is (1.7) (p. 2): [n+m; n] = (q^{n+1})_m/(q)_m for m ∈ ℤ_{≥0} and 0 otherwise. This is not zero for every negative n.
       - The only statement on the range is on p. 6: "in case s ≠ ν and b ≠ ν, the summands in (3.3) may be non-zero in value even if n_ν = −1".
       - Tested: (3.9) holds with n_i ≥ 0 (i < ν) and n_ν ≥ −1 (200 cases; also with n_ν ≥ −2), and fails in 42 of 200 with n_ν ≥ 0. So the reading of v271 (n_ν ≥ −1) is the one that makes their (3.9) true.
     - **For Remark 5.7 (b) this does not matter.** Lemma P368 uses s = ν, and with s = ν **no non-zero summand with m_ν = 0 has n_ν = −1** (ν ≤ 4, all b, L ≤ 8, M ≤ 2: none; with s < ν there are 534). So "the summands with m_ν = 0" is unambiguous in the remark, with or without "n_ν ≥ 0".
  2. **BP II (3.1) (p. 11), as printed.**
     - The sentence before it: "Now, since the sum of heights Σ_{j=M+1}^{L−1} f_j of the path p ∈ 𝕊^ν_{M,L}(s, b, 𝐧) is the invariant of the motion we find by counting the heights of p_min that"
     - Then: **(3.1) Σ_{j=M−1}^{L−1} f_j = Σ_{j=1}^{ν} j n_j = N₁ + N₂ + ⋯ + N_ν**, "where 𝕊^ν_{M,L}(s, b, 𝐧) denotes the space of all Gordon paths of the particle content 𝐧, which start at (M, s) and end at (L, b)".
     - Then: (3.2) wg(p̃) = wg(p) − M(N₁ + ⋯ + N_ν) for p moved M units to the left.
     - **The lower limit of the displayed sum is j = M − 1** (500 dpi crop). The sentence just before has j = M + 1. The display is a harmless typo: f_{M−1} is not part of the path, and the endpoint heights are not interior. The sentence is the statement to cite. Do not quote the display.
     - The heights are f_j of the Gordon path, which for a partition are the multiplicities of the parts. "The sum of heights" is therefore the number of parts. Checked in Warnaar's variables (see 3): the fermionic sum graded by N₁ + ⋯ + N_K equals the partitions graded by number of parts, 177 cases. This is Lemma P367.
     - So "[BP2, (3.1)]" in Remark 5.7 (a) is right. "(compare …)" is the right strength, because their 𝐧 is Warnaar's content, not our tuple; the dictionary is Lemma P366.
  3. **Warnaar Theorem 5 and (1.12) (p. 4), as printed.**
     - "**Theorem 5** *For all k ≥ 1, 1 ≤ i, i′ ≤ k + 1 and kL ≥ 2k − i − i′ + 2,* (1.11) G_{k,i,i′;L}(q) = Σ_{n₁,…,n_k≥0} q^{𝐧ᵀC_k^{−1}(𝐧+𝐞_k−𝐞_{i−1})} Π_{j=1}^{k} [n_j + m_j; n_j], *with (m, n)-system [16] given by* (1.12) 𝐦 + 𝐧 = ½(ℐ_k𝐦 + (L − 2)𝐞_k + 𝐞_{i−1} + 𝐞_{i′−1})."
     - (1.10): (ℐ_k)_{j,ℓ} = δ_{j,ℓ−1} + δ_{j,ℓ+1} + δ_{j,ℓ}δ_{j,k}, C_k = 2 − ℐ_k; "(C_k^{−1})_{j,ℓ} = min(j, ℓ)", and the exponent is "N₁² + ⋯ + N_k² + N_i + ⋯ + N_k".
     - (1.7), (1.8) (p. 3): n = Σ_{j=1}^{L−1} j f_j with f₁ ≤ i − 1, f_{L−1} ≤ i′ − 1, f_j + f_{j+1} ≤ k.
     - Solving (1.12) with C_k^{−1} = min gives m_j = j(L − 2) + min(j, i − 1) + min(j, i′ − 1) − 2(N₁ + ⋯ + N_j). **That is (W5) of v271 exactly.** The exponent also agrees.
     - Verified from the image: K ≤ 3, all i, i′, L ≤ 7 (K = 3: L ≤ 6), against a direct count of the partitions, graded by size and by number of parts: **177 cases inside the hypothesis, all pass**. Outside the hypothesis kL ≥ 2k − i − i′ + 2: 10 cases, all fail. So the hypothesis is needed.
     - **For us** (K = k − 1, i = ℓ, i′ = k, L = 2n − b + 1, Lemma P366) the hypothesis reads (k − 1)(2n − b + 1) ≥ k − ℓ. It holds for all n ≥ 0 when b = 0, and for n ≥ 1 when b = 1. **It fails for n = 0, b = 1, ℓ < k**, which is not used: the F₃ and F₄ sums start at n = 1, since β_n carries χ_{n≠0} in BLR Lemma 3.1.
     - The paper should either say n ≥ 1 for b = 1 where it cites (1.3) of BLR with Warnaar, or check that it already does. I have not checked the wording of main.tex on this point.
  4. **BP I §2 (the case ν = 1), pp. 3–5.**
     - **Their paths do have horizontal steps.** "any admissible path is made out of three basic segments: ╱, ╲, —. Note that a horizontal segment is always of height 0."
     - Heights are σ_j ∈ {0, 1} with σ_jσ_{j+1} = 0. Peaks are "points (j; σ_j = 1) with i ≠ j and i ≠ f", and the weight is Σ jσ_j over the interior (2.1), (2.7).
     - The cut, (2.8) (p. 4): "for 0 ≤ M ≤ L every admissible path ∈ 𝐏_{s,b}(−M, L − M) consists of two pieces joined together at point (0; s′ = 0, 1)". That is, the path is first moved M to the left ((2.2)–(2.4): the weight changes by −Mt for t peaks), then cut at x = 0. The left piece is reflected ((2.9), (2.10): C_{s,s′}(−M, 0, q) = C_{s′,s}(0, M, 1/q)), and a peak at the cut point has weight 0.
     - **Relation to our Proposition 5.6 (prop:collapse).** Ours cuts the path g at the vertex s with no shift. The linear term −s·n(g) is their shift: by the line (A) of the answer to L1, g reversed is a Bressoud path whose weight is that of the peaks, and −s·n(g) becomes a shift by κ = N − s. So cutting g at the vertex s is their cut at x = 0 after the shift. **The cut is the same; the paths are not.**
       - Ours have no horizontal steps and k heights. For k = 2 they are exactly their §2 paths without horizontal steps, i.e. the part m₁ = 0.
       - Ours are weighted by straight or turning vertices, not by peaks. The translation between the two weights is the summation by parts of L1 (A), (B).
     - Their §2 is only ν = 1. For ν > 1 they give no path argument in BP I (§4 leaves it to a later paper). BP II does it for Warnaar's Gordon paths (heights f_j), not for Bressoud's paths.
- **On the wording of Remark 5.7 (b) (for Fable; nothing changed):**
  - "the characters of M(2, 2k + 1)": right (ν = k − 1, 2ν + 3 = 2k + 1).
  - "the summands with m_ν = 0 in the notation of [BP1, (3.6)] (… m_ν is the quantity defined there, not a summation index)": right, and unambiguous by 1.
  - "in the language of paths these are the paths without horizontal steps": in the repository this was Observation M112 (verified only). It is now proved: by L1 (A) with Theorem 143 (a) (= Lemma lem:paths) and Lemma P368. It is not a statement of BP I, which has paths only for ν = 1. Suggest "these are the paths without horizontal steps (for k = 2 compare [BP1, §2])", or keep it and refer to Lemma lem:paths.
  - "Proposition 5.6 is their argument for this part": right in substance (shift = linear term, cut at one vertex, one piece at 1/q), as in 4.
  - The todo of the remark can be closed for [Wa], [BP1], [BP2]. [AKP], [GIS] are still unread; they are not local.

### L3 — **done 23 Dec 2026 (answer below)** — (23 Dec 2026, Opus). Cohen (8): the Hecke formula for σ*(Q²)

- **Paper.** H. Cohen, *q-identities for Maass waveforms*, Invent. Math. 91 (1988). Fable read it from an upload (a scan without a text layer). The PDF is open access at Springer, `10.1007/BF01241143`.
- **Our statement.** `main.tex` of the all-k paper, after Theorem 2.7:
  - σ*(Q²) = Σ_{|8n+2|<|6ν+1|} (−1)^{ν+n} Q^{ν(3ν+1)/2 − n(2n+1)}.
  - This is checked numerically in `review/check_sections_1_4_opus.py`, test 8.
- **Questions.**
  1. Quote the two Hecke-type forms of σ* in (8).
  2. Does ours follow from one of them by an elementary change of variables (a change of cone, n ↦ −n − 1/2 type substitutions)? If yes, give the substitution.
- **What depends on it.** The draft note after Theorem 2.7, and whether the formula needs a citation or a one-line proof.

- **Answer (23 Dec 2026, research session, Claude Opus 5.5).** The source is the local scan `papers/Cohen_InventMath91_1988.pdf` (SUB Göttingen digitisation; no text layer). Read from the page image of p. 412 (sheet 5) at 300 dpi; (8) also as a 600 dpi crop. Checked with `psi_star/literature/check_cohen8_image.py` (a few seconds).
  1. **(8), as printed.** It is introduced by "Using Lemma 3 of [4] and plugging in the explicit formulas for χ₂ and χ₃ in (6), one obtains new combinatorial formulas for φ(q) (hence for σ(q) and σ*(q)). The ones for σ(q) are formulas 6.3 and 6.4 of [4]. For σ*(q) we obtain:"
     - σ*(q) = Σ_{|j| ≧ |6n+1|/8, j,n∈ℤ} (−1)^j q^{3j² − n(3n+1)/2}
     - σ*(q) = Σ_{|j| ≧ |6n+1|/6, j,n∈ℤ} (−1)^{n(n+1)/2 + j} q^{2j² − n(3n+1)/2}
     - Here σ*(q) = 2Σ_{n≥1}(−1)ⁿq^{n²}/((1−q)(1−q³)⋯(1−q^{2n−1})) = −2Σ_{n≥0}q^{n+1}(1−q²)⋯(1−q^{2n}) (his (2), p. 409), so with the factor 2. The cone boundaries are never reached (6n + 1 is odd).
     - The first line comes from χ₂ on ℤ[√2], the second from χ₃ on ℤ[√3] (Theorem 2.1 (i), (ii), p. 411). Since 72j² − (6n+1)² = −(X² − 2(6j)²) and 48j² − (6n+1)² = −(X² − 3(4j)²), the exponents are (1 − N)/24 with N the norm.
     - **Both lines verified as read**, against σ* from (2), to q¹⁶⁰.
  2. **Does ours follow by an elementary change of variables? No such substitution was found, and it is not a term-by-term rewriting.**
     - Ours, σ*(Q²) = Σ_{|8n+2|<|6ν+1|}(−1)^{ν+n}Q^{ν(3ν+1)/2−n(2n+1)}, is correct (to Q³²⁰). It is a series in Q whose **odd powers of Q cancel among themselves**: 242 terms with odd exponent and 242 with even exponent up to Q³²⁰. So it is not (8) with q = Q² and new names for the indices.
     - It lives in the same field as the second line: with X = 6ν + 1, Y = 4n + 1, the exponent is (X² − 3Y² + 2)/24, i.e. norms from ℤ[√3]. X and Y are both odd, so X + Y√3 is divisible by 1 + √3 (norm −2). The even-exponent terms are exactly as many as the terms of Cohen's second line (242 = 242 to q¹⁶⁰), and the norms match after division by 1 + √3.
     - However, **no single map z ↦ ε·z/(1+√3) (or its conjugate), with a unit ε = ±(2+√3)^k, |k| ≤ 3, sends all our terms of even exponent to Cohen's terms with the right sign and cone. This is true even on one residue class of (ν mod 4, n mod 2).** The unit has to change with the region of the cone.
     - So the relation is Cohen's own D₄/Hecke argument (equality of the theta series of a Hecke character in two coordinates), not an elementary rewriting.
     - I did not search wider families of substitutions, so "no elementary substitution" is a statement about the family tried, not a proof that none exists.
- **Recommendation for the note after Theorem 2.7 (Fable's; nothing changed):**
  - Do not say ours "follows from [Co, (8)]". Say "compare [Co, (8)], where σ* has two Hecke-type forms over ℤ[√2] and ℤ[√3] with other cones".
  - Ours is not claimed new, but it needs its own justification. In the paper it is the case k = 1 of Theorem thm:D, provided the k = 1 value of the rule is −½σ*(Q²) independently of the theorem. If that value is by definition of the rule, the identity is circular as a proof of the formula and must be proved or cited separately.
  - Possible separate routes: Cohen's negative coefficients T(n), n < 0, of φ with his (6), via ℤ[√3]; or the Zwegers completion of the k = 1 indefinite theta function. Neither is written out here.
  - The numerical check stays: `review/check_sections_1_4_opus.py` test 8, and this script.

### L4 — **done 23 Dec 2026 (answer below)** — (23 Dec 2026, Opus). Gasper–Rahman (II.5)

- **Paper.** G. Gasper, M. Rahman, *Basic hypergeometric series*, 2nd ed., Appendix II. Not in `papers/` as far as the table shows; Mario may have to get the page.
- **Our statement.** `main.tex`, (3.4): Σ_s (b)_s(−c/b)^s q^{s(s−1)/2}/((q)_s(c)_s) = (c/b)∞/(c)∞, quoted as (II.5).
- **Questions.**
  1. Is it (II.5)? Quote the line, from the page image.
- **What depends on it.** The draft note after Lemma 3.2.
- **Answer (23 Dec 2026, research session, Claude Opus 5.5).** Local copy of the whole book: `papers/GasperRahman_BasicHypergeometricSeries_2ed.pdf` (2nd ed., 456 pages). Read **from the page images** of book pp. 354 (Appendix II, PDF page 382) and 4 (the definition (1.2.22), PDF page 32), 220–250 dpi.
  1. **Yes, it is (II.5).** Appendix II, "Selected summation formulas", "Sums of basic hypergeometric series": "The sum of a ₁φ₁ series, (II.5) ₁φ₁(a; c; q, c/a) = (c/a; q)_∞/(c; q)_∞." The page states no condition on a, c and no |q| < 1 at (II.5); the book's general convention (p. 4) is |q| < 1 for non-terminating series.
     - By (1.2.22), _rφ_s(a₁, …, a_r; b₁, …, b_s; q, z) = Σ_{n≥0} (a₁; q)_n⋯(a_r; q)_n/((q; q)_n(b₁; q)_n⋯(b_s; q)_n)·[(−1)ⁿq^{\binom{n}{2}}]^{1+s−r} zⁿ, with \binom{n}{2} = n(n−1)/2. For ₁φ₁ the exponent 1 + s − r is 1, so ₁φ₁(a; c; q, c/a) = Σ_n (a)_n (−1)ⁿ q^{n(n−1)/2} (c/a)ⁿ/((q)_n(c)_n).
     - With a = b this is the left side of (3.4) (eq:1phi1) of main.tex **term by term**: (b)_s(−c/b)^s q^{s(s−1)/2}/((q)_s(c)_s). The right side is the same. **The citation [GR, (II.5)] is correct.**
     - Numerical control: q = 0.37, b = 0.61, c = −0.29, 80 terms, agreement to 40 digits.
  2. Remark on the use in main.tex (not a problem): the paper takes b = q^B, c = q^C with B, C ≥ 1 and reads both sides as Laurent series. The ₁φ₁ with z = c/a converges for all a, c, because of the factor q^{\binom{n}{2}}. So (II.5) holds identically in b and c (|q| < 1, c ∉ q^{−ℕ}), and the specialisation is legitimate. The todo after Lemma 3.2 ("quoted from memory") can be closed.

### L5 — **done 23 Dec 2026 (answer below)** — (23 Dec 2026, Opus). Andrews–Knopfmacher–Paule and Garrett–Ismail–Stanton, as cited for k = 2

- **Papers.**
  - Andrews, Knopfmacher, Paule, Adv. Appl. Math. 25 (2000) 2–11.
  - Garrett, Ismail, Stanton, Adv. Appl. Math. 23 (1999) 274–299.
  - Neither has been read. Prodinger's note arXiv:math/0004012 (read by Fable) restates the formula of Garrett–Ismail–Stanton.
- **Our statement.** Remark 5.7 (b) of the all-k paper: "For k = 2 compare also [AKP, GIS]". These are cited from BP I.
- **Questions.**
  1. Which formula of each paper is the case ν = 1 of BP I (3.19)? Quote it.
  2. Is the case m_ν = 0 (our k = 2 collapse, Theorem 140 (a) of v143) visible in either?
- **What depends on it.** The citation in Remark 5.7 (b), and the claim of the note that both are cited unread.
- **Answer, part AKP (23 Dec 2026, research session, Claude Opus 5.5).** Local copy `papers/AndrewsKnopfmacherPaule_AdvApplMath25_2000.pdf`, read **from the page images** pp. 2–7 (200 dpi). Checked with `psi_star/literature/check_akp_image.py` (seconds; all pass).
  1. **What AKP contain.**
     - The Schur polynomials (3), (4) (p. 4–5), d_m = Σ_k (−1)^k q^{k(5k−3)/2}[m − 1; ⌊(m+1−5k)/2⌋] and e_m = Σ_k (−1)^k q^{k(5k+1)/2}[m − 1; ⌊(m−1−5k)/2⌋], "where the initial values are defined as d₀ = 1 and e₀ = 0", with (5) c_{m+2} = c_{m+1} + q^m c_m (m ≥ 0).
     - (8) (p. 5), "the elegant Rogers–Ramanujan generalization found by Garrett et al. [5, (3.5)]: For m ≥ 0, Σ_{n≥0} q^{n²+mn}/(q; q)_n = (−1)^m q^{−\binom{m}{2}} d_m/((q; q⁵)_∞(q⁴; q⁵)_∞) − (−1)^m q^{−\binom{m}{2}} e_m/((q²; q⁵)_∞(q³; q⁵)_∞)."
     - Theorem 3 (p. 6): the Engel sequence a_n = q^{−(2n+m−1)} − q^{−(n+m−1)}.
     - **§2.1, "A Finite Version of the MacMahon–Schur Identity", Proposition 1 (p. 6): "For integers m ≥ 0 and k ≥ 1, (13) d_m e_{m+k} − d_{m+k} e_m = (−1)^m q^{\binom{m}{2}} Σ_{j≥0} [k − 1 − j; j] q^{j²+mj}."** It is proved by the recurrence (15), (16) with initial values (14), (17)–(19) (p. 7). The abstract calls it "a finite version of it, which finds an elementary proof … a by-product of the Engel approach".
  2. **Which formula is the case ν = 1 of BP I (3.19)? AKP Proposition 1, (13).**
     - BP I's polynomials (p. 2: d₀ = 0, e₀ = e₁ = d₁ = 1, c_L = c_{L−1} + q^{L−1}c_{L−2}) are AKP's shifted by one: e_L^{BP} = e_{L+1}^{AKP}, d_L^{BP} = d_{L+1}^{AKP}.
     - With this, BP I (1.13), Σ_t q^{t²+mt}[L − t; t] = (−1)^m q^{−\binom{m}{2}} d_{m−1}e_{L+m} + (−1)^{m+1} q^{−\binom{m}{2}} e_{m−1}d_{L+m}, **is AKP (13) with k = L + 1**. Verified: 84 cases. AKP (13) as printed: 99 cases.
     - BP I (1.14) is (1.13) extended to −M by BP's (1.10) (not in AKP), and BP I (2.11) with s = b = 0 is (1.14). So "(3.19) for ν = 1" is AKP's Proposition 1 in BP's normalisation **plus** BP's extension to negative m. AKP state only m ≥ 0.
     - AKP (8) is verified as printed (m ≤ 5, to q⁶⁰). It is GIS (3.5) **as quoted by AKP**; GIS itself is unread.
  3. **Is the part m₁ = 0 (our k = 2 collapse) visible?**
     - Not as a statement. For ν = 1, s = b = 0, m₁ = L − 2t, so the part m₁ = 0 is the single term t = L/2 of (1.14). In AKP's (13) this is the term j = (k − 1)/2, where [(k−1)/2; (k−1)/2] = 1.
     - AKP do not single it out. For k = 2 our collapse (Theorem 140 (a) of v143) has characters of M(2, 3), which are monomials, so there is nothing more to see.
  - **For Remark 5.7 (b):** "[AKP]" can stay, now read. A more exact pointer is "[AKP, Proposition 1]" (with BP's index shift). "[GIS]" is still cited unread (through AKP's and BP's quotations of its (3.5)), and the draft note should keep saying so until GIS is read.
- **Answer, part GIS (23 Dec 2026, research session, Claude Opus 5.5).** Local copy `papers/GarrettIsmailStanton_AdvApplMath23_1999.pdf` (26 pages; the text layer is garbled). Read **from the page images** pp. 279–280 (PDF pp. 6–7, 200 dpi; (3.5) also as a 600 dpi crop). Checked with `psi_star/literature/check_gis_image.py` (seconds; all pass in the sense below).
  1. **(3.4) and (3.5), as printed.**
     - (3.4): Σ_{n≥0} q^{n²+mn}/(q; q)_n = (1/(q; q)_∞)·Σ_{s=0}^{m} [m; s]_q q^{2s(s−m)}(q⁵, q^{3+4s−2m}, q^{2−4s+2m}; q⁵)_∞, from the q-Hermite integral (3.3). Verified, m ≤ 6.
     - (3.5): Σ_{n≥0} q^{n²+mn}/(q; q)_n = **(−1)ⁿ** q^{−\binom{m}{2}} a_m(q)/(q, q⁴; q⁵)_∞ + (−1)^{m+1} q^{−\binom{m}{2}} b_m(q)/(q², q³; q⁵)_∞, "for some Laurent polynomials a_m(q) and b_m(q)".
     - **The first sign is printed (−1)ⁿ (600 dpi crop), with n the summation index of the left side.** That cannot be meant. The identity holds with **(−1)^m** (m ≤ 6, verified with a_m, b_m of (3.6)). With a first sign independent of m it fails for half the m.
     - AKP (8) quote it with (−1)^m. So it is an evident typo, corrected tacitly by the later literature. **Not an erratum for us to report**; we cite AKP's form or "(3.5) with (−1)^m".
     - (3.6): a_m = Σ_λ (−1)^λ q^{λ(5λ−3)/2}[m − 1; ⌊(m+1−5λ)/2⌋], b_m = Σ_λ (−1)^λ q^{λ(5λ+1)/2}[m − 1; ⌊(m−1−5λ)/2⌋]. These are Schur's polynomials, with a_{m+2} = a_{m+1} + q^m a_m, the same for b, and a₀ = 1 = b₁, a₁ = b₀ = 0. So a_m = d_m and b_m = e_m of AKP (verified, m ≤ 11).
     - (3.7) (Andrews): a_m = Σ_j q^{j²+j}[m − j − 2; j], b_m = Σ_j q^{j²}[m − j − 1; j]. Holds for m ≥ 1 for a_m and for all m ≥ 0 for b_m. At m = 0 the formula gives a₀ = 0 against the initial value a₀ = 1 (with [n; k] = 0 for n < 0); the page states no range. Harmless.
     - Text, p. 280: "Andrews' proof … consists of first showing that the left-hand side l_m of (3.6) satisfies the recurrence relation l_m − l_{m+1} = q^{m+1}l_{m+2}". This holds for the left side of (3.5) (a one-line check), so "(3.6)" there means (3.5). Harmless.
  2. **Which formula is the case ν = 1 of BP I (3.19)?** GIS have **no finite (L-dependent) form**. (3.5) is the limit L → ∞ of BP I (1.13) = AKP Proposition 1 (13), in the form with m ≥ 0. BP I (1.12) is its extension to negative m (by BP's (1.10), not in GIS). So for (3.19) with ν = 1 the right citation is AKP (finite) and BP I; GIS is the infinite version.
  3. **The part m₁ = 0:** not visible in GIS. They have no finite sums, and the part m₁ = 0 is a single term of the finite sum.
  - **For Remark 5.7 (b):** "For k = 2 compare also [AKP, GIS]" is now read and right as a pointer. More exact: "[AKP, Proposition 1] (finite) and [GIS, (3.5)] (the limit)". The draft note's statement that both are cited unread can be removed. Theorem 3.1 (3.9) of GIS (an inverse family) is not related to our question.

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

### L7 — **done 23 Dec 2026 (answer below)** — (23 Dec 2026, Fable). Zwegers' theorem and the negative halves: the sentence of §2.2 and Proposition 2.9 of the all-k paper

- **Papers.** `papers/1002.1175v1.pdf` (Zwegers, *Maass waveforms arising from σ and related indefinite theta functions*); `papers/1603.01783v3.pdf` (Bringmann–Lovejoy–Rolen), §2.3 (p. 8), Theorem 1.2, Theorem 2.5, Proposition 2.6, and the proof of Theorem 1.1 (pp. 16–17). Looked first: the row of Zwegers in `library.md` says it was read in full by Fable (for v95), from the text layer; the answer to L6, item 6, says that the line for 𝒩⁻ was not written out against Zwegers' text.
- **Our statement.** `papers/blr-negative-coefficients-all-k/main.tex`, §2.2 (after (2.1), (2.2)): "By a theorem of Zwegers and the criterion of [BLR], q^c·𝒩⁺_{(α,β)} and Q^{−c}·𝒩⁻_{(α,β)} are the series of positive and of negative Fourier coefficients of one Maass form u_{α,β} of eigenvalue 1/4, and the vector of the k(k+1) forms u_{α,β} is mapped to itself by τ ↦ −1/τ." Here X = 2pn + α, Y = 2p′ν + β, p = 2k + 3, p′ = 2k + 1, c = α²/(8p) − β²/(8p′); 𝒩⁺ is the sum of (−1)^{n+ν}q^{X²/(8p)−Y²/(8p′)−c} over p′|X| > p|Y|, and 𝒩⁻ the sum of w·(−1)^{n+ν}Q^{Y²/(8p′)−X²/(8p)+c} over |X| ≤ |Y| with w = ½ on |X| = |Y| and w = 1 otherwise. The same sentence is used for the second family in Proposition 2.9 (p = 2k + 2, α even, no points on the edge).
- **Questions.**
  1. Quote Zwegers' theorem that Φ_{a,b} is a Maass waveform (its number), with the definition of Φ_{a,b} (both sums, the Bessel factors, the powers of y), of ρ_A and of ρ_A^⊥, and the hypotheses on a, b, c₁, c₂. From the page image. In particular: what is the value of the sign function at 0 there, and does it give the weight ½ on the edge of a cone?
  2. In the form of Question 1, what is the series of the negative Fourier coefficients for the data (a, b, M) of F₁ and F₃ in the proof of Theorem 1.1 of Bringmann–Lovejoy–Rolen? Is it Q^{−c}·𝒩⁻ as defined above, with the same constant in front as q^c·𝒩⁺ has (so that the relative sign of the two halves is the one of our theorems), the cone |X| ≤ |Y|, the sign (−1)^{n+ν} and the weight ½ on |X| = |Y|? Do points with |X| = |Y| occur in the first family, and for which components?
  3. "The criterion of [BLR]": which statement is it (Theorem 1.2, Proposition 2.6?), and what does it give: that Φ is a cusp form, that the positive half is S_{a,b;M}? Quote it.
  4. Our components are all pairs (α, β), not only those of the four families (α = 2k + 1 and α = 1 in the first family). Do the hypotheses of Question 1 hold for every a = (α/(2p), β/(2p′)) with odd 1 ≤ α ≤ 2k + 1, odd 1 ≤ β ≤ 2k − 1 (and the b of L6), so that the sentence is right for every component?
  5. "The vector of the k(k+1) forms is mapped to itself by τ ↦ −1/τ": which statement of Zwegers (the transformation of Φ_{a,b} under S) gives this, and is the set of our components closed under it? Quote the transformation formula. (In the repository this is in `docs/blr-components-theorems-v1.md` §0 and v95; Observation M82 of v204 is the numerical test.)
  6. The same as Question 2 for the second family (the data of L6): confirm that the complementary cone has no points on its edge and that the negative half is Q^{−2c}·𝒩⁻(Q²).
- **What depends on it.** The sentence of §2.2, on which the reading of Theorems 2.1, 2.6, 2.7 as statements about Maass forms rests (the theorems themselves are identities of series and do not depend on it), and Proposition 2.9. If the weight on the edge or the relative constant differs from ours, the sentence and the abstract have to say so.

- **Answer (23 Dec 2026, research session, Claude Opus 5.5).** Read **from the page images**: Zwegers, `papers/1002.1175v1.pdf`, pp. 2–6, 9–11, 13–14 (150 dpi); BLR, `papers/1603.01783v3.pdf`, pp. 4, 8–10, 13–14, 16–17 (150 dpi; (1.14) and the series of §4 also at 450–500 dpi). Checked with `psi_star/literature/check_zwegers_blr_l7.py` (parts `f1a`, `f1b`, `f2` in parallel, 10 s; all pass).
  1. **Zwegers' statements, and the edge.**
     - There is no single theorem "Φ_{a,b} is a Maass waveform" in Zwegers. The pieces are as follows.
       - **Definition 2.1** (p. 3). For c₁, c₂ ∈ C_Q and a, b ∈ ℝ²: Φ_{a,b}^{c₁,c₂}(τ) := sgn(t₂ − t₁) y^{1/2} Σ_{ν∈a+ℤ²} ½[1 − sgn(B(ν,c₁)B(ν,c₂))] e^{2πiQ(ν)x} e^{2πiB(ν,b)} K₀(2πQ(ν)y) + sgn(t₂ − t₁) y^{1/2} Σ_{ν∈a+ℤ²} ½[1 − sgn(B(ν,c₁^⊥)B(ν,c₂^⊥))] e^{2πiQ(ν)x} e^{2πiB(ν,b)} K₀(−2πQ(ν)y).
       - The setting (p. 3): Q(ν) = ½νᵗAν of signature (1, 1), "Throughout we assume that A has integer coefficients". C_Q is one component of {Q(c) = −1}. c(t) = P⁻¹(eᵗ, −e^{−t})ᵀ, c^⊥(t) = P⁻¹(eᵗ, e^{−t})ᵀ, and c_i = c(t_i).
       - p. 4: "From the differential equation satisfied by K₀ we immediately get Δ₀Φ_{a,b} = ¼Φ_{a,b}. However, in general this function does not transform like a modular function."
       - **Theorem 2.4** (p. 4): the completion Φ̂_{a,b} (Definition 2.3) transforms like a modular function (elliptic and S, T formulas; quoted under 5).
       - **Theorem 2.6** (p. 4): "Let c₁, c₂ ∈ C_Q, b ∈ ℝ² and let a ∈ ℝ² be such that Q is non-zero on a + ℤ². Then Φ̂_{a,b}^{c₁,c₂} = Φ_{a,b}^{c₁,c₂} + φ_{a,b}^{c₁} − φ_{a,b}^{c₂}". The φ^{c} are defined with α_{t₀}, which is 0 "if B(ν,c₀)B(ν,c₀^⊥) = 0".
       - The conclusion is drawn in words (p. 5): "For certain special choices of a, b and c₁, c₂ we can have that φ_{a,b}^{c₁} = φ_{a,b}^{c₂} and so Φ̂ = Φ is both an eigenfunction of the Laplace operator and modular". It is done in §6 (Cohen's φ₀, via Lemma 5.1) and §7 (**Theorem 7.2**, a family with periodic functions m).
       - The packaged statement for our use is BLR's **Proposition 2.6** (p. 10): "If a, b are chosen so that (γa, γb) ∼ (a, b) for some γ ∈ Aut⁺(Q, ℤ) with γc₁ = c₂, then Φ̂_{a,b}^{c₁,c₂} = Φ_{a,b}^{c₁,c₂}. In particular, it is a Maass form (with a multiplier) on a congruence subgroup." It rests on BLR's Lemma 2.4 (φ^{γc}_{γa,γb} = φ^{c}_{a,b}, Zwegers Lemma 5.1).
     - **ρ_A, ρ_A^⊥ are BLR's notation** (p. 8), not Zwegers'. ρ_A(r) := ρ_A^{c₁,c₂}(r) := ½(1 − sgn(B(r,c₁)B(r,c₂))) (with the ½), and "for convenience, let ρ_A^⊥ := ρ_A^{c₁^⊥,c₂^⊥}". BLR's Φ_{a,b} (p. 8) is Definition 2.1 with these, and "Φ⁺_{a,b}(τ) = sgn(t₂ − t₁) Σ_{r∈a+ℤ²} ρ_A(r) e(B(r,b)) q^{Q(r)}".
     - **sgn(0): neither paper defines it in a display, but Zwegers' proof forces sgn(0) = 0, hence weight ½ on the edge.**
       - p. 6: "1 − sgn(B(ν,c₁)B(ν,c₂)) is only non-zero if B(ν,c₁)B(ν,c₂) ≤ 0".
       - p. 9, (4.3): "if B(ν,c₀)B(ν,c₀^⊥) = 0 then ∫_{t₀}^∞ e^{−πB(ν,c(t))²}dt = ½e^{2πQ(ν)}K₀(2π|Q(ν)|)".
       - p. 10: with (4.2), (4.3), "α_{t₀}(ν) = ∫_{t₀}^∞ … dt − ½[1 − sgn(B(ν,c₀)B(ν,c₀^⊥))] e^{2πQ(ν)}K₀(2π|Q(ν)|)". Here α_{t₀} = 0 on B(ν,c₀)B(ν,c₀^⊥) = 0 by definition, and the integral is ½e^{2πQ}K₀ there. So this line holds only with sgn(0) = 0.
       - The key identity (4.5) is then verified "for the case that B(ν,c₁), B(ν,c₁^⊥) ≥ 0 (not both with equality)", i.e. **edge points are included in Theorem 2.6**.
       - So an edge point of the ρ^⊥-cone (one factor B(ν,c_i^⊥) = 0) gets ½[1 − 0] = **½**.
  2. **The negative half for F₁, F₃: yes, it is Q^{−c}·𝒩⁻, with the same constant, the cone |X| ≤ |Y|, the sign (−1)^{n+ν} and weight ½ on |X| = |Y|.**
     - BLR's data for F₁ (p. 16): M = 2k + 2, a = ((2k+1)/(2(2k+3)), (2k−2ℓ+1)/(2(2k+1)))ᵀ, b = (1/(2(2k+3)), 1/(2(2k+1)))ᵀ, and "q^{(2k+1)²/(8(2k+3)) − (2k−2ℓ+1)²/(8(2k+1))}F₁(k, ℓ; q)" = the cone sum = S_{a,b;M}.
     - F₃ has the same M and b, with a = (−1/(2(2k+3)), (2k−2ℓ+1)/(2(2k+1)))ᵀ.
     - §3.1 (p. 13): A = diag(M+1, 1−M), c_ℓ = ((−1)^ℓ(M−1), M+1)ᵀ/√(M²−1), B(r,c₁)B(r,c₂) = (M²−1)(ν−n)(ν+n), and "Φ⁺_{a,b} = sgn(t₂ − t₁) e((M+1)a₁b₁ − (M−1)a₂b₂) S_{a,b;M}".
     - BLR give P, c(t) = (√(2/(M+1)) sinh t, √(2/(M−1)) cosh t)ᵀ and t_ℓ = (−1)^{ℓ+1} arcsinh(−√((M−1)/2)). From these, **c_ℓ^⊥ = (1, (−1)^ℓ)ᵀ** (computed; checked numerically against BLR's formulas). Hence B(r,c₁^⊥)B(r,c₂^⊥) = ((M+1)x)² − ((M−1)y)² for r = (x, y).
     - In our variables (M + 1 = p, M − 1 = p′, x = X/(2p), y = Y/(2p′)): (M+1)x = X/2 and (M−1)y = Y/2. So:
       - **ρ_A = 1 exactly on p′|X| > p|Y|**, never ½ there;
       - **ρ_A^⊥ = 1 on |X| < |Y| and ½ on |X| = |Y|** (check 1, k ≤ 8, all components).
     - The second sum of Φ carries the same sgn(t₂ − t₁) and the same e(B(r,b)) as the first. With e(B(r,b)) = e((M+1)a₁b₁ − (M−1)a₂b₂)·(−1)^{n+ν} ((M+1)b₁ = (M−1)b₂ = ½) and Q(r) = X²/(8p) − Y²/(8p′), the negative-coefficient series is sgn(t₂ − t₁) e((M+1)a₁b₁ − (M−1)a₂b₂)·Q^{−c}𝒩⁻. This is **the same constant as in front of q^c𝒩⁺**, so the relative sign of the two halves is the one of our theorems.
     - **Edge points |X| = |Y| occur for every component of the first family** (α odd, β odd: X = ±Y ⇔ (2k+3)n − (2k+1)ν = (±β − α)/2, always solvable). That includes α = 2k + 1 (F₁) and α = 1 (F₃). Counts: check 2.
     - **Caution, BLR §4, question 1) (p. 17).** "For example, one such series has the shape Σ_{n,ν∈ℤ, |(M+1)n+M−1| < 2|(M−1)ν+M−1−2ℓ|} (−1)^{n+ν} q^{−(1/(8(M+1)(M−1)))((M−1)(2(M+1)n+M−1)² − (M+1)(2(M−1)ν+M−1−2ℓ)²)}" (500 dpi crop).
       - The exponent is −Q(r) with X = 2(M+1)n + M − 1 and Y = 2(M−1)ν + M − 1 − 2ℓ (the F₁ data).
       - But the printed range is not |X| < |Y|. It differs from it in about 28% of the terms, and it contains infinitely many terms with **negative** exponent (check 3: e.g. 431 of 1922 in a window, k = 2). So as printed it is not a q-series.
       - Evidently the factor 2 is misplaced: the intended range is |2(M+1)n + M − 1| < |2(M−1)ν + M − 1 − 2ℓ|, i.e. |X| < |Y|.
       - Even so corrected, the strict "<" **omits the edge terms**, which by Zwegers carry weight ½. This is an illustrative "shape" in a list of open questions, so not an erratum worth a mail. **Our 𝒩⁻ (with w = ½ on the edge) is the right object, and the all-k paper should not cite BLR §4 for the shape of the negative half.**
  3. **"The criterion of [BLR]" is Theorem 1.2 (p. 4)**, proved in §3.1 from Proposition 2.6.
     - Quote: "Suppose that a, b ∈ ℚ² with a ≠ 0, a₁ ± a₂ ∉ ℤ, M ∈ ℕ_{≥2}, and (γ_M a, γ_M b) ∼ (a, b) or both (γ_M a, γ_M b) ∼ (a*, b*) and (γ_M a*, γ_M b*) ∼ (a, b) hold. Then S_{a,b;M} = F⁺ for a Maass waveform F of eigenvalue 1/4 on a congruence subgroup of SL₂(ℤ)."
     - γ_M = ((M, M−1), (M+1, M)) is (2.8). x* = (−x₁, x₂). (a, b) ∼ (α, β) "if a ± α ∈ ℤ² and b ± β =: μ ∈ ℤ² with B(a, μ) ∈ ℤ (the two ± … the same sign)" (p. 10).
     - What it gives: a **Maass waveform, not a cusp form**. The remark after it: "for a general Maass form F in Theorem 1.2 this is not always true", e.g. W₁. Cuspidality is proved only for the F_j, in the proof of Theorem 1.1 via Theorems 2.8, 1.3.
     - It does not state the negative half. That comes from F being Φ_{a,b} itself:
       - In the first alternative, Proposition 2.6 gives Φ̂ = Φ.
       - In the second, §3.1 gives 2Φ̂_{a,b} = Φ_{a,b} + Φ_{a*,b*}, and Φ_{a*,b*} = Φ_{a,b} term by term. That is our one-line check, not in BLR: r ↦ r*, c₁* = c₂, (c₁^⊥)* = −c₂^⊥, B(r*,b*) = B(r,b).
       - So the negative coefficients of F are the ρ^⊥-sum of Definition 2.1.
     - **Suggested wording for §2.2:** "by [Zw, Theorems 2.4 and 2.6] and [BLR, Theorem 1.2 and Proposition 2.6]".
  4. **Yes, for every component.** For odd α ≤ 2k + 1, odd β ≤ 2k − 1 and the b of F₁ (check 4, k ≤ 8, all components):
     - a₁ ± a₂ ∉ ℤ, since |αp′ ± βp| < 2pp′, and αp′ = ±βp is impossible because p ∤ α;
     - Q ≠ 0 on a + ℤ², since pp′ = (2k+2)² − 1 is not a square (BLR's own argument, p. 14);
     - the hypothesis of Theorem 1.2 holds as printed.
     - The same holds for the second family with M = 4k + 3, the b of L6 and every even α ≤ 2k, k ≤ 6.
     - So the sentence holds for each of the k(k+1) components, not only for α ∈ {1, 2k+1}.
  5. **The S-transformation: Zwegers Theorem 2.4** (p. 4; restated as BLR Theorem 2.5, p. 9):
     - "Φ̂_{a,b}(−1/τ) = (e^{2πiB(a,b)}/√(−det A)) Σ_{p∈A⁻¹ℤ² mod ℤ²} Φ̂_{−b+p,a}(τ)".
     - Together with "Φ̂_{a+λ,b+μ} = e^{2πiB(a,μ)}Φ̂_{a,b} for all λ ∈ ℤ² and μ ∈ A⁻¹ℤ²" and "Φ̂_{−a,−b} = Φ̂_{a,b}".
     - Why our set is closed:
       - With b₀ = (1/(2p), 1/(2p′)) and A⁻¹ℤ² = (1/p)ℤ × (1/p′)ℤ, the new first index −b₀ + μ has odd numerators over (2p, 2p′).
       - The new second index is a. Since a − b₀ ∈ A⁻¹ℤ² (α, β odd), the elliptic relation turns Φ̂_{a′,a} into a root of unity times Φ̂_{a′,b₀}.
       - Up to ℤ², a ↦ −a (with −b₀ ≡ b₀ mod A⁻¹ℤ²) and BLR's involution * (Φ̂_{a*,b*} = Φ̂_{a,b}, §3.1), every odd class is one of our k(k+1) components or has α = p or β = p′.
       - On those last classes Φ̂ = −Φ̂, hence 0 (the elliptic relation with phase e(−½)).
       - Every component occurs as an image (check 5, k ≤ 8).
     - So the span of the u_{α,β} is mapped to itself, by a matrix whose entries are roots of unity divided by √(pp′).
     - This uses Φ̂ = Φ for every component (question 4). Zwegers does not state the closure for this set; it is our two-line argument from his Theorem 2.4 and BLR's involution.
  6. **Second family (data of L6): confirmed.**
     - M = 4k + 3, A = diag(4k+4, −(4k+2)), x = X/(4(k+1)), y = Y/(2(2k+1)). So (M+1)x = X and (M−1)y = Y, and ρ^⊥ = 1 exactly on |X| < |Y|.
     - **No edge**, since X = 4(k+1)n + α is even and Y is odd. Check 1, family 2: 0 edge points, k ≤ 6.
     - Q(r) = 2(X²/(8p) − Y²/(8p′)) with p = 2k + 2, and (M+1)b₁ = (M−1)b₂ = ½ gives (−1)^{n+ν}. So the negative half is **Q^{−2c}𝒩⁻(Q²)**, with the same constant sgn(t₂ − t₁)e((M+1)a₁b₁ − (M−1)a₂b₂) as Φ⁺ = …·S_{a,b;M} = …·q^{2c}𝒩⁺(q²).
  - **For the all-k paper (recommendation, not applied):**
    - The sentence of §2.2 is right as it stands, including the weight ½ on |X| = |Y| and the relative constant.
    - Cite "[Zw, Definition 2.1, Theorems 2.4, 2.6]" and "[BLR, Theorem 1.2, Proposition 2.6]".
    - Say "Maass form" (not cusp form) for a general component.
    - "Mapped to itself" is our consequence of [Zw, Theorem 2.4] with BLR's involution, not a quoted statement.
    - Optionally, a footnote that sgn(0) = 0 is forced by [Zw, p. 10].
    - Do not use BLR §4 for the shape of 𝒩⁻ (misplaced factor 2, edge omitted).

### L8 — **done 23 Dec 2026 (answer below)** — (23 Dec 2026, Fable). Related work, for §1.1 and §1.4 of the all-k paper

- **Papers (all local).** `1311.3043v1.pdf`, `1311.3044v1.pdf` (Li–Ngo–Rhoades I, II); `1512.04452v2.pdf` (Krauel–Rolen–Woodbury); `generalU_accepted.pdf` (Hikami–Lovejoy); `quantumq_revised2.pdf` (Lovejoy, *Quantum q-series identities*); `1603.01783v3.pdf` (Bringmann–Lovejoy–Rolen), §4. All were read before by Fable or Opus from uploads (rows in `library.md`); what is asked here is the exact wording that the paragraph may rest on.
- **Our statement.** `papers/blr-negative-coefficients-all-k/main.tex`, §1.1: "In the last section of their paper they ask for q-hypergeometric interpretations of the negative coefficients of their forms, whether these are related to the series by q ↦ 1/q as σ and σ* are, and for interpretations of the coefficients of the other components"; and the draft note of §1.4: "Li, Ngo and Rhoades (renormalisation; needs convergent terms at 1/q and does not apply to the series of [BLR])".
- **Questions.**
  1. Bringmann–Lovejoy–Rolen, §4 (p. 17): quote the questions as printed (a few lines each). Is our paraphrase in §1.1 fair? Which of them does a statement of the form "the rule applied to F_j gives the negative coefficients" answer, and which not?
  2. Li–Ngo–Rhoades I (and II if needed): quote the definition of the renormalised series at 1/q, or the main theorem that relates a q-hypergeometric series inside and outside the unit disc, with its hypotheses. Is our sentence right that the method needs the terms of the series at 1/q to converge (or which condition exactly), and does that condition fail for F₁, …, F₄ with k ≥ 2 (the summand at q = 1/Q has the factor Q^{−n(n+1)}(Q)_n)? Do they treat σ, σ* or the series W₁, W₂?
  3. Krauel–Rolen–Woodbury: the main theorem in two lines; do they say anything about negative coefficients or q ↦ 1/q of their series?
  4. Hikami–Lovejoy: the statement that relates the Kontsevich–Zagier type series F_t at a root of unity to U_t at the inverse root (theorem number, formula). Is there a statement there for |q| ≠ 1, or only at roots of unity?
  5. Lovejoy, *Quantum q-series identities*: one line on what kind of identity it is (roots of unity only?), and whether any of its examples is one of our series A_α, B_α for small k.
  6. For each paper: is there a place where a divergent sum at 1/q is replaced by a power series through a recurrence, as our rule does? (Yes or no, with the place.)
- **What depends on it.** The paragraph §1.4 (related work), not yet written, and the sentence of §1.1. With the answers it can be written without a statement from memory; the search request S6 covers the other half (the collapse).

- **Answer (23 Dec 2026, research session, Claude Opus 5.5).** Read **from the page images** (130 dpi unless stated):
  - BLR pp. 1–2, 4, 17–18 (150 dpi);
  - Li–Ngo–Rhoades I (`1311.3043v1.pdf`) pp. 1–8;
  - LNR II (`1311.3044v1.pdf`) pp. 4–6, 8, 10;
  - Krauel–Rolen–Woodbury (`1512.04452v2.pdf`) pp. 1–4;
  - Hikami–Lovejoy (`generalU_accepted.pdf`) pp. 1–3, 12;
  - Lovejoy (`quantumq_revised2.pdf`) pp. 1–12, every page.

  A text-layer search over all six papers (for "recurr", "q ↦ q⁻¹", "|q| > 1") was used only to find pages. Question 2 is checked by `psi_star/literature/check_l8_renorm.py` (exact, sympy, seconds).
  1. **BLR §4 (pp. 17–18), "five interesting directions":**
     - **1)** "As the example of σ, σ* indicates, it is worthwhile to look at the negative coefficients of the related Maass form. Thus, it is natural to ask: are there nice hypergeometric representations for the q-series formed by the negative coefficients of the Maass forms G_{j,k,ℓ} in Theorem 1.2? For example, one such series has the shape [the series quoted under L7, 2]. If so, do they have relations to the q-hypergeometric series defining the F_j-functions, as σ and σ* satisfy? Such a connection could help explain relationships between passing from positive to negative coefficients of Maass waveforms and letting q ↦ q⁻¹ in q-hypergeometric series. Examples of such relationships were observed by Li, Ngo, and Rhoades [12], and further commented on in [9]. However, the authors were unable to identify suitable Bailey pairs to make this idea work in our case." ("Theorem 1.2" is as printed; the G_{j,k,ℓ} are those of Theorem 1.1.)
     - **2)** "… we may also think of the Maass forms corresponding to the F_j-functions as components of vector-valued Maass waveforms … Is it possible to find nice q-hypergeometric interpretations for the corresponding positive (or negative) coefficients of the other components of such vectors as well? That is, are the q-series associated to the expansions of the Maass waveforms at other cusps than i∞ interesting from a q-series or combinatorial point of view?"
     - **3)** They define 𝒰_k^{(ℓ)}(x; q) := Σ_{n≥0} qⁿ(−x)_n(−q/x)_n H_n(k, ℓ; 0; q), "analogous to" Hikami–Lovejoy's U_k^{(ℓ)}, with "F_k^{(ℓ)}(ζ_N) = U_k^{(ℓ)}(−1; ζ_N⁻¹)". They ask: "Are the 𝒰_k^{(ℓ)}(−1; q) also quantum modular forms like the U_k^{(ℓ)}(−1; q)? Are they related at roots of unity to some sort of Kontsevich–Zagier type series?"
     - **4)** Hecke-type expansions of 𝒰_k^{(ℓ)}(−x; q) and U_k^{(ℓ)}(−x; q): "What sort of modular behavior is implied by these expansions?"
     - **5)** Hecke characters or multiplicative q-series ("as per the discussion in [12]").
     - **Our paraphrase in §1.1 is fair.** Two refinements:
       - (a) In 1), the relation q ↦ q⁻¹ is the motivation of the second question ("do they have relations to the q-hypergeometric series defining the F_j"), and the paper says it could not find suitable Bailey pairs. Worth quoting in §1.4.
       - (b) In 2), "the other components" are glossed by BLR as the expansions "at other cusps than i∞". By L7, 5, our k(k+1) components are exactly the S-images, so the paraphrase holds for the vector of the first family.
     - **What a theorem "the rule applied to F_j gives the negative coefficients" answers:**
       - The second half of 1) (a relation to the defining series under q ↦ 1/q), fully.
       - The first half of 1) (hypergeometric representations of the negative coefficients), in the form "multiple sum with the rule's functional". That is a representation, but not a closed q-hypergeometric series of the classical kind.
       - 2), for the vector of the first family: positive and negative coefficients of every component.
       - **Not** 3), 4), 5) (quantum modularity of 𝒰, modular meaning of the Hecke-type expansions, Hecke characters).
  2. **Li–Ngo–Rhoades.**
     - **Part I, Definition 1.2 (p. 2):** "(Renormalization) Let φ(z) = Σ_{n∈ℚ} h_n K₀(2πλ|n|y)e^{2πiλnx} for some λ ∈ ℚ⁺. Consider a q-hypergeometric series H(q) = Σ_{n=0}^∞ H_n(q) that converges for |q| < 1 such that H(q) = Σ_{n∈ℚ^±} h_n q^{λ|n|+α} for some α ∈ ℚ. When lim_{n→∞} H_n(q⁻¹) converges as a power series in q with |q| < 1, define … (1.2) 𝒮[H](q) := Σ_{n=0}^∞ (H_n(q⁻¹) − H_∞(q⁻¹)) − 𝒢[H](q), where H_∞(q⁻¹) := lim_{n→∞} H_n(q⁻¹) such that (1) 𝒢[H](q) vanishes to infinite order at every root of unity q where H(q⁻¹) converges. (2) 𝒮[H](q) converges for |q| < 1 and 𝒮[H](q) = −Σ_{n∈ℚ^∓} h_n q^{λ|n|−α}."
       - Definition 1.1 (p. 2): q-hypergeometric means H_{n+1}/H_n = R(q, qⁿ).
       - Remark (p. 3): "In certain cases, the construction in (1.2) is known as the 'sums of tails'."
       - It is a definition with a hypothesis, not a theorem: nothing in it guarantees that 𝒮[H] is the other half. That is shown example by example (σ in Example 1.3; W in Theorem 2.2).
     - **Part II** repeats it as Definition 1.4 (p. 5) for mock theta functions (condition (2) with the Zagier shadow).
     - **The exact condition** is that the terms H_n(q⁻¹), read as power series in q, converge to a power series H_∞(q⁻¹) as n → ∞. It is not convergence of the sum at 1/q, which the construction replaces by the sum of tails.
     - **It fails for F₁, …, F₄ for every k, including k = 1, in BLR's form (1.4).** Exact computation from BLR (1.1), (1.4), n ≤ 5, k ≤ 3, all ℓ: the n-th summand at q = 1/Q is a Laurent polynomial with lowest exponent −k·n(n+1) for F₁ and F₂, and −k·n² for F₃ and F₄. This agrees with BLR (1.3), H_n(k, ℓ; b; q⁻¹) = q^{(k−1)bn − 2(k−1)\binom{n+1}{2}}G_{k−1,ℓ,k,2n−b+1}(q) (p. 2, page image). So no limit H_∞ exists.
     - For k = 1, σ(q²) = 2F₂(1, 1; q) is renormalisable only after rewriting it in Ramanujan's form Σ q^{n(n+1)/2}/(−q)_n, where σ_n(q⁻¹) = 1/(−q; q)_n (LNR I, (1.4)).
     - **Our sentence is right but should be sharpened:** "needs the terms of the series, read at 1/q, to tend to a power series; for the series of [BLR] in the form (1.4) their lowest order is −k n(n+1) (resp. −k n²), for every k".
     - **Which series they treat:**
       - Part I treats σ and σ* (§1: Example 1.3, 𝒮[σ] = −σ*; Remark p. 6, 𝒮[𝒮[σ]] = σ).
       - Part I also treats W(q) = Σ_{n≥1}(−1; q²)_n(−1)ⁿqⁿ/(q; q²)_n (2.3), which is Corson–Favero–Liesinger–Zubairy's W₂ (KRW p. 2). Theorem 2.2: W = Σ_{n>0} T_W(8n−1)qⁿ and 𝒮[W] = −Σ_{n<0} T_W(8n+1)qⁿ = −Σ_{n≥0}(q; q²)_n(−1)ⁿqⁿ/(−q²; q²)_n; "the renormalization construction is an involution".
       - W₁ does not appear under that name in Part I (text search). KRW p. 2 say LNR "studied the functions W₁(q) and W₂(q)".
       - LNR II (p. 8) has its own series called F₁, …, F₄ ((2.3)–(2.6)), unrelated to BLR's. **Beware the clash of names.**
  3. **Krauel–Rolen–Woodbury, Theorem 1.1 (p. 3):** "Let g be any of the series f₁, f₂, …, f₈, L, LL. Then there is a component F_g of a vector-valued Maass waveform on SL₂(ℤ) of eigenvalue 1/4 such that F_g⁺ = C + q^α g for constants α and C given in … Table 1." This answers LNR's open problem.
     - **On negative coefficients and q ↦ q⁻¹** (Remarks (1), p. 4): they recall LNR's root-of-unity relations f₃(q⁻¹) = f₃(q), f₄(q⁻¹) = −f₄(q), f₅(q⁻¹) = −f₆(q), f₇(q⁻¹) = −f₈(q), L(q⁻¹) = LL(q), and write: "Indeed, after checking with a computer we suspect it can be shown that F⁻_{f₃}(q⁻¹) = −F⁺_{f₃}(q), F⁻_{f₄}(q⁻¹) = F⁺_{f₄}(q), F⁻_{f₅}(q⁻¹) = F⁺_{f₆}(q), F⁻_{f₆}(q⁻¹) = F⁺_{f₅}(q), and F⁻_{f₇}(q⁻¹) = e(−1/3)F⁺_{f₈}(q) … The general phenomenon behind these relations remains a mysterious direction meriting further investigation." These are conjectural, computer-suggested, about the Fourier halves.
     - Remark (3): "identify the other components of the vector-valued Maass waveforms … as q-hypergeometric series" (the same as BLR's 2)).
  4. **Hikami–Lovejoy, Theorem 1.2 (p. 3):** "F_t(ζ_N⁻¹) = U_t(−1; ζ_N)" (1.11).
     - F_t(q) := q^t Σ_{k_t≥…≥k₁≥0}(q)_{k_t}Π_{i=1}^{t−1}q^{k_i(k_i+1)}[k_{i+1}; k_i]_q (1.8), Hikami's generalised Kontsevich–Zagier series.
     - U_t is Definition 1.1 (1.10).
     - The vector-valued version is Theorem 5.5 (p. 12), F_t^{(m)}(ζ_N⁻¹) = U_t^{(m)}(−1; ζ_N) (5.20), with U_t^{(m)} from Definition 5.4.
     - **Only at roots of unity.** Of F(q) they write (p. 1): "F(q) does not converge on any open subset of ℂ, but it is well-defined at any roots of unity".
     - For |q| < 1 they have only the Hecke-type expansions of U_t, Theorem 1.3 ((1.12), (1.13)) and Theorem 5.6. No statement relates F_t to U_t off the unit circle.
  5. **Lovejoy, *Quantum q-series identities*.** Abstract: "an identity which does not hold as an equality between power series inside the unit disk in the classical sense, but does hold on a dense subset of the boundary – namely, at roots of unity."
     - Notation (1.22), (1.23) (p. 4): f =_q g and f =_{q⁻¹} g. The mechanism is truncation at a root of unity of terminating classical identities: (1.21), q-Pfaff–Saalschütz, Jackson, Sears, Jain, Singh, Watson.
     - **Roots of unity only.**
     - **None of the examples is one of our A_α, B_α.** By inspection of every displayed series, pp. 1–12: our series have the shape (−1)ⁿq^{n(n±1)/2}(q)_{n(−1)}·(polynomial in qⁿ)·H_n. Lovejoy's are single sums with linear exponents or with denominators such as (−q)_n.
     - The closest ones:
       - (1.10) σ = 1 + Σ(−1)ⁿq^{n+1}(q)_n = 2Σ(−1)ⁿ(q)_n;
       - (4.32)–(4.34) (p. 12), where the left side of (4.34) is Σ(q)_n(−1)ⁿq^{\binom{n+1}{2}}/(−q)_n, "a q-series with similar properties to σ(q) studied by Corson, Favero, Liesinger, and Zubairy" (KRW's W₁);
       - (5.1) (p. 12), the Hikami–Lovejoy duality for T(2, 2t+1) written with =_{q⁻¹}. Its right side is Hikami's F_t, a relative of H_n(k, ℓ; 1; q) through Hikami–Lovejoy, but not one of our series.
  6. **A divergent sum at 1/q replaced by a power series through a recurrence?**
     - **BLR: no.** Footnote 1 (p. 2): "F₂(k, ℓ; q) has a convergence issue, which we overcome by averaging over the even and odd partial sums with respect to n". This is at q inside the disc, by averaging, not at 1/q.
     - **LNR I: no.** Sums of tails plus a ghost, (1.2).
     - **LNR II: not at 1/q, but the closest precedent.** Remarks p. 6 (on M₁) and p. 8 (on their F₂): "The series defining … does not technically converge for |q| < 1. However, standard recurrence relations for the series extend converge into this domain. See (3.2) and the discussion thereafter." (3.2) (p. 10) is Fine's (2.4): "when |t| = 1, but t ≠ 1 and |q| < 1 the series converges via the recurrence F(a, b; t) = (1−b)/(1−t) + ((b − atq)/(1−t)) F(a, b; tq)". So a recurrence in t gives a value to a series whose terms do not tend to 0. That happens inside the disc, at |t| = 1, and not at 1/q or for the last index of a multiple sum. **Worth a "compare" in §1.4.**
     - **KRW: no** (only the computer-suggested formal relations above).
     - **Hikami–Lovejoy: no** (roots of unity).
     - **Lovejoy: no** (roots of unity, truncation).
  - **Side check, main.tex line 280** ("In [BLR] the first is taken from Hikami and Lovejoy [HL] and the second from Lovejoy [Lo]"): **right**. BLR Lemma 3.1, proof (p. 14, page image): "The Bailey pair relative to 1 was established in [7, Section 5]", with [7] = Hikami–Lovejoy; the pair relative to q comes from "part (i) of Theorem 1.1 of [13]" with K → k, ℓ → k − ℓ, where [13] = Lovejoy, *Bailey pairs and indefinite quadratic forms*, JMAA 410 (2014).

### L9 — **answered 23 Dec 2026 (answer below; (Q1) settled from Duke late on 23 Dec; Gordon–McIntosh still not available)** — (23 Dec 2026, Fable). The literature inputs of the z-family paper, Part I (`papers/zfamily-1-exact-formula/`)

- **Papers.** In `papers/` according to `library.md`: `0807.4834v1.pdf` (Zwegers, thesis), `1304.2705v1.pdf` (Garoufalidis–Kashaev), `2111.04763v2.pdf` (Garoufalidis–Gu–Mariño–Wheeler), `2111.06645v3.pdf` (Garoufalidis–Zagier), Andrews–Garvan (Adv. Math. 73). **Probably not in `papers/`:** Gordon–McIntosh, *A survey of classical mock theta functions* (Dev. Math. 23, Springer 2012; the law of χ₀, χ₁ was quoted in v24 from a later paper, arXiv:2604.20034); Faddeev–Kashaev–Volkov, *Strongly coupled quantum discrete Liouville theory I* (Comm. Math. Phys. 219 (2001); arXiv:hep-th/0006156; reference from memory, please confirm that this is where the Fourier transform of the quantum dilogarithm is); Wheeler's thesis (Bonn 2023); Slater's list (Proc. London Math. Soc. 54 (1952)). Looked first: the rows of these papers in `library.md` (Zwegers §4.4 and Proposition 4.13 read by Opus on 30 Nov; Watson's identities in Andrews–Garvan compared with v30 §1 by Opus on 29 Nov; Garoufalidis–Kashaev §1 read on 30 Nov). Those readings were not made for a citation and may rest on the text layer; here the exact statements are needed.
- **Our statements.** `papers/zfamily-1-exact-formula/main.tex` (Sections 1 to 4 written; README of the folder for the plan). The inputs of stage 5 are listed in `docs/addendum-v24.md` §4 ((Q1), (Q2), (S1) to (S6)), `docs/addendum-v18.md` §3.1 (four identities 'in Slater's list') and `docs/addendum-v30.md` §1 ((R3), (R4)).
- **Questions.**
  1. **The Fourier transform of the quantum dilogarithm.** Where is it printed (Faddeev–Kashaev–Volkov; also Garoufalidis–Kashaev, or Garoufalidis–Kashaev, *Resurgence of Faddeev's quantum dilogarithm*, `2008.12465v2.pdf`), and in which normalisation? Our Lemma 4.2 (ii): with Φ_b(y) = (−q^{1/2}e^{2πby}; q)∞/(−p·e^{2πy/b}; p²)∞, q = e^{2πib²}, p = e^{−πi/b²}, c_b = i(b + 1/b)/2: ∫_C Φ_b(y)e^{2πiϱy}dy = −ib·((q; q)∞/(p²; p²)∞)·e^{2πic_bϱ}/Φ_b(−ϱ − c_b) and ∫_L e^{2πiϱy}/Φ_b(y) dy = (i/b)·((p²; p²)∞/(q; q)∞)·e^{−2πic_bϱ}·Φ_b(ϱ + c_b). Is this the printed formula after the change of normalisation, and is the printed one stated for real b only?
  2. **Garoufalidis–Kashaev.** Quote Theorem 1.1 (the factorisation of the state integral) with its hypothesis on the parameters (A, B). Our integral I(u) = ∫ e^{−πiy² + 2πuy}/Φ_b(y) dy is, by the inversion relation, an integral of Φ_b(−y)e^{−2πiy²}: is it inside or outside their range, and do they say what happens outside? (The announcement says 'outside the range of parameters treated in [GK]'; Remark 4.3 of the paper says that our contour cannot be closed.)
  3. **Garoufalidis–Gu–Mariño–Wheeler.** One or two sentences, quoted, for each of: the 3 × 3 matrix with a trivial row; the state integral with the kernel of tanh type; its factorisation into q-series and dual series. The paper's §1.3 says that the structure of our formula 'is the one found' there for the figure-eight knot; is that a fair description?
  4. **Zwegers' thesis, Propositions 4.10 and 4.13** (and Gordon–McIntosh, if Mario can get it): the transformation laws of the fifth-order functions f₀, f₁, ψ₀, ψ₁ (and of χ₀, χ₁, F₀, F₁, φ₀, φ₁ as far as they are needed in v24), quoted exactly, with the definition of the Mordell integral that occurs (our L(r, α) of v24 §3) and the conventions (q = e^{−α}, q₁ = e^{−β}, αβ = π², or others). From the page images.
  5. **The classical identities.** For each of (S1) to (S6) of v24 §4 and the four identities of v18 §3.1: is it in Slater's list (number), or in another standard source (Rogers, Watson, Andrews' book), and does the printed form agree with ours? For (Q1), the transformation of the Rogers–Ramanujan pair G, H under τ ↦ −1/τ: a source with the exact statement.
  6. **(R3), (R4) of v30 §1** come from relations of Ramanujan's last letter as proved by Watson (1937). Give the printed relations (Watson's paper or Andrews–Garvan (2.12)R to (2.21)R) from the page image, so that the paper can cite them.
- **What depends on it.** Stage 5 of the paper (Section 11, Theorem 2.6: the classical points) is not written before the answers to 4, 5, 6: it is 'proved, given' exactly these statements, and they have to be cited as printed. Questions 1 to 3 decide the wording of Lemma 4.2, Remark 4.3 and §1.3 (two draft notes in the text). If a printed statement differs from ours, the text says which form is used and where the difference lies.
- **Reading.** From the page images for every formula.
- **Answer (23 Dec 2026, research session, Claude Opus 5.5).** Every formula below was read **from the page images** (110–130 dpi; one crop at 300 dpi). Each one was then checked by computation, unless the text says otherwise. Two new local copies: `papers/0006156v1.pdf` (Faddeev–Kashaev–Volkov, arXiv:hep-th/0006156v1, 20 pp.) and `papers/2604.20034.pdf` (Costin–Dunne–Saraeb, *On uniqueness of mock theta functions*, v1). Wheeler's thesis was already local (`papers/Wheeler_thesis_Bonn_2023.pdf`); nothing was asked of it here. **Not available:** Gordon–McIntosh (Dev. Math. 23) and Slater 1952 itself. Slater's numbers below are taken from Sills' book, which prints the list with them.
  1. **Fourier transform: Faddeev–Kashaev–Volkov, Comm. Math. Phys. 219 (2001), §6, pp. 15–17 of the arXiv version.** The reference from memory is right.
     - **Their function.** (15) defines e_b(z) by Faddeev's integral. (21) gives the product form e_b(z) = (e^{2π(z+c_b)b}; q²)∞/(e^{2π(z−c_b)b^{−1}}; q̄²)∞, with q = e^{iπb²}, q̄ = e^{−iπb^{−2}}, and c_b = i(b + b^{−1})/2 on p. 15.
     - **b is complex.** They write: "we choose b to lay in the first quadrant of the complex plane, namely Re b > 0, Im b ≥ 0, which implies that Im τ > 0, τ ≡ b²". So b is **not** restricted to real values. (Strictly, Im b = 0 gives τ real; the product (21) needs Im b > 0.) The inversion relation (16) is e_b(z)e_b(−z) = e^{iπz²−iπ(1+2c_b²)/6}.
     - **The transforms.** §6.4, (30) and (31), p. 17:
       - φ₊(w) ≡ ∫_ℝ e_b(x)e^{2πiwx}dx = e^{2πiwc_b − iπ(1−4c_b²)/12}/e_b(−w − c_b) = e^{−iπw² + iπ(1−4c_b²)/12}·e_b(w + c_b);
       - φ₋(w) ≡ ∫_ℝ e_b(x)^{−1}e^{2πiwx}dx = e^{−2πiwc_b + iπ(1−4c_b²)/12}·e_b(w + c_b) = e^{iπw² − iπ(1−4c_b²)/12}/e_b(−w − c_b).
       - They are obtained as limits of the "integral Ramanujan identity" (23), (26)–(27): Ψ(u, v, w) = ∫_ℝ e_b(x + u)/e_b(x + v)·e^{2πiwx}dx with the conditions (24). Their remark (25) says these conditions relax by deforming the path, keeping the two ends in the sectors ±(|arg x| − π/2) > arg b. The proof there is a sketch: "using the residue method, we easily come to the following result".
       - (32) gives the inverse transforms, "where the pole at y = 0 is surrounded from below".
     - **Comparison with Lemma 4.2 (ii)** (`psi_star/literature/check_fkv_l9.py`, 15 s, PASS):
       - (a) e_b(z) = Φ_b(z) of the paper (our q = FKV's q², our p² = FKV's q̄²), checked at complex b and z.
       - (b) The constants agree: e^{−iπ(1−4c_b²)/12} = −ib·(q; q)∞/(p²; p²)∞ and e^{iπ(1−4c_b²)/12} = (i/b)·(p²; p²)∞/(q; q)∞. So **(30) and (31) are exactly the two formulas of Lemma 4.2 (ii)**, with w = ϱ. The only difference is the contour: FKV integrate over ℝ, the paper over C and L, which is the deformation their (25) describes.
       - (c) The first formula is checked by quadrature on C itself at b = 1.1 + 0.3i, two values of ϱ, to 10⁻²⁰. My first run disagreed; the cause was the branch of q^{1/2} in my own script (the paper's q^{1/2} is e^{πix}, not the principal root). It is not a discrepancy in the paper.
     - **Garoufalidis–Kashaev.** Neither GK paper prints this transform. 1304.2705 has no Fourier transform. 2008.12465 p. 10, (34)–(43), Fourier-transforms log(1 + e^{θy}) and 1/(1 + e^{y−z}) for its integral formula of log Φ_b, which is not this formula.
     - **Suggested wording for the remark after Lemma 4.2:** "These are the Fourier transformation formulas (30), (31) of Faddeev, Kashaev and Volkov [FKV, §6.4], who take b in the first quadrant; the constants e^{∓iπ(1−4c_b²)/12} there equal −ib(q;q)∞/(p²;p²)∞ and (i/b)(p²;p²)∞/(q;q)∞. They integrate over ℝ; our contours are deformations of the kind described in their (25)."
  2. **Garoufalidis–Kashaev, 1304.2705v1, pp. 2–3.**
     - **Their Φ_b.** (1) is Φ_b(x) = (e^{2πb(x+c_b)}; q)∞/(e^{2πb^{−1}(x−c_b)}; q̃)∞ with q = e^{2πib²}, q̃ = e^{−2πib^{−2}}, Im(b²) > 0. This is the same function as the paper's (e^{2πbc_b} = −q^{1/2}, e^{−2πc_b/b} = −p, q̃ = p²).
     - **Their range.** p. 2, verbatim: "For natural numbers A, B with B > A > 0, we consider the absolutely convergent integral 𝓘_{A,B}(b) = ∫_{ℝ+iε} Φ_b(x)^B e^{−Aπix²} dx with small positive ε. The condition B > A > 0 ensures not only the convergence of 𝓘_{A,B}(b) for Im(b²) > 0, but also the convergence of the q-series and the q̃-series (for |q|, |q̃| < 1) that appear in Theorem 1.1 below."
     - **Their series.** (2): F_{A,B}(q, x) = Σ_{m≥0}(−1)^{Am}q^{Am(m+1)/2}x^m/(q)_m^B and F̃_{A,B}(q, x) = F_{B−A,B}(q, x).
     - **Theorem 1.1, (7), p. 3:** 𝓘_{A,B}(b) = (q̃/q)^{(B−3A)/24}·e^{πi(B+2(A+1))/4}·⟨P_{A,B}(F_{A,B}(q, x)F̃_{A,B}(q̃, x̃))⟩. Here P_{A,B} is the operator-valued residue (4)–(5), and ⟨F⟩ = F(1, 1) by (6). The proof (§2.4) again says "Fix natural numbers A and B with B > A ≥ 1".
     - **Our integral.** I(u) = ∫_L e^{−πiy²+2πuy}/Φ_b(y)dy. By the inversion relation and y → −y it is Φ_b(0)^{−2}·∫ Φ_b(y)e^{−2πiy² − 2πuy}dy, that is B = 1, A = 2, with a linear term. This is **outside** their range: it needs B > A, and with B = 1 no natural A qualifies.
     - **Outside the range they say nothing more.** The only statement is the one quoted. Two consequences can be read off from their own definitions:
       - on their contour ℝ + iε our integrand grows (|e^{−πix²}| = e^{2πεRe x}), so the integral does not converge there; the paper needs the turned line L;
       - their dual series F̃_{2,1} = F_{−1,1} has q^{−m(m+1)/2} and diverges.
     - So the announcement's "outside the range of parameters treated in [GK]" is accurate. Remark 4.3 (A = 2, the contour cannot be closed) is consistent with it.
  3. **Garoufalidis–Gu–Mariño–Wheeler, 2111.04763v2.**
     - **The trivial row.**
       - §1.2, p. 4: "completing the matrix J^red(x, q) to a square matrix with one extra row (namely (1, 0, . . . , 0)^T) and column, whose distinguished (σ₀, σ₁) entry is conjecturally the Gukov–Manolescu series".
       - §2.2, (12), p. 8: J_m(q) = [[1, G_m^{(2)}(q), G_{m+1}^{(2)}(q)], [0, G_m^{(1)}(q), G_{m+1}^{(1)}(q)], [0, G_m^{(0)}(q), G_{m+1}^{(0)}(q)]]. The trivial entries form the first **column**, (1, 0, 0)^T, and the new series G^{(2)} fill the top row.
     - **The tanh kernel.** §2.6, (73), p. 21: 𝒵(τ) = −(i/(2b³))∫_𝒞 tanh(πy/b)·Φ_b(−y + i/(2b))/Φ_b(y − i/(2b)) dy, over "the horizontal contour 𝒞 slightly below the horizontal line Im(y) = Re(b^{−1})/2". Then §2.7, (76): the descendants 𝒵_{λ,μ}(τ) carry the extra factor e^{−2π(λb−μb^{−1})y}.
     - **Factorisation.** Theorem 7, (78), p. 22: 𝒵_{λ,μ}(τ) = q^{λ/2}(−1)^μ(G_λ^{(2)}(q) + τ^{−1}G_λ^{(1)}(q)L_μ^{(0)}(q̃) − τ^{−2}G_λ^{(0)}(q)L_μ^{(1)}(q̃)) + ½q^{λ/2}(−1)^μ(τ^{−1}G_λ^{(1)}(q)G_μ^{(0)}(q̃) − τ^{−2}G_λ^{(0)}(q)G_μ^{(1)}(q̃)). The proof: "This follows by applying the residue theorem to the state-integral (76), along the lines of the proof of Theorem 1.1 in [GK17]". Theorem 10 then says W_{S,λ,μ} = J_λ(q̃)^{−1}diag(τ^{3/2}, τ^{1/2}, τ^{−1/2})J_μ(q) "extends to a holomorphic function on ℂ′ and equals to the matrix (𝒵_{λ+i,μ+j}(τ)) (for i, j = 0, 1, 2), up to left-multiplication by a matrix of automorphy factors".
     - **Verdict: fair, with two precisions.** In the paper the q-series F stands alone (it pairs with the 1), and the dual series 𝒲 pair with state integrals. Rearranged, the kernel integral J = F/(iPe^{−πia}) + (state integrals)·(dual series) has the same shape as (78): a q-series alone plus terms bilinear in q-series and q̃-series. The kernel 1/(1 + e^{2πy/b}) = (1 − tanh(πy/b))/2 even has the same argument πy/b as GGMW's tanh.
       - (i) In GGMW the trivial entries are a column (1, 0, 0)^T of J_m(q), "one extra row (1, 0, …, 0)^T and column" in their words, not "a row with a trivial entry".
       - (ii) Their statements about the 4₁ knot mix theorems (Theorems 7 and 10, proofs by residues) with conjectures (Stokes constants, the Gukov–Manolescu entry). Our sentence should cite the theorems.
     - **Suggested wording:** "…the one found by Garoufalidis, Gu, Mariño and Wheeler [GGMW, §2.2 and Theorem 7] for the figure-eight knot, where the matrix of q-series is completed by a trivial column (1, 0, 0)^T and the new entry is a state integral with the kernel tanh(πy/b) that factorises into a q-series plus products of q-series and q̃-series."
  4. **Zwegers' thesis (0807.4834v1, book pp. 64–83), from the page images.**
     - **Conventions.** τ ∈ ℋ, q = e^{2πiτ}, ζ_n = e^{2πi/n}, and the laws are for τ → τ + 1 and τ → −1/τ. This is **not** q = e^{−α}, αβ = π². The definitions of the functions are Watson's, p. 64, e.g. f₀(q) = Σq^{n²}/(−q; q)_n. Note: pp. 72–73 list the eight functions by Andrews' Hecke-type identities, and p. 73 says "Note that there are mistakes in the 3rd and 8th formula in [2]. We will use these identities as the definitions".
     - **Mordell integral.** Definition 1.1, p. 6: h(z) = h(z; τ) := ∫_ℝ e^{πiτx² − 2πzx}/cosh πx dx (z ∈ ℂ, τ ∈ ℋ). Proposition 1.2 (5): h(z/τ; −1/τ) = √(−iτ)·e^{πiz²/τ}h(z; τ).
     - **Proposition 1.10, p. 14:** (1) R(u; τ + 1) = e^{−πi/4}R(u; τ); (2) (1/√(−iτ))·e^{πiu²/τ}R(u/τ; −1/τ) + R(u; τ) = h(u; τ). This is the only place where h enters the fifth-order laws.
     - **Definition 4.1, p. 64:** R_{a,b}(τ) = Σ_{ν∈a+ℤ} sgn(ν)β(2ν²y)e^{−πiν²τ − 2πiνb}, with y = Im τ. Proposition 4.2 (1), p. 65: R_{a,b}(τ) = ie^{−πi(a−½)²τ − 2πi(a−½)b}R((a − ½)τ + b + ½; τ) for a ∈ (0, 1), b ∈ ℝ.
     - **Proposition 4.10, pp. 75–76:** F_{5,1} = H_{5,1} + G_{5,1}.
       - F_{5,1} = (q^{−1/60}f₀(q), q^{11/60}f₁(q), q^{−1/240}(−1 + F₀(q^{1/2})), q^{71/240}F₁(q^{1/2}), q^{−1/240}(−1 + F₀(−q^{1/2})), q^{71/240}F₁(−q^{1/2}))^T (p. 74).
       - H_{5,1} = (1/(2η(τ)))·(ϑ_{(1/10,0),(0,1/4)}, ϑ_{(3/10,0),(0,1/4)}, ϑ_{(1/5,1/4),(1/2,1)}, ϑ_{(2/5,1/4),(1/2,2)}, ζ₈ϑ_{(1/5,1/4),(0,1/4)}, ζ₈ϑ_{(2/5,1/4),(0,1/4)})^T(τ), with A = [[5, 0], [0, −2]], c₁ = (2, 5)^T, c₂ = (−2, 5)^T.
       - G_{5,1}(τ) = ½·(2ζ₁₂R_{1/30,5/2} + 2ζ₁₂^{−1}R_{11/30,5/2}; 2ζ₁₂R_{13/30,5/2} + 2ζ₁₂^{−1}R_{23/30,5/2}; −R_{19/60,0} − R_{29/60,0} + R_{49/60,0} + R_{59/60,0}; −R_{13/60,0} − R_{23/60,0} + R_{43/60,0} + R_{53/60,0}; ζ₂₄^{−5}R_{19/60,5/2} + ζ₂₄^{5}R_{29/60,5/2} + ζ₂₄R_{49/60,5/2} + ζ₂₄^{−1}R_{59/60,5/2}; ζ₂₄R_{13/60,5/2} + ζ₂₄^{−1}R_{23/60,5/2} + ζ₂₄^{−5}R_{43/60,5/2} + ζ₂₄^{5}R_{53/60,5/2})^T(30τ).
       - (1) H_{5,1}(τ + 1) = [ζ₆₀^{−1} ⊕ ζ₆₀^{11} ⊕ (the 4 × 4 block swapping components 3↔5 and 4↔6 with ζ₂₄₀^{−1}, ζ₂₄₀^{71})]H_{5,1}(τ), and H_{5,1}(−1/τ) = √(−iτ)·(2/√5)·M₅H_{5,1}(τ).
       - M₅ = [[0, 0, √2 s₁, √2 s₂, 0, 0], [0, 0, √2 s₂, −√2 s₁, 0, 0], [s₁/√2, s₂/√2, 0, 0, 0, 0], [s₂/√2, −s₁/√2, 0, 0, 0, 0], [0, 0, 0, 0, s₂, s₁], [0, 0, 0, 0, s₁, −s₂]], with s_j = sin(jπ/5).
       - H_{5,1} is an eigenfunction of Ω_{1/2} with eigenvalue 3/16. (2) G_{5,1} is bounded as τ ↓ ξ ∈ ℚ.
     - **Proposition 4.13, pp. 80–81:** F_{5,2} = H_{5,2} + G_{5,2}.
       - F_{5,2} = (2q^{−1/60}ψ₀(q), 2q^{11/60}ψ₁(q), q^{−1/240}φ₀(−q^{1/2}), −q^{−49/240}φ₁(−q^{1/2}), q^{−1/240}φ₀(q^{1/2}), q^{−49/240}φ₁(q^{1/2}))^T (p. 79).
       - H_{5,2} = (1/(2η(τ)²))·(2ζ₁₂η(2τ)ϑ_{(1/10,1/6),(0,1/6)}, 2ζ₁₂η(2τ)ϑ_{(3/10,1/6),(0,1/6)}, ζ₆₀^{−1}η(τ/2)ϑ_{(1/5,1/6),(1/10,1/6)}, ζ₆₀^{−7}η(τ/2)ϑ_{(2/5,1/6),(1/10,1/6)}, ζ₁₆η((τ+1)/2)ϑ_{(1/5,1/6),(0,1/6)}, ζ₁₆η((τ+1)/2)ϑ_{(2/5,1/6),(0,1/6)})^T(τ), with A = [[5, 0], [0, −3]], c₁ = (3, 5)^T, c₂ = (−3, 5)^T (Lemma 4.11).
       - G_{5,2}(τ) = −½·(the same vector of R's as G_{5,1})(30τ), so G_{5,2} = −G_{5,1}.
       - (1) The same T-matrix as in 4.10, and H_{5,2}(−1/τ) = √(−iτ)·(2/√5)·M₅H_{5,2}(τ) "with M₅ as in Proposition 4.10"; eigenvalue 3/16. (2) G_{5,2} is bounded as τ ↓ ξ ∈ ℚ.
     - **Then Proposition 4.14:** F₅ := F_{5,1} + F_{5,2} is a vector-valued modular form of weight ½ with the same two transformation matrices. Its six components, p. 83, include q^{−1/60}f₀(q) + 2q^{−1/60}ψ₀(q) and q^{11/60}f₁(q) + 2q^{11/60}ψ₁(q), which is the remark "which integral" of v24 §2.
     - **χ₀, χ₁ are not treated** by Zwegers (p. 83: identities for them "are not available in the literature, as far as I know"). He only states triple-sum identities without proof.
     - **What this means for the paper.** Zwegers states the laws for the completed vectors, with R_{a,b}. He prints **no law with a Mordell integral of the form L(r, α)**. The laws with h follow from Propositions 1.10 (2) and 4.2 (1), so a citation of Zwegers for the "transformation laws of ψ₁, ψ₀, f₁, f₀ with Mordell integrals" must say that they are derived from 4.10/4.13 through Proposition 1.10. I did not carry out that derivation here.
     - **The χ-law with L(r, α).** The only printed form I can read is arXiv:2604.20034v1, p. 5 (pages read; the paper is now local):
       - Its convention, (7): Q = q² = e^{−2α}, Q₁ = q₁² = e^{−2π²/α}, so q = e^{−α}, q₁ = e^{−π²/α}.
       - (4): χ₀(q) := Σ qⁿ/(q^{n+1}; q)_n and χ₁(q) := Σ qⁿ/(q^{n+1}; q)_{n+1}.
       - (5): L(r, α) = ∫₀^∞ e^{−3αx²/2}·(cosh((3r − 2)αx) + cosh((3r − 1)αx))/cosh(3αx/2) dx, "([2], page 118)".
       - (6a): q^{−1/120}(χ₀(q) − 2) = −√(π(5−√5)/(5α))·q₁^{−1/30}(χ₀(q₁⁴) − 2) − √(π(5+√5)/(5α))·q₁^{71/30}χ₁(q₁⁴) − √(135α/(2π))·L(1/5, 5α).
       - (6b): q^{71/120}χ₁(q) = −√(π(5+√5)/(5α))·q₁^{−1/30}(χ₀(q₁⁴) − 2) + √(π(5−√5)/(5α))·q₁^{71/30}χ₁(q₁⁴) − √(135α/(2π))·L(2/5, 5α).
       - They are stated "for Re(α) > 0 [2, p. 118]", with [2] = Gordon–McIntosh. Checked as printed by `psi_star/literature/check_cds_chi_law.py` (10 s, PASS): α = 0.7, 1.3, 2.1 and 1 + 0.4i, to 10⁻³⁰. (My first complex run failed through the branch of q^{−1/120} in my script; with the powers taken as e^{−αs} it passes.) This is the form (Q2) of v24.
       - **Gordon–McIntosh itself is still unread** (not local; Mario would have to obtain Dev. Math. 23, the chapter "A survey of classical mock theta functions", p. 118).
  5. **The classical identities: Slater numbers from Sills' book**, `papers/Sills_InvitationToRogersRamanujan_2018.pdf`, Appendix A, book pp. 174 and 186 (PDF pp. 197, 209). Notation p. 169: χ(q) = (−q; q²)∞. In Sills, (S1) and (S2) appear as χ(−q²)G(q) and χ(−q²)H(q), which is the same since 1/(−q²; q²)∞ = (q²; q⁴)∞; (S3)–(S6) appear as G(q⁴)/χ(−q) etc. All six were checked as printed in Sills by `psi_star/literature/check_sills_slater_l9.py` (exact series to q²⁰⁰, 2 s, PASS).
     - (S1) Σ q^{n²}/(q⁴; q⁴)_n = χ(−q²)G(q): **Slater 20**, Sills (A.45), [Rog94, p. 330].
     - (S2) Σ q^{n²+2n}/(q⁴; q⁴)_n = χ(−q²)H(q): **Slater 16**, (A.44), [Rog17, p. 331, above (7)].
     - (S3) Σ q^{m²}/(q)_{2m} = G(q⁴)/χ(−q): **Slater 79**, (A.158), [Rog94, p. 330 (3)]. The same sum is also **Slater 98**, (A.160), with the quintuple-product form Q(q¹⁰, −q²)/(q)∞.
     - (S4) Σ q^{m²+m}/(q)_{2m+1} = H(−q)/χ(−q): **Slater 94**, (A.161), [Rog94, p. 331, eq. (6)].
     - (S5) Σ q^{m²+m}/(q)_{2m} = G(−q)/χ(−q): **Slater 99**, (A.159), [Rog94, p. 332, eq. (13)].
     - (S6) Σ q^{m²+2m}/(q)_{2m+1} = H(q⁴)/χ(−q): **Slater 96**, (A.162), [Rog94, p. 331, eq. (7)].
     - The four identities of v18 §3.1 are (S3), (S4) and (S1), (S2) at the nome r. Rog94 = Rogers, Proc. London Math. Soc. 25 (1894); Rog17 = Rogers, Proc. London Math. Soc. (2) 16 (1917). These are Sills' citations; I did not see Slater's or Rogers' pages.
     - **(Q1), the S-transformation of (q^{−1/60}G, q^{11/60}H): no printed source found locally.** It is not in Andrews–Berndt Part I (text search) or Sills. Zwegers' M₅ has the block (2/√5)·[[s₂, s₁], [s₁, −s₂]], but for theta functions, not for G, H. Duke, *Continued fractions and modular functions*, Bull. AMS 42 (2005), is open access, but ams.org refused the automated download (it served an HTML page, deleted again). **Ask Mario** to fetch it in his browser, or name another source he prefers.
  6. **Watson's relations: Andrews–Garvan, Adv. Math. 73 (1989), pp. 244–245** (`papers/1-s2.0-0001870889900704-main.pdf`, page images at 110 dpi, one crop at 300 dpi). Definitions (2.1)–(2.10) as in Watson. Note (2.3) ψ₀(q) = Σ_{n≥1}q^{n(n+1)/2}(−q; q)_{n−1}, which is the paper's qF(q; q), and (2.5) χ₀ has two printed forms, both checked. They write: "In this last letter to G. H. Hardy [11, p. 354], Ramanujan asserted relationships holding in each family. These assertions were all proved by G. N. Watson [13] … The identities established by Watson are"
     - (2.12)R φ₀(−q) + χ₀(q) = 2F₀(q)
     - (2.13)R f₀(−q) + 2F₀(q²) − 2 = ϑ₄(0, q)G(q)
     - (2.14)R φ₀(−q²) + ψ₀(−q) = ϑ₄(0, q)G(q)
     - (2.15)R 2φ₀(−q²) − f₀(q) = ϑ₄(0, q)G(q)
     - (2.16)R ψ₀(q) − F₀(q²) + 1 = qψ(q²)H(q⁴)
     - (2.17)R χ₁(q) − q^{−1}φ₁(−q) = 2F₁(q)
     - (2.18)R f₁(−q) − 2qF₁(q²) = ϑ₄(0, q)H(q)
     - (2.19)R q^{−1}φ₁(−q²) + ψ₁(−q) = ϑ₄(0, q)H(q)
     - (2.20)R 2q^{−1}φ₁(−q²) + f₁(q) = ϑ₄(0, q)H(q)
     - (2.21)R ψ₁(q) − qF₁(q²) = ψ(q²)G(q⁴)
     - with (2.22) ϑ₄(0, q) = Σ(−1)ⁿq^{n²} = (q; q)∞/(−q; q)∞ and (2.23) ψ(q) = Σ_{n≥0}q^{n(n+1)/2} = (q²; q²)/(q; q²) [13, p. 276]. **The ∞ subscripts are missing in (2.23) as printed** (300 dpi crop). This is a harmless misprint: the product must be infinite. Cite it as (q²; q²)∞/(q; q²)∞.
     - (2.24), (2.25): the Rogers–Ramanujan G, H as sums and products.
     - **Checked literally as printed**, all ten relations and the sum = product forms of (2.22)–(2.25), with `psi_star/literature/check_andrews_garvan_watson.py` (exact series to q¹⁴⁴, 2 s, PASS). The forms of `addendum-v30.md` §1 are related to the printed ones as follows; they hold in the same run:
       - (R1) is (2.12)R and (R2) is (2.17)R times q.
       - (A0) is (2.13)R = (2.14)R at q → −q.
       - (A1) is (2.18)R = (2.19)R at q → −q.
       - The other chain members quoted in v30 are (2.15)R, (2.20)R, (2.16)R, (2.21)R.
     - So (R3), (R4) of v30 can be cited as "proved from Watson's identities (2.12)R–(2.14)R, (2.17)R–(2.19)R as listed by Andrews–Garvan [AG, p. 244–245]; Watson, Proc. London Math. Soc. 42 (1937)".
  - **Still open, for Mario:**
    - (a) Gordon–McIntosh (Developments in Math. 23, Springer 2012), p. 118, for (Q2) at first hand;
    - (b) ~~a printed source for (Q1)~~ **settled 23 Dec 2026 (late), see below;**
    - (c) optionally, Slater 1952 itself, if the paper should cite Slater's page and not only her numbers.
  - **Addendum (23 Dec 2026, late, research session): (Q1) from Duke.** Mario fetched W. Duke, *Continued fractions and modular functions*, Bull. AMS 42 (2005) 137–162 (`papers/dukes_bams4.pdf`). Read from the page image of p. 9 (§4); script `psi_star/literature/check_duke_rr.py`, PASS.
    - **What Duke prints:**
      - (4.5): the transformation law of the theta constants θ[ε; ε′], cited from [FK, Thm 1.11 p. 81].
      - (4.7): θ[ε; ε′](−1/τ) = e(−1/8)√τ e(εε′/4) θ[ε′; −ε](τ).
      - (4.8): the product formula.
      - (4.9): r(τ) = e(−1/10) θ[3/5; 1](5τ)/θ[1/5; 1](5τ).
      - The computation of r(−1/τ) through the five-term sums Σ_k θ[(1+2k)/5; 3](5τ) and Σ_k θ[(1+2k)/5; 1](5τ).
      - (4.10): r(−1/τ) = ((e(1/5) − e(4/5)) r(τ) + (e(3/5) − e(2/5)))/((e(3/5) − e(2/5)) r(τ) − (e(1/5) − e(4/5))) = T r(τ), "and this can be written r(−1/τ) = (−(1 + √5) r(τ) + 2)/(2 r(τ) + 1 + √5)".
    - **What follows for (Q1).** (4.10) is the quotient 𝔥/𝔤 of (Q1): (Q1) gives 𝔥(−1/τ)/𝔤(−1/τ) = (s₁ − s₂ r)/(s₂ + s₁ r), and this equals Duke's form because s₂/s₁ = (1 + √5)/2. Checked to 10⁻³¹ at three points.
    - **The vector form itself (with the factor 2/√5 and the signs) is not printed by Duke.** It follows from his ingredients:
      - 𝔤 = e(−1/20) θ[1/5; 1](5τ)/η(τ) and 𝔥 = e(−3/20) θ[3/5; 1](5τ)/η(τ), from (4.8) (checked to 10⁻³⁰);
      - Duke's own computation of the numerator and denominator before (4.10);
      - η(−1/τ) = √(τ/i) η(τ).
    - **The overall sign** is fixed by 𝔤(i), 𝔥(i) > 0 (1.1125, 0.3160).
    - **Suggested citation:** "(Q1) is classical; its projective form is [Duke 2005, (4.10)], and the vector form follows from [Duke, (4.7)–(4.9)] and the transformation of η."

  - **Addendum 2 (23 Dec 2026, late, research session): Watson 1937 at first hand.** Mario fetched G. N. Watson, *The mock theta functions (2)*, Proc. London Math. Soc. (2) 42 (1937) 274–304 (local copy: `papers/The Mock Theta Functions (2) (Watson, G. N) (z-library.sk, 1lib.sk, z-lib.sk).pdf`, 31 pp., a scan). Read from the page images, pp. 275–279 and §6 (pp. 292–294). Script `psi_star/literature/check_watson_1937.py`: 26 checks, power series to q¹²⁹, **all hold as printed**.
    - **Notation (p. 275):** Π_m(x, q) = ∏_{r=0}^{m−1}(1 + xq^r), with a plus sign, so Π_n(−q, q) = (q; q)_n. Also ϑ₄(0, q) = Π∞(−q, q)/Π∞(q, q) (J1), and ψ(q) = Σ q^{n(n+1)/2}.
    - **Definitions:** f₀, φ₀, ψ₀, F₀, χ₀ (p. 277, compact forms p. 278); f₁, φ₁, ψ₁, F₁, χ₁ (p. 278). The footnote on p. 278 notes "a trivial misprint in the definition of φ₁(q) in Ramanujan's Collected papers (1927), 355".
    - **The relations, as printed:**
      - (B₀) φ₀(−q) + χ₀(q) = 2F₀(q); (B₁) χ₁(q) − q⁻¹φ₁(−q) = 2F₁(q).
      - (C₀) and (C₁), with the right sides ϑ₄(0, q)G(q) (remark p. 278) and ϑ₄(0, q)H(q).
      - (D₀) ψ₀(q) − F₀(q²) + 1 = qψ(q²)H(q⁴); (D₁) ψ₁(q) − qF₁(q²) = ψ(q²)G(q⁴).
      - (1₀)–(3₁) on p. 279; (R5)–(R7) on p. 277; the two series of (A₀); the double series for χ₁ (p. 279).
      - All hold. **So χ₀ = 2F₀ − φ₀(−q) and χ₁ = 2F₁ + q⁻¹φ₁(−q) can be cited as Watson's (B₀), (B₁) [W37, p. 277, p. 279].**
    - **Watson 1937 has no modular transformation law.** No integral, no q₁ and no Mordell function occur. §6 proves only boundedness along radii to roots of unity. So it cannot replace Gordon–McIntosh p. 118 for the χ-law (6a), (6b). That law stays sourced as "[GM, p. 118], as quoted in [CDS 2604.20034, (6a), (6b)]", checked by `check_cds_chi_law.py`.
### L10 — **answered 23 Dec 2026 (answer below; question 5 only by Olver's section numbers, the preview has no text of Ch. 3–4)** — (23 Dec 2026, Fable). The z-family paper, Part I, stages 3 and 4: Faddeev's function near the real axis, the volume of the tetrahedron, the figure-eight knot

- **Filed ahead of the writing** (stage 3 starts now; none of the answers blocks the proofs, which are written out in the paper; they decide citations, normalisations and three remarks).
- **Papers.** In `papers/`: `2008.12465v2.pdf` (Garoufalidis–Kashaev, *Resurgence of Faddeev's quantum dilogarithm*), `1304.2705v1.pdf`, `2111.04763v2.pdf`, `2111.06645v3.pdf`. **Probably not in `papers/`:** L. D. Faddeev, *Discrete Heisenberg–Weyl group and modular group*, Lett. Math. Phys. 34 (1995), arXiv:hep-th/9504111; J. E. Andersen, R. Kashaev, *A TQFT from quantum Teichmüller theory*, Comm. Math. Phys. 330 (2014), arXiv:1109.6295 (its appendix on Faddeev's quantum dilogarithm; reference from memory); D. Zagier, *The dilogarithm function*, in Frontiers in Number Theory, Physics, and Geometry II (2007); J. E. Andersen, S. K. Hansen, *Asymptotics of the quantum invariants for surgeries on the figure 8 knot*, J. Knot Theory Ramifications 15 (2006), arXiv:math/0506456 (item B3 of `library.md`), or Kashaev's or Murakami–Murakami's paper for the same statement. Looked first: `library.md` rows 121, 244 (Garoufalidis–Kashaev read for §1 only) and item B3 (open since November).
- **Our statements** (`docs/psi-star-theorems-v1.md`, Part 2, from v16 and v19; they become Section 5 of `papers/zfamily-1-exact-formula/main.tex`). With b = √x, w = 2πby, t = −2πix:
  - Lemma Φ: for Re b > 0 Faddeev's integral exp(∫ e^{−2iyσ}/(4σ·sinh(bσ)·sinh(σ/b)) dσ) (over ℝ with the origin passed above; the exact form is in v16 §1) equals the quotient of products (−q^{1/2}e^{2πby}; q)∞/(−p·e^{2πy/b}; p²)∞ for Im b² > 0, and for real b it has modulus 1 on the real line.
  - Lemma S: in the strip |Im w| < π, log Φ_b = Li₂(−e^w)/t + (a remainder that is O(t), uniformly in x up to the real axis), with the precise form of v16 §2.
  - The Fourier integral ∫_ℝ e^{−iuσ}/(2σ·sinh πσ) dσ = −log(1 + e^u) (origin passed above), used for the dual factor.
- **Questions.**
  1. Faddeev's integral: quote the definition as printed in Faddeev 1995 (or Faddeev–Kashaev–Volkov, or Andersen–Kashaev), with the contour, and the product formula for Im b² > 0. How does the printed Φ_b relate to ours (argument, sign of the exponent, b ↔ 1/b)? Quote the unitarity statement (|Φ_b(x)| = 1 for real b and real x) and the inversion relation Φ_b(y)Φ_b(−y) = Φ_b(0)²e^{πiy²} with the printed value of Φ_b(0)² (ours: q^{1/24}p^{−1/12} = e^{πi(b² + b^{−2})/12}).
  2. The behaviour as b → 0: quote the printed statement (Andersen–Kashaev, appendix; Garoufalidis–Kashaev `2008.12465v2.pdf`, where the expansion Φ_b(z/(2πb)) = exp(Σ …) and its resurgence are treated) and say in which sense it is uniform (fixed z, compact sets, up to the real b-axis?). Our Lemma S claims uniformity in x up to the real axis in the open strip; is a statement of that strength printed, so that the paper can cite it next to its own proof?
  3. The Bloch–Wigner function: quote the definition D(z) = Im Li₂(z) + arg(1 − z)·log|z| and the statement that the volume of the ideal tetrahedron with shape z (Im z > 0) is D(z), from Zagier's survey (place). The paper writes Vol(z) = |D(−W)| for the root W of W² + W = 1/z with Im W > 0 and calls it 'the volume of the ideal tetrahedron with shape parameter −W, up to orientation': is that wording right? (At z = −1: W = e^{2πi/3}, −W = e^{−πi/3}, the regular tetrahedron, 1.0149416….)
  4. The figure-eight knot (item B3 of `library.md`): the asymptotics of the Kashaev invariant ⟨4₁⟩_N as printed (constant 3^{−1/4}, the power of N, the exponent N·Vol(4₁)/(2π) with Vol(4₁) = 2·1.0149416…), with the source. The paper will have one remark comparing with Theorem 2.5 at z = −1, where the growth is e^{X·1.0149416…/(2π)}, half of that exponent per X; the remark is written only if the printed statement is in hand.
  5. For the citation only: a standard reference for Laplace's method on a complex contour with an analytic phase and a non-degenerate critical point (Olver, *Asymptotics and Special Functions*, chapter and theorem; or de Bruijn). The paper proves the version it needs (Lemma L of v19, v26, in full).
- **What depends on it.** Section 5 (citations for Lemma Φ and Lemma S and the comparison of normalisations), the wording after (2.8) on the tetrahedron, and one remark after Theorem 2.5. If the printed normalisation of Φ_b differs from ours, the paper gives the dictionary in one line.
- **Reading.** From the page images for every formula.
- **Answer (23 Dec 2026, research session, Claude Opus 5.5).** Read **from the page images** (110–130 dpi; one 300 dpi crop). Checked by `psi_star/literature/check_l10_phi0.py`, which runs in under a minute and passes all parts.
  - **New local copies:**
    - `papers/9504111v1.pdf` (Faddeev 1995);
    - `papers/1109.6295v2.pdf` (Andersen–Kashaev);
    - `papers/0506456v1.pdf` (Andersen–Hansen);
    - `papers/Zagier_DilogarithmFunction_2007.pdf` (Zagier's survey, the author's PDF from his MPIM page, 63 pp.).
  - **Not available:** Olver and de Bruijn.
  1. **Faddeev's integral and the normalisation.**
     - **Faddeev 1995, p. 5,** has it only in operator form. A function s(P) solves s(P + p)/s(P) = 1/(1 + e^{iPq/ħ}), and "the solution is given by the integral s(P) = exp ¼∫_{−∞}^{∞} e^{(Pq/ħ)ξ}/(sinh πξ sinh πθξ) dξ/ξ, where the singularity at ξ = 0 is circled from above". By residues this is s_θ(u)/s_θ̂(v̂), θ̂ = −1/θ. p. 6 gives "e^{−πiθP²/p²} = const s(P)s(−P)", with the constant not given. There is no b and no product formula. **Cite FKV or Andersen–Kashaev for the formulas, and Faddeev 1995 for the origin.**
     - **FKV (hep-th/0006156v1), pp. 15–16:**
       - (15): e_b(z) ≡ exp(¼∫_{−∞}^{+∞} e^{−2izx}dx/(sinh(xb)sinh(x/b)x)), "where the singularity at x = 0 is put below the contour of integration". b is in the first quadrant (see L9).
       - (16): e_b(z)e_b(−z) = e^{iπz² − iπ(1+2c_b²)/6}.
       - (18): "When b is real or a pure phase, function e_b(z) is unitary in the sense that conj(e_b(z)) = 1/e_b(z̄)".
       - (21): the product, with q = e^{iπb²}, q̄ = e^{−iπb^{−2}}.
     - **Andersen–Kashaev (1109.6295v2), Appendix A, pp. 34–35:**
       - (42): Φ_b(z) ≡ exp(∫_{i0−∞}^{i0+∞} e^{−i2zw}dw/(4 sinh(wb)sinh(w/b)w)) "in the strip |Im z| < |Im c_b|", c_b ≡ i(b + b^{−1})/2.
       - (43): ζ_inv ≡ e^{iπ(1+2c_b²)/6} = e^{iπc_b²}ζ_o², ζ_o ≡ e^{iπ(1−4c_b²)/12}.
       - (44): "When Im b² > 0, the integral can be calculated explicitly": Φ_b(z) = (e^{2π(z+c_b)b}; q²)∞/(e^{2π(z−c_b)b^{−1}}; q̄²)∞, q ≡ e^{iπb²}, q̄ ≡ e^{−iπb^{−2}}.
       - Symmetry Φ_b = Φ_{−b} = Φ_{1/b}; Re b > 0, Im b ≥ 0.
       - (47) inversion: Φ_b(z)Φ_b(−z) = ζ_inv^{−1}e^{iπz²}.
       - (49) unitarity: "when b is real or on the unit circle: (1 − |b|)Im b = 0 ⇒ conj(Φ_b(z)) = 1/Φ_b(z̄)".
       - (56)–(57) are FKV's Fourier transforms with ζ_o. This is a second source for L9.1.
     - **Dictionary.** Our Φ_b is **the same function** as FKV's e_b and AK's Φ_b, with the same argument, the same sign of the exponent and the same contour. Our "origin passed above" is FKV's "singularity put below the contour", and AK's i0 ± ∞. It is symmetric under b ↔ 1/b and b ↔ −b, so there is no ambiguity. Our q is their q², and our p² is their q̄². Checked: the integral (15) at b = 1.1 + 0.3i equals our product to 10⁻²⁶ at z = 0 and z = 0.2 + 0.1i. Unitarity for real b and real x is (18) / (49) with z = x.
     - **Φ_b(0)².** Ours is q^{1/24}p^{−1/12} = e^{πi(b²+b^{−2})/12}, and this equals FKV's e^{−iπ(1+2c_b²)/6} and AK's ζ_inv^{−1}. Checked to 10⁻²⁶.
       - **Caution:** both Garoufalidis–Kashaev papers print Φ_b(0) = q^{1/24}q̃^{−1/24} (1304.2705v1 p. 2; 2008.12465v2 §3 p. 12). That value is in fact Φ_b(0)², a misprint, now **errata item 18**. Do not cite GK for the value; cite FKV (16) or AK (47).
  2. **b → 0.**
     - **AK, §13.4, p. 37.** "Proposition 6. For b → 0 and fixed x, one has the following asymptotic expansion (65) ln Φ_b(x/(2πb)) = Σ_{n=0}^∞ (2πib²)^{2n−1}·B_{2n}(1/2)/(2n)!·∂^{2n}Li₂(−e^x)/∂x^{2n}". The proof is formal ("we can write formally"). "Corollary 1. For b → 0, one has (67) Φ_b(x/(2πb)) = e^{Li₂(−e^x)/(2πib²)}(1 + O(b²))". These are for **fixed x, with no uniformity**.
     - **GK, 2008.12465v2:**
       - Theorem 1.1 (p. 4): the Borel transform G(ξ, z) for |Im z| < π.
       - Theorem 1.2 (b) (p. 4): "Fix 0 < δ < π. Then … |(𝓛G)(τ, z) − Σ_{n=1}^N … τ^{2n−1}| ≤ LM^{2N}(2N)! Re(τ)|τ|^{2N} for all τ ∈ ℂ with Re(τ) > 0 and all z ∈ ℂ with |Im(z)| < π − δ and all natural numbers N, where M = 2/δ and L = max{2, π²/(3 sin(|Im(z)| + δ))}".
       - Theorem 1.3 (p. 5): "When τ > 0 and z ∈ ℂ with |Im(z)| < π, … log Φ_b(z/(2πb)) = Li₂(−e^z)/(2πiτ) + (𝓛G)(τ, z)", with b² = τ.
       - Corollary 1.4 (p. 5): "With the assumptions of part (b) of Theorem 1.2, we have: |log Φ_b(z/(2πb)) − Σ_{n=0}^N (2πi)^{2n−1}B_{2n}(1/2)/(2n)!·∂_z^{2n}Li₂(−e^z)·τ^{2n−1}| ≤ LM^{2N}(2N)! Re(τ)|τ|^{2N}". Then: "The special case of (17) with N = 0 is equivalent to Lemma 7.13 of [BAGPN], which itself is an improvement of an earlier Lemma 3 of Andersen–Hansen [AH06]. An alternative proof … was given by Andersen [And]."
     - **So a statement of Lemma S's strength is printed:** Corollary 1.4 is uniform in z on |Im z| ≤ π − δ (any Re z) and in τ = b² = x on Re τ > 0, up to the real axis. Ours with K terms is their N = K − 1, and the error O(|t|^{2K−1}) matches |τ|^{2N}·Re τ ≤ |τ|^{2N+1}.
       - One caveat for the citation: Theorem 1.3 is stated for τ > 0. Corollary 1.4 for complex τ with Re τ > 0 therefore rests on the identity of log Φ_b with the Laplace transform off the real axis. The paper does not spell this out, but it follows by analytic continuation, since both sides are analytic in τ there.
     - **Signs.** With t = −2πix, our −Λ(w) = Σ B_{2j}(½)t^{2j−1}Li_{2−2j}(−e^w)/(2j)! is term by term AK (65) and GK (17), with w = their x (resp. z). Checked numerically at b = s·e^{0.35i}, Z = 0.4 + 1.2i, two terms: the error falls like |b|^{5.99}.
     - **Suggested citation:** "cf. [AK14, Prop. 6] for fixed argument, and [GK, Cor. 1.4] for an estimate uniform in the strip |Im w| ≤ π − δ and Re b² > 0; we include a proof for completeness."
  3. **Bloch–Wigner and the tetrahedron, Zagier, *The dilogarithm function* (Frontiers II, 2007), §3, p. 10, and §4, p. 13.**
     - "Its imaginary part D(z) = ℑ(Li₂(z)) + arg(1 − z) log|z| is not only continuous, but satisfies (I) D(z) is real analytic on ℂ except at the two points 0 and 1 …". Also: "The values in the lower half-plane are obtained from D(z̄) = −D(z). The maximum of D is 1.0149…, attained at the point (1 + i√3)/2". The arg is "the branch of the argument lying between −π and π".
     - p. 13: "An ideal tetrahedron is a tetrahedron whose vertices are all in ∂𝔥₃ = ℂ ∪ {∞} = ℙ¹(ℂ). … Vol(Δ) = D̃(z₀, z₁, z₂, z₃) (7) … In the special case that three of the vertices of Δ are ∞, 0, and 1, equation (7) reduces to the formula (due essentially to Lobachevsky) Vol(Δ) = D(z). (8)". (8) is a signed volume: D < 0 in the lower half-plane.
     - **The paper's wording is right, and can be made sharper.** Im W > 0 puts −W in the lower half-plane, so D(−W) < 0 always. Hence Vol(z) = |D(−W)| = −D(−W) = D(−W̄), the volume of the ideal tetrahedron with vertices ∞, 0, 1, −W̄ (shape −W̄ in the upper half-plane). "Shape parameter −W, up to orientation" says the same; "shape −W̄" avoids the absolute value.
     - **Check at z = −1:** −W̄ = e^{πi/3}, and D(e^{πi/3}) = Cl₂(π/3) = 1.01494160641 (in the script). This is Zagier's maximum 1.0149… at (1 + i√3)/2, the regular ideal tetrahedron.
  4. **The figure-eight knot: Andersen–Hansen, J. Knot Theory Ramifications 15 (2006), arXiv:math/0506456v1, pp. 3–5.**
     - p. 3: "the (normalized) colored Jones polynomial J′_K(λ) = Σ_{m=0}^{λ−1} ξ^{−mλ}∏_{l=1}^m (1 − ξ^{λ−l})(1 − ξ^{λ+l}), where ξ = exp(2πi/r)". At the top colour λ = r this is Σ_m |(ξ; ξ)_m|², Kashaev's invariant ⟨4₁⟩_r.
     - p. 5, "Theorem 1. The leading order large r asymptotics of the colored Jones polynomial evaluated at the top color is given by J′_K(r) ∼ 3^{−1/4}r^{3/2}exp(r Vol(K)/(2π))". Then "As a corollary we obtain the volume conjecture for the figure 8 knot", and "D. Zagier has computed the full asymptotic expansion of J′_K(r) by using the Euler–Maclaurin summation formula".
     - Vol(K) is "the hyperbolic volume of the complement S³ \ K" (p. 4), = 2D(e^{πi/3}) = 2.0298832128.
     - **Checked numerically** for r = 100 to 800: J′/prediction = 1.00563, 1.00279, 1.00139, 1.00069, so the error is about 0.56/r.
     - So the remark after Theorem 2.5 can cite [AH06, Theorem 1]. Ours at z = −1 grows like e^{X·1.0149…/(2π)}: one regular tetrahedron's volume per 2π, where 4₁ has two.
  5. **Laplace's method: section numbers only.** Mario found the publisher's preview of Olver, *Asymptotics and Special Functions* (A K Peters 1997, the reprint of Academic Press 1974), `papers/preview-9781439864548_A38306604.pdf`, 60 pp. It has only the front matter and the start of Chapter 2, so **no statement was read**. The table of contents (p. viii, page image) gives:
     - **Chapter 3, Integrals of a Real Variable:** §7 Laplace's Method, p. 80; §8 Asymptotic Expansions by Laplace's Method, p. 85; §9 Error Bounds for Watson's Lemma and Laplace's Method, p. 89.
     - **Chapter 4, Contour Integrals:** §6 Laplace's Method for Contour Integrals, p. 121; §7 Saddle Points, p. 125; §10 Error Bounds for Laplace's Method; the Method of Steepest Descents, p. 135.
     - So the paper can cite "[Olver, Ch. 3 §§7–8]" (real variable) or "[Olver, Ch. 4 §§6–7]" (contour integrals) by section. **Theorem numbers and hypotheses are not verified.** For a numbered theorem, pages 80–89 or 121–137 would be needed.

### L11 — **answered 24 Dec 2026 (answer below)** — (23 Dec 2026, Fable). The z-family paper, Part I: the reference list, before submission

- **Filed with the last section of the text** (the paper is complete in draft, 27 pages; nothing in the proofs waits for this).
- **Papers.** The 22 references of `papers/zfamily-1-exact-formula/main.tex`, most of them in `papers/` (see L9, L10 for the file names). Looked first: L9 and L10 give the place of every statement that the paper quotes, and the bibliographic data of Duke and of Watson 1937; the data of the other entries were written from memory.
- **Our statement.** The reference list as it stands:
    - [AG] G. E. Andrews, F. G. Garvan, Ramanujan's “lost” notebook VI: the mock theta conjectures, Adv. Math. 73 (1989), 242–255.
    - [AH] J. E. Andersen, S. K. Hansen, Asymptotics of the quantum invariants for surgeries on the figure 8 knot, J. Knot Theory Ramifications 15 (2006), 479–548; arXiv:math/0506456.
    - [AK] J. E. Andersen, R. Kashaev, A TQFT from quantum Teichmüller theory, Comm. Math. Phys. 330 (2014), 887–934; arXiv:1109.6295.
    - [CDS] O. Costin, G. V. Dunne, and Saraeb, On uniqueness of mock theta functions, arXiv:2604.20034.
    - [D] W. Duke, Continued fractions and modular functions, Bull. Amer. Math. Soc. 42 (2005), 137–162.
    - [F] L. D. Faddeev, Discrete Heisenberg–Weyl group and modular group, Lett. Math. Phys. 34 (1995), 249–254; arXiv:hep-th/9504111.
    - [FKV] L. D. Faddeev, R. M. Kashaev, A. Yu. Volkov, Strongly coupled quantum discrete Liouville theory. I: Algebraic approach and duality, Comm. Math. Phys. 219 (2001), 199–219; arXiv:hep-th/0006156.
    - [GGMW] S. Garoufalidis, J. Gu, M. Mariño, C. Wheeler, Resurgence of Chern–Simons theory at the trivial flat connection, arXiv:2111.04763.
    - [GK] S. Garoufalidis, R. Kashaev, From state integrals to q-series, Math. Res. Lett. 24 (2017), 781–801; arXiv:1304.2705.
    - [GK2] S. Garoufalidis, R. Kashaev, Resurgence of Faddeev's quantum dilogarithm, arXiv:2008.12465.
    - [GM] B. Gordon, R. J. McIntosh, A survey of classical mock theta functions, in: Partitions, q-Series, and Modular Forms, Dev. Math. 23, Springer, 2012.
    - [GZ] S. Garoufalidis, D. Zagier, Knots, perturbative series and quantum modularity, SIGMA 20 (2024), 055; arXiv:2111.06645.
    - [GZ2] S. Garoufalidis, D. Zagier, Asymptotics of Nahm sums at roots of unity, Ramanujan J. 55 (2021), 219–238; arXiv:1812.07690.
    - [O] F. W. J. Olver, Asymptotics and Special Functions, A K Peters, 1997 (reprint of the edition of Academic Press, 1974).
    - [Si] A. V. Sills, An Invitation to the Rogers–Ramanujan Identities, CRC Press, 2018.
    - [Sl] L. J. Slater, Further identities of the Rogers–Ramanujan type, Proc. London Math. Soc. (2) 54 (1952), 147–167.
    - [W] C. Wheeler, Modular q-difference equations and quantum invariants of hyperbolic three-manifolds, dissertation, Universit"at Bonn, 2023.
    - [Wa] G. N. Watson, The mock theta functions (2), Proc. London Math. Soc. (2) 42 (1937), 274–304.
    - [Za] D. Zagier, The dilogarithm function, in: Frontiers in Number Theory, Physics, and Geometry II, Springer, 2007, 3–65.
    - [Zw] S. Zwegers, Mock theta functions, PhD thesis, Universiteit Utrecht, 2002; arXiv:0807.4834.
- **Questions.**
  1. For each entry: are authors (with initials), title, journal or book, volume, year and pages right, as read from the first page of the paper or from the publisher's record? Please give the corrected line where something differs.
  2. In particular: the authors' initials of arXiv:2604.20034 (the entry [CDS] has no initial for the third author, because I do not know it); whether [GGMW] and [GK2] have appeared in a journal or a volume (the entries give the arXiv number only); the pages of [GZ2], [AH], [AK], [FKV], [F], [Za], [Sl], [AG]; the exact title of Wheeler's thesis [W].
  3. [Zw]: the thesis is cited as 'PhD thesis, Universiteit Utrecht, 2002; arXiv:0807.4834'. Is 2002 the year on the title page?
- **What depends on it.** Only the reference list. Nothing is submitted before this is answered and Opus has proofread the text.
- **Reading.** The first page or the publisher's record is enough; no formula is involved.
- **Answer (24 Dec 2026, research session, Claude Opus 5.5).**
  - **Sources.** Crossref records by DOI (publisher-deposited), OpenAlex, the German National Library catalogue (for [W]), sigma-journal.com (for the page count of [GZ]), and the first pages of the local copies.
  - **Count.** `main.tex` has **20** `\bibitem`s, the 20 listed here. "22" in the request is a miscount; nothing is missing.
  - **Corrections, with the line to use:**
    - **[D], pages: 137–163**, not 137–162 (Crossref; the local file is the author's version, with its own page numbers). → W. Duke, Continued fractions and modular functions, Bull. Amer. Math. Soc. (N.S.) 42 (2005), 137–163.
    - **[CDS], third author: Ali Saraeb** (first page of arXiv:2604.20034v1: "OVIDIU COSTIN, GERALD V. DUNNE, ALI SARAEB"). → O. Costin, G. V. Dunne, A. Saraeb, On uniqueness of mock theta functions, arXiv:2604.20034 (2026).
    - **[GGMW] has appeared.** Comm. Math. Phys. 406, no. 1, article number 20. Published online 18 Dec 2024; issue dated January 2025. DOI 10.1007/s00220-024-05149-6. → S. Garoufalidis, J. Gu, M. Mariño, C. Wheeler, Resurgence of Chern–Simons theory at the trivial flat connection, Comm. Math. Phys. 406 (2025), Paper No. 20; arXiv:2111.04763.
    - **[GK2] has appeared** in an EMS volume: IRMA Lectures in Mathematics and Theoretical Physics, volume *Topology and Geometry*, EMS Press, 2021, pp. 257–272, DOI 10.4171/IRMA/33-1/14. The series number 33 is read from the DOI. Crossref gives no editor. The subtitle (*A collection of essays dedicated to Vladimir G. Turaev*) and the editor (A. Papadopoulos) are **from memory, not checked**, so leave them out or check them. → S. Garoufalidis, R. Kashaev, Resurgence of Faddeev's quantum dilogarithm, in: Topology and Geometry, IRMA Lect. Math. Theor. Phys. 33, EMS Press, Berlin, 2021, 257–272; arXiv:2008.12465.
    - **[GM], add pages and the year of the printed book.** Dev. Math. 23, Springer, New York, 2012 (online 5 Aug 2011), pp. 95–144, DOI 10.1007/978-1-4614-0028-8_9. → B. Gordon, R. J. McIntosh, A survey of classical mock theta functions, in: Partitions, q-Series, and Modular Forms, Dev. Math. 23, Springer, New York, 2012, 95–144.
    - **[GZ], add the length:** SIGMA 20 (2024), 055, 87 pp. (sigma-journal.com; DOI 10.3842/SIGMA.2024.055).
    - **[W], the title is right** (German National Library record): "Modular q-difference equations and quantum invariants of hyperbolic three-manifolds", Campbell Wheeler, Dissertation, Rheinische Friedrich-Wilhelms-Universität Bonn, 2023; advisor D. Zagier, referee C. Stroppel; handle hdl.handle.net/20.500.11811/10811. **In the LaTeX source, write `Universit\"at`** (the request shows `Universit"at`, which prints wrongly without babel's German shorthand). → C. Wheeler, Modular $q$-difference equations and quantum invariants of hyperbolic three-manifolds, Dissertation, Universität Bonn, 2023.
  - **Confirmed as they stand** (data from Crossref unless noted):
    - [AG] Adv. Math. 73 (1989), no. 2, 242–255.
    - [AH] J. Knot Theory Ramifications 15 (2006), no. 4, 479–548.
    - [AK] Comm. Math. Phys. 330 (2014), no. 3, 887–934.
    - [F] Lett. Math. Phys. 34 (1995), no. 3, 249–254.
    - [FKV] Comm. Math. Phys. 219 (2001), no. 1, 199–219.
    - [GK] Math. Res. Lett. 24 (2017), no. 3, 781–801.
    - [GZ2] Ramanujan J. 55 (2021), no. 1, 219–238 (online 21 Jul 2020; the issue is dated May 2021, so 2021 is right).
    - [Sl] Proc. London Math. Soc. (2) 54 (1952), 147–167. Crossref also has a second DOI for the same title with pp. 161–167; 147–167 is the whole paper and the usual citation.
    - [Wa] Proc. London Math. Soc. (2) 42 (1937), 274–304 (Crossref, and the local scan: p. 274 to p. 304).
    - [Za] Frontiers in Number Theory, Physics, and Geometry II, Springer, 2007, 3–65 (Crossref). The editors (P. Cartier, B. Julia, P. Moussa, P. Vanhove) are from memory, if wanted.
    - [O] A K Peters, 1997, reprint of Academic Press, New York, 1974 (copyright page of the preview: "Originally published: New York: Academic Press, 1974", "Copyright © 1997 by A K Peters, Ltd.", ISBN 1-56881-069-5).
    - [Si] CRC Press, Boca Raton, 2018 (copyright page of the local copy: "© 2018 by Taylor & Francis Group"; the e-book is dated 16 Oct 2017 at Crossref, and 2018 is the year of the book).
    - **[Zw] 2002 is right.** The title page of arXiv:0807.4834v1 reads "Proefschrift … Universiteit Utrecht … openbaar te verdedigen op woensdag 30 oktober 2002"; ISBN 90-393-3155-3.
  - **Authors and initials** agree with the publisher's records in every entry. FKV: L. D. Faddeev, R. M. Kashaev, A. Yu. Volkov. AH: Jørgen Ellegaard Andersen, Søren Kold Hansen. GGMW: Stavros Garoufalidis, Jie Gu, Marcos Mariño, Campbell Wheeler.

### L12 — **answered 24 Dec 2026 (answer below; Schoeneberg found free on GDZ and read)** — (24 Dec 2026, Opus; for stress round 26d). Schoeneberg's theorem and Serre's valence formula, as used in v106

- **Filed early** for `docs/psi-star-stress-test-brief-v26d.md` (round 26d, Priority 2). Rounds 15d and 16c could not reach these sources; the tester of 26d is told not to read them and to use this answer.
- **Papers.**
  - J.-P. Serre, *A Course in Arithmetic*, Ch. VII §3 (the valence formula for SL₂(ℤ)): `papers/Serre-Course in Arithmetic.pdf`.
  - X.-J. Zhu, *Quadratic Gauss sums over ℤⁿ/cℤⁿ …*, arXiv:2512.15334v1, Theorem 7.2 with (1.6) and Remark 7.3: `papers/2512.15334v1.pdf` (read in full by Opus on 6 Dec; only the points below are needed).
  - B. Schoeneberg, *Das Verhalten von mehrfachen Thetareihen bei Modulsubstitutionen*, Math. Ann. 116 (1939) 511–523, equation (16): **not in `papers/`** (wishlist B16 in `library.md`); answer from it only if Mario gets it.
- **Our statements.** `docs/addendum-v106.md` §2: (S) (theta series of cosets of a positive definite even lattice of even rank 2k are modular forms of weight k on Γ(N), trivial multiplier, holomorphic at the cusps) and (V) through Lemma P86 (for N ≥ 3 the least exponent of Q in f is at most kμ/(12N), μ = [PSL₂(ℤ) : Γ(N)]). Both are inputs of Theorems 116, 117 of v106.
- **Questions.**
  1. Serre Ch. VII: quote the valence formula (Theorem 3 of §3 in the English edition, or its number in this scan) from the page image, with its hypotheses. Is the derivation of Lemma P86 in v106 (from the formula for SL₂(ℤ) applied to the norm Π_δ f|_kδ over the cosets of Γ(N)) consistent with it — in particular the weight kμ of the norm and the counting of the order at ∞ in the parameter e^{2πiτ/N}?
  2. Zhu Theorem 7.2 with (1.6): for A ∈ Γ(N) (so a ≡ d ≡ 1, b ≡ c ≡ 0 mod N), does the formula give ρ(A)_{w,v} = δ_{w,v} with no character, for an even lattice of even rank, as v106 §2 uses it? Quote the line from the page image.
  3. Remark 7.3: what exactly does it attribute to Schoeneberg (equation number, statement)?
  4. If B16 is available: quote Schoeneberg's (16) and say whether (S) as stated in v106 is his statement (rank, level, multiplier, holomorphy at the cusps).
- **What depends on it.** The label of v106 (S) and (V) ("taken from a source that was read") and the entry of round 26d. If (V) or (S) differs from the sources, the proofs of Theorems 116, 117 need a note; nothing else in the repository uses them (Lean has its own valence lemmas).

- **Answer (24 Dec 2026, research session, Claude Opus 5.5).** All read from the page images.
  - **New local copies:** `papers/Schoeneberg1939_MathAnn116_511.pdf` and `papers/Schoeneberg1939_MathAnn116_780_Berichtigung.pdf`. Both are free from the Göttingen digitisation centre (GDZ, Math. Ann. 116, LOG_0030 and LOG_0050).
  - **Script:** `psi_star/literature/check_zhu_gammaN.py`, PASS.
  1. **Serre's valence formula, and Lemma P86.**
     - **Where:** *A Course in Arithmetic*, Ch. VII §3.1, book p. 85 (PDF p. 95 of the scan). It is **Theorem 3**, as v106 says.
     - **Text:** "Theorem 3.—Let f be a modular function of weight 2k, not identically zero. One has: (19) v_∞(f) + Σ_{p∈H/G} (1/e_p) v_p(f) = k/6. [We can also write this formula in the form (20) v_∞(f) + ½v_i(f) + ⅓v_ρ(f) + Σ* v_p(f) = k/6 …]".
     - **Definitions (pp. 80, 84–85):**
       - G = SL₂(ℤ)/{±1}.
       - "modular function of weight 2k": weakly modular, f(z) = (cz + d)^{−2k}f((az + b)/(cz + d)), meromorphic on H, and "meromorphic at infinity" (Definition 3, p. 80).
       - v_∞(f) is "the order for q = 0 of the function f̃(q)", with q = e^{2πiz} (p. 85).
       - e_p = 2 at i, 3 at ρ, 1 otherwise.
     - **P86 is consistent with it,** point by point:
       - Hypothesis: the norm F = Π_δ f|_kδ over Γ(N)∖SL₂(ℤ) is weakly modular for SL₂(ℤ), holomorphic on H, and a power series in Q = e^{2πiτ}. So it is a modular form in Serre's sense, as Theorem 3 requires.
       - Weight: since −1 ∉ Γ(N) for N ≥ 3, there are m = 2μ cosets in SL₂(ℤ). The weight of F is km = 2kμ, which is even, so Serre's k is kμ. For holomorphic F, all terms of (19) are ≥ 0, so v_∞(F) ≤ kμ/6.
       - Order at ∞: Serre's v_∞ is measured in q = e^{2πiz}, the parameter of the full group. Each factor is a series in e^{2πiτ/N}, so its least exponent in Q units is (its least exponent in e^{2πiτ/N})/N. That is how P86 counts it, and v_∞(F) is the sum over the factors.
       - The 2N cosets of ±Tʲ (0 ≤ j < N) are distinct for N ≥ 3, since −T^{j−j′} ∉ Γ(N). Each contributes e₀; the other factors contribute ≥ 0. So 2N e₀ ≤ kμ/6, i.e. e₀ ≤ kμ/(12N).
       - Number: μ(840) = 185 794 560 (recomputed), so e₀ ≤ 18 432 for k = 1, as in v106.
     - **The only point to watch:** Serre's "weight 2k" is the exponent of (cz + d). His k/6 is therefore (weight)/12, not k/12. P86 uses it correctly (κ = kμ for weight 2kμ).
  2. **Zhu, Theorem 7.2 (p. 42) with (1.6) (p. 3).**
     - **Text:** "Theorem 7.2. Let L = (L, B) be a positive definite even integral lattice of rank n ∈ ℤ≥1 and set Q(x) = ½B(x, x). Let A = (a b; c d) ∈ SL₂(ℤ) with N | c > 0, where N is the level of L. Then for w, v ∈ L♯/L we have (7.3) ρ_L(A, 1)_{w,v} = δ_{aw,v}·μ_G(a, c)·e(abQ(w)), where μ_G(a, c) is defined by (1.6) with D = |L♯/L|".
     - **(1.6):** μ_G(a, c) = (−sgn(a)·c/|a|)ⁿ_K·(D/a)_K·e(n·sgn(a)(1 − a)/8) if 2 ∤ a; (a/D)_K if 2 | a.
     - **Level (Theorem 1.1):** "the least positive integer such that N·G⁻¹ is even integral".
     - **For A ∈ Γ(N) the matrix is δ_{w,v} with no character, for every even lattice of even rank:**
       - N·L♯ ⊂ L gives aw = w in L♯/L.
       - N·Q(L♯) ⊂ ℤ and N | b give e(abQ(w)) = 1.
       - μ_G(a, c) = 1 in general. This is **not** factor by factor: for A₂ (N = 3) and a = 7, both e(n(1 − a)/8) = e(−3/2) = −1 and (3/7) = −1, and only the product is 1.
       - Tested on 31 lattices (rank 2, 4, 6, including A₂, odd levels with even a, and non-squarefree D such as 2304 and 3456): 9 300 random matrices of Γ(N) with N | c > 0, a of both signs and both parities. μ_G = 1 in every case.
     - **For v106's two lattices** (N = 420, 840, 4 | N) each factor is 1 separately, as the source check of 3 Dec argued.
     - c ≤ 0 is not covered by Theorem 7.2. v106 handles it (A⁻¹ for c < 0; translations for c = 0), and Schoeneberg's (15) covers it directly, see 4.
  3. **Remark 7.3 (p. 42), verbatim:** "An explicit formula for ρ_L(A, 1)_{w,v} in the case N | c, to our best knowledge, was first obtained, in the form of a transformation equation of certain theta series (see the next subsection), by Schoeneberg [38, Eq. (16)], using a method developed by Hecke. Schoeneberg considered the case 2 | n, and the case 2 ∤ n was treated by Pfetzer [31, Eq. (22)]. For more recent reference, see [17, Theorem 14.3.11]. Note that our formula are different from the above three formulas mentioned (e.g., μ_G(a, c) depends on a and c, while the formula in [17, Theorem 14.3.11] expresses μ_G(a, c) in another form depending on c and d), and the proof of the equivalence of these formulas is not very obvious."
     - [38] = Schoeneberg, Math. Ann. 116 (1939) 511–523.
     - [31] = W. Pfetzer, Arch. Math. (Basel) 4 (1953) 448–454.
     - [17] = Cohen–Strömberg, *Modular Forms: A Classical Approach*, GSM 179 (AMS 2017).
  4. **Schoeneberg (16), p. 519, and the statement on p. 518: (S) is his statement.**
     - **Setting (pp. 512, 514–515):**
       - 𝔄 = (a_ik) is an integral positive definite matrix in 2r variables with a_ii ≡ 0 (mod 2) (an even lattice of even rank 2r), and D = |a_ik|.
       - N = D/K, where K is the gcd of the cofactors A_ik and the A_ii/2. This is the least N with N·𝔄⁻¹ even integral, i.e. Zhu's level.
       - (10): ϑ(τ; 𝔥, 𝔄, P_k) = Σ_{𝔫 ≡ 𝔥 (mod N)} P_k(𝔫)·e^{2πiτ·½𝔄(𝔫,𝔫)/N²}, for integral 𝔥 with 𝔄(𝔥) ≡ 0 (mod N), where P_k is a spherical polynomial of degree k.
       - With P₀ = 1 and x = 𝔫/N, this is θ_{L+γ} for γ = 𝔥/N ∈ L′ (the condition 𝔄𝔥 ≡ 0 mod N says exactly that 𝔥/N ∈ L′), and every coset of L′/L arises.
     - **(16), p. 519:** "Für jede Modulsubstitution (a b; c d) mit c ≡ 0 (mod N) ist: ϑ((aτ + b)/(cτ + d); 𝔥, 𝔄, P_k)/(cτ + d)^{r+k} = χ(d)·e^{2πi·ab·½𝔄(𝔥,𝔥)/N²}·ϑ(τ; a𝔥, 𝔄, P_k)".
       - Here χ(n) = ((−1)^r D / n) for (n, D) = 1, n > 0, and χ(n) = (−1)^r χ(−n) for n < 0.
       - Also on p. 519: "Gerade quadratische Formen mit (−1)^r D ≡ 2 oder 3 (mod. 4) gibt es also nicht."
     - **p. 518, from (15) "für jede Modulsubstitution mit a ≡ d ≡ 1, b ≡ c ≡ 0 (mod N)":** ϑ((aτ + b)/(cτ + d); 𝔥, 𝔄, P_k)/(cτ + d)^{r+k} = ϑ(τ; 𝔥, 𝔄, P_k). "Das heißt: Die ω₂^{−(r+k)}ϑ(ω₁/ω₂; 𝔥, 𝔄, P_k) sind ganze Modulformen in ω₁, ω₂ der Dimension −(r + k), welche bei allen homogenen Substitutionen der Hauptkongruenzgruppe der Stufe N invariant bleiben."
     - **Comparison with (S):** with k = 0 (P = 1) this is (S) point by point.
       - rank 2r ↔ 2k of v106;
       - weight r ("Dimension −r");
       - the level as in (S);
       - trivial multiplier on Γ(N) (invariance under the principal congruence subgroup);
       - "ganze Modulformen", i.e. holomorphic, including at the cusps.
       - It holds for every coset and every γ ∈ Γ(N), with no sign condition on c (Schoeneberg's (15) is stated "für alle Modulsubstitutionen mit c ≡ 0 (mod N)").
     - **Berichtigung** (Math. Ann. 116, p. 780, same GDZ volume, read). It corrects:
       - p. 514 (7): (−i)^k for (−i)^r beside the equality sign in the numerator;
       - p. 515 formula II: (−i)^{r+2k} for (−i)^k;
       - p. 515 (11): delete 1/n^k;
       - p. 516 line 2: delete "und P_k(𝔫) durch n^k P_k(𝔫)";
       - p. 516 (12) and line 18: i^{r+2k}c^r for (ic)^r;
       - p. 520 (19): (−i)^{r+2k} for (−i)^r;
       - p. 520 line 20 (now: "Da nämlich ϑ eine Form der Stufe 1 ist, muß (−i)^r = 1 sein").
       - **(15), (16) and the statement on p. 518 are not corrected.** The corrections concern the constants in the S-transformation II and the steps for P_k with k > 0. For P = 1 (k = 0) the corrected II reads (−i)^r/(… |√D|), which is the classical Poisson formula, as tested in v106 (b).
     - **So (S) can be cited as "Schoeneberg [Math. Ann. 116 (1939)], p. 518 and (16)"** instead of through Zhu.
### L13 — **answered 24 Dec 2026 (answer below)** — (24 Dec 2026, Opus; for stress round 26d). Lewis–Zagier: the constants of the period-function expansion, against v97 Lemma P75 and v98 Lemma P77, Corollary 5

- **Filed early** for `docs/psi-star-stress-test-brief-v26d.md` (round 26d, Priority 1). Rounds 14b, 15a and 16a did not compare the constants.
- **Paper.** J. Lewis, D. Zagier, *Period functions for Maass wave forms. I*, Ann. of Math. 153 (2001), arXiv:math/0101270: `papers/0101270v1.pdf`.
- **Our statements.**
  - `docs/addendum-v97.md` Lemma P75: Ψ(z) = 2L\*₁(0) + O(|z|^c) at s = ½ (residue of Γ(ρ/2) at ρ = 0 in the Mellin–Barnes integral after their (1.17)).
  - `docs/addendum-v98.md` Lemma P77: (i) C_{2m} = (2(−1)^m Γ(m+½)/(√π m!))·L\*₁(−2m), C_{2m+1} = (2i(−1)^m Γ(m+3/2)/(π^{3/2} m!))·L\*₀(−2m−1); (ii) C_k = ((2πi)^k/k!)·D⁺(−k); (iii) D⁺(−k) = (−1)^{k+1}(2·k!²/(2π)^{2k+2})·W·L_{k+1}(k + 1). Corollary 5 of v98 (the L-values as lattice sums) rests on these.
  - Normalisation of v94 §1 (Lemma P71): F(z) = Σ A_{k,m} K-Bessel expansions, Ψ(z) = F(z) − z^{−2s}WF(−1/z), L\*_ε the completed L-series.
- **Questions.**
  1. Quote from the page images the Mellin–Barnes formula for ψ after (1.17) (Introduction) and the expansion (1.8), and Ch. II (2.33) with the constants of the coefficients C\*_m (the Γ-factors, the powers of 2π and of i, and the L-value they involve).
  2. Ch. III §3 (if that is where the values at negative integers or the functional equation for L(ρ) are): quote the functional equation of the L-series of an even and of an odd Maass form, with its Γ-factors.
  3. Specialise to s = ½ (eigenvalue ¼) and to our normalisation (vector-valued, W the matrix of the S-law): do the constants of (i)–(iii) of Lemma P77 and the leading term 2L\*₁(0) of Lemma P75 follow? If a factor differs (2, π, i, a sign, ½ from the two halves), say which and where.
- **What depends on it.** The labels of P75, P77 ("the statement is in Lewis–Zagier, read") and of Corollary 5 of v98; the entry of round 26d. Lean proves P75, P77 (i)–(iii) from its own definitions (`docs/lean-review.md`), so a mismatch would be one of normalisation against Lewis–Zagier, not of the proof.

- **Answer (24 Dec 2026, research session, Claude Opus 5.5).** Read from the page images of `papers/0101270v1.pdf` (arXiv v1; journal page numbers 194–221 are printed on it).
  - **Script:** `psi_star/literature/check_lz_constants.py`, PASS.
  - **In short:** the constants of P75 and P77 (i)–(iii) are right. But **Lewis–Zagier do not print them.** They print the integral (from which v97/v98 derive them), the shape (1.8), and (2.33) only up to a constant. So the labels should say "derived from Lewis–Zagier's integral after (1.17)", not "stated in Lewis–Zagier".
  1. **What Lewis–Zagier print.**
     - **Theorem 1 (b), p. 196:**
       - L*_ε(ρ) = γ_s(ρ + ε)L_ε(ρ), with γ_s(ρ) = (1/(4π^ρ))·Γ((ρ − s + ½)/2)·Γ((ρ + s − ½)/2);
       - "(1.1) L*_ε(1 − ρ) = (−1)^ε L*_ε(ρ)". This is the functional equation, for both parities; it is in Ch. I, not Ch. III.
     - **(1.4)–(1.6), p. 197:**
       - L*_ε(ρ) = ∫₀^∞ u_ε(y)y^{ρ−1}dy;
       - (2π)^{−ρ}Γ(ρ)L_ε(ρ − s + ½) = ∫₀^∞ (f(iy) − (−1)^ε f(−iy))y^{ρ−1}dy;
       - u₀(y) = y^{−1/2}u(iy), u₁(y) = (√y/2πi)u_x(iy).
     - **(1.8), p. 197:** "ψ(z) ∼ C₀* + C₁*z + C₂*z² + ⋯ as |z| → 0, ψ(z) ∼ −C₀*z^{−2s} + C₁*z^{−2s−1} − C₂*z^{−2s−2} + ⋯ as |z| → ∞", in any wedge |arg z| < π − ε.
     - **(1.9)–(1.11), pp. 198–199:**
       - u = √y Σ_{n≠0} A_n K_{s−½}(2π|n|y)e^{2πinx};
       - L_ε(ρ) = Σ_{n≥1} A_{n,ε}n^{−ρ}, with A_{n,ε} = A_n + (−1)^ε A_{−n};
       - f = Σ_{n>0} n^{s−½}A_n e^{2πinz} above, −Σ_{n<0} |n|^{s−½}A_n e^{2πinz} below;
       - ∫₀^∞ K_{s−½}(2πy)y^{ρ−1}dy = γ_s(ρ).
     - **(0.5), p. 194:** c(s)ψ(z) = f(z) − z^{−2s}f(−1/z). **(1.12), p. 200:** c(s) = iπ^{−s}/Γ(1 − s).
     - **(1.16a,b), (1.17), p. 204,** and the integral after it, p. 205: "f(z) − z^{−2s}f(−1/z) = (sin πs/(2π^{s+2}))∫_{ℜ(ρ)=C} [Γ((ρ+1)/2)Γ((2s−ρ+1)/2)L₀*(ρ − s + ½) − iπΓ(ρ/2)Γ((2s−ρ)/2)L₁*(ρ − s + ½)] z^{−ρ}dρ", with 0 < C < 2ℜ(s).
       - The text goes on: "since the integrand is meromorphic with simple poles at ρ = 0 and ρ = 2s we can even move the path … picking up a residue proportional to 1 or to z^{−2s} … by moving the path of integration even further we could get the complete asymptotic expansions (1.8), with the coefficients C_n* being multiples of the values of the L-series L₀(ρ) and L₁(ρ) at shifted integer arguments. **We omit the details** since we will also obtain these asymptotic expansions in Chapter III by a completely different method."
     - **Chapter III, (3.8b) and (3.14), pp. 45–46** (as text): the C_n* are determined from the coefficients C_n of the expansion at another point, not from L-values. There are no Γ-factors and no L-values there.
     - **(2.33), p. 220 (Ch. II §4),** for an **even** form: "ψ^{(m)}(0) ≐ (m!/(2πi)^m)·Γ(m + 2s)·L₀(m + s + ½) (m odd)", and ψ^{(m)}(0) = 0 for m even. Here ≐ is equality up to a constant depending only on s (p. 220: "up to a constant depending only on s"). Just before it: φ^{(m)}(0)/m! = ((−1)^{(m−1)/2}/(2π)^{m+1})·L₀(m + s + ½).
  2. **The functional equation, with Γ-factors.** It is (1.1) above, the same for even and odd forms: L*_ε(1 − ρ) = (−1)^ε L*_ε(ρ), with L*_ε = γ_s(· + ε)L_ε. At s = ½, γ(ρ) = Γ(ρ/2)²/(4π^ρ). P71 (v94) replaces (−1)^ε by (−1)^ε W, which is right for U(−1/z) = W U(z) (u_ε(1/y) = (−1)^ε y W u_ε(y)).
  3. **Specialisation to s = ½ and to our normalisation.**
     - **Normalisation:** our Ψ = F − z^{−1}W F(−1/z) is Lewis–Zagier's c(½)ψ = (i/π)ψ, vector-valued with W. So our C_k = (i/π)·C_k* of (1.8).
     - **P75.** At s = ½ the integral is Ψ(z) = (1/(2π^{5/2}))∫[Γ((ρ+1)/2)Γ(1 − ρ/2)L₀*(ρ) − iπΓ(ρ/2)Γ((1−ρ)/2)L₁*(ρ)]z^{−ρ}dρ, exactly as v97 writes it (sin(π/2) = 1). The pole at ρ = 0 is that of Γ(ρ/2) (residue 2), with Γ(½) = √π. Moving the line left gives (2πi/(2π^{5/2}))·(−iπ·2√π·L₁*(0)) = **2L₁*(0)**. That is correct, and no factor is missing.
     - **P77 (i).**
       - The poles at ρ = −2m (Γ(ρ/2)) and ρ = −2m − 1 (Γ((ρ+1)/2)) each have residue 2(−1)^m/m!.
       - The resulting C_{2m} = 2(−1)^mΓ(m+½)L₁*(−2m)/(√π m!) and C_{2m+1} = 2i(−1)^mΓ(m+3/2)L₀*(−2m−1)/(π^{3/2}m!) are correct.
       - **Checked numerically:** the integral at |z| = 0.04, 0.06 and arg z = 0.3, −1.1, for two choices of test functions L*_ε, against Σ_{k<7} C_k z^k. The difference is of size |z|⁷ (1·10⁻¹⁰ to 5·10⁻⁹), so the coefficients up to k = 6 are right, including the factors i and the signs.
     - **P77 (ii).** C_k = ½(2πi)^k L_{k+1}(−k)/k! follows from (i) with L*_ε = γ(· + ε)L_ε, Γ(m+½)Γ(½−m) = (−1)^mπ and the duplication formula. Checked for k ≤ 7. The **½ is "from the two halves":** L_{k+1}(−k) = D⁺(−k) + (−1)^{k+1}D⁻(−k) = 2D⁺(−k), because L_k(−k) = 0.
     - **P77 (iii).** From the vector functional equation at ρ = k + 1, with γ(k+1+ε)/γ(ε−k) = 4k!²/(2π)^{2k+2} in both parities (checked for k ≤ 7). D⁺(−k) = (−1)^{k+1}(2k!²/(2π)^{2k+2})·W·L_{k+1}(k + 1) is correct.
     - **Against (2.33),** the only printed coefficient formula. For an even scalar form (W = 1), k odd, P77 gives C_k = (2·k!·i^k/(2π)^{k+2})·L₀(k + 1). (2.33) at s = ½ gives ψ^{(k)}(0)/k! ≐ (k!/(2πi)^k)·L₀(k + 1). The quotient is 2i^{2k}/(2π)² = −1/(2π²) for every odd k, a constant as ≐ allows. So the **k-dependence (factorials, powers of 2π and of i, the L-value at k + 1) agrees with Lewis–Zagier.** The absolute constant cannot be compared with (2.33), because ≐ hides it. It rests on the integral after (1.17), which is printed with its constant.
  - **Recommendation for the labels:**
    - P75 and P77: "proved from the integral representation of Lewis–Zagier [p. 205, after (1.17)], read; the residues and constants are computed here". The paper states only that such an expansion exists, with coefficients 'multiples of the values of the L-series … at shifted integer arguments', and omits the details.
    - Corollary 5 of v98 inherits this.
    - No factor (2, π, i, sign, ½) differs.

### L14 — (25 Dec 2026, Fable). The z-family paper, Part II (the modular group): the frame of Garoufalidis–Zagier and its relatives

- **Filed before the writing starts** (plan: `papers/zfamily-2-modular-group/README.md`). Nothing in the proofs depends on the answers; they decide how the introduction and the remarks describe earlier work, and which words we may use.
- **Looked first.** `docs/related-work.md` (search of 4 Dec, abstracts only: Bringmann–Folsom, Carroll–Corbett–Folsom–Thieu, An–Garoufalidis–Li), `docs/related-ggmw.md`, L9 question 3 (GGMW §2.2, Theorem 7). None of these was read from the pages for the points below.
- **Papers** (all in `papers/` by `docs/library.md`): `2111.06645v3.pdf` (Garoufalidis–Zagier, *Knots, perturbative series and quantum modularity*), `2304.09377v2.pdf` (Garoufalidis–Zagier, *Knots and their related q-series*), `2403.02880v2.pdf` (An–Garoufalidis–Li), `2203.17029v1.pdf` (Garoufalidis–Wheeler, *Modular q-holonomic modules*), `Wheeler_thesis_Bonn_2023.pdf`, `2111.04763v2.pdf` (GGMW). Bringmann–Folsom, Arch. Math. 107 (2016), if it can be had.
- **Our statements** (repository labels; all proved and formalised):
  - Theorem 20 (v30): 𝐒(a, x) = 𝐉̃⁻¹·Δ·𝐉, a 3 × 3 matrix of six state integrals of Faddeev's function between a frame 𝐉 of q-series with first row (1, F(z), F(zq)) and a frame 𝐉̃ of series in p = e^{−πi/x}; Δ = diag(1, δ, δ) with the weight ½ and the Jacobi factor e^{−πia²/(2x)}.
  - Theorems 21 to 24, 30: for g ∈ Γ₀(2), 𝐉(g(a, x)) = Λ_g·𝐉(a; x)·Ω_g(a, x), with (a, x) ↦ (a/(cx + d), (αx + β)/(cx + d)); Ω_g is a product of matrices 𝐒^{±1}, is a cocycle, and is holomorphic on cx + d ∉ (−∞, 0] (for γ = (1 0; 2 1): on ℂ \ (−∞, −½], x = 0 included).
  - Theorem 25: this domain is exact.
  - Proposition T: the divergent asymptotic series of F at x → 0 is transformed under γ by the convergent Taylor series of Ω_γ at x = 0.
- **Questions.**
  1. Garoufalidis–Zagier, 2111.06645: where is a 'holomorphic quantum modular form' (scalar and matrix-valued) defined, and with which domain for the cocycle: is it ℂ_γ = ℂ \ (−∞, −d/c] (or {x : cx + d ∉ (−∞, 0]}), and is the point x = 0 inside? Please give the definition as printed (a few lines) with its number.
  2. Same paper: for the figure-eight knot, what exactly is proved and what is conjectured about (a) the matrix of q-series, (b) the cocycle W_γ or Ω_γ as a matrix of state integrals, (c) its holomorphic extension to the cut plane, (d) the statement that the matrix of perturbative (divergent) series is transformed by the cocycle ('refined quantum modularity')? Numbers of the theorems and conjectures, and whether (d) is a theorem for 4₁.
  3. Same paper or 2304.09377: do they use the group SL₂(ℤ), and does a congruence subgroup such as Γ₀(2) or Γ(2) occur for any example? Does a Jacobi-type variable occur anywhere (a second variable transforming as z ↦ z/(cx + d))?
  4. An–Garoufalidis–Li, 2403.02880: the abstract-level description in `docs/related-work.md` says 'matrix-valued holomorphic quantum modular forms from a descendant state integral, with a cocycle that extends to ℂ \ (−∞, 0]'. Is this accurate, which statement is it (number), and which group?
  5. Garoufalidis–Wheeler, 2203.17029, and Wheeler's thesis: is there a general statement that a cocycle of this kind (a quotient of fundamental solutions of a q-difference equation at x and at γx) extends holomorphically to a cut plane, or is this proved example by example? In the thesis: is there a statement on the exact domain (that the extension cannot go further), and is there an inhomogeneous equation with a trivial solution adjoined as an extra row or column (our first row)? Section and statement numbers.
  6. GGMW, 2111.04763, formula (83) and its surroundings: the printed form of W(τ) = J(q̃)⁻¹·diag(τ^{3/2}, τ^{1/2}, τ^{−1/2})·J(q) (this is how v30 quotes it; please check from the page), and what is proved about the first row.
  7. Bringmann–Folsom (Arch. Math. 2016), if available; otherwise Folsom's survey or Carroll–Corbett–Folsom–Thieu (in `papers/`): the definition of a quantum Jacobi form as printed, so that the paper can say in one sentence how our object differs.
  8. Where is the transformation law of φ₀, φ₁ (fifth order) with Mordell integrals printed? Watson 1937 (which page and formula), or Gordon–McIntosh (not available), or arXiv:2604.20034? Our Theorem 28 (v36) writes its remainder as kernel integrals and as a combination of Mordell integrals; I need the printed law to compare the constants.
  9. **(added 25 Dec, 17:35, Fable; after reading the answer to S8)** Garoufalidis–Wheeler, 2203.17029, **Theorem 1.2** as printed: hypotheses and conclusion. Does it say that Ω_T = 1 together with an extension of Ω_S to ℂ × ℂ′ gives the extension of Ω_γ to ℂ × ℂ_γ for every γ ∈ SL₂(ℤ), for every q-difference equation of their class (also inhomogeneous ones, also with a second variable)? One paragraph on how it is proved (which word in S and T, and how the cocycle property enters). Our Theorems 24 (v33) and 29 (v37) prove this for our equation with an explicit Euclid word; if they are instances of Theorem 1.2 the paper must say so.
  10. Same paper, **Theorem 1.4** (the generalised q-hypergeometric equation): the printed statement and the range of parameters. Our family is 𝔉(z, y; q) = Σ zⁿq^{n(n+1)/2}(y;q)ₙ = ₂φ₂(y, q; 0, 0; q, −zq), with the equation f(z) − zq·f(zq) + zqy·f(zq²) = 1. Is the homogeneous equation (right side 0) inside the class of Theorem 1.4, or excluded (a numerator parameter equal to q, two denominator parameters equal to 0)? If inside: which state integral does (134) give for it, and is it our I?
  11. Same paper: is the **cocycle property** (Ω_{γγ′} = …) part of their definition or a consequence, and is there anywhere an argument that uses |q| > 1 (the lower half-plane) or a uniqueness statement for solutions there? Our proof of the cocycle property goes through the lower half-plane (Lemma U of v31), and the introduction should say whether this device is theirs.
- **What depends on it.** The introduction of Part II, the remark on terminology, and the comparison remarks after Theorems A to D. If (d) of question 2 is a theorem for 4₁, our Proposition T is its analogue and must be described so.
- **Reading.** From the page images, please, for every formula and every theorem number.

- **Answer to items 9 to 11** (25 Dec 2026, research session, Opus 5.5). Read from page images of `papers/2203.17029v1.pdf`: pp. 3–7 (§1.3, Definition 1.1, Theorem 1.2, Theorem 1.4 with (11)–(18)), p. 10 (Γ′, Theorem 1.8), pp. 17–20 (§2.4, proof of Theorem 1.2), p. 24 (§3.1, Figure 1), pp. 28–29 (§3.3, (134)–(139)), pp. 45–46 (Corollary 5.5, §5.5). Text layer searched for "|q|", "unique", "lower half", "Im(τ) <", "confluent", "degenerate". Script `psi_star/literature/check_gw_newton.py`.
  - **Item 9: Theorem 1.2 as printed** (p. 5). In the setting of §1.3 (p. 3), U is a fundamental matrix solution of σX = AX at t = 0, A ∈ GL_r(ℚ(t, q)), |q| ≠ 1, of weight κ_U. The cocycle is Ω_{U,γ} = (U|_{κ_U}γ)U⁻¹ (4), where the slash operator (69)–(70) is F ↦ F(γ(z, τ))·diag((cτ + d)^{−κ}) and γ(z, τ) = (z/(cτ + d), (aτ + b)/(cτ + d)). The theorem has three parts:
    - (a) If the monodromy law (6) holds for S and T, it holds for every γ.
    - (b) "If Ω is an SL₂(ℤ)-cocycle with Ω_T = I, then Ω_S satisfies the 4-term and the 3-term functional equations" (8a), (8b), and conversely such Ω_S defines a cocycle.
    - (c) "If Ω is a cocycle such that Ω_T = I and Ω_S extends as a meromorphic function of (z, τ) ∈ ℂ × ℂ′, then Ω_γ extends as a meromorphic function of (z, τ) ∈ ℂ × ℂ_γ for all γ ∈ SL₂(ℤ)."

    Here ℂ′ = ℂ \ (−∞, 0]; ℂ_γ = ℂ \ (−∞, −d/c] for c > 0, ℂ \ [−d/c, ∞) for c < 0, ℂ \ ℝ for c = 0 (p. 4).
    - **So yes, but in the abstract form.** Part (c) is a statement about any SL₂(ℤ)-cocycle Ω. Nothing about the equation enters (homogeneous or not, one variable or two). Its three hypotheses are: Ω is a cocycle on all of SL₂(ℤ) (on ℂ × (ℂ \ ℝ) to start with); **Ω_T = I exactly**; and Ω_S extends to ℂ × ℂ′. In the examples it is applied in exactly this way. On p. 46, §5.5 computes Ω_{V,S} as state integrals, "extends to … ℂ × ℂ′", and "noting that … Ω_{Av(U),T} = I, part (c) of Theorem 1.2 proves part (b) of Theorem 1.7". On p. 10, for the inhomogeneous and two-variable cases, "the modularity of the module follows from Theorem 1.2".
    - **The proof** (pp. 18–20) has four steps.
      1. From the cocycle law, Ω_{γ⁻¹}(z, τ) = Ω_γ(γ⁻¹(z, τ))⁻¹ (75), so Ω_γ extends if and only if Ω_{γ⁻¹} does; in particular Ω_{−S} extends (76).
      2. For a > 0, c > 0, Gauss reduction gives γ = T^{a₀}ST^{a₁}S⋯T^{a_r}ST^{a_{r+1}} (77), with a₀ ≥ 0, a₁, …, a_r > 0, from the negative continued fraction of a/c "using nearest integers from above" (78). The cocycle law writes Ω_γ as a product of r values of Ω_S (74). Each factor extends where its argument (T^{a_j}ST^{a_{j+1}}⋯ST^{a_{r+1}})(τ) > 0. Because the first columns of these partial words are positive, the system "cascades" to the single inequality τ > −d/c. The worked example is γ = (17 29; 7 12) = T³ST²ST⁴ST², (79).
      3. For c < 0, they conjugate by ε = (−1 0; 0 1) ∈ GL₂(ℤ): εTε = T⁻¹, εSε = −S, (80). The same cascade with Ω_{−S} (81)–(83) gives τ < d/c.
      4. Ω_{Tγ} = Ω_γ by Ω_T = I, so only the bottom row matters.

      The cocycle property is used throughout as a hypothesis.
    - **Consequences for Theorems C and F (24/30 and 29), for Fable to judge against our definitions.**
      - Theorem C lives on Γ₀(2), which does not contain S, and its word is built from T and γ = (1 0; 2 1). So it is not literally an instance of 1.2(c), which needs a cocycle on all of SL₂(ℤ) together with Ω_S.
      - GW handle subgroups differently. When the monodromy is modular only on a finite-index subgroup, "an averaging of the monodromy leads to fundamental solutions whose cocycle extends for all γ ∈ SL₂(ℤ)" (p. 17; Av(U) in Theorems 1.7–1.9). In other words, they average up to SL₂(ℤ) instead of working on the subgroup.
      - For Theorem F, 1.2(c) needs Ω_T = I. GW's cocycle has no left factor Λ_g and no lattice shift. As far as I understand our setting (C_T, the shift of κ under T, the factors M_{n,s} of v275), our Ω_T is not I in their sense, so a literal application would first have to remove these factors.
      - The mechanism is the same: the cocycle written as a product of Ω_S (resp. 𝐒^{±1}) along a continued-fraction word, with the extension domain obtained by the cascade of inequalities, and C < 0 by a reflection (their ε, v275's ρ₀).
      - Suggested wording: "the extension along a word is the argument of [GW, Theorem 1.2(c)]; Theorems C and F are not literally instances of it, because Γ₀(2) does not contain S and because our T acts with an elementary factor (and, with the second variable, a shift of κ), but the domain is obtained by the same cascade of inequalities."
  - **Item 10: Theorem 1.4 as printed** (p. 7): "The two cocycles (4) Ω_U and Ω_V are equal and modular."
    - **The class** (p. 6): equation (11), (∏_{j=0}^{r−1}(1 − q⁻¹b_jσ) − t∏_{j=1}^{r}(1 − a_jσ)) f = 0, with a = (a₁, …, a_r), b = (b₀, …, b_{r−1}), b₀ = q. Its solution at t = 0 is _rφ_{r−1}(a; b; q, t) (12). The fundamental matrices (13)–(17) involve θ(q⁻¹b_jt; q), θ(q⁻¹b_j; q) in a denominator (15), and (qa_i/b_j; q)_∞. So the parameters are generic: nonzero and with b_j distinct mod q^ℤ.
    - The only statement on special values is on p. 7: "The theorem will also hold when we specialise the values of a, b … because the integral representations of the cocycle will be regular at these specialisations and the factorisation … will involve the computation of residues of higher order". This concerns resonant values (§3.4), where the a_j or b_j collide; it is not about b_j = 0 or a_j → ∞.
    - §3.1 (p. 24, Figure 1): the Newton polygon of (11) is a rectangle of width r and height 1. "We see that there are no slopes of the Newton polygon"; the solutions come from the indicial polynomials (109), (110).
    - **Our equation is outside the class, homogeneous or not.**
      - Homogeneous: the operator is L₀ = 1 − tqσ(1 − yσ), with t = z. Its Newton polygon has the points (0, 0), (1, 1), (2, 1), so one edge of slope ½.
      - Inhomogeneous: L f = 1 is turned into the order-3 homogeneous equation (1 − σ)∘L = (1 − σ) − tqσ(1 − qσ)(1 − yσ). Its points are (0, 0), (1, 0), (2, 1), (3, 1): an edge of slope 0, then an edge of slope ½ of length 2.
      - Compared with (11) for r = 3, this needs b₁ = b₂ = 0 (bottom edge of length 1 instead of 3) and one a_j → ∞ with a_jt fixed (the factor qσ in place of (1 − a_jσ)). That is the confluent limit ₃φ₂(a, q, y; 0, 0; q, t) with a → ∞, matching Fable's ₂φ₂(y, q; 0, 0; q, −zq).
      - Both conditions break the rectangle, and b_j = 0 makes (14), (15) undefined (θ(0; q)).
      - The script checks L𝔉 = 1 and ((1 − σ)∘L)𝔉 = 0 at a generic complex point (both to 10⁻⁴⁰) and records the polygon.
    - **The state integrals differ in form as well.** (134) is ∫_C Φ_b(x)∏_{j=1}^{r−1}Φ_b(x + ib⁻¹β_j + ib⁻¹ − ib) / ∏_{j=1}^{r}Φ_b(x + ib⁻¹α_j + ib⁻¹ − ib) · exp(−2πzx/b) dx: balanced, r factors over r, with no Gaussian. It gives the cocycle by (135)–(139). Our I(u) = ∫_L e^{−πiy² + 2πuy}/Φ_b(y) dy has a single Faddeev function and a Gaussian. That is the shape of GW's figure-eight integrals (34), (38), (246) (Φ_b(x)^B exp(−Aπix² − 2πzx/b)) and of a confluent limit of (134).
    - **So (134) does not give our I. GW make no claim covering our equation; it is not "inside" Theorem 1.4.**
  - **Item 11: the cocycle property, |q| > 1, uniqueness.**
    - **Consequence, not definition.** Definition 1.1 (p. 4) only asks that Ω_γ extend to ℂ × ℂ_γ for every γ. The cocycle law (5) is stated on p. 3 as a property of (4) ("The map γ ↦ Ω_{U,γ} is a cocycle of SL₂(ℤ), i.e., it satisfies (5)"), with no proof. It is formal: U is one fundamental matrix, defined for |q| ≠ 1 (p. 3), and (71) (F|γ)|γ′ = F|γγ′ gives (5) at once. In Theorem 1.2(b), (c) the cocycle law is a hypothesis on an abstract Ω.
    - **No argument through |q| > 1.** U is assumed defined for |q| ≠ 1. Comment 1 on p. 4 says that for a modular equation "the two sides of τ ∈ ℂ \ ℝ communicate: the restriction of Ω_γ on the one side … uniquely determines (and is determined by) the function on the other side". That is the identity theorem applied to the extension; it is not a tool in any proof. I found no argument that uses the lower half-plane, and no uniqueness statement for solutions at |q| > 1.
    - **The nearest device.**
      - Corollary 5.5 (p. 45): a solution of the figure-eight equation (28) holomorphic on t ∈ ℂ^× is C₀(q)g^{(0,0)}(t, q). The proof uses elliptic functions.
      - The remark after it (p. 46) gives an alternative proof: a holomorphic solution has a Laurent expansion Σ α_k t^k, "the functional equations imply this expansion is divergent if α₋₁ ≠ 0", so α_k = 0 for k < 0.
      - This is a Laurent-series uniqueness argument, close in spirit to our Lemma U0. But it does not single out |q| > 1, and it serves to identify solutions, not to prove a cocycle law.
      - The similar remark on p. 52 ("unique up to the addition of an elliptic function", citing [24, Thm. 4]) has the same role.
    - **For the introduction.** The cocycle property is formal in GW because their U is a single solution on both sides. In our setting it is not formal (Part II, line 117: F diverges for |q| > 1, and the frame there is given by the integral). The proof through the lower half-plane and Lemmas U0, U is ours as far as this paper goes. Our introduction may say so, citing Corollary 5.5 and the remark after it as the nearest relative: a Laurent-series uniqueness used for a different purpose.
  - **Checks on the Part II introduction (lines 108–114) against the pages.** The quotations of [GW] are accurate:
    - Definition 1.1 and ℂ_γ (for C > 0);
    - Theorems 1.7–1.9 (figure-eight, inhomogeneous version with kernel (38), second variable (39a));
    - p. 10, "an index three subgroup Γ′ of SL₂(ℤ) (conjugate to the θ subgroup and to the congruence subgroup Γ₀(2))", said of the figure-eight monodromy of Theorem 1.7 (equation (28)), with "the corresponding state integrals … defined in forthcoming work [27]".

    One small point: GW also write ℂ_γ for C < 0 (ℂ \ [−d/c, ∞)). The introduction gives only the C > 0 form; that is fine if Part II only treats C > 0 there.
- **Answer to items 1 to 8** (25 Dec 2026, research session, Opus 5.5). Every statement quoted below was read from page images; the text layers were used only to find the pages. Script `psi_star/literature/check_cds_mf5.py`.
  - **Item 1: where "holomorphic quantum modular form" is defined, and with which domain.**
    - **2111.06645 (GZ, *Knots, perturbative series…*)** has no definition.
      - Intro p. 7: Q^hol(γτ)⁻¹Q^hol(τ) "extends holomorphically across both the half-lines (γ⁻¹(∞), ∞) and (−∞, γ⁻¹(∞))". This "means that Q^hol is an example of a 'holomorphic quantum modular form', a new type of object … described briefly in Section 5.4 and in detail in the papers [44, 85]". Here [44] = 2304.09377 and [85] = Zagier, *Holomorphic quantum modular forms*, in preparation.
      - §5.4 (pp. 40–42) is qualitative and ends with **Conjecture 5.4**: "The function W_γ on ℚ \ {γ⁻¹(∞)} extends to a real-analytic function on ℝ \ {γ⁻¹(∞)}, and its restriction to each component of ℝ \ {γ⁻¹(∞)} extends to a holomorphic function on the cut plane consisting of this half-line and ℂ \ ℝ."
    - **2304.09377 (GZ, *Knots and their related q-series*)**: the definition, insofar as there is one, is **§5.4 "Matrix-valued holomorphic quantum modular forms", p. 24, property (i)**. Q = Q^K is holomorphic and periodic on ℂ \ ℝ, with power series in q (upper half-plane) and q⁻¹ (lower half-plane), a weight k = (k₁, …, k_r) and ρ: SL₂(ℤ) → GL_r(ℂ) factoring through Γ(N). Then j_γ(τ) := ρ(γ)diag((cτ + d)^{k_i}) is a cocycle, and "The key property, which is the one that says that Q is a holomorphic quantum modular form, is that the matrix-valued function W_γ(τ) = Q(γτ)⁻¹j_γ(τ)Q(τ), τ ∈ ℂ \ ℝ extends holomorphically from ℂ \ ℝ to ℂ_γ for each γ ∈ SL₂(ℤ)". It is not set as a numbered Definition.
    - **The domain** (p. 22, Observation 5.1) is "ℂ_γ := ℂ \ {τ | cτ + d ≤ 0}". That is exactly our {x : cx + d ∉ (−∞, 0]}, and it agrees with GW's ℂ_γ for c > 0 and for c < 0.
      - **x = 0 is inside iff d > 0.** For γ = (1 0; 2 1), ℂ_γ = ℂ \ (−∞, −½], which contains 0. GZ say nothing about x = 0 specially.
      - The continuation to ℝ goes through PSL₂(ℤ): (5.4), W^ℝ_γ̄(x) = W_γ(τ)|_{τ=x} for cx + d > 0, p. 22.
  - **Item 2: the figure-eight knot, what is proved and what is conjectured.**
    - (a) **The matrix of q-series** is in 2304.09377: the 2 × 2 Q of (4.4), §6 p. 26 ("a 2 by 2 matrix Q of periodic functions on ℂ \ ℝ associated to the 4₁ knot"). It is defined explicitly by q-series, so as a definition it is not conjectural. The factorisation of the Andersen–Kashaev integral (2.7) as (2.11) is used as known (refs [4], [27] there). Most statements about these series are labelled **Observations** (2.1–2.5, 3.1, 3.3, 3.4), which is numerical evidence. Appendix A proves some of them: A.1 (2.6), via Zwegers; A.2 proves Observation 2.1 "as an indication of the method".
    - (b) **The cocycle as a matrix of state integrals.**
      - 2304.09377 (5.2), p. 22: W_γ(τ) = Q(γτ)⁻¹diag((cτ + d)⁻¹, 1)Q(τ), with the cocycle law (5.3), "because the diagonal matrix … is a cocycle, so that γ ↦ W_γ is a 'twisted coboundary'".
      - For γ = S the entries are state integrals ((2.7), (5.1)).
      - For general γ, the identification with an "SL₂(ℤ)-version of the state-integral using an SL₂(ℤ)-version of Faddeev's quantum dilogarithm" is "discussed in current joint work with Kashaev [28], where in particular a proof of the above observation is given". [28] is Garoufalidis–Kashaev–Zagier, unpublished (the same work as in the S8 answer).
    - (c) **Holomorphic extension to the cut plane.**
      - For S it follows from the state integral (holomorphic on ℂ′).
      - For every γ it is **Observation 5.1** (p. 22): "For every γ ∈ SL₂(ℤ), the function Z_{4₁}(γ; τ) extends to the cut plane ℂ_γ". It is found "experimentally (by looking at the asymptotics …)", with the proof deferred to [28].
      - In 2111.06645 it is Conjecture 5.4 (for general knots).
      - The only theorem in this direction is **Theorem 5.2** of 2304.09377 (p. 23, proof in A.3): "The cocycles W^ℝ and W^Hab coincide" for 4₁. The proof reduces to S because SL₂(ℤ) = ⟨S, T⟩ and both cocycles are trivial on T, then uses the factorisation of state integrals at rational points ([26], Garoufalidis–Kashaev).
    - (d) **Refined quantum modularity (the perturbative matrix transformed by the cocycle)** is a **conjecture**: the RQMC, 2111.06645 §4.5 (final form (4.12); "Proposition 5.2 (assuming RQMC)").
      - What is *proved* for 4₁ is the original QMC: 2111.06645 **§8, "Proof of the modularity conjecture for the 4₁ knot"**, (8.1), J((aX + b)/(cX + d)) ∼ (cX + d)^{3/2}J(X)Φ̂_{a/c}(2πi/(c(cX + d))) to all orders, c > 0. Another proof is credited to [6] there.
      - The q-series analogue, 2304.09377 Observation 3.4 (p. 12), is an Observation, not proved.
      - **So our Proposition T (a proved statement: the divergent series at x = 0 transformed by the convergent Taylor series of Ω_γ) is an analogue of a conjecture of GZ, for our family. It must not be described as an analogue of a theorem.**
  - **Item 3: SL₂(ℤ), congruence subgroups, Jacobi variable.**
    - Both papers work with SL₂(ℤ) (PSL₂(ℤ) for the cocycle on ℝ).
    - **Congruence subgroups.**
      - 2111.06645 p. 4, bullet "Level": "the modular invariance properties are not always under the full modular group SL₂(ℤ), but sometimes under the subgroup Γ(N)". The level N is 1 for 4₁ and 5₂ and 2 for the (−2, 3, 7)-pretzel knot.
      - 2304.09377 §3.5, p. 15: for (−2, 3, 7) "a representation ρ of SL₂(ℤ) on ⟨H⟩ which … has kernel Γ(2) on W₀", through S₃ = Γ/Γ(2). Section 5.4 (i): ρ "factors through Γ(N)".
      - **Γ₀(2) does not occur in either paper.** The only mention of Γ₀(N) is 2111.06645 p. 39, as a remark that the definition of "functions near ℚ" would need a level "if we want to include modular or mock modular forms of level N (say on Γ = Γ₀(N) or Γ(N))".
    - **Jacobi variable.**
      - 2304.09377 p. 7: the ε of the ε-deformation (2.8) is "analogous to the theory of Jacobi forms, where ε plays the role of a Jacobi variable".
      - §6, p. 26: "In the present paper we do not study the dependence of the invariants on Jacobi variables, but postpone this for a later study. An example … with the Jacobi variable corresponding to the holonomy of the meridian … was given in [23]" (GGM).
      - No variable transforming as z ↦ z/(cτ + d) is used in either paper.
  - **Item 4: An–Garoufalidis–Li, 2403.02880v2.** The description in `docs/related-work.md` is accurate, with one restriction:
    - **Theorem 4** (p. 6), for the (−2, 3, 7)-pretzel knot: "(a) The matrix-valued function F_{λ,λ′}(τ) := W_{−λ′−5}(q̃⁻¹)·(6 × 6 constant matrix with entries ±τ/2, −1, −1/(2τ), ±i/2, −i)·W_λ(q)^T (12) … has entries given by the descendant state integrals up to a prefactor … and therefore extends to a holomorphic function on the cut plane ℂ′". (b) The matrix-valued function W_{λ,λ′}(τ) := (W_{λ′}(q̃)^T)⁻¹·diag-type matrix·W_λ(q)^T (13) "extends to a holomorphic function of τ ∈ ℂ′".
    - "To make contact with the results of the paper [GW], Equation (13) becomes the cocycle U(−1/τ)⁻¹D(τ)U(τ)."
    - **The group:** only γ = S (q̃ = e(−1/τ)). Nothing is stated for other γ, and no congruence subgroup or Jacobi variable appears. λ, λ′ ∈ ℤ are descendant indices.
    - The intro (p. 3, (c)) calls it "the corresponding cocycle". §5.2 lists the analytic aspects not treated: asymptotics, Borel resummation, asymptotics of the q-series.
  - **Item 5: a general statement or example by example; an exact domain; an inhomogeneous equation with a trivial row or column.**
    - **General statement.**
      - The only general statement is GW Theorem 1.2(c) (see item 9): S and T suffice, given Ω_T = I. The thesis repeats it as Proposition 14 (§8.5–8.6).
      - The extension of Ω_S itself is proved example by example, always by identifying Ω_S with a matrix of state integrals: GW Theorems 1.4–1.9 (e.g. p. 46, §5.5); thesis Theorem 6 (§8.7, printed p. 319, "extends to a holomorphic function for τ ∈ ℂ_S", proved in §9.1) and Theorem 7 (§8.8, printed p. 320); AGL Theorem 4; GGMW Theorem 10.
    - **Exact domain:** I found no statement in GW, the thesis, GZ, AGL or GGMW that the extension cannot go further. The thesis text layer (all 461 pages) was searched for "natural boundary", "cannot be extended", "does not extend", "maximal domain" and "optimal". The only "natural boundary" (thesis introduction, PDF p. 32) is |x| = 1 for q-series. GW p. 5 (after (9)) says only that Ω_{−I} is "meromorphic on ℂ × (ℂ \ ℝ), in general does not extend any further", with Theorem 1.5 as an instance, without proof.
    - **Inhomogeneous equation with a trivial row or column: yes, for 4₁.**
      - **GGMW (12), p. 8** is the closest precedent to our 𝐉: J_m(q) = [[1, G⁽²⁾_m, G⁽²⁾_{m+1}], [0, G⁽¹⁾_m, G⁽¹⁾_{m+1}], [0, G⁽⁰⁾_m, G⁽⁰⁾_{m+1}]]. "G⁽²⁾_m(q) is a solution of the inhomogenous equation obtained by replacing the right hand side of (5) by 1". Theorem 3 there (p. 9): fundamental solution of J_{m+1} = J_m A(q^m, q), det J_m = −1, and the extension (14) to |q| > 1. The intro (p. 3) describes this as "completing the matrix J^red(x, q) to a square matrix with one extra row (namely (1, 0, …, 0)^T) and column".
      - GZ 2304.09377 p. 23: the matrix of 2111.06645 §7.1 "was a 3 × 3 matrix with first column (100)^T and bottom 2 × 2 piece J". On p. 26: "Wheeler [51] has found an extension of our 2 by 2 matrix Q (with one boring column (1, 0, 0)^t and one interesting row) using the ε-deformation series (2.8)".
      - GW Theorem 1.8 (p. 10): the inhomogeneous 4₁ equation (35), U = W(f⁽¹⁾, f⁽⁻¹⁾, f⁽⁰⁾), weights (2, 1, 0), kernel integral (38).
      - **Thesis Theorem 7** (§8.8, printed p. 320; Wheeler credits [85, 86, 70]) uses the 3 × 3 𝔤_m = (g, G, 𝔊) with the inhomogeneous solutions G, 𝔊 (8.135)–(8.136) as columns. It is not in the (1, 0, 0)-bordered form. The cocycle (8.143) is "an analytic function on ℂ_γ"; the "final steps missing in the literature are outlined in Section 9.2".
      - Wheeler 2308.03265 §5.3 (already in `docs/library.md`): an inhomogeneous extension with a kernel state integral.
  - **Item 6: GGMW (83).** As printed (p. 22): "W_{S,λ,µ}(τ) = J_λ(q̃)⁻¹diag(τ^{3/2}, τ^{1/2}, τ^{−1/2})J_µ(q) (τ ∈ ℂ \ ℝ)". v30's quotation is right, except that the printed form carries the descendant indices λ, µ (J with index λ at q̃, µ at q).
    - **Theorem 10** (p. 22): "W_{S,λ,µ}(τ) extends to a holomorphic function on ℂ′ and equals to the matrix (Z_{λ+i,µ+j}(τ)) (for i, j = 0, 1, 2), up to left-multiplication by a matrix of automorphy factors." Here Z_{λ,µ} is the tanh-kernel state integral (76), p. 21.
    - **The first row:** "For the bottom block of four entries, this result is already known from [GGMn21, GGMn], and it follows from (66) … The top two non-trivial entries (σ₀, σ_j) … are given by (84)", that is τ^{3/2}(G⁽²⁾_{µ−1+j}(q) + τ⁻¹G⁽¹⁾_{µ−1+j}(q)L⁽⁰⁾_λ(q̃) − τ⁻²G⁽⁰⁾_{µ−1+j}(q)L⁽¹⁾_λ(q̃)). "In view of Theorem 7 and (66) they can be written as a sum of state-integrals Z_{λ,µ} and Z_{λ,µ+1}, multiplied by holomorphic factors." Theorem 7 (p. 22) is the factorisation (78) of Z_{λ,µ}, proved by residues.
    - **So the first row is proved, for S only.** Nothing is said about other γ.
  - **Item 7: quantum Jacobi forms.**
    - Bringmann–Folsom (Arch. Math. 2016) is not local. Its definition is quoted from **Carroll–Corbett–Folsom–Thieu, Res. Math. Sci. 6 (2019) 6, Definition 2.1, p. 5**, "first defined in [2]" = Bringmann–Folsom: "A weight k ∈ ½ℤ and index m ∈ ½ℤ quantum Jacobi form is a complex-valued function φ on ℚ × ℚ such that for all M = (c₁ c₂; c₃ c₄) ∈ SL₂(ℤ) and (λ, µ) ∈ ℤ × ℤ the functions h_M(z; τ) := φ(z; τ) − ε₁(M)(c₃τ + c₄)^{−k}e^{−2πimc₃z²/(c₃τ+c₄)}φ(z/(c₃τ + c₄); (c₁τ + c₂)/(c₃τ + c₄)) (2.6), g_{λ,µ}(z; τ) := φ(z, τ) − ε₂(λ, µ)e^{2πim(λ²τ+2λz)}φ(z + λτ + µ; τ) (2.7) satisfy a 'suitable' property of continuity or analyticity in (a subset of) ℝ × ℝ."
    - Remarks there: the property is "intentionally slightly vague", parallel to Zagier's quantum modular forms. Subgroups of SL₂(ℤ) ⋉ (ℤ × ℤ) and subsets of ℚ × ℚ are allowed.
    - **One sentence for the paper:** a quantum Jacobi form is a scalar function on ℚ × ℚ whose modular and elliptic defects are continuous or analytic on (part of) ℝ × ℝ. Our object is a matrix-valued function of (a, x) with a ∈ ℂ and x in the upper half-plane, whose cocycle is holomorphic on a cut plane in x (and entire in a). That is the holomorphic notion of GZ 2304.09377 §5.4 with a Jacobi variable, close to Wheeler's thesis Definition 23 (quantum Jacobi form with continuous z, §8.6).
  - **Item 8: the printed law for φ₀, φ₁ with Mordell integrals.**
    - **Not in Watson 1937.** Watson, *The mock theta functions (2)*, Proc. LMS (2) 42 (1937) 274–304, p. 274: "I have failed to construct a complete and exact transformation theory of the functions … I am becoming somewhat sceptical concerning the existence of an exact transformation theory for functions of the fifth order. The somewhat nebulous results given in § 6 are all that I have succeeded in obtaining". §6 (pp. 292–295) only proves radial boundedness (f₀(q), f₁(q) = O(1) on radii of the first category, ψ₀, ψ₁ on the third) and says that approximations by theta functions follow from (10₀)–(13₁).
    - **The printed laws with Mordell integrals** are in the Gordon–McIntosh survey (Developments in Math. 23, 2012, pp. 95–143), **p. 118** (and p. 110), which we do not have; it is the open library item. They are reproduced in **Costin–Dunne–Saraeb, arXiv:2604.20034v1**:
      - (6a), (6b), p. 5, for χ₀, χ₁, quoted "[2, p. 118]". With q = e^{−α}, q₁ = e^{−π²/α} and Re α > 0: q^{−1/120}(χ₀(q) − 2) = −√(π(5 − √5)/(5α))·q₁^{−1/30}(χ₀(q₁⁴) − 2) − √(π(5 + √5)/(5α))·q₁^{71/30}χ₁(q₁⁴) − √(135α/(2π))·L(1/5, 5α), and q^{71/120}χ₁(q) = −√(π(5 + √5)/(5α))·q₁^{−1/30}(χ₀(q₁⁴) − 2) + √(π(5 − √5)/(5α))·q₁^{71/30}χ₁(q₁⁴) − √(135α/(2π))·L(2/5, 5α).
      - The Mordell integral is (5): L(r, α) = ∫₀^∞ e^{−(3/2)αx²}(cosh((3r − 2)αx) + cosh((3r − 1)αx))/cosh((3/2)αx) dx.
      - The matrix form is (8), with Q = q², M = (2/√5)[[sin π/5, sin 2π/5], [sin 2π/5, −sin π/5]] (11), and 𝓛(α) = √(135α/π)(L(1/5, 10α), L(2/5, 10α)) (10).
      - **φ₀, φ₁** appear in Appendix C, p. 14, (69): the pair 𝒦₀(Q) = (3/2)(φ₀(−Q) − ψ₀(√Q)), 𝒦₁(Q) = −(3/2)(φ₁(−Q) + √Q·ψ₁(√Q)) satisfies the **same** law (8), with the same Mordell integrals. So do (67) (ψ₀, ψ₁ at −√Q) and (68) (f₀, f₁ at −√Q), "combining known identities listed in [2]".
    - **Checked here:** (8) holds for all four pairs (9), (67), (68), (69), to between 2·10⁻³¹ and 1.2·10⁻³⁰, at α = 0.9, 1.7, 2.6, with the standard definitions (Gordon–McIntosh p. 100 = Watson): φ₀ = Σq^{n²}(−q; q²)ₙ, φ₁ = Σq^{(n+1)²}(−q; q²)ₙ, ψ₀ = Σq^{(n+1)(n+2)/2}(−q; q)ₙ, ψ₁ = Σq^{n(n+1)/2}(−q; q)ₙ. So the law of φ₀, φ₁ in a printed and verified form is "(69) satisfies (8)": φ at −Q combined with ψ at +√Q. Differences such as (69) − (67) satisfy the homogeneous law, which is a modular relation.
    - Note: ψ₁(q) = Σq^{n(n+1)/2}(−q; q)ₙ is our F(1) at y = −q. For Theorem 28 (v36), Fable can compare constants with (6), (8), (69) directly. Andersen 2016 (5.3), (5.4) give φ₀, φ₁ through Zwegers' completions, but with R, not with Mordell integrals.
  - **L14 is now answered in full (items 1 to 11).**
### L15 — **answered 26 Dec 2026 (answer below)** — (26 Dec 2026, 09:55, Fable; Mario: 'Add a reading request'). Two proofs that now exist in Lean: how the literature proves identity (10) of Kalita–Kundu–Storzer–Wang, and whether the asymptotic of Cohen's σ at e(−1/N) is printed

- **Why.** The Lean session proved two statements by routes of its own, and I entered notes on them in two addenda of mine on 26 Dec (`docs/addendum-v224.md`, the note after 'Verified (part E)'; `docs/addendum-v187.md`, the note after the statement of Observation M72). Both notes say what was *not* checked against the literature. This request is for those two checks. Nothing in a proof depends on the answers; they decide whether the notes may say 'a new proof' and 'not found in print', or must cite.
- **Looked first.** `docs/library.md` (the paper of Kalita–Kundu–Storzer–Wang, Cohen and Andrews–Dyson–Hickerson are in `papers/`; Zagier's *Quantum modular forms* is not in the table); `docs/addendum-v46.md` line 16 and `docs/zfamily-theorems-v1.md` (the description 'two lemmas on truncated series and three ₁₀φ₉ transformations for the other two' of the proofs of the four lost-notebook identities, from an earlier reading, not from the page images as far as the record says); `docs/errata.md` items 11, 12 (on the same paper, other formulas). None of these answers the questions below.

**Part 1. Identity (10).**
- **Paper.** `papers/2607.01210v2.pdf`, Kalita–Kundu–Storzer–Wang, *On a conjecture of Andrews and almost alternating sign patterns*. Where: the statement of identity (10) and its proof (the section with the four identities from the Lost Notebook), and the source they give for it ((19.7.1) of the lost notebook; Andrews–Berndt?).
- **Our statement.** v₃(q) = v₁(−q) + 2P(q) for |q| < 1, with v₃(q) = Σ_{n≥0}(−1)ⁿq^{n(n+1)/2}/(−q;q)_n², v₁(q) = Σ_{n≥0}q^{n(n+1)/2}/(−q²;q²)_n, P(q) = Σ_{m≥1}(−1)^{m−1}q^{2m²}/(−q;q²)_{2m}. Lean: `MockTheta.N77.n77_t10_eq` (`lean/MockTheta/N77T10C90.lean`, `N77T10Lat.lean`). Its proof: for real q = p², the lattice functions t(n) = T(qⁿ) (T(z) = Σ_j(−1)ʲq^{j(j+1)/2}zʲ/(−q;q)_j²) and S(n) = Σ_{m≥0}(−1)ᵐ∏_{j<m}(1 − i·p^{n+1+2j−m})⁻¹ satisfy three-term recursions in n; E(n) = (−1)ⁿ(t(n) − 2 + 2·Re S(n)) solves E(n+1) + E(n−1) = (2+qⁿ)E(n), is bounded for n ≥ 0 and tends to 0 for n → −∞, so E = 0 by a maximum principle; then the identity theorem.
- **Questions.**
  1. The identity as printed (number, both sides, the definition of their P or its name there), from the page image. Is it the same as ours, sign for sign?
  2. How do they prove it? Which transformations (is it one of 'the other two' with the ₁₀φ₉ transformations, and how many are used), which lemmas on truncated series, and how long is the proof (page range)?
  3. Do they say that the identity was proved before (Andrews–Berndt, *Ramanujan's Lost Notebook*, which part and entry; or others), and by what method?
  4. Is there anywhere in the paper an argument of the kind 'both sides satisfy the same three-term recursion in a lattice variable (z = qⁿ) and a boundedness or maximum principle fixes the solution', for this or another identity?
- **What depends on it.** Whether the note in v224 may say 'a second proof, without ₁₀φ₉ transformations'. If question 2 shows that their proof does not use such transformations for (10), the note and the description in v46 must be corrected (then please say so explicitly; I will change both, and `docs/errata.md` is not concerned since this is our description, not a misprint of theirs).

**Part 2. Cohen's σ at e(−1/N).**
- **Papers.** `papers/Cohen_InventMath91_1988.pdf` (H. Cohen, *q-identities for Maass waveforms*), `papers/AndrewsDysonHickerson_InventMath91_1988.pdf`; and D. Zagier, *Quantum modular forms*, Clay Math. Proc. 11 (2010) 659–675, Example 1 (σ and σ*), which is not in `papers/` — if it can be had by open access, please read Example 1 from the pages; if not, say so and Mario can decide whether to get it. Also, if it is at hand, the place where Zagier or others give the values or the growth of σ at roots of unity (the function f(x) = q^{1/24}σ(q), x rational).
- **Our statement.** For even N = 2M and ζ = e(−1/N) = e^{−2πi/N}: σ(ζ) = −√2·N·e(−N/48) + O(1), where σ at a root of unity is the terminating value of Cohen's series σ(q) = Σ_{n≥0}q^{n(n+1)/2}/(−q;q)_n = 1 + Σ_{n≥0}(−1)ⁿq^{n+1}(q;q)_n; in our notation Σ_{i<M}(−ζ;ζ)_i = (N/√2)·e(−N/48) + O(1) and this sum is −σ(ζ)/2. Lean: `MockTheta.N77.n77_c9_sigma_size` (`lean/MockTheta/N77C9M72.lean`), with the definition `n6_sigM` of σ at a root of unity.
- **Questions.**
  5. Which of the two series for σ, and which convention at roots of unity (which root: ζ or its inverse; σ or σ*), do Cohen, Andrews–Dyson–Hickerson and Zagier use? I need this to compare signs and the direction e(−1/N) against e(+1/N).
  6. Is an asymptotic or exact formula for σ (or σ*) at e(±1/N), or at roots of unity near 1, printed in any of the three? In particular a main term of size N with the phase e(∓N/48) (the 48 is the 24 of q^{1/24} doubled), or the statement that f(x) = q^{1/24}σ(q) behaves like a Maass-form period (growth |x|^{−1}-type under x ↦ −1/x). If something of this kind is printed, the formula as printed and its normalisation.
  7. If nothing is printed there: is there a reference in these papers to where the values at roots of unity are studied (for example the 'strange' identity literature, or Li–Ngo–Rhoades)? Only the pointer, no search beyond the three papers is asked for here; I will file a search request if the pointer leads on.
- **What depends on it.** The last sentence of the note in v187 ('whether this form is printed there I have not checked'); and whether the asymptotic deserves a numbered statement of its own.

- **Please read from the page images** (the Göttingen scans of Cohen and of Andrews–Dyson–Hickerson have no reliable text layer), and say for each answer whether it is from the image.

- **Answer (26 Dec 2026, research session, Claude Opus 5.5).** Everything below was read **from page images** (`pdftoppm`, 85–130 dpi), and the text layer was used only to find pages. The Göttingen scans of Cohen and of Andrews–Dyson–Hickerson have no text layer at all. Zagier's *Quantum modular forms* is open access as part of the Clay volume (Clay Math. Proc. 11, *Quanta of Maths*, 2010, the whole volume at claymath.org, 8.7 MB). It is now local as `papers/Clay_cmip011_QuantaOfMaths.pdf`; the article is pp. 659–675, PDF pp. 678–694. Checks: `psi_star/literature/check_ln4_identity.py`, `check_cohen_roots.py`, `check_zagier_qmf_ex1.py`.

  **Part 1. KKSW (10) does not have a proof in KKSW. It is Ramanujan's identity (4.1)_R of Andrews, *Lost Notebook IV* (Adv. Math. 53 (1984) 55–74, local `1-s2.0-0001870884900173-main.pdf`), and v46's description is that of Andrews's proof there.**
  - **Q1.** In KKSW, the definitions are on p. 2 and (10) is on p. 11, at the start of §4:
    - v₁(q) := Σ_{n≥0} q^{n(n+1)/2}/(−q²;q²)_n;
    - v₃(q) := Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}/(−q;q)_n² (the square is on the Pochhammer symbol, not a subscript 2n);
    - v₄(q) := Σ_{n≥0} (−1)ⁿq^{2n²}/(−q;q²)_{2n} = 1 − q² + q³ − q⁴ + 2q⁵ + ⋯;
    - the identity: "It is recorded in [4, (19.7.1)] that v₃(q) = v₁(−q) − 2v₄(q) + 2. (10)".
    
    They have no P; their v₄ = 1 − P, since the n = 0 term is 1 and the signs flip. So −2v₄ + 2 = 2P, and (10) is our statement sign for sign. Numerically (10), our form and Andrews's (4.1) all hold to 10⁻⁴⁰ at four values of q, one of them complex.
  - **Q2. KKSW give no proof.** (10) is quoted, and used only to get the asymptotics of v₃ from those of v₁ and v₄: p. 12, p. 21 (proof of Corollary 4.8, "we use the relationship (10)"; page image not rendered for this, the quotation is from the text layer), and p. 26. The acknowledgement on p. 5 thanks Koustav Banerjee "for pointing out equations (10) and (36)". **The proof with ₁₀φ₉ transformations is Andrews's, in LN IV.**
    - The identity is printed there, p. 70, as
      (4.1)_R Σ_{n≥0}(−1)ⁿq^{n(n+1)/2}/((1+q)²⋯(1+qⁿ)²) = Σ_{n≥0}(−q)^{n(n+1)/2}/((1+q²)⋯(1+q^{2n})) + 2Σ_{n≥1}(−1)^{n−1}q^{2n²}/((1+q)(1+q³)⋯(1+q^{4n−1})).
      This is **literally our v₃ = v₁(−q) + 2P**, introduced by "If we subtract identity (1.11) from (1.10) and divide the result by 2, we obtain". The subscript R means the formula is in the lost notebook (p. 57: "Actually one finds there '(1.10) + (1.11)' and '(1.10) − (1.11)'"). (1.10)_R and (1.11)_R are on p. 57 and were checked separately to 10⁻⁴⁰.
    - Andrews's proof is in §2, pp. 57–66; the part for (1.10), (1.11) is pp. 60–66. It uses:
      - **Lemma 1** (2.5), p. 60, a truncated-series identity in m and a, proved pp. 60–62;
      - **Lemma 2** (2.8), p. 62, derived from Lemma 1;
      - **three ₁₀φ₉ identities**, pp. 62–63: (2.9) and (2.10) are Bailey's (Proc. LMS 1949, (6.1) and (6.3)), and (2.11) is the case k = 3 of Andrews's generalisation of Watson's q-Whipple theorem (Andrews 1975, Theorem 4).
    - **Proof of (1.10)**, pp. 64–65: [Andrews, *Theory of Partitions*, p. 19], then Lemma 1, then [ibid., last equation of p. 38], then (2.11), then (2.10) with a ↦ −q.
    - **Proof of (1.11)**, pp. 65–66: p. 19, then Lemma 2, then p. 38, then (2.11), then (2.9) with q ↦ q², a = q³, r₁ = q², and b, r₂, N → ∞.
    - The conclusion, p. 74, speaks of "the four essential separate transformations that are required in each of the proofs of (1.10) and (1.11)".
    - So the description in v46 ("two lemmas on truncated series and three ₁₀φ₉ transformations for the other two") **is correct as a description of LN IV**, which is what v46 describes. Proving (4.1) needs both (1.10) and (1.11), so it uses all of it. **What must be corrected is the v224 note** (`docs/addendum-v224.md` line 101, "their proof, by the description in v46, uses ₁₀φ₉ transformations"):
      - KKSW have no proof;
      - the identity is (4.1)_R of LN IV, which is (1.10)_R − (1.11)_R, proved by Andrews with Lemmas 1 and 2 and the three ₁₀φ₉ identities (2.9)–(2.11).
      
      With that correction, "a second proof, without ₁₀φ₉ transformations" is accurate. I suggest citing [Andrews, LN IV, (4.1)] next to KKSW (10). `docs/errata.md` is not affected.
  - **Q3.** KKSW say only "It is recorded in [4, (19.7.1)]". [4] in their list is **Andrews, *Ramanujan's "lost" notebook V. Euler's partition identity*, Adv. Math. 61 (1986) 156–164**, not LN IV and not Andrews–Berndt. Their [5] is Andrews–Berndt Part I, which I searched by text layer for "19.7" and for the identity, with no hit. LN V is not in `papers/`, so **I could not see what "(19.7.1)" refers to.** The label does not look like an equation number of a 9-page paper, but I have not seen LN V, so this is **not** recorded as an erratum. LN V is in Elsevier's open archive (DOI 10.1016/0001-8708(86)90072-1, PII 0001870886900721). *26 Dec: Mario asked for it; a direct download is refused (403) and in the browser the PDF link stops at the site's bot check, so it needs Mario at the machine. Still open.* Neither KKSW nor LN IV mentions another proof. LN IV p. 74 adds only Askey's remark that Lemma 1 "undoubtedly follows from some quadratic transformation for basic hypergeometric series".
  - **Q4.** Nowhere in KKSW is there a "same recursion in a lattice variable plus boundedness or maximum principle" argument (text search for recurr, maximum and bounded; the only hit is the boundedness of V_{r,b}, p. 12). The nearest relatives:
    - LN IV **Lemma 1** is proved (pp. 60–62) by showing that both sides satisfy the same first-order recursion (2.6)/(2.7), f₀ = 1, (1 − a)f_{m+1}(a) − ((1 − q^{2m+1})/(1 − aq))f_m(aq²) = (q^{2m+2} − a)/(q²;q²)_{m+1}, and then by induction. That is an exact finite induction in the truncation index m (with a ↦ aq²), not a boundedness argument.
    - The proofs of Zagier's Lemma (below) and of ADH's Lemma 2 are also recursion-plus-induction.
    - No maximum principle occurs in any of the four papers.

  **Part 2. Cohen's σ at roots of unity.**
  - **Q5, conventions.** All three use the same σ and σ*:
    - σ(q) = Σ q^{n(n+1)/2}/((1+q)⋯(1+qⁿ)) = 1 + Σ_{n≥0}(−1)ⁿq^{n+1}(1−q)⋯(1−qⁿ);
    - σ*(q) = 2Σ_{n≥1}(−1)ⁿq^{n²}/((1−q)(1−q³)⋯(1−q^{2n−1})) = −2Σ_{n≥0}q^{n+1}(1−q²)⋯(1−q^{2n}).
    
    Where each defines them:
    - **Cohen**: (1) and (2), p. 409. At a root of unity ξ = e^{2πia/c}, approached radially (q = e^{2πiτ}, τ → a/c vertically), he takes the finite sums given by the second forms of (1) and (2) at q = ξ (proof of Cor. 4.3, p. 420).
    - **ADH**: (1.1), p. 391, first form only, with no roots of unity. Their §5, p. 404, uses Σ(−1)ⁿq^{n²}/(q;q²)_n (= σ*/2) without the name σ*.
    - **Zagier**: (8), p. 663, defines σ and σ* at roots of unity by the second forms. His Lemma: σ(q) = −σ*(q⁻¹) for every root of unity q. Also f(x) = q^{1/24}σ(q) = −q^{1/24}σ*(q⁻¹) for x ∈ ℚ, q = e^{2πix} (10).
    
    So **our σ at a root of unity is theirs**, and both directions occur: Cohen's statements are for every primitive k-th root, Zagier's for every x ∈ ℚ. Our ζ = e(−1/N) is Zagier's x = −1/N, with q^{1/24} = e(−1/(24N)).
  - **Q6.** **The exact identity behind the Lean statement is printed; the asymptotic is not.**
    - **Cohen, Remark 4.6, p. 421** (from the image; proof "left to the reader"): both sides of (19) equal −Σ_{n=0}^{k/2−1}(1+ξ⁻¹)(1+ξ⁻²)⋯(1+ξ⁻ⁿ) if ξ is a primitive k-th root of unity with k even, and Σ_{n=0}^{(k−1)/2}(1−ξ)(1−ξ³)⋯(1−ξ^{2n−1}) if k is odd.
    - The right side of (19), Σ_{n≥0}(ξ⁻¹−1)⋯(ξ⁻ⁿ−1), is σ(ξ⁻¹)/2: this is the rearrangement in the proof of Cor. 4.3, p. 420, Σ(−1)ⁿξ^{n+1}(1−ξ)⋯(1−ξⁿ) = 2Σ(ξ−1)⋯(ξⁿ−1) − 1, applied at ξ⁻¹.
    - With η = ξ⁻¹ this reads **σ(η) = −2Σ_{i<k/2}(−η;η)_i for every primitive root η of even order k**. That is exactly **our Σ_{i<M}(−ζ;ζ)_i = −σ(ζ)/2**, so the step `QSeries.Identities.RootPochSum` is Cohen's Remark 4.6, a statement without proof there. Checked at all primitive roots of order ≤ 40, worst residual 8·10⁻²⁶, and at e(−1/N) for N ≤ 1024.
    - **The size is not printed.** Cohen, p. 421, after (20), where the radial limit of φ at ξ is 4i·Im(ξ^{1/24}Σ_{n≥0}(ξ−1)⋯(ξⁿ−1)), writes: "I do not know whether (20) can be computed explicitly. I believe that it can, using the partial quotients of the continued fraction expansion of a/c, or similar quantities."
    - Zagier prints values only at denominators ≤ 4 (p. 663: σ(1) = 2, σ(−1) = −2, σ(ω) = 2ω + 6, σ(±i) = ∓2i − 4, all correct) and the expansion σ(e^{−t}) = 2 − 2t + 5t² − (55/3)t³ + ⋯, correct to t⁶ (p. 664). He says that f "jumps around erratically" (p. 663; Figure 1 plots Re f for denominators ≤ 100).
    - **What Zagier does print is the "Maass-form period" statement.** Proposition (11), p. 663: f(x+1) = e^{2πi/24}f(x) and (2x+1)⁻¹f(x/(2x+1)) = e^{2πi/24}f(x) + h(x), with h C^∞ on ℝ and real-analytic except at x = −1/2. That is weight 1 on Γ₀(2). It is proved by (12)–(14), pp. 664–665: f on ℍ ∪ ℍ⁻ is the Lewis–Zagier integral of the Maass form u of (7) (Cohen's φ₀, Theorem 3.1), with u(−1/(2z)) = conj u(z).
    - Our main term of size N (= the denominator) is what weight 1 leads one to expect, but neither Zagier nor Cohen derives a main term with the phase e(∓N/48). ADH have nothing on roots of unity.
    - **So "not found in print" may be said of the asymptotic for these three papers. It must not be said of the identity Σ_{i<M}(−ζ;ζ)_i = −σ(ζ)/2, which is Cohen's Remark 4.6 (to be cited).** In my view the asymptotic does merit a numbered statement: Cohen explicitly asked whether (20) can be computed, and ours answers the case a/c = −1/N, N even.
    - Numerically, |σ(e(−1/N)) + √2·N·e(−N/48)| = 1.29, 1.38, 2.19, 1.64, 2.31, 1.68, 2.33, 1.69 at N = 8, 16, …, 1024 (working precision 30 + N/2 digits; at 30 digits it fails from N = 512 on).
  - **Q7, pointers.** There are no pointers in the three papers to later work on values at roots of unity, which postdates them.
    - Cohen: Remark 4.4 (Cor. 4.3 follows from the automorphy of φ₀) and Remark 4.5 (Gordon: Ramanujan's last letter to Hardy, on mock theta functions not being theta functions).
    - ADH p. 406: "In a subsequent paper, H. Cohen considers a number of these questions".
    - Zagier: Lewis–Zagier [12] (1997) and [13] (Ann. Math. 153 (2001)) for the period-function integral, and Bruggeman, *Quantum Maass forms* [3] (Fukuoka 2006, World Scientific 2007) "for a treatment of this more general case" (other Maass forms on groups commensurable with SL₂(ℤ)). Of these, Bruggeman [3] is the natural next pointer for a search request.

### L16 — **Q1 answered, Q2 in part, 27 Dec 2026 (answer below)** — (26 Dec 2026, 10:22, Fable; follow-up of L15, Q3). What is '[4, (19.7.1)]' in Kalita–Kundu–Storzer–Wang, and is identity (10) proved again in the Andrews–Berndt volumes?

- **Why.** L15 found that identity (10) of `papers/2607.01210v2.pdf` is quoted there as 'recorded in [4, (19.7.1)]', that their [4] is Andrews, *Ramanujan's 'lost' notebook V. Euler's partition identity*, Adv. Math. 61 (1986) 156–164, and that this paper is not in `papers/`. The label (19.7.1) looks like an entry number of the Andrews–Berndt volumes (chapter.section.number), not like an equation of a nine-page paper. The note in `docs/addendum-v224.md` now says 'a reference that the research session could not see'.
- **Looked first.** L15 (answer to Q3): Andrews–Berndt Part I was searched by the text layer for '19.7' and for the identity, without a hit. `docs/library.md`: of the Andrews–Berndt volumes only Part I is in `papers/`.
- **Papers.** (a) Andrews, Lost Notebook V, Adv. Math. 61 (1986) 156–164 (Elsevier open archive; please fetch it, as L15 offered). (b) The reference list of Kalita–Kundu–Storzer–Wang once more, items [4] and [5] and their neighbours, from the page image. (c) If (a) has no (19.7.1): whichever Andrews–Berndt volume has a Chapter 19 with an Entry 19.7.1 — only if it can be had without a purchase; otherwise say which volume it must be (the tables of contents of Parts II to V are on the publisher's pages) and stop there.
- **Questions.**
  1. Does Lost Notebook V contain a formula numbered (19.7.1), or the identity v₃(q) = v₁(−q) − 2v₄(q) + 2 (= (4.1)_R of Lost Notebook IV) under another number?
  2. If not: which source has an Entry or equation 19.7.1 with this identity? Is the citation in Kalita–Kundu–Storzer–Wang then a slip in the reference number ([4] for another item of their list), or is the source missing from their list?
  3. If the identity is treated in an Andrews–Berndt volume: is a proof given there, and is it Andrews's proof of Lost Notebook IV (Lemmas 1, 2 and the three ₁₀φ₉ identities) or a different one? One sentence on the method is enough.
- **What depends on it.** The wording of the note in v224 ('the first proof is Andrews's'): if a different proof is printed in Andrews–Berndt, the note must name it. If question 2 shows a slip in the citation, it is a candidate for `docs/errata.md` (entered by whoever has seen the page image, by the rule on page images), and Mario may want it in the letter to the authors, which is still a draft; I will not change the draft without his word.

- **Partial answer (26 Dec 2026, research session, Claude Opus 5.5). Questions 1 to 3 are still open, because Mario is away from the machine and Springer is down.**
  - **(b) KKSW's reference list, from the page image (p. 32), confirmed:**
    - [2] Andrews, LN IV, Adv. Math. 53(1) (1984) 55–74;
    - [3] Andrews, *Questions and conjectures in partition theory*, Amer. Math. Monthly 93 (1986);
    - [4] Andrews, LN V, *Euler's partition identity*, Adv. Math. 61(2) (1986) 156–164;
    - [5] Andrews–Berndt, *Ramanujan's lost notebook. Part I*, Springer 2005;
    - [6] ADH.
    
    No other Andrews–Berndt volume is in their list. The text layer shows every locator they attach to these items: [2, (1.9)–(1.11)], [2, Definitions 2 and 3], [2, Definition 3], [4, (19.7.1)], [5, Entry 9.4.1] and [20, p. 10]. So when they cite Andrews–Berndt they write "[5, Entry …]".
  - **(a) LN V was not fetched.** A direct download is refused (403). In Mario's browser the article page opens and offers "View PDF" (open archive), but the PDF link stops at the site's bot check. This needs Mario at the machine. Identifiers: DOI 10.1016/0001-8708(86)90072-1, PII 0001870886900721.
  - **(c) Which volume has a Chapter 19.**
    - **Part I has none:** its table of contents (local PDF, text layer) ends with Chapter 18, *Fragments on Lambert Series*, p. 395.
    - Springer's book pages for Parts II to V returned HTTP 503 both to a plain fetch and in Mario's browser, so the tables of contents could not be read.
    - Crossref chapter records give only this, and it is **not a confirmed chapter numbering**: DOI 10.1007/978-1-4614-4081-9_19 (Part IV) is titled *Miscellaneous Results in Analysis*, and 10.1007/978-3-319-77834-1_19 (Part V) is titled *The Continuing Mystery*. For both books, the suffix _1 record is titled *Introduction*, which suggests that suffix = chapter number. No _19 record was found for 978-1-4614-3810-6 (Part III). For Part II I used the guessed prefix 978-0-387-77766-5, which may be wrong.
    - Neither title fits an identity of this kind. **Tentatively, then: no Andrews–Berndt volume has an obvious Entry 19.7.1 with (10).** This is not a finding until LN V and the tables of contents have been seen.
  - **Next steps, when possible:** LN V from the page images (Mario clicks through the check); the Springer tables of contents of Parts II–V once the site is back.

- **Answer to Q1, and Q2 in part (27 Dec 2026, research session, Claude Opus 5.5).** Mario downloaded LN V into `papers/1-s2.0-0001870886900721-main.pdf`. All nine pages were read from the page images (100 dpi), and KKSW p. 11 again from its page image.
  - **Q1: no.** Lost Notebook V (Adv. Math. 61 (1986) 156–164) has no formula (19.7.1). Its numbered formulas are (1.1)–(1.8) (Ramanujan's (1.4)_R, (1.5)_R, (1.6)_R), (2.1)–(2.9) and (3.1)–(3.17), in four sections. It does not contain v₃(q) = v₁(−q) − 2v₄(q) + 2 under any number, and v₁, v₃, v₄ do not occur.
    - Its subject: Euler's partition identity, S(q) = (−q;q)_∞, D(q) = −½ + Σd(n)qⁿ, and R(q) = Σ q^{n(n+1)/2}/(−q)_n.
    - R(q) is **σ of Andrews–Dyson–Hickerson**. (1.6)_R, R(q) = 1 + Σ_{n≥1}(−1)^{n−1}qⁿ(q;q)_{n−1}, is Cohen's second form of σ. (1.4)_R is Σ(S(q) − (−q)_n) = S(q)D(q) + ½R(q), and (1.5)_R is the same for odd parts with D(q²). They are proved by differentiating the parameter z in Heine's transformation, Fine's identity and the identity (1.8) of LN I.
    - The coefficients of R(q) are listed to q²⁰ in (2.8), with large values in (2.2) (6q¹⁶⁰⁹, 8q³²⁸⁸). On p. 164 Andrews asks how fast they grow: "Presumably these coefficients have +∞ as their upper limit in absolute value; apparently infinitely many are zero."
    - This is a citable early source for σ in the v187 note: the lost notebook itself, two years before ADH.
  - **Q2, in part.** KKSW p. 11 (page image): "It is recorded in [4, (19.7.1)] that v₃(q) = v₁(−q) − 2v₄(q) + 2. (10)". Their [4] is LN V (p. 32, page image). So the citation does not point to the identity. In print, the identity is (4.1)_R of LN IV, p. 70 (L15). That is KKSW's [2], cited elsewhere in their paper as "[2, (1.9)–(1.11)]". **Entered as `docs/errata.md` item 24** (wrong reference; both page images seen). What "(19.7.1)" refers to remains unidentified. It is not an equation of LN IV or LN V and not an entry of Andrews–Berndt Part I. A later Andrews–Berndt volume is possible but not seen, since Springer is still unavailable (503).
  - **Q3: still open** (Andrews–Berndt Parts II–V not seen).
  - **Also downloaded by Mario, 27 Dec:** the Narosa facsimile *The Lost Notebook and Other Unpublished Papers* (1988, 400 pp.) and Ramanujan's *Collected Papers*, both in `papers/`. Neither was read for L16. The facsimile could locate (4.1)_R on Ramanujan's own pages if wanted.

### L17 — (26 Dec 2026, 10:59, Fable; follow-up of S9). Lovejoy's proof of Cohen's Remark 4.6 from the page images; and Bettin–Drappeau on quantum modular forms of non-zero weight

- **Why.** S9 left two pointers. (i) The note in `docs/addendum-v187.md` now cites Lovejoy, *Quantum q-series identities*, (1.13) and Proposition 1.1, for the step Σ_{i<M}(−ζ;ζ)_i = −σ(ζ)/2, but on the text layer only (S9 says so). (ii) For Cohen's question after his (20), S9 names Bettin–Drappeau, *On the distribution of non-zero weight quantum modular forms* (their [BDc]), not local.
- **Looked first.** S9 (answer and the reading of the two candidates); L15 Q5, Q6; `docs/library.md` (`papers/quantumq_revised2.pdf` is local; [BDc] is not).
- **Questions, part (i)** — `papers/quantumq_revised2.pdf`, pp. 4–6, from the page images.
  1. (1.13) as printed: both sides, the condition on q, and which of σ, σ* and which root (q or q⁻¹) it uses. Is it, sign for sign, Σ_{i<M}(−ζ;ζ)_i = −σ(ζ)/2 for ζ primitive of order 2M, with σ at a root of unity as in L15 Q5?
  2. Proposition 1.1, (1.26): the statement, and the sentence that says it is equivalent to Cohen's exercise.
  3. The proof in one sentence (which transformation, at which specialisation).
- **Questions, part (ii)** — [BDc], if it can be had by open access (I do not know its arXiv number and do not want to guess one).
  4. Which weights, groups and multipliers does it cover? Is weight 1 on Γ₀(2) with a multiplier of order 24 (Zagier's f(x) = q^{1/24}σ(q), his Proposition (11)) inside?
  5. Does it mention Cohen, σ or Zagier's Example 1?
  6. Does it state a formula or a bound for f(a/c) at a single rational through the continued fraction of a/c (the kind of statement Cohen expected), or only limit laws over all rationals with bounded denominator? If there is a bound: what it gives for x = −1/N.
- **What depends on it.** (i): whether the citation of Lovejoy in the v187 note may stand without the proviso 'text layer only'. (ii): the sentence 'no answer to Cohen's question was found' in the same note.
- **If [BDc] cannot be had:** say so and stop; part (i) is independent of it.

- **Note (27 Dec 2026, 21:37, Fable): what is still asked here.** Part (ii) is answered in S10 (Bettin–Drappeau, arXiv:2210.07854, §1 and §4.4, read there). For part (i): Lovejoy's paper was read on every page from the page images under L8 (23 Dec), so the paper as a whole is not a 'text layer only' source; what was taken from the text layer is only the quotation of (1.13) and (1.26) in S9. Questions 1 to 3 stay open for that comparison; they are of low priority, because the σ paper cites Lovejoy without quoting a formula.

### L18 — **answered in part 27 Dec 2026 (answer below)** — (27 Dec 2026, Opus; from the check of v282). Are the unary-theta closed forms of f₀ + 2ψ₀ and f₁ + 2ψ₁ in the literature?

Our statement: `docs/addendum-v282.md` Theorem 324, proved there and in Lean (`n77_u4_thm324`):
f₀(q) + 2ψ₀(q) = (q²; q²)_∞/(q; q)_∞³ · Σ_{n∈ℤ} (10n + 1) q^{n(5n+1)/2} and f₁(q) + 2ψ₁(q) = (q²; q²)_∞/(q; q)_∞³ · Σ_{n∈ℤ} (10n + 3) q^{n(5n+3)/2}.
v282 §0 says that neither Watson (1937), nor Bajpai–Kimport–Liang–Ma–Ricci (2015), nor Wheeler (2023) records them. It compares only Ramanujan's Lost Notebook Part I, (1.3.1)–(1.3.2), which have the alternating-sign sums Σ(−1)ⁿ(10n + s)q^{n(5n+s)/2}.

Questions:
1. Do these two identities, or the equivalent weight-3/2 statements (q^{−1/60}·η(τ)³/η(2τ)·(f₀ + 2ψ₀) = Σ(10n + 1)q^{(10n+1)²/40}, and the same with 3), appear in Andrews–Berndt, *Ramanujan's Lost Notebook* Part II (the chapters on the fifth-order functions) or Part V? Give the entry and the page.
2. Do they appear in Andrews–Garvan, *Ramanujan's "lost" notebook IV: stacks and alternating parity in partitions* or *VI: the mock theta conjectures*, in Hickerson's *A proof of the mock theta conjectures* (Invent. Math. 94, 1988), or in Gordon–McIntosh's survey *A survey of classical mock theta functions*? Give the place.
3. Lost Notebook Part I, (1.3.1)–(1.3.2) (page images): is the comparison in v282 §0 accurate, i.e. are those the alternating-sign sums with (10n + s), s = 1, 3, expressed through the Rogers–Ramanujan continued fraction?

What depends on it: the novelty statement in v282 §0 item "Unary-theta closed forms" and summary item 3. If either form is printed, §0 gets the reference and the claim of novelty is withdrawn; otherwise it stays, with this request cited.


**Answer (research session, Claude Opus 5.5, 27 Dec 2026). Not found in any source that could be read; Andrews–Berndt Parts II and V and the Gordon–McIntosh survey could not be read, so Q1 and part of Q2 stay open.** Formulas were read from page images. Numerical checks: `psi_star/literature/check_l18_unary.py` (both identities of Theorem 324 and LN I (1.3.1), (1.3.2) to ≤ 1e-37 at four, resp. three, values of q; PASS).

*Q3 (LN Part I, pp. 18–19, Entry 1.3.1, lost notebook p. 48; from the page images).* The comparison in v282 §0 is correct in substance, but the numbering is the other way round from what "(1.3.1)–(1.3.2) … (10n + s), s = 1, 3" suggests:
- (1.3.1) is the **s = 3** sum: Σ_{n∈ℤ}(−1)ⁿ(10n + 3)q^{(5n+3)n/2} = (3/R²(q) + R³(q)) q^{2/5} f³(−q⁵);
- (1.3.2) is the **s = 1** sum: Σ_{n∈ℤ}(−1)ⁿ(10n + 1)q^{(5n+1)n/2} = (1/R³(q) − 3R²(q)) q^{3/5} f³(−q⁵).
Here f(−q) = (q; q)_∞ (1.1.8), and R(q) is the Rogers–Ramanujan continued fraction with the factor q^{1/5}, through (1.1.10): 1/R(q) − 1 − R(q) = f(−q^{1/5})/(q^{1/5}f(−q⁵)). The proof (pp. 19–20) is Jacobi's f³(−q) = Σ(−1)ⁿnq^{n(n+1)/2} (1.3.3) dissected mod 5; no mock theta function occurs in §1.3. The check script confirms both, and that swapping the labels fails. The alternating sums are not ours under q ↦ −q: (−1)^{n(5n+1)/2} is not (−1)ⁿ (checked, difference 1.6 at q = 0.3). Suggested wording for §0: "compare LN I, Entry 1.3.1, (1.3.2) for s = 1 and (1.3.1) for s = 3".

*Q2.*
- **Andrews–Garvan, *Ramanujan's "Lost" Notebook VI*, Adv. Math. 73 (1989) 242–255** (local, read in full from page images): no. The fifth-order part consists of the definitions (2.1)–(2.10) (their ψ₀ = Σ_{n≥1}q^{n(n+1)/2}(−q;q)_{n−1}, the same as ours), Watson's ten identities (2.12)_R–(2.21)_R, the ten identities (3.1)_R–(3.10)_R, and the Lambert-series reductions (3.15)–(3.32). There is no f₀ + 2ψ₀ and no weight-3/2 sum. The closest are (2.13)_R, f₀(−q) + 2F₀(q²) − 2 = ϑ₄(0, q)G(q), and (2.16)_R, ψ₀(q) − F₀(q²) + 1 = qψ(q²)H(q⁴).
- **Hickerson, *A proof of the mock theta conjectures*, Invent. Math. 94 (1988) 639–660** (fetched free from GDZ Göttingen, now local `papers/Hickerson_InventMath94_1988.pdf`; all 22 pages read from page images): no. ψ₀, ψ₁ never occur. The paper has Andrews' Hecke identities for (q)_∞f₀, (q)_∞f₁ ((3.0)–(3.3)), the function B(z, q) (3.4) with Theorem 3.2 (3.8), the θ-identity Theorem 4.0, and (4.11), (4.12), the mock theta conjectures (0.9), (0.10).
- **Andrews, *Ramanujan's "Lost" Notebook IV: Stacks and alternating parity in partitions*, Adv. Math. 53 (1984) 55–74.** This paper is by Andrews alone, not Andrews–Garvan. In L15 its identity list (p. 57) and pp. 60–66, 70, 74 were read: these concern the third-order-type functions of KKSW (10), not the fifth-order family. There is no fifth-order identity on the pages read; the remaining pages were not reread for L18.
- **Gordon–McIntosh, *A survey of classical mock theta functions*** (Dev. Math. 23, Springer 2012, pp. 95–144): **not read.** It is not local, no free copy was found, and Springer answered 503 both to a script and in the browser (27 Dec).

*Q1.* **Andrews–Berndt, *Ramanujan's Lost Notebook* Parts II and V: not read.** Neither is local, and Springer was unavailable (503, as above). Open.

*Extra screen.* The text layers of all 156 local PDFs were searched for "(10n + 1)" and "(10n + 3)". Only LN Part I matched (§1.3, above). For "f₀ + 2ψ₀" only Bajpai et al. matched, which v282 already cites. Scans without a text layer (Watson 1937, ADH, Cohen) are not covered by this screen.

*Consequence for v282 §0.* Nothing printed was found. However, the two places where such a form would most likely appear (LN Part II, the fifth-order chapters, and the Gordon–McIntosh survey) are unread. I recommend "not found in Watson, Bajpai et al., Wheeler, Andrews–Garvan VI, Hickerson (L18)" rather than an unqualified novelty claim, until Part II and the survey are checked. No errata.

### L19 — **answered 27 Dec 2026 (below)** — (27 Dec 2026, Opus; from the check of v287). Are the seventh-order functions at 1/q, F₀(1/q) = −Φ₁⁽⁷⁾(q), F₁(1/q) = −Φ₂⁽⁷⁾(q), F₂(1/q) = −qΦ₃⁽⁷⁾(q), in the literature?

Our statement: `docs/addendum-v287.md` Theorem 334 (checked, `psi_star/v287/check_v287_opus.py`). With Ramanujan's F₀ = Σq^{n²}/(q^{n+1};q)_n, F₁ = Σ_{n≥1}q^{n²}/(q^n;q)_n, F₂ = Σq^{n²+n}/(q^{n+1};q)_{n+1}, the defining series converge for |q| > 1, and at 1/q they are unary false theta series: −Φ_j⁽⁷⁾ (Costin–Dunne–Saraeb's (43)), i.e. F₀(1/q) = 1 + q − q⁵ − … = −Σ_{n≥1} χ₁⁽⁷⁾(n) q^{(n²−1)/168} with χ₁⁽⁷⁾ odd mod 84, +1 on n ≡ 13, 41, …; the precise characters are in v287's notation line. v287 Corollary 156 calls order 7 the first family where the defining series themselves equal the continued-law solution with factor 1.

Questions:
1. Does Costin–Dunne–Saraeb (arXiv:2609.40276, local) state the values of Ramanujan's seventh-order q-series at 1/q, or compare them with their crossing of Theorem 3.28 (3), e.g. in §4.6.1? Give the place.
2. Are F_j(1/q) as false theta functions in Hikami's papers on seventh-order mock theta functions and quantum invariants (e.g. *Mock (false) theta functions as quantum invariants*, Regul. Chaotic Dyn. 10 (2005); *q-series and L-functions related to half-derivatives of the Andrews–Gordon identity*, Ramanujan J. 11 (2006)), in Lawrence–Zagier, in Bringmann–Folsom–Rhoades (arXiv:1109.6560, local), or in Andrews–Berndt, *Lost Notebook* Part II/V? Give the place.
3. Is the observation that the 1/q-values coincide with the S-law continuation with factor 1 (unlike order 5, factor 2/3) stated anywhere?

What depends on it: the novelty wording of v287 §0 item 3 and Corollary 156. If printed, v287 gets the reference; the proofs stay.

**Answer (27 Dec 2026, research session, Opus 5.5).** **Theorem 334 is in print:** K. Hikami, *Mock (false) theta functions as quantum invariants*, Regul. Chaotic Dyn. 10 (2005) 509–530, arXiv:math-ph/0506073 (fetched, `papers/math-ph0506073v1.pdf`), §5, eqs (5.4)–(5.9), **Proposition 9** (pp. 13–14, read from the page images). Hikami writes 𝓕₀*(q) = 𝓕₀(1/q), 𝓕₁*(q) = 𝓕₁(1/q) and 𝓕₂*(q) = q⁻¹𝓕₂(1/q), states the three series (5.4)–(5.6), and proves "by applying the method of the Bailey chain (3.9) with the Bailey pair A(3), A(2), and A(4) in Slater's list" that 𝓕₀* = Σ_{n≥0} χ₈₄^{(1,1,1)}(n) q^{(n²−1)/168}, 𝓕₁* = Σ χ₈₄^{(1,1,2)}(n) q^{(n²−25)/168} and 𝓕₂* = Σ χ₈₄^{(1,1,3)}(n) q^{(n²−121)/168}, with χ^{(1,1,1)} = ψ⁽¹⁾ − ψ⁽¹³⁾ − ψ⁽²⁹⁾ + ψ⁽⁴¹⁾, χ^{(1,1,2)} = −ψ⁽⁵⁾ − ψ⁽¹⁹⁾ − ψ⁽²³⁾ − ψ⁽³⁷⁾ and χ^{(1,1,3)} = −ψ⁽¹¹⁾ − ψ⁽¹⁷⁾ − ψ⁽²⁵⁾ − ψ⁽³¹⁾ (mod 84). This is the same statement as Theorem 334, and the proof also uses Bailey pairs. The two character lists agree because v287's a₂ = 7p − 6j gives residue 43, and ψ₈₄⁽⁴³⁾ = −ψ₈₄⁽⁴¹⁾. **Checked** (`psi_star/literature/check_l19_hikami.py`, integer arithmetic): the defining series at 1/q, Hikami's Proposition 9 and v287's −Φ₁⁽⁷⁾, −Φ₂⁽⁷⁾, −qΦ₃⁽⁷⁾ agree coefficient by coefficient up to q⁶⁰. Side note: the expansion in the request above, "F₀(1/q) = 1 + q − q⁵ − …", is misquoted. The series is 1 − q − q⁵ + q¹⁰ − q¹¹ + …; v287 itself states no expansion.
1. **Costin–Dunne–Saraeb (2609.40276):** they do not evaluate the q-series themselves at 1/q (text searched for "|Q| > 1", "converge", "defining", 1/q; §4.5 read). Their false theta vector on the |Q| > 1 side comes from the transformation laws (Theorem 3.28 (3)) and from resurgence (Theorem 3.30, §5.5, (233)–(234)). The order-7 laws are in §4.5.1 (eqs (163)–(164)); **§4.6.1 is order 11**, so it was the wrong place to look. Their ρ₀ in (233) is −Hikami's χ^{(1,1,1)}, consistent. They cite Hikami's Brieskorn-sphere papers [41, 42], not the 2005 paper. The comparison remark in v287 that rests on Gemini's reading was not rechecked beyond this.
2. **Hikami: yes, as above.** The other pages of that paper are relevant to the wording too. Hikami gives q → 1/q formulas of the same kind for orders 3 (φ, ν in (4.3), (4.4), also f, ω, χ, ϱ), 5 (χ₀*(q) = 2 − χ₀(1/q), with the constant 2, (3.3); χ₁, (3.4)), 6 ((6.4)–(6.6)), 10 ((7.5)–(7.8)) and the proposed 2, 4, 8 ((8.5)–(8.8)). Several of these (third-order φ, ν; sixth order; tenth order) come out as false theta series with no constant. Whether they also match the respective continued-law solution with factor 1 was not checked. So "first classical family" in Corollary 156 is safe only if it is restricted to the families the project treats (orders 3 with f, ω; 5 with χ₀, χ₁; 7). Bringmann–Folsom–Rhoades (local) cite Hikami 2005 as [17] but treat only g₂, g₃, K, not order 7. Lawrence–Zagier and Andrews–Berndt Parts II/V: not available here, not read.
3. **"Coincidence with the continued law with factor 1":** not stated as a theorem in what was read. Hikami comes closest. He calls the vector (q^{1/168}𝓕₀*, q^{25/168}𝓕₁*, q^{121/168}𝓕₂*) (5.10) "the Eichler integral of the vector-valued modular form with weight 3/2" with the S- and T-matrices (5.12). In §8 (p. 20, page image) he writes: "This substitution q → 1/q seems to correspond to study, not directly the Eichler integral Ψ̃ (2.6), but the Eichler integral Ψ̂(z) (2.7) defined in the lower half plane, which has a nice transformation property (2.8)." That is a heuristic version of the coincidence, without the normalisation comparison. Combined with CDS Theorem 3.28 (3) (unique false theta solution), the factor-1 coincidence follows from two printed formulas.

**What this means for v287 (for Fable):** Theorem 334 needs the citation Hikami 2005, Proposition 9; the proof can stay as an independent one. Corollary 156 should credit Hikami (5.10), (5.12) and §8 for the identification, and restrict "first" to the project's families or drop it. §0 item 3 should not present the 1/q values as new.

### L20 — **answered 27 Dec 2026 (below; question 3 answered from Berndt III: not printed there, follows from Ch. 20 Entry 1)** — (27 Dec 2026, Opus; from the check of v288). Are the modular sum 𝒞₁ + 𝒞₂ or the difference g₂,₂(w; 1/q) − g₂,₁(w; 1/q) printed?

Our statements: `docs/addendum-v288.md` (checked, `psi_star/v288/check_v288_opus.py`).
(a) Lemma P409 (2): with 𝒞₁(q) = Σ q^{n(n−1)/2}(−q;q)_n²/(−q³;q³)_n and 𝒞₂(q) = Σ q^{n(n−1)/2}(q²;q²)_n/(q³;q³)_n (the two census hits through g₂, `docs/formulas.md` §7), 𝒞₁ + 𝒞₂ = 2 + 2(−q;q)∞(q²;q²)∞³/((q;q)∞(q⁶;q⁶)∞); more generally H(x;q) + H(−x;q) = 2 + 2(−q;q)∞(q²;q²)∞²/((q;q)∞(x²q², q²/x²; q²)∞).
(b) Lemma P408 (2): g₂,₂(w; 1/q) − g₂,₁(w; 1/q) = (−q;q)∞/((w, q/w; q)∞), in the notation of Bringmann–Folsom–Rhoades (arXiv:1109.6560, local), Theorems 4.1–4.2.
(c) Theorem 335 (2): the values of 𝒞₁, 𝒞₂ at 1/q as false theta series plus a product term.

Questions:
1. Is (b), or an equivalent comparison of the two outside formulas of BFR Theorem 4.2, in BFR (the Remark after Theorem 4.2) or in later papers citing it (for example on the overpartition rank function at 1/q)? Give the place.
2. Are (a) or (c), or the series 𝒞₁, 𝒞₂ themselves, in Gordon–McIntosh's survey, in McIntosh's papers on second-order mock theta functions (g₂ and its Appell–Lerch form, which v288 Lemma P409 (1) attributes to McIntosh), or in the literature on the overpartition rank? Give the place, and confirm the attribution of P409 (1).
3. Is the cubic theta identity of Theorem 335 (3), (3ϑ₄(q⁹) − ϑ₄(q))/2 = (q²;q²)∞(−q;q³)∞(−q²;q³)∞, attributed correctly to Ramanujan, and where is it (Berndt, *Ramanujan's Notebooks* III, chapter on cubic theta functions)?

What depends on it: the wording of v288 (no novelty is claimed there; the references would be added).

### L21 — **answered 27 Dec 2026 (below)** — (27 Dec 2026, 15:56, Fable; Mario: 'Yes write that paper'). For a paper on Cohen's σ at roots of unity: what exactly Zagier, Cohen and Lewis–Zagier print, and what v289 takes from them

- **Why.** Mario asked for a short paper on Cohen's function σ at roots of unity: v277 (σ(e(−1/N)), N even, to all orders; checked and formalised) and, if it survives the check, v289 (every root e(−h/N), from the involution x ↦ −1/(2x) of Cohen's Maass form; Gemini Neon, not yet checked). v277 uses nothing from the literature on Maass forms. v289 rests on formulas quoted from Zagier's Example 1 and from Cohen, read by its author from the page images; for the paper I need them once more from a second reader, and I need to know how close the printed text comes to our statements, so that the introduction says the right thing about priority.
- **Looked first.** L15 (answers Q5, Q6), S9, `docs/library.md` rows for `Clay_cmip011_QuantaOfMaths.pdf`, `Cohen_InventMath91_1988.pdf`, `0101270v1.pdf` (Lewis–Zagier I), `1311.3043v1.pdf` (Li–Ngo–Rhoades I); `docs/addendum-v289.md` §1 (its quotations).
- **Papers (all local).** Zagier, *Quantum modular forms*, Example 1, pp. 661–665 (PDF pp. 680–684 of the Clay volume); Cohen 1988, pp. 409–411 and 419–422; Lewis–Zagier I, the place of the integral that Zagier's (13) uses; Li–Ngo–Rhoades I, §1.
- **Questions on Zagier's Example 1.**
  1. The Proposition as printed: the function f, the two laws (for x ↦ x + 1 and for the second generator of Γ₀(2)), the weight and the multiplier, and what is said about the function h (defined on ℝ? smooth? real-analytic where?). Formulas in full.
  2. (12), (13), (14) as printed, with all constants: the Fourier expansion of u, the integral that represents f (or σ) on the two half-planes through u, with its normalisation (v289 Lemma P410 says the constants are −2/π and +2/π and proves them by a Hankel loop: are they printed, or left implicit?), and the sentence with u(−1/(2z)) and the complex conjugate.
  3. Does Zagier state, or use, a relation for f under x ↦ −1/(2x) (in any form, for instance f(−1/(2x)) against the conjugate of f(x))? If it is only used inside the proof: for which statement?
  4. What does he say about the values or the growth of f at rationals: the table of values (which denominators), the expansion at q = e^{−t} (formula as printed, how many terms, and whether he says it is the expansion of h at 0 or of f), any sentence on the size of f(x) as the denominator grows?
  5. Is anything said about the expansion of the period function h at 0 or ∞, or about Gevrey or factorial growth of the coefficients, or about L-values of the Maass form in terms of the coefficients of σ(e^{−t})? (v289 Lemma P411 states such formulas.)
- **Questions on Cohen.**
  6. The sentence after (20) on p. 421 about the radial limits and the continued fraction: its content, with at most a few words quoted, and whether it is a question, a conjecture or a remark; and what (20) itself is.
  7. The theorem on the Maass form (his φ₀ or u): level, eigenvalue, the behaviour under z ↦ z + 1, under Γ₀(2) and under z ↦ −1/(2z), with the multiplier, as printed.
- **Questions on the others.**
  8. Lewis–Zagier I: the formula that turns a Maass form into a period function by an integral of a closed form along a path (the one Zagier's (13) specialises), with its constants, and the domain on which the resulting function is holomorphic.
  9. Li–Ngo–Rhoades I §1: what is proved about σ and σ* as quantum modular forms (which group, which laws); is the relation between σ at ζ and σ* at ζ⁻¹ stated (formula); is anything said about asymptotics at roots of unity?
- **What depends on it.** The introduction and the section 'what is in the literature' of the paper; whether v289's Lemma P410 may be quoted as 'Zagier's formula with the constants made explicit' or is a new statement; the wording 'answers a question of Cohen'.

**Answer (27 Dec 2026, research session, Opus 5.5; every formula below from the page images: Zagier pp. 661–665 at 120 dpi, one formula at 300 dpi; Cohen pp. 409–415, 420–421 at 190 dpi; Lewis–Zagier I pp. 212–213 at 120 dpi; Li–Ngo–Rhoades I p. 2 at 200 dpi, the rest of its §1 from the text layer).**

*Zagier, Example 1 (Clay volume pp. 661–665).*
1. **The Proposition (p. 663)** as printed: "The function f : ℚ → ℂ defined by (10) satisfies (11) f(x + 1) = e^{2πi/24} f(x), (1/(2x + 1)) f(x/(2x + 1)) = e^{2πi/24} f(x) + h(x), where h : ℝ → ℂ is C^∞ on ℝ and real-analytic except at x = −1/2." Here (10) is f(x) = q^{1/24}σ(q) = −q^{1/24}σ*(q⁻¹) (x ∈ ℚ, q = e^{2πix}). The weight (1) and the group (Γ₀(2)) are stated in words just before: "the cocycle defined by (3) with Γ = Γ₀(2) and k = 1 is almost everywhere analytic". The multiplier appears only as the factors e^{2πi/24} in (11). On h: "extended to a neighborhood of ℝ ∖ {−1/2} by analytic continuation" (p. 664). In the proof (p. 665), h is "the restriction to ℝ₊" of a function holomorphic on ℂ ∖ (−∞, 0]; similarly for x < 0 with ℂ ∖ [0, ∞); C^∞ at −1/2 by "using that u is a cusp form, as was done in [13]".
2. **(12), (13), (14).**
   - (12) (p. 664): f(z) = q^{1/24}σ(q) on ℌ ∪ ℚ and −q^{1/24}σ*(q⁻¹) on ℌ⁻ ∪ ℚ. Then "Inserting the Fourier expansions (6) into (12)": f(z) = Σ_{n>0} T(n)qⁿ (z ∈ ℌ), −Σ_{n<0} T(n)qⁿ (z ∈ ℌ⁻). The exponent is printed as qⁿ (checked at 300 dpi); with (6) and q = e^{2πiz} it must be read as q^{n/24}, as v289 writes it. **Not an erratum to report: an obvious shorthand, and nothing depends on it.**
   - The Maass form is (7) (p. 662): u(z) = √y Σ_{n∈24ℤ+1} T(n) K₀(2π|n|y/24) e^{2πinx/24}. The sentence: "satisfies u(−1/2z) = \overline{u(z)} as well as the more obvious functional equation u(z + 1) = e^{2πi/24}u(z), whence also u(z/(2z + 1)) = e^{2πi/24}u(z)". It also says that u is an eigenfunction of −y²(∂²/∂x² + ∂²/∂y²) with eigenvalue 1/4, so a Maass wave form on Γ₀(2).
   - (13) (p. 665), introduced by "Making the needed minor changes in the results given there [12, 13]": f(z) = ∫_z^∞ [u(τ), r_z(τ)] (z ∈ ℌ), −∫_{z̄}^∞ [r_z(τ), u(τ)] (z ∈ ℌ⁻), with r_z(τ) = (ℑ(τ)/((τ − z)(τ̄ − z)))^{1/2} and the Green's form [u, v] = (∂u/∂τ) v dτ + u (∂v/∂τ̄) dτ̄. **No constant is printed in front of either integral.** With u normalised as in (7) the equality can only hold up to a constant factor. v289's factors −2/π and +2/π are the same constant c = −2/π times Zagier's two lines (signs consistent).
   - (14): (2z + 1) f(z/(2z + 1)) − e^{2πi/24} f(z) = −∫_{−1/2}^∞ [u(τ), r_z(τ)], "for z in either the upper or the lower half-plane, where the integral is taken along any path from −1/2 to ∞ passing to the left of z or z̄". Again no constant.
   - In Lewis–Zagier I (Q8 below) the corresponding formulas carry "≐", "equality up to a factor depending only on s". So **the constants of Lemma P410 (1) are printed in neither source.** Quoting P410 (1) as "Zagier's (13) with the normalisation made explicit (constant −2/π, our computation)" is accurate. Calling the constants printed would not be.
3. **x ↦ −1/(2x) for f: not stated and not used.** The only appearance of the involution is the Maass-form law u(−1/2z) = \overline{u(z)} (p. 662). The Proposition, (14) and its proof use only the generators of Γ₀(2) (z + 1 and z/(2z + 1)). No relation between f(−1/(2x)) and \overline{f(x)} appears anywhere in Example 1.
4. **Values and growth at rationals.**
   - Values: σ(1) = 2, σ(−1) = −2, σ(ω) = 2ω + 6, σ(±i) = ∓2i − 4 (denominators ≤ 4, p. 663; checked).
   - Figure 1 (p. 664) plots ℜ f(x) for x ∈ [−1.7, 1.1] with denominator ≤ 100. Figure 2 plots ℜ h and ℑ h.
   - The only words on size: f "jumps around erratically as x runs through the rational numbers" (p. 663).
   - The expansion (p. 664) is of σ, not of f or h: "σ(e^{−t}) = −σ*(e^t) = 2 − 2t + 5t² − (55/3)t³ + (1073/12)t⁴ − (32671/60)t⁵ + (286333/72)t⁶ − ⋯", seven terms. It comes with the statement that (8) gives power series in t with coefficients in ℚ[ξ] at q = ξe^{−t}, and that σ(q) = −σ*(q⁻¹) holds in ℚ[ξ][[t]]. Checked from (8) through t⁶ (`psi_star/literature/check_l21_zagier.py`).
   - **No sentence on the size of f(x) as the denominator grows.**
5. **Nothing** on the expansion of h at 0 or ∞, on Gevrey or factorial growth, or on L-values from the coefficients of σ(e^{−t}). The L-function appears only on p. 662: L(s) as an Euler product with ε(p), Cohen's Artin L-function = ζ_{ℚ(√(3+√3))}/ζ_{ℚ(√3)} = ζ_{ℚ(√(3+√6))}/ζ_{ℚ(√3)} as printed, and L̂(s) = (24√2/π)^s Γ(s/2)² L(s) with L̂(s) = −L̂(1 − s). But see Q8: Lewis–Zagier I state the general SL(2, ℤ) version of P411's L-value statement.

*Cohen 1988.*

6. **(20) and the sentence after it (p. 421).** (20) is "the radial limit of φ(q) as q → ξ is equal to 4i Im(ξ^{1/24} Σ_{n≥0}(ξ − 1)⋯(ξⁿ − 1))", with φ = q^{1/24}σ + q^{−1/24}σ* (3), giving Corollary 4.3 (the radial limit exists and is purely imaginary).
   - The sentence: "I do not know whether (20) can be computed explicitly. I believe that it can, using the partial quotients of the continued fraction expansion of a/c, or similar quantities." That is **a remark of belief, not stated as a conjecture or a problem**, and it asks for an *explicit computation* (closed form) of the exact value.
   - v289 gives an all-orders *asymptotic* along a recursion of the form x ↦ −1/(2x), not an exact evaluation. "Answers a question of Cohen" would overstate it. "In the direction Cohen suggests (continued-fraction-type recursion), for the asymptotics" is accurate.
   - Remark 4.4 (same page): Corollary 4.3 can be deduced "directly from the knowledge that φ₀ is an automorphic form".
7. **Theorem 3.1 (p. 415)**, for φ₀(τ) = y^{1/2} Σ_{n∈ℤ, n≠0} T(n) e^{2iπnx/24} K₀(2π|n|y/24) (11):
   - (i) eigenfunction of Δ = −y²(∂²/∂x² + ∂²/∂y²) with λ = 1/4;
   - (ii) φ₀(−1/(2τ)) = \overline{φ₀(τ)};
   - (iii) for γ ∈ Γ₀(2), φ₀(γτ) = v(γ)φ₀(τ) with |v(γ)| = 1, "v is a multiplier system defined uniquely by v((1 1; 0 1)) = v((1 0; 2 1)) = e^{2iπ/24}" ("As in the case of the Dedekind η-function, v can be given explicitly if desired").
   - Proof of (ii) via the Mellin transform Λ(s + 1/2) and Λ(1 − s) = −Λ(s), Λ(s) = (1152)^{s/2}π^{−s}Γ(s/2)²L(χ_j, s) (Theorem 2.1 (iii), (7), pp. 411–412). So Cohen calls φ₀ "automorphic of weight 0 (with multiplier system)" (p. 415); the level is Γ₀(2), with the involution (ii) as an extra symmetry.

*The others.*

8. **Lewis–Zagier I, Chapter II §2 (pp. 212–213; arXiv 0101270v1 PDF pp. 22–23).**
   - Green's form {u, v} (2.5) and its complex version [u, v] = v (∂u/∂z) dz + u (∂v/∂z̄) dz̄; both closed for eigenfunctions with the same eigenvalue (Lemma (ii)).
   - (2.9): ψ₁(ζ) ≐ ∫_0^{i∞} [u, R_ζ^s](z) = f₁(ζ) − ζ^{−2s} f₁(−1/ζ), with f₁(ζ) ≐ ∫_ζ^{i∞} [u, R_ζ^s](z) (ζ ∈ ℋ). In the lower half-plane f₁(ζ) is defined as −∫_{ζ̄}^{i∞}[R_ζ^s, u](z). Text: "term-by-term integration … shows that f₁ is proportional to the function f defined by (1.11)".
   - Proposition (p. 213): f(ζ) ≐ ∫_ζ^{i∞} ((∂u/∂z) y^s/((z − ζ)^s(z̄ − ζ)^s) dz + (is/2) u(z) y^{s−1}/((z − ζ)^{s−1}(z̄ − ζ)^{s+1}) dz̄), "where the integral can be taken along any path".
   - **"≐" is defined on p. 207: "the symbol ≐ denotes equality up to a factor depending only on s".** So the constants are deliberately not given.
   - Holomorphy: f₁ is holomorphic in ℋ (∂f₁/∂ζ̄ = 0 is computed). ψ extends to ℂ′ = ℂ ∖ (−∞, 0] (p. 213, "extends to ℂ′").
   - **For S10 (b), (d):** p. 195 (intro): "the Taylor coefficients of ψ(z) around z = 0 and z = ∞ are proportional to the values at integral arguments of the Hecke–Maass L-function associated to u". (1.8), p. 197: ψ(z) ∼ C₀* + C₁*z + ⋯ (|z| → 0), ψ(z) ∼ −C₀*z^{−2s} + C₁*z^{−2s−1} − ⋯ (|z| → ∞), in any wedge |arg z| < π − ε. p. 205: "the coefficients C_n* being multiples of the values of the L-series L₀(ρ) and L₁(ρ) at shifted integer arguments". All of this is for Maass cusp forms on SL(2, ℤ) and with constants "≐". **It is the general form of v289 Lemma P411's L-value statement** and should be cited next to it. The Γ₀(2), weight-1 version for σ, with explicit constants, is not there.
9. **Li–Ngo–Rhoades I, §1 (arXiv 1311.3043v1).**
   - They quote, without new proof: Cohen's φ₀ with "φ₀(−1/2z) = \overline{φ₀(z)} and φ₀(z + 1) = e^{2πi/24}φ₀(z)" (p. 2; the bar is in the image, not in the text layer); (1.5), (1.6) (the terminating forms); "Cohen observed that for every root of unity q, σ(q⁻¹) = −σ*(q)"; Q_σ = Zagier's (12); and Zagier's two Γ₀(2) laws with h (p. 4).
   - Their new content for σ is the renormalisation S[σ](q) = −σ*(q) ((1.2), (1.4), "sums of tails", with the ghost G[σ] vanishing to infinite order at roots of unity), and Definition 1.4 of a quantum modular form.
   - The relation between σ at ζ and σ* at ζ⁻¹ is stated (as Cohen's), in the form σ(q⁻¹) = −σ*(q).
   - **Nothing on asymptotics at roots of unity and nothing on x ↦ −1/(2x) for σ or Q_σ.** Their Theorem 2.1 for the new example ϕ₀,W has (2) ϕ₀,W(−1/(4z)) = ϕ₀,W(z) (Fricke of level 4), again only for the Maass form.

**For the paper (Fable):**
- v289's quotations from Zagier (6)–(10), (12) and from Cohen agree with the page images. The σ(ζ) = 2Σ(−1)ⁿ(ζ;ζ)ₙ form is Cohen's rearrangement in the proof of Corollary 4.3 (p. 420) together with Zagier's Lemma (9).
- Lemma P410 (1) is "Zagier's (13) (after Lewis–Zagier, where it holds up to a constant) with the constant made explicit". P410 (2), the Fricke law for f, is not in any of the four sources.
- Lemma P411's L-value statement has the general SL(2, ℤ) precedent Lewis–Zagier I (1.8) (p. 197) and p. 205.
- On Cohen: "a question of Cohen" is acceptable only with the qualification that Cohen asked for an explicit (exact) computation of (20).

**Answer (27 Dec 2026, research session, Opus 5.5; BFR from page images at 150 dpi: pp. 6, 8, 9).**

**1. BFR.**
- Theorem 4.2 (p. 8) as printed:
  - (4.6) g₂,₁(w; q⁻¹) = −w⁻²ψ₃(w; q) − w⁻¹ + S₄(w; q);
  - (4.7) g₂,₂(w; q⁻¹) = ψ₃(w⁻¹; q) + S₁(−w⁻¹; q);
  - (4.8) g₂,₃(w; q⁻¹) = ψ₃(w⁻¹; q) for |w| > 1.
  - This uses ψ₃ (4.2), ψ₄ (4.3), S₁ (4.4) = (−q)∞/((−w⁻¹, −wq)∞)·(w⁻¹ψ₁(w; q) + 1), S₄ (4.5) = (−q)∞/((wq, w⁻¹)∞)·ψ₄(w; q), and ψ₁ from (3.1), p. 6.
- First Remark: ψ₄(w; q) = w⁻¹ − w⁻² + w⁻³ψ₁(−w; q).
- Second Remark (p. 9): ψ₃(w⁻¹; q) + w⁻²ψ₃(w; q) + w⁻¹ = Σ_{n∈ℤ}(−1)^{n+1}w^{2n−1}q^{n²} "is the classical Jacobi theta function. In this way, by Theorem 4.1, we have two series, g₂,₁(w; q) and g₂,₂(w; q), that are equal to each other, and define a mock theta function inside the unit disc. On the other hand, by Theorem 4.2, outside of the disc these series are essentially each equal to half of a Jacobi theta function, but not the same half!"
- **So BFR compare the partial-theta parts only.** The difference (4.7) − (4.6) = Jacobi theta + S₁(−w⁻¹) − S₄(w) is not written down, and neither is its product form (−q)∞/((w, q/w)∞).
- Numerically, (4.7) − (4.6) equals that product to 30 digits at q = 0.3, w = 0.7 + 0.4i (`psi_star/literature/check_l20_bfr.py`).
  - The Jacobi theta alone does not equal it; S₁ − S₄ is needed.
  - BFR's first Remark was also checked against (3.1) directly.
- **Suggested citation for v288 Lemma P408 (2):** "a reformulation of BFR (4.6)–(4.7) together with their Remark after Theorem 4.2".
- Later papers citing BFR (overpartition rank at 1/q) were not searched for this. A cites-run can be done if wanted.

**2. McIntosh / Gordon–McIntosh: none of the relevant sources is local.**
- Not in `papers/`:
  - McIntosh, *Second order mock theta functions* (CMB 2007, B13);
  - McIntosh, *The H and K family of mock theta functions* (BFR's [21]: "To appear in Canad. J. Math., (2011-12)");
  - the Gordon–McIntosh survey (A2).
  The only local McIntosh is the 2023 note on two other functions.
- What BFR say about McIntosh (p. 8, page image): "the overpartition function O₂(w; q) is equal to McIntosh's function K₂(w; q), and the universal mock theta function g₂(w; q) is equal to McIntosh's function H(w; q) (see [21])". Their proof of Theorem 4.1 starts "By (3.2) of [21]": g₂,₁ = (1+w)/(2w(1−w))·O₂ − 1/(2w).
- **The attribution of P409 (1) (the Appell–Lerch series of g₂) to McIntosh cannot be confirmed from what is here.** It is plausible for *The H and K family*, but not seen.
- Whether 𝒞₁ + 𝒞₂ or (c) appear there is likewise unknown.
- **Mario: the PDF of McIntosh, *The H and K family of mock theta functions*, Canad. J. Math. 64 (2012), would settle both.**

**3. The cubic theta identity.** Berndt, *Ramanujan's Notebooks* III is not local. Not answered; the place is not guessed here. (Answered in the update below, after Berndt III arrived.)

**Update, same day: McIntosh read.** Mario uploaded R. J. McIntosh, *The H and K family of mock theta functions*, Canad. J. Math. 64 (4) (2012) 935–960, DOI 10.4153/CJM-2011-066-0; now `papers/McIntosh_HK_family_CJM2012.pdf`. Page images at 130 dpi: pp. 937–940, 943. Checked numerically in `psi_star/literature/check_l20_mcintosh.py`, 30 digits at q = 0.35, x = 0.6 + 0.5i.
- **Notation.** McIntosh's H(x, q) = Σ q^{n(n+1)/2}(−q)ₙ/((x)ₙ₊₁(q/x)ₙ₊₁) (p. 936) is v288's g₂. It is **not** v288's H. Numerically, v288's H(x; q) = (1 − x²)g₂(x; q) + 1 − x.
- **P409 (1) is McIntosh's (2.7) with (2.1) inserted. Attribution confirmed.**
  - (2.1): U_k(x, q) = Σ_{n∈ℤ}(−1)ⁿq^{kn(n+1)/2}/(1 − xqⁿ).
  - (2.7) (p. 940): H(x, q) = U₂(x, q)/θ₄(0, q), with θ₄(0, q) = (q)∞/(−q)∞ (p. 940).
  - So g₂(x; q) = ((−q)∞/(q)∞)Σ(−1)ⁿq^{n²+n}/(1 − xqⁿ), exactly as in v288. He proves (2.5)–(2.10) "by the Watson–Whipple transformation".
  - In BFR's words (p. 8), "the universal mock theta function g₂(w; q) is equal to McIntosh's function H(w; q)".
- **The general form of P409 (2) is McIntosh's (3.1), up to normalisation.**
  - (3.1) (p. 943): H(x, q) + H(−x, q) = 2ψ²(q)/j(x², q²), derived from U₂(x, q) + U₂(−x, q) = 2U₁(x², q²) = 2(q²; q²)³∞/j(x², q²). Here ψ(q) = (q²; q²)²∞/(q)∞ and j(x, q) = (x)∞(q/x)∞(q)∞ (p. 939).
  - With v288's H = (1 − x²)g₂ + 1 − x this becomes exactly v288's H(x) + H(−x) = 2 + 2(−q)∞(q²;q²)²∞/((q)∞(x²q², q²/x²; q²)∞). Checked numerically, together with (2.7) and (3.1) themselves.
  - Also on p. 943: (3.2) ((1+y)/(1−y))K₂(y, q) = 1 + 2yH(y, q), (3.3), and H(xq, q) = −x²H(x, q) − x.
  - Also on p. 943: in Gordon–McIntosh's survey, H, K, M, N are denoted g₂, h₂, g₃, h₃.
- **Not found in McIntosh:** the specialisation at x = ω (𝒞₁ + 𝒞₂), the series 𝒞₁, 𝒞₂ themselves, and any value at 1/q, i.e. (c). These were searched in the text layer of all 26 pages: no cube roots of unity, and no q³-products except in the even-order "conjectures" of §6.
- **Suggested wording for v288:**
  - P409 (1): "McIntosh [CJM 2012, (2.7)]".
  - P409 (2), general x: "McIntosh's (3.1), in our normalisation H = (1 − x²)g₂ + 1 − x".
  - 𝒞₁ + 𝒞₂ is its case x = ω, not printed there.

**Update, same day: question 3 answered (Berndt III read).** Mario supplied B. C. Berndt, *Ramanujan's Notebooks, Part III*, Springer 1991 (521 PDF pages, text layer; PDF page = book page + 11); now `papers/Berndt_RamanujansNotebooks_PartIII.pdf`. Formulas read from page images at 110–130 dpi: pp. 49, 221–223, 345–350. Checked in `psi_star/literature/check_l20_berndt.py` (all pass, 40 digits, four values of q).
- **Part III has no chapter on cubic theta functions.** Its chapters are 16–21 (q-series and theta functions; elliptic functions; Jacobian elliptic functions; modular equations of degrees 3, 5, 7; higher and composite degrees; Eisenstein series). The Borweins' cubic theta functions are treated in Part V; Part V is not local and was not searched.
- **The identity is not printed in Part III in the form of Theorem 335 (3), nor in the equivalent compact form found below.** Searched: Chapter 20, Entries 1–2 (pp. 345–350, page images); Chapter 19, Entries 1–3 (pp. 221–223, page images); Chapter 16, Entry 31 and its Corollary (p. 49, page image); the whole text layer for φ(±q⁹) combined with a factor 3, χ or ψ. The text layer garbles formulas, so this search cannot exclude a place outside the pages read.
- **In Ramanujan's notation it is 3φ(−q⁹) − φ(−q) = 2ψ(q)χ(−q³).** Here φ(q) = Σq^{n²}, ψ(q) = Σq^{n(n+1)/2}, χ(q) = (−q;q²)∞ (Ch. 16 Entry 22), so ϑ₄(q) = φ(−q). The right side of Theorem 335 (3) equals ψ(q)χ(−q³) by the product formulas.
- **It follows in two lines from Ramanujan's Entry 1 of Chapter 20 (p. 345).** Entry 1 defines v := q^{1/3}χ(−q)/χ³(−q³). Then:
  - (ii), second equality: 2v = 1 − φ(−q^{1/3})/φ(−q³). This gives (3φ(−q³) − φ(−q^{1/3}))/2 = φ(−q³)(1 + v).
  - (i), second equality: 1 + 1/v = ψ(q^{1/3})/(q^{1/3}ψ(q³)). Multiplying by v gives 1 + v = χ(−q)ψ(q^{1/3})/(χ³(−q³)ψ(q³)).
  - The products give φ(−x) = χ³(−x)ψ(x). So (3φ(−q³) − φ(−q^{1/3}))/2 = χ(−q)ψ(q^{1/3}), and q → q³ gives the identity.
  - Berndt's proof of (ii) (p. 347) shows that its second equality is Chapter 16, Entry 31, Corollary (i) (p. 49: φ(q) = φ(q⁹) + 2qf(q³, q¹⁵)) combined with (22.3) of Chapter 16.
- **The ψ-companion is printed:** Chapter 20, Entry 2(ii) (p. 349): ψ(q) − 3qψ(q⁹) = φ(−q)/χ(−q³). Our identity is its φ-counterpart, which Ramanujan does not state there.
- **Attribution.** "Ramanujan's identity" with a place would claim more than Part III prints. **Suggested wording for v288:** "This follows from Ramanujan's Entry 1 (i), (ii) of Chapter 20 [Berndt, *Ramanujan's Notebooks* III, p. 345] (compare Entry 2(ii), p. 349)". Or state it as a consequence of Chapter 16, Entry 31, Corollary (i) and the product formulas. Part V (cubic theta functions) might print it directly; it was not checked.

### L22 — **answered 27 Dec 2026 (below; the narrowed questions 2 and 3; question 1 (ADH) not done, optional)** — (27 Dec 2026, 17:18, Fable; for the paper on Cohen's σ, `papers/cohen-sigma-roots/`). Andrews–Dyson–Hickerson and Cohen on the coefficients T(n): the formula, a bound, and the second series of σ and σ*

- **Why.** Section 6 of the paper quotes three facts and needs the places: (i) the two series of σ and of σ* (the second ones terminate at roots of unity); (ii) the arithmetic description of the coefficients T(n) and a bound of the kind |T(n)| ≤ d(|n|) (used for the absolute convergence of Σ|T(n)|·|n|^{−s} and so for the explicit remainder bound); (iii) σ(ζ) = −σ*(ζ⁻¹) at roots of unity. L21 has (iii) (Cohen Corollary 4.2 (19); Zagier's Lemma (9)) and the second series in Zagier's (8).
- **Looked first.** L15, L21 (answers), S10; `docs/library.md` (both papers local: `AndrewsDysonHickerson_InventMath91_1988.pdf`, `Cohen_InventMath91_1988.pdf`).
- **Questions** (from the page images).
  1. Andrews–Dyson–Hickerson: the theorem that describes the coefficients S(n) of σ (and of σ*) through the number of solutions of u² − 6v² = 24n + 1 (or ideals of ℚ(√6)): statement, number, page, with the congruence conditions and signs. Does the paper state a bound for the coefficients (for instance by the number of divisors of 24n + 1), or only what follows from the description? If only the description: what is the cleanest printed consequence (e.g. 'S(n) is the excess of the number of … over the number of …')?
  2. In Cohen: the definition of T(n) (his (1)–(3) or near them) and its relation to ADH's S(n); is |T(n)| ≤ d(|n|), or T(n) as a sum of a Hecke character over ideals of norm |n|, printed (Theorem 2.1?), with the field and the character?
  3. Where the two series of σ and of σ* are printed in ADH (equation numbers), and to whom the second series (1 + Σ(−1)ⁿq^{n+1}(q;q)_n and −2Σq^{n+1}(q²;q²)_n) are attributed there.
- **What depends on it.** Three citations with page numbers in Section 6; the constant in the explicit bound of the remainder uses only Σ|T(n)|·|n|^{−s} < ∞ for s > 1, so any polynomial bound that is printed will do.

- **Note (27 Dec 2026, 21:37, Fable): narrowed.** Cohen's paper was read in full from the page images on 23 Dec (`docs/library.md`: Theorem 1.1, T as a character of order 2 and conductor 4(3+√6) on the ideals of ℤ[√6]; (1), (2) the two series of σ and σ*; Corollary 4.2), and AJO (1.16), (4.9) say the same. So questions 2 and 3 need only this: the exact wording of Cohen's Theorem 1.1 (is T(n) the sum of χ over the ideals of norm |n|, for both signs of n?). Question 1 (ADH) is now optional: the paper rests (C1) on Cohen, and Lean proves |T(n)| ≤ 210|n| independently (`N77.n77_ak2_T_le`).


**Answer (27 Dec 2026, research session, Opus 5.5; Cohen, Invent. Math. 91 (1988) 409–422, from the page images: pp. 409–410 at 150 dpi, Theorem 1.1 at 400 dpi, references pp. 421–422; check `psi_star/literature/check_l22_cohen_thm11.py`).**
- **Theorem 1.1 (p. 410), as printed:** "For an ideal 𝔞 = (α) ⊂ ℤ[√6] coprime to 6, where α = x + y√6, define χ₁ by χ₁(𝔞) = i^{yx⁻¹}(12/x) if y is even, i^{yx⁻¹+1}(12/x) if y is odd. Then χ₁ is a well defined character of order 2 and conductor 4(3+√6) on ideals of ℤ[√6], and furthermore, setting as usual χ₁(𝔞) = 0 if 𝔞 is not coprime to 6, we have the identity (4) φ(q) = Σ_{𝔞⊂ℤ[√6]} χ₁(𝔞) q^{N𝔞/24}."
  - The exponent of i is printed as "yx" with a raised "−1" on the x. It must be read as y·x⁻¹ with x⁻¹ the inverse of x mod 4 (x is odd). The reading "yx − 1" gives χ₁ = ±i, not a character of order 2. Checked: with x⁻¹ ≡ x (mod 4), χ₁ takes only the values ±1 and is invariant under α ↦ −α and α ↦ (5+2√6)α. The other reading fails at once (χ₁ = −i at norm 1).
  - Proof (p. 410): "Using the notation of Lemma 4 of [4] … χ₁(𝔞) = f(α)", and Theorem 1.1 "is equivalent to Theorem 1, 2 and 5 of [4]" (ADH). So the arithmetic description is ADH's Theorems 1, 2, 5 in Cohen's form.
- **"T(n) = Σ_{N𝔞=|n|} χ₁(𝔞) for both signs of n": not printed in these words. It follows at once from (3) and (4).**
  - (3) (p. 409): φ(q) = q^{1/24}σ(q) + q^{−1/24}σ*(q) = Σ_{n∈ℤ, n≡1 (mod 24)} T(n) q^{|n|/24}.
  - In (3), |n| ≡ 1 (mod 24) for n > 0 and |n| ≡ 23 (mod 24) for n < 0. So the class of |n| mod 24 fixes the sign of n, and comparing coefficients with (4) gives T(n) = Σ_{N𝔞=|n|} χ₁(𝔞) for every n ≡ 1 (mod 24), positive or negative. The ideal sums at norms ≡ 5, 19 (mod 24) must vanish, and they do.
  - Checked by enumerating one generator per ideal (α > 0, 1 ≤ α/|α′| < (5+2√6)²): Σ_{N𝔞=m} χ₁(𝔞) = [q^k]σ for m = 24k+1, = [q^k]σ* for m = 24k−1, and = 0 otherwise, for all m ≤ 1441 (k ≤ 60).
  - Suggested citation: "T(n) = Σ_{N𝔞=|n|} χ₁(𝔞) (Cohen [Theorem 1.1 and (3)]; equivalently ADH Theorems 1, 2, 5)".
- **Bound.** Theorem 1.1 states none. Since |χ₁| ≤ 1, |T(n)| ≤ #{ideals of ℤ[√6] of norm |n|} ≤ d(|n|). This is the standard bound for a quadratic field, stated by us and not printed on pp. 409–410. The rest of Cohen was not reread for this.
- **The two series (question 3).** (1) (p. 409): σ(q) = Σ_{n≥0} q^{n(n+1)/2}/((1+q)⋯(1+qⁿ)) = 1 + Σ_{n≥0}(−1)ⁿq^{n+1}(1−q)⋯(1−qⁿ). (2): σ*(q) = 2Σ_{n≥1}(−1)ⁿq^{n²}/((1−q)(1−q³)⋯(1−q^{2n−1})) = −2Σ_{n≥0}q^{n+1}(1−q²)(1−q⁴)⋯(1−q^{2n}). Cohen: "(Identity (1) is proved in [1] and (2) can be proved in a similar way.)" [1] = G. E. Andrews, *Ramanujan's "lost" notebook V: Euler's partition identity*, Adv. Math. 61 (1986) 156–164 (p. 421). The series in the check agree with (1), (2): σ = 1 + q − q² + 2q³ − 2q⁴ + q⁵ + q⁷ − ⋯, σ* = −2q − 2q² − 2q³ + 2q⁷ + 2q⁸ + 2q¹⁰ + ⋯.
### L23 — **answered 28 Dec 2026 (below; none of the four is in the memoir)** — (27 Dec 2026, 21:37, Fable; for the paper on Cohen's σ). Bruggeman–Lewis–Zagier (Mem. AMS 2015): is the law under an element outside the group, or the expansion at a cusp with L-values, in the general theory?

- **Why.** The σ paper says that a law of f under x ↦ −1/(2x) was not found in print (S10 (a)) and attributes the L-values to AJO and, in general, to Lewis–Zagier I (1.8). The memoir is now local and unread; it treats cofinite groups, so Γ₀(2) is inside.
- **Looked first.** S10 (answer), L21; `docs/library.md` (the row of the memoir: 'not read').
- **Questions.**
  1. Does the memoir state, for a cofinite group Γ with several cusps, the asymptotic expansion of the period function (or of the boundary germ) of a Maass form at each cusp, with the coefficients as L-values or as Fourier coefficients? Statement, number, page.
  2. Is anything said about elements of the normaliser of Γ (Fricke or Atkin–Lehner involutions), or about forms with u∘W = ū?
  3. Are Cohen's form, σ, or Zagier's quantum modular form mentioned (search the text; then the page image of any hit)?
  4. Is Zagier's integral with the Green's form printed with its constant (the analogue of f(z) = −(2/π)∫_z^{i∞}[u, R_z])? If yes: the constant and the normalisation of R.
- **What depends on it.** Two sentences of Section 8 of the paper ('not found in print'; 'without the constants').
- **Answer (28 Dec 2026, research session, Opus 5.5).** Read: the introduction and Theorems A–C (printed pp. 3–8), §1.2–1.3 (pp. 10–11), §3.2 to (3.4d) (pp. 19–20), §8.1–8.3 (pp. 44–48), §9.3 with Proposition 9.7 (pp. 51–52), §12.1 (pp. 76–77), §14.4 and §15 with Theorem 15.1 (pp. 92–96), the references (pp. 127–128). All formulas and numbers below are quoted from the page images. The rest of the memoir (Chapters II, III §9.4–9.6, V, VI) was searched in the text extraction only. The file is the Utrecht repository copy, "Date: August 26, 2013 (with corrections till December 13, 2017)"; **PDF page = printed page + 1** (the first PDF page is the repository cover sheet).
  - **Two facts about the setting that matter for the σ paper.**
    - (a) *Only Γ-invariant functions.* "Recall that a *Maass wave form* (or simply *Maass form*) on Γ is a Γ-invariant function on ℌ satisfying Δu = λu for some λ ∈ ℂ, with polynomial growth" (p. 4, PDF 5). No multiplier systems or characters occur anywhere in the text (searched: multiplier, character in this sense, unitary). Cohen's u has u(τ + 1) = e(1/24)u(τ) (σ paper, (C2)), so it falls under the memoir only as an invariant function of a smaller group on which it is invariant, not as a form on Γ₀(2).
    - (b) *s = ½ is often excluded.* Cohen's form has eigenvalue ¼, i.e. s = ½. Theorem B (cusp forms, all cofinite Γ, 0 < Re s < 1, p. 6, PDF 7) includes s = ½. Theorem C (all of E_s^Γ, p. 7, PDF 8), Proposition 8.2 (p. 45, PDF 46), Proposition 8.4, §14.4 (the diagrams (14.15), (14.24)) and Theorem 15.1 all assume s ≠ ½. In (8.1) the constant term must be changed for s = ½ (p. 44, PDF 45).
  - **Q1 (expansion of the period function at each cusp, coefficients as L-values or Fourier coefficients): not in the memoir for general Γ.**
    - For cusp forms on any cofinite Γ the cocycle is given by integrals of the Green's form up to the cusps, r(x)(ζ) = ∫ₓ[u, R(ζ; ·)^s] (12.1), with values in 𝒱_s^{ω*,∞}, i.e. smooth on ℙ¹_ℝ and real-analytic except at finitely many points (Proposition 12.1, p. 76, PDF 77). That is a qualitative statement: smooth at the cusps. No expansion at a cusp is written down.
    - The one-cusp prototype is Proposition 9.7 (p. 51, PDF 52): f_{z₀}(ζ) = ∫_{z₀}^∞[u, R(ζ; ·)^s] (9.6) is in 𝒱_s^{ω,∞}[∞]. In the proof, near ζ = ∞ the coefficient of ξⁿ (ξ = 1/ζ) "contains a term y^{s+n}u(iy). So analyticity at ∞ seems out of the question" (p. 52, PDF 53). The coefficients are not identified with L-values there: "In part I, the first statement has been proved with the proposition in §2 of Chap. II and use of L-functions" (p. 51), i.e. it refers to Lewis–Zagier I.
    - The only place with L-values is §14.4, and only for Γ₁ = PSL₂(ℤ) (p. 92, PDF 93): f_u is defined by the series (14.16), f_u(τ) = Σ_{n>0} n^{s−½}A_n(u)e^{2πinτ} (Im τ > 0), −Σ_{n<0}|n|^{s−½}A_n(u)e^{2πinτ} (Im τ < 0). Then: "In [21], Chap. I, §4, the function f_u is expressed in terms of the L-functions of u by inverse Mellin transformation. By moving the line of integration in this representation we obtain an asymptotic expansion for f_u(iy) as y → 0. This expansion is the same for y ↓ 0 and y ↑ 0." The coefficients of that expansion are not printed. What follows is the limit f_u(0) (14.17), the extension to ℚ (14.18) and the law f_u|₂ₛγ(ξ) = f_u(ξ) − c_γ(ξ) for almost all ξ ∈ ℚ, γ ∈ Γ₁ (14.19).
    - The memoir's last sentence on the subject: "We expect that these results can be extended to all cofinite discrete Γ with cusps" (p. 93, PDF 94). So for groups with several cusps it is stated as an expectation only.
    - §15 (pp. 93–96) is about Fourier coefficients at all cusps: the map j: u ↦ (β(u|g_κ))_κ (15.1), the Maass–Selberg relation (15.2) and the exact sequence of Theorem 15.1. It concerns the growing coefficients B_n, not period functions or L-values.
  - **Q2 (elements of the normaliser, Fricke or Atkin–Lehner involutions, u∘W = ū): nothing.** No hit in the text for Fricke, Atkin, Lehner (only the book [17] by J. Lehner), normaliser/normalizer, involution, commensurator, or Γ₀(2) outside the one sentence of §14.4 quoted under Q3. The equivariance [u∘g, v∘g] = [u, v]∘g (1.10a) holds for every g ∈ G = PSL₂(ℝ) (p. 11, PDF 12). That is the only general tool the memoir offers for an element outside Γ, and it is not applied to one anywhere. Even and odd forms occur only for Γ₁ in the introduction (pp. 4, 7: Lewis's equation (2), the transfer operator). Complex conjugation of u occurs only in the Petersson product ("(u, v) = ⟨u, v̄⟩", Chapter VI, from the text extraction). It is not combined with a group element.
  - **Q3 (Cohen, σ, Zagier's quantum modular form): Cohen, σ, Ramanujan, Andrews, Dyson and Hickerson are not mentioned** (no hits; no "Cohen" in the references). **Zagier's quantum modular forms are mentioned once, in §14.4, p. 92 (PDF 93), quoted from the page image:** "The notion of *quantum modular forms* was introduced by the third author based on several examples ranging from Dedekind sums to quantum invariants of knots [35]. … Example 1 in [35] was related to the period function, in the sense of [21], of a particular Maass form (on Γ₀(2) and with eigenvalue 1/4), and this was extended by the first author in [3] with the application in this subsection in mind." Here [35] = Zagier, *Quantum modular forms*, Clay Math. Proc. 11 (2010), 659–675, and [3] = Bruggeman, *Quantum Maass forms*, Fukuoka 2006 proceedings, World Scientific 2007, pp. 1–15 (references, p. 127, PDF 128; [3] is our wanted item A4). The rest of §14.4 is about Γ₁ only: qMaass_s(Γ₁) = Q_s^{Γ₁}/R_s^{Γ₁} (14.23), built from the expansions p(ξ, τ) = d_ξ/(τ − ξ) + c_ξ + o(1) (14.20), and "Theorems 2 and 4 in [3] give for s ≠ ½" the diagram (14.24) with qMaass_s(Γ₁) ≅ H¹(Γ₁; 𝒱_s^ω) (p. 93, PDF 94). The Maass form of Example 1 is not written down or treated, and its eigenvalue ¼ (s = ½) is exactly the case §14.4 excludes.
  - **Q4 (Zagier's integral with the Green's form and its constant, the analogue of f(z) = −(2/π)∫_z^{i∞}[u, R_z]): not printed with a constant.** What is printed:
    - *Green's form* (1.9), p. 11 (PDF 12): [u, v] = u_z v dz + u v_z̄ dz̄, and {u, v} = 2i[u, v] − i d(uv). Properties (1.10a–d), among them d[u, v] = (1/2i)(uΔv − vΔu)dμ. This is the same bracket as in the σ paper (main.tex, the definition before Lemma "green").
    - *Kernel*, p. 10 (PDF 11): R(t; z)^s = (Im 1/(t − z))^s = y^s/|t − z|^{2s} (1.6), and R(ζ; z)^s = y^s/((ζ − z)^s(ζ − z̄)^s) (1.7), "We choose the branch such that arg(ζ − z) + arg(ζ − z̄) = 0 for ζ ∈ ℝ." Here z is the integration variable and ζ the variable of the period function. In Zagier's R_z the roles are written the other way round, so the comparison has to be made with care.
    - *Integrals without a constant.* The cocycle r_γ(t) = ∫_{γ⁻¹z₀}^{z₀}[u, R(t; ·)^s] ((6), p. 5, PDF 6; (5.5a)); r(x)(ζ) = ∫ₓ[u, R(ζ; ·)^s] for paths up to the cusps ((12.1), p. 76); and f_{z₀}(ζ) = ∫_{z₀}^∞[u, R(ζ; ·)^s] ((9.6), p. 51). The last is the closest analogue of Zagier's integral to i∞, but it has a fixed base point z₀ and a variable ζ in the kernel, and no constant.
    - *The only constants attached to such integrals.* β(u)(ζ) = (−b(s)/πi)Av_T(r_T)(ζ) = (−b(s)/πi)∫_{iy₀−∞}^{iy₀+∞}[u, R(ζ; ·)^s] ((8.8), Proposition 8.2, s ≠ ½, p. 45, PDF 46), with b(s) = B(s, ½) = √π Γ(s)/Γ(s + ½) ((3.4d), p. 20, PDF 21). This gives the growing coefficients B_n (β(u) = Σ B_n e^{2πinζ}), which vanish for a cusp form. So it is not the analogue of f. The transverse Poisson transform (3.4a–c) carries the factor 1/(i b(s)).
    - For Γ₁ the function f_u of §14.4 is defined by its Fourier series (14.16), not by an integral, and the relation f_u(τ) − τ^{−2s}f_u(−1/τ) = ψ_u(τ) is quoted from [21] (p. 92). **So the constant −2/π (for s = ½), or in general the normalisation of f as an integral of [u, R], is not in the memoir.** For the constant, the place to look is Lewis–Zagier I, Chap. II (cited by the memoir for (9.6)).
  - **For the two sentences of Section 8 of the σ paper.**
    - "Not found in print" (a law under x ↦ −1/(2x)) stays true for this memoir. It has no element outside Γ, no Fricke involution and no u∘W = ū.
    - The memoir's general theory (Theorem B) needs u to be Γ-invariant. For Cohen's u that means a subgroup on which u is invariant, because of the factor e(1/24) under τ ↦ τ + 1.
    - The L-value expansion at a cusp is stated only for PSL₂(ℤ), and even there without its coefficients and with reference to Lewis–Zagier I, Chap. I §4. For several cusps it is an expectation (p. 93).
    - "Without the constants" can stay, with this memoir cited for the Green's form (1.9) and the kernel (1.7) if wanted.
    - A citation that fits: "Bruggeman–Lewis–Zagier [BLZ, §14.4] mention Zagier's Example 1 ('a particular Maass form (on Γ₀(2) and with eigenvalue 1/4)') but treat quantum Maass forms only for PSL₂(ℤ) and s ≠ ½."
  - **Follow-up (28 Dec 2026, research session, Opus 5.5): Bruggeman, *Quantum Maass forms* (Fukuoka 2006 volume, 2007), the reference [3] of BLZ §14.4, now local (from Mario) and read in full from the page images (11 pp., author's version).** It does not change the answer.
    - *Setting* (p. 1–2): "We work with the discrete subgroup Γ = PSL₂(ℤ)"; u Γ-invariant, "Our main interest is in the case 0 < Re s < 1. For convenience, we assume s ≠ ½"; for Theorem 4 (p. 10) "Here it is essential". No other group, no multipliers.
    - *Q1 (values or expansions at cusps):* only for PSL₂(ℤ), at the rationals. Theorem 1 (p. 3, "not explicitly stated in [3]. Don Zagier pointed it out to me"): the periodic function f of a Maass cusp form, (4) f(τ) = ½π^sΓ(1 − s)Σ n^{s−½}a_n e^{2πinτ} (Im τ > 0), extends to ℚ with f(τ) = f(ξ) + o(1) as τ → ξ along geodesics, f(ξ + 1) = f(ξ), ξ^{−2s}f(−1/ξ) = f(ξ) − ψ(ξ). (8) (p. 3): f(a/c) = −¼π^{−s−½}Γ(s + ½)c^{2s}L₀(s + ½, −ā/c), with the twisted L-series (7) L₀(ρ, ξ) = Σ_{n≠0} n a_n e^{2πinξ}|n|^{1−ρ}. For Eisenstein series, (16) (p. 5): "we do not have a limit value, but an expansion" at a/c (with Hurwitz zeta values). No asymptotic expansion beyond o(1), no second cusp.
    - *Q2:* no normaliser elements, no u∘W = ū. *Q3:* Cohen, σ, Andrews, Ramanujan are not mentioned; Zagier's example appears only as the quantum modular form φ(ξ) = e^{πiξ/12}Σ∏(1 − e^{2πijξ}) of [9] (p. 1, (1), (2)), not σ and not Γ₀(2). So BLZ's "extended by the first author in [3]" (§14.4) refers to the general notion, not to Cohen's form. *Q4:* f is defined by its Fourier series (4) with the constant ½π^sΓ(1 − s); the Green's-form integral is not used (§2 works with hyperfunctions and the Poisson map).

### L24 — **answered 28 Dec 2026 (below; a sign misprint in Andrews's Theorem 4, errata item 25)** — (28 Dec 2026, 17:04, Fable; for the paper on the odd-even partitions, `papers/odd-even-partitions/`). The statements to be cited, with numbers and pages: Andrews (LN IV), Jang, Folsom–Males–Rolen–Storzer, Kalita–Kundu–Storzer–Wang

- **Why.** The introduction and the last section cite four sources by theorem and equation number. All four are local (`docs/library.md`); the note of 30 Nov quotes them, partly from text readers.
- **Looked first.** `docs/odd-even-partitions-note-v4.md` §5; `docs/addendum-v46.md` (Ramanujan's four identities, a sign misprint in (1.9)); `docs/errata.md` item 1; L15 (pp. 57–74 of Andrews partly read).
- **Questions** (from the page images).
  1. Andrews, *Ramanujan's 'Lost' Notebook IV* (Adv. Math. 53 (1984)): where OE(n) is defined (wording: parts alternate in parity, smallest part odd? any condition on the largest part?) and where its generating function Σ q^{m(m+1)/2}/(q²;q²)_m is stated (equation number, page); the numbers of the identities that give θ₄(q)·𝒪(q) = v₁(−q) − 2P(q) in our notation, with their printed form (the definitions of the series on the right, signs included).
  2. Jang: the main theorem on OE(n) (number, page, the exact statement with its error term, if any) in the thesis (local) — and whether the thesis says that it reproduces the Electron. J. Combin. paper (so that the paper can be cited for the statement). Does Jang state the generating function as a Nahm sum or mention non-modularity?
  3. Folsom–Males–Rolen–Storzer (the newer of the two local versions): the numbers and statements of the theorem on v₁ at roots of unity (the two exponentials with Cl₂ at orders divisible by 4; boundedness elsewhere) and of the theorem on V₁(n) (main term and error term, exactly); the sentence in which they mention Jang's function or 𝒪.
  4. Kalita–Kundu–Storzer–Wang (v2): the theorem that gives the coefficients of v₄ = 1 − P (number, statement with the error term), and their sentence on v₅.
- **What depends on it.** Citations in Sections 1 and 9 of the paper; the corollary on the coefficients of P uses FMRS's theorem on V₁(n) and Ramanujan's identity as inputs.
- **Answer (28 Dec 2026, research session, Opus 5.5).** Everything quoted below was read from page images (130 dpi for Andrews, 110–120 dpi for the others). Check script: `psi_star/literature/check_l24_andrews_lniv.py` (exact power series to q⁶⁰ and enumeration of the partition functions; < 1 s).
  1. **Andrews, LN IV** (`papers/1-s2.0-0001870884900173-main.pdf`; PDF page = printed page − 54).
     - **Definition** (p. 55, §1, first sentence): "OE(n), the number of partitions of n in which the parts (arranged in ascending order) alternate in parity starting with the smallest part odd. Briefly, OE(n) counts the number of "odd-even" partitions of n." **No condition on the largest part.** Alternation forces distinct parts. A table on p. 55 gives OE(1..7) = 1, 0, 2, 0, 2, 1, 3 with the partitions.
     - **Generating function:** (1.1), p. 55: 1 + Σ_{n≥1} OE(n)qⁿ = 1 + Σ_{n≥1} q^{n(n+1)/2}/((1 − q²)(1 − q⁴)⋯(1 − q^{2n})). It is (1.6) on p. 56, printed as "= ?" among the identities (1.2)–(1.7), with the sentence "there appears to be no mention of (1.6) in the literature". It is restated as (4.3), p. 70, Σ_{n≥0} OE(n)qⁿ = Σ_{n≥0} q^{n(n+1)/2}/(q²;q²)_n, with the Ferrers-graph proof on pp. 70–71. Checked: (1.1) = enumeration to q⁶⁰.
     - **Ramanujan's identities** (p. 56–57, the subscript R means "actually in Ramanujan's 'Lost' Notebook"):
       - (1.10)_R: ∏(1 − qⁿ)/(1 + qⁿ) · Σ_{m≥0} q^{m(m+1)/2}/((1 − q²)⋯(1 − q^{2m})) + Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}/((1 + q)²(1 + q²)²⋯(1 + qⁿ)²) = 2Σ_{n≥0} (−q)^{n(n+1)/2}/((1 + q²)(1 + q⁴)⋯(1 + q^{2n})).
       - (1.11)_R: the same left side with "−" before the second sum = −4Σ_{n≥1} (−1)^{n−1}q^{2n²}/((1 + q)(1 + q³)⋯(1 + q^{4n−1})).
       - p. 57: "Actually one finds there "(1.10) + (1.11)" and "(1.10) − (1.11)" rather than the equivalent formulas given above."
       - **θ₄(q)·𝒪(q) = v₁(−q) − 2P(q) is ((1.10)_R + (1.11)_R)/2.** The first factor is ∏(1 − qⁿ)/(1 + qⁿ) = θ₄(q); Σ(−q)^{n(n+1)/2}/(−q²;q²)_n = v₁(−q); the last sum is our P. Andrews makes this addition himself on p. 73 ("Finally the addition of (1.10) and (1.11) yields after division by 2:") and states the result only in coefficient form, as **Theorem 4** (see the misprint below). The difference ((1.10)_R − (1.11)_R)/2 is (4.1)_R, p. 70 (the identity (10) of KKSW, errata item 24).
       - Checked as printed to q⁶⁰: (1.8)_R, (1.10)_R, (1.11)_R, (4.1)_R, and θ₄𝒪 = v₁(−q) − 2P hold; (1.9)_R fails as printed and holds with (q²;q²)_m (errata item 1, confirmed).
     - **New: two misprints in §4, pp. 71–73 (errata item 25).**
       - **Theorem 4 (p. 73)** reads "OE(n) − 2OE(n − 1) − 2OE(n − 4) + ⋯ + 2(−1)^j OE(n − j²) + ⋯ = (OE₊(n) − OE₋(n))(−1)ⁿ − 2(P₊(n) − P₋(n))". With P₊ − P₋ as given by Andrews's own series (4.5) (p. 71) and his own table (p. 72), it holds with **+2(P₊(n) − P₋(n))**, not −2 (checked to n = 60). The smallest case, from Andrews's table: at n = 2 the left side is OE(2) − 2OE(1) = −2, while OE±(2) = 0, P₊(2) = 0, P₋(2) = 1 (2P₋(2) = 2 in the table), so the printed right side is +2. The cause is the sign: (4.5) has Σ(−1)ⁿq^{2n²}/(−q;q²)_{2n} = −P, and (1.10)_R + (1.11)_R gives −2P, i.e. +2Σ(P₊ − P₋)qⁿ. Theorem 1 (4.6) (p. 71), derived from (4.1)_R, (4.2), (4.4), (4.5), holds (checked to n = 60, and against the table on p. 72).
       - **Definition 3 (p. 71)**: "P₊(n) (resp. P₋(n)) denote the number of partitions of n into an even (resp. odd) number of parts in which: (i) no part is divisible by 4; (ii) at least one part is even; (iii) each integer congruent to 2 modulo 4 and ≤ largest part in the partition appears exactly once as a part." Read literally, it does not match the series (4.5) beside it: the series counts the partitions whose parts ≡ 2 (mod 4) are exactly 2, 6, …, 4k − 2 for some k ≥ 1 and whose odd parts are < 4k. The wording also admits, e.g., 5 + 2 (largest part 5; the only integer ≡ 2 (mod 4) below 5 is 2). The two differ from n = 7 on (P₊ − P₋ = 3 by the wording, 2 by the series); the table on p. 72 stops at n = 6. The theorems use the series, so the paper is not affected beyond the wording.
       - **For our paper:** cite (1.10)_R and (1.11)_R (p. 57) for θ₄𝒪 = v₁(−q) − 2P, not Theorem 4 as printed; (4.4) (p. 71) for the half-rank interpretation of v₁, which we checked by enumeration to n = 60.
  2. **Jang.**
     - **Thesis** (`papers/Jang_MyThesis.pdf`, Köln 2018; PDF page = printed page + 1). Chapter IV, p. 49: "This chapter is based on a manuscript to be published in The Electronic Journal of Combinatorics [33]". [33] (p. 75) = "M.-J. Jang, Asymptotic behavior of Odd-Even partitions, Electron. J. Combin. (3) 24 (2017) #P3.62". The Declaration (p. 77) says "[33] is entirely my own work". So the thesis chapter reproduces the EJC paper, and the paper can be cited for the statement. The EJC version itself is not local; the arXiv v1 (`papers/1703.01837v1.pdf`, 6 Mar 2017) has the same statement.
     - **Main theorem:** Theorem IV.1 (thesis p. 50) = Theorem 1.1 (arXiv p. 2): "OE(n) ∼ (1/(2√5 n^{3/4})) e^{π√(n/5)} as n → ∞." **No error term**; the proof is by Ingham's Tauberian theorem applied to a modified function (both texts say why the circle method was avoided: "𝒪(q) has a pole at every root of unity and it is not easy to find the bounds for 𝒪(q) at every root of unity"). There is no second term and no parity term.
     - **Definition and generating function:** thesis p. 50 (IV.1.4) / arXiv p. 2 (1.2): 𝒪(q) := 1 + Σ OE(n)qⁿ = Σ_{m≥0} q^{m(m+1)/2}/(q²;q²)_m, "parts alternate in parity starting with the smallest part odd" (Andrews's wording).
     - **Nahm sums, modularity:** the word "Nahm" does not occur in either text (text search, both files). The only statement on modularity is "Zagier [Zag07, Table 1] determined that (IV.1.1) is not modular" (thesis p. 50; arXiv p. 1: "figured out that (1.1) is not modular"); [Zag07] = Zagier, *The dilogarithm function* (2007), whose Table 1 is the list of rank-1 Nahm sums.
  3. **Folsom–Males–Rolen–Storzer.** The two local files are the same version: `2305.16654v5.pdf` is arXiv v5, 16 Mar 2026, and `signpattern.pdf` (created the same day) differs only in the arXiv stamp (text diff). 36 pages; PDF page = printed page.
     - **Definition** (p. 2, (1)): v₁(q) := Σ_{n≥0} q^{n(n+1)/2}/(−q²;q²)_n =: Σ V₁(n)qⁿ; V₁(n) "count the difference between the number of odd-even partitions of n with rank congruent to 0 (mod 4) and congruent to 2 (mod 4)" (rank = largest part − number of parts; this is Andrews's (4.4) with half-rank parity).
     - **Theorem 1.2** (p. 4): ζ = e(α) a root of unity of order m. "(1) If 4 ∤ m, then v₁(ζe^{−z}) = O(1) as z → 0 along any ray in the right half-plane. (2) If 4 | m, then as z → 0, on a ray in the right half-plane with 0 ≠ |arg z| < π/2, v₁(ζe^{−z}) = exp(16V/(zm²))√(2πi/z) γ⁺_{(α)}(z)(1 + O(|z|^L)) + exp(−16V/(zm²))√(2πi/(−z)) γ⁻_{(α)}(z)(1 + O(|z|^L)) for all L > 0", V = D(e(1/6))·i/8 = 0.1268677…i (Bloch–Wigner D; Remark (1): V = 𝒢i/8, 𝒢 = 1.0149… the Gieseking constant, i.e. Cl₂(π/3)). "(3) In particular, for ζ = ±i", γ^±_{(1/4)}(z) = γ^± (1 + (1/3 ∓ 77√3/216)iz + …), γ⁺ = 1/(2·⁴√(3(2 − √3))) = 0.5280518…, γ⁻ = 1/(2·⁴√(3(2 + √3))) = 0.2733397… (constants rechecked numerically). Note the cones exclude the real direction (arg z ≠ 0) in (2).
     - **Theorem 1.3** (p. 4, (3)): "As n → ∞ we have V₁(n) = (−1)^{⌊n/2⌋} (e^{√(2|V|n)}/√n)(γ⁺ + (−1)ⁿγ⁻)(cos(√(2|V|n)) − (−1)ⁿ sin(√(2|V|n)))(1 + O(n^{−1/2})) + O(n^{−1/2}e^{√(|V|n/2)})." (2|V| = Cl₂(π/3)/4.) The stronger "(non-convergent) asymptotic formula" (4), p. 5, summing over all 4m-th roots, is stated without proof of an error bound ("there is no error term being bound", p. 5).
     - **Jang/𝒪:** one sentence, p. 6: "Also note that v₁ is closely related to the function 𝒪 studied by Jang in [24]." [24] = Jang, Electron. J. Combin. 24 (2017), no. 3, Paper No. 3.62. On the same page: v₁ "is nearly a Nahm sum", its Nahm-type equation is (1 − Q)² = −Q, "Theorem 1.2 implies that v₁(q) is not a modular form". OE(n) itself is not treated.
  4. **Kalita–Kundu–Storzer–Wang** (`papers/2607.01210v2.pdf`, 21 Aug 2026; 33 pages).
     - **Definition** (p. 2): v₄(q) := Σ_{n≥0} (−1)ⁿq^{2n²}/(−q;q²)_{2n} = 1 − q² + q³ − q⁴ + 2q⁵ + ⋯ =: Σ V₄(n)qⁿ, so v₄ = 1 − P and the coefficients of P are −V₄(n) (n ≥ 1). They cite the four series as "[2, (1.9)–(1.11)]" (Andrews LN IV).
     - **Theorem B** (p. 3): "For j ∈ {2, 3, 4}, as n → ∞, V_j(n) = (−1)ⁿα_j (e^{2√n Re(√W_j)}/√n) cos(2√n Im(√W_j) + π/4)(1 + O(n^{−1/2})) + O(e^{√n Re(√W_j)}/√n)", with α₄ = 1/(2·⁴√3), W₄ = D(e^{πi/3})·i/2, D(e^{πi/3}) = 1.014942… (α₂ = 1/(√2·⁴√3), W₂ = −π²/24 + D(e^{πi/3})i/2; α₃ = −1/⁴√3, W₃ = W₄). Proved in §5 via Theorem 5.1 (p. 22). Consistency with our Theorem B: 2α₄ = 3^{−1/4} and 2Re√W₄ = √Cl₂(π/3) = 1.00744. **Caveat for citing:** errata item 12 (the factor (1 + O(n^{−1/2})) in the statement and the minor arc in the proof of Theorem 5.1; v224 §3) applies to this theorem.
     - **v₅** (p. 30, §7 "Future directions and further examples"), defined there as v₅(q) := Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}/(q²;q²)_n (the twist of 𝒪), inside (36) (errata item 11). The sentence: "The function v₅(q) can also be found in [20, p.10] and its coefficients seem to satisfy a similar sign pattern as described in Theorem A." No theorem on v₅; 𝒪 and OE(n) are not mentioned.
  - **Summary for the paper.** Andrews: definition p. 55, (1.1); identities (1.10)_R, (1.11)_R p. 57; Theorem 4 has a sign misprint. Jang: Theorem 1.1 (= thesis Theorem IV.1), leading term only, no error term, citable as the EJC paper. FMRS: Theorems 1.2, 1.3, p. 4; one sentence on 𝒪, p. 6. KKSW: Theorem B, p. 3 (with errata item 12), v₅ only as an observation, p. 30. None of the four has a second term or a parity term for OE(n).

### L25 — **answered 29 Dec 2026 (below)** — (29 Dec 2026, 11:10 CET, Fable; Mario: 'Start working on part III'; for `papers/zfamily-3-other-side/`). The printed statements on crossing the unit circle at order 5 and on the Eichler integral of the shadow, with numbers and pages

- **Why.** Part III of the z-family paper ('the other side of the real axis': v38, v51 to v53, v55, v56) stands next to recent papers on the same question. Its introduction must say exactly what is theirs. The notes of 29 Nov and 6 Dec (`docs/related-dual-false-theta.md`) were made partly from statements only and partly from text layers; the proofs of Costin–Dunne–Saraeb §4–§5 were not read (wanted B5), Lawrence–Zagier is quoted from memory (wanted B2).
- **Looked first.** `docs/related-dual-false-theta.md` (all sections); `docs/library.md` (entries for arXiv:2609.40276, 2604.20034, 2610.00516, 2505.14441, 2508.10112, 2403.14920, Zwegers' thesis, Hikami math-ph/0506073, Bringmann–Folsom–Rhoades); the note on Zwegers in `docs/addendum-v51.md`; wanted items B2, B5.
- **Questions** (from the page images; theorem and equation numbers and pages, please).
  1. **Costin–Dunne–Saraeb, arXiv:2609.40276.** (a) Theorems 3.25 and 3.28 as printed: the hypotheses (which vectors, which law), the statement of uniqueness on |Q| > 1, and the explicit solution at order 5 (the pair they call Φ₁⁽⁵⁾, Q·Φ₂⁽⁵⁾: its series, and the constant in front, the −3/2 of v53 against (χ₀ − 2, χ₁)). (b) The proof of Theorem 3.25 (§4 or §5): is it the two-line argument 'a homogeneous solution satisfies G = −G because M² = 1 and the square root changes sign', as Proposition X of v38 uses it? Does it need anything about the remainder beyond holomorphy on the cut plane? (c) Do they treat any pair other than (χ₀, χ₁) at order 5, in particular (φ₀, φ₁) at the argument −q or ψ₀, ψ₁, f₀, f₁, F₀, F₁? (d) Do they say that the Mordell–Appell integral is a period (Eichler) integral of a unary theta function, or name the shadow?
  2. **Costin–Dunne–Saraeb, arXiv:2604.20034** ('On uniqueness of mock theta functions'): the main statements, and whether it adds anything on |q| > 1 beyond 2609.40276.
  3. **Adams–Costin–Dunne–Gukov–Öner, arXiv:2505.14441v2, §5.4 and (5.30), (5.31):** the sentences that say that f₀, f₁, ψ₀, ψ₁ satisfy the K₅ but not the L₅ identities and 'do not cross', as printed; and what they call the continuation of a function whose law is not closed, if they define one.
  4. **Jagadale, arXiv:2610.00516v2:** Theorem 1 as printed; §3.3, the line Ẑ(−Σ(2,3,5), q) = χ₀(q) − 2 with its normalisation; whether φ₀, φ₁, ψ₀, ψ₁ occur.
  5. **Zwegers, thesis (arXiv:0807.4834):** where a Mordell integral is written as a period integral of a unary theta function of weight 3/2 (the statement that Lemma P2 of v51 re-derives for 1/cosh; in Chapter 1 I expect the function R and its relation to h, numbers from memory: Theorem 1.16, Lemma 1.18 or near), and Proposition 4.13 with the shadows of the fifth-order functions as printed (the pairs and the theta functions g_{a,b}).
  6. **Lawrence–Zagier (wanted B2; not local as far as the library says):** the false theta functions of the Poincaré sphere as printed (the character mod 60, the normalisation of A, and whether B occurs), and the statement that they are Eichler integrals of theta functions of weight 3/2 with their behaviour at the rationals. If the paper cannot be obtained: which local paper states this with a reference (Hikami math-ph/0506073 §1, Cheng et al. arXiv:2403.14920, Bringmann–Rolen).
  7. **Hikami, math-ph/0506073:** what it states for the fifth order under q → 1/q (L19 located the statements in the text layer of §§3–8): which functions, which false theta functions, proved or observed.
  8. **Gordon–McIntosh (survey of mock theta functions), if obtainable:** the transformation law of χ₀, χ₁ as printed, and the shadows; at present the law is quoted through arXiv:2604.20034 (5), (6a), (6b) and through 2609.40276 (153).
- **What depends on it.** The introduction and the attributions in Parts A to C of the paper; item 1 of §2 of `papers/zfamily-3-other-side/README.md`.

- **Answer (29 Dec 2026, research session, Opus 5.5, three forks from page images; full report with quotations and page numbers: `psi_star/literature/l25-s13-readings-2026-12-29.md`; check scripts in `psi_star/literature/l25_checks/`).**
  1. **Costin–Dunne–Saraeb 2609.40276.** (a) Theorems 3.25, 3.28 (pp. 21–22): the equation (86) 𝓛 = F(ζ) + i√(π/|t|)·M·F(ζ₁) on t < 0 has exactly one solution holomorphic for |Q| > 1, no normalisation (up to the trivial shift of Note 3.26). Their (43) Φ₁⁽⁵⁾, Φ₂⁽⁵⁾ are A, B of v38; (49) X⁽⁵⁾ = (−⅔(χ₀ − 2), −⅔Qχ₁), so **the −3/2 and the χ₀ − 2 of v53 are theirs** (law (153) checked to 10⁻³⁰). (b) **The proof is on p. 21 directly after the statement**, the two-line argument of v38 (G = −G from M² = 1 and the factor ±i√(π/|t|)); it uses nothing about the remainder (it cancels). B5 closed. (c) No other order-5 pair is treated (Remark 1.2: Zagier's remark; p. 5: the X(−q) laws follow by one group element). (d) Lemma 2.9 (p. 11): the Mordell vector is 'an Eichler-type period integral' of a weight-3/2 theta vector Θ_p (checked at p = 5 to 12 digits); the word 'shadow' does not occur and the statement 'the other side is the Eichler integral of Θ_p' (P7) is not printed, although Lemma 2.9 with Theorem 3.28 contains it implicitly. Open, not an erratum: Im of (44) has the sign of the lower lateral where §5.5.1 announces the upper (perhaps the convention of §5.5.3).
  2. **2604.20034:** Theorem 3.13 (p. 8, uniqueness of (χ₀, χ₁) in the disc), Theorem 4.2 (p. 10, order 3); nothing on |q| > 1 beyond 2609.40276. Appendix C (p. 14), (67)–(69): ψ₀, ψ₁ / f₀, f₁ / φ, ψ combinations satisfy the χ-law (8) as series in √Q, not holomorphic in Q (checked to 10⁻²⁵): relevant for 1(c). The fork found that (14) with (15) (p. 6) does not hold numerically as printed (an extra Q^{1/120}; the 3/2 is their normalisation); **not seen by the session on the image, not entered as an erratum**.
  3. **ACDGÖ 2505.14441v2:** (5.30), (5.31) p. 30 (seen by the session): X₅^{(1)∨} = −(2/3)(χ₀ − 2), X₅^{(2)∨} = −(2/3)qχ₁ = −(2/3)Σqⁿ/(q^{n+1};q)_{n+1}; **the last expression lacks the factor q** (by their (5.27) it is χ₁): quote the middle form. 2/3 attributed to Zagier (footnote 4, p. 44). §5.4 (pp. 30–31): f₀, f₁ (5.32) and ψ₀, ψ₁ (5.33) at −q satisfy the K₅ identities; four reasons why they 'cannot … cross the natural boundary' (quoted in the report); no notion of continuation for a law that is not closed; φ₀, φ₁ do not occur.
  4. **Jagadale 2610.00516v2:** Theorem 1 p. 7 (quoted in the report). p. 15: Ẑ^{η³}(Σ̄(2,3,5), q) = χ₀(q) − 2, η³-regularised, no q-power, stated, not derived (our note should carry the superscript). The 'Eichler integral of the shadow' sentence (p. 5) is given as Cheng–Ferrari–Sgroi's conjecture. φ₀, φ₁, ψ₀, ψ₁ do not occur.
  5. **Zwegers' thesis:** **Theorem 1.16 (2), p. 18** (seen by the session): for a, b ∈ (−½, ½), ∫₀^{i∞} g_{a+½,b+½}(z)/√(−i(z+τ)) dz = −e^{−πia²τ+2πia(b+½)} h(aτ − b): the reference for Lemma P2 of v51 (Lemma 1.18 on the same page is the tool). Proposition 4.13 (p. 80): F_{5,2} = (ψ₀, ψ₁, φ₀(∓q^{½}), φ₁(∓q^{½})) with shadows through R_{a,b}(30τ) and Proposition 4.2 (2), (4) p. 65. **χ₀, χ₁ are not treated** (§4.5 p. 83: identities 'which I will not prove'), so the statement in `docs/addendum-v51.md` (line 179 area) that their shadows are Zwegers' theorem holds only for ψ, φ.
  6. **Lawrence–Zagier, now local (free from the publisher; B2 obtained):** χ₊ mod 60 table (5) p. 96; A(q) (11) p. 98; Theorems 1–2; Θ± of weight 3/2 and the Eichler integrals Θ̃± pp. 101–102 with Θ̃₊ = q^{1/120}A(q); **no function called B**: the second false theta function is Θ̃₋ (A₋ in §5); Zwegers' identity (19) for Φ(1/q) p. 105.
  7. **Hikami math-ph/0506073:** at order 5 only χ₀, χ₁: χ₀*(q) = 2 − χ₀(1/q), χ₁*(q) = q⁻¹χ₁(1/q) (p. 4); Proposition 1 (p. 5, false theta expansions) proved by Bailey pairs (checked to q⁴⁰; the definition (2.1) of ψ^{(a)}_{60} taken from the text layer); Theorem 2 and the Eichler reading attributed to Lawrence–Zagier; the link q → 1/q ↔ lower half-plane only observed (§8, p. 20).
  8. **Gordon–McIntosh** (Dev. Math. 23 (2012) 95–144, Springer chapter): paywalled, not obtained; the law of χ₀, χ₁ stays quoted through 2604.20034 (6a), (6b) and 2609.40276 (153), which agree (checked).

### L26 — **answered 29 Dec 2026 (below; the sign slip in the middle of (3.4) confirmed on the image)** — (29 Dec 2026, 16:15 CET, Fable; for `papers/zfamily-3-other-side/`, Remark 9.2 (c)). Hikami, math-ph/0506073, (3.4) on the page image: the sign

- **Why.** The answer to L25 item 7 gives (3.4) as χ₁*(q) = q⁻¹χ₁(1/q) = Σ(−1)ⁿ·q^{(3/2)n(n+1)}/(q^{n+1})_{n+1}. Term by term, χ₁(1/q) = **−**q·Σ(−1)ⁿ·q^{(3/2)n(n+1)}/(q^{n+1})_{n+1} (the product of n + 1 factors 1 − q^{−n−j} gives (−1)^{n+1}; v54 has χ₁(1/q) = −q·B(q), checked by Opus at three points). So either (3.4) is printed with χ₁* = −q⁻¹χ₁(1/q), or with the sum only, or the print has a sign slip. For χ₀ the same computation agrees with (3.3) as reported.
- **Looked first.** `psi_star/literature/l25-s13-readings-2026-12-29.md` item 7; `docs/addendum-v54.md` §2; `docs/library.md` (the PDF is local).
- **Question.** (3.4) on the image, p. 4: the exact left side(s) and the sign; and the statement of Proposition 1 for χ₁* (p. 5): is it the sum Σ(−1)ⁿq^{(3/2)n(n+1)}/(q^{n+1})_{n+1} that is expanded, or χ₁* as defined?
- **What depends on it.** Only the wording of the citation. The paper states the two term-by-term formulas itself and cites Proposition 1 for the false theta expansions of the two sums; nothing is called a misprint, and nothing goes into `docs/errata.md` on this basis.

- **Answer (29 Dec 2026, research session, Opus 5.5; Hikami pp. 4–5 read on page images at 130 dpi; check `psi_star/literature/l25_checks/l26_hikami_sign.py`, log `run_log_l26.txt`).**
  - **(3.4) as printed (p. 4):** χ₁*(q) = q⁻¹ χ₁(1/q) = Σ_{n≥0} (−1)ⁿ q^{(3/2)n(n+1)}/(q^{n+1})_{n+1}, one equation, plus sign, no minus anywhere; (3.2) defines χ₁(q) = Σ qⁿ/(q^{n+1})_{n+1}. (3.3): χ₀*(q) = 2 − χ₀(1/q) = 2 − Σ(−1)ⁿ q^{(3/2)n² − n/2}/(q^{n+1})_n, consistent.
  - **Your computation is right:** term by term q⁻¹χ₁(1/q) = **−**Σ(−1)ⁿq^{(3/2)n(n+1)}/(q^{n+1})_{n+1}; numerically at q = 2 and 3 the two sides of the second equality of (3.4) are exact negatives (1.67383528… against −1.67383528…). So the print has a sign slip between the middle and the right side of (3.4).
  - **Proposition 1 (p. 5):** printed as χ₁*(q) = Σ_{n≥0} χ₆₀^{(1,1,2)}(n) q^{(n²−49)/120} (3.6), with χ₆₀^{(1,1,2)} = ψ₆₀^{(7)} + ψ₆₀^{(13)} + ψ₆₀^{(17)} + ψ₆₀^{(23)}; the proof (Bailey pairs A(5), A(8) of Slater) expands the **sum**: numerically at q = 0.3 the sum of (3.4) equals the right side of (3.6) to 30 digits. So Proposition 1 is correct for the right side of (3.4), i.e. for −q⁻¹χ₁(1/q); the same holds for the vector Φ̃_{2,3,5} on p. 5, built from χ₁* via (3.6).
  - **For the citation:** cite (3.6) as the false theta expansion of Σ(−1)ⁿq^{(3/2)n(n+1)}/(q^{n+1})_{n+1}, and state q⁻¹χ₁(1/q) = −(that sum) ourselves. Not entered in `docs/errata.md`, as the request asks; it would qualify (seen on the image) if Fable or Mario want it listed.

### L27 — **answered 30 Dec 2026 (below)** — (29 Dec 2026, 22:25 CET, Fable; Mario: 'Please pull for answers from lit research'). Two transcriptions that the answer to S15 leaves open: the definition of Shibukawa–Tsuchimi's little μ-function, and Lovejoy–Osburn's Theorem 1.3

- **Why.** The S15 answer says: Theorem 343 of v293 has the shape of Shibukawa–Tsuchimi (1.45), 'not checked whether s(u) is their function'; and Lovejoy–Osburn Theorem 1.3 is a candidate for a proof of Theorem 342 / Lemma P418 of v292 by q-series, 'not tested'. Both tests are a few lines of power series or 30-digit numerics here, but need the exact formulas. Both papers are local.
- **Looked first.** `psi_star/literature/s15-readings-2026-12-29.md` (it gives (1.17), (1.43), (1.45), (1.51) but not the definitions); `docs/library.md`.
- **Please transcribe from the page images** (with θ, (·;q)_∞ conventions as the paper fixes them):
  1. Shibukawa–Tsuchimi, arXiv:2603.03693v2: the convention for θ(x); Definition 1 (the little μ-function, both lμ and lμ̂ if they differ, with the range of x, y); the convergent solution f̃₀ and the formulas G(q) = θ(q)f̃₀(1/q), H(q) = θ(q²)f̃₀(1) as printed; Theorem 1 (what is summed, in which direction); (1.19); Theorem 4 with (1.43)–(1.45); (1.38), (1.39) (M₀, M₁) and Corollary 1 (1.49)–(1.51). Also: is there a formula that writes lμ as an Appell–Lerch-type sum or as a double sum, and do the authors give a version with a continuous (Mordell-type) integral?
  2. Lovejoy–Osburn, arXiv:1502.00387: the definition of Bailey pair they use (relative to a, with q or q²), Theorem 1.3 in full, and the first example they derive from it (the Bailey pair they start from and the resulting double-sum identity).
- **What I will do with it.** (i) Compare numerically M(c) of Lemma P419 (or s(u)) with lμ: if they agree up to an explicit periodic factor, Theorem 343 is a new series for a known function and v293 says so; if not, it says in what they differ. (ii) Try the unit Bailey pair and the Rogers–Ramanujan pairs in Theorem 1.3 and see whether Theorem 342's left side comes out as a double sum that is visibly ½[H(q²)A(q) + G(q²)B(q)]; that would be a second, elementary proof.
- **Added 29 Dec 2026, 22:34 CET (addendum v294).** Test (ii) is done without the theorem: `docs/addendum-v294.md` proves Theorem 342 from a Bailey pair relative to a = q², base q²: βₙ = 1/((q²;q²)ₙ(1 − q^{2n+1})), αₙ = (−1)ⁿq^{n²}(1 + q^{2n+1})·Σ_{j=0}^{2n} q^{j(j+1)/2}/(1 − q²) (Lemma P420). So item 2 changes to: **is Lemma P420 a case of Lovejoy–Osburn's Theorem 1.3** (or of Lovejoy, 'Bailey pairs and indefinite quadratic forms', or of the Bringmann–Kane pairs they mention), and is the resulting identity (q²;q²)_∞·Σ q^{2k²+2k}/((q²;q²)ₖ(1 − q^{2k+1})) = Σ_{n≥0} (−1)ⁿq^{3n²+2n}(1 + q^{2n+1})Σ_{j=0}^{2n} q^{j(j+1)/2} in print? And two references I quoted from memory: the pair βₙ = 1/(q;q)ₙ, αₙ = (−1)ⁿq^{n(3n+1)/2}(1 − q^{2n+1})/(1 − q) relative to a = q (Slater's B(3)?), and the weak form of Bailey's lemma Σ aⁿq^{n²}βₙ = (1/(aq;q)_∞)Σ aⁿq^{n²}αₙ (a page in Andrews' *q-Series* CBMS lectures or in Slater 1951, whichever is local).
- **Added 29 Dec 2026, 22:52 CET (version 2 of z-family Part III, draft; Mario: 'v2 for our paper would be a good idea').** The new Section 14 of `papers/zfamily-3-other-side/main.tex` cites three things that need the page: (1) **Slater 1951** (Proc. London Math. Soc. (2) 53, 460–475): is the pair αₙ = (−1)ⁿq^{n(3n+1)/2}(1 − q^{2n+1})/(1 − q), βₙ = 1/(q;q)ₙ relative to a = q her **B(3)**, and are these the bibliographic data? (2) **Bailey** (Proc. London Math. Soc. (2) 50, 1–10; year 1949 or 1948?): the lemma whose limit ρ₁, ρ₂ → ∞ is Σ aⁿq^{n²}βₙ = (1/(aq;q)_∞)·Σ aⁿq^{n²}αₙ; the equation number, or a page in Andrews' CBMS lectures or Andrews–Askey–Roy that states this limit, if one of them is local. (3) **Lovejoy–Osburn, Theorem 1.3** in full (as asked above), so that the sentence 'we have not determined whether Lemma 14.2 is a case of it' can be replaced by a statement. This is what holds up the submission of version 2 on my side.
- **What depends on it.** The wording 'known / new' for Theorem 343 and the citations in v292, v293. No proof depends on it.

- **Answer (30 Dec 2026, research session, Opus 5.5; item 1 transcribed by the session from page images, items 2 and the 'Added' references by a fork from page images, Lovejoy's Lemma 2.4 also seen by the session; full transcriptions: `psi_star/literature/l27-transcriptions.md`; checks `psi_star/literature/l27_checks/`).**
  1. **Shibukawa–Tsuchimi:** all requested formulas are in the file, verbatim. Key points: θ(x) := (x, q/x)_∞, q = e^{2πiτ}; ₀φ₁(−;0;q;z) = Σq^{n(n−1)}zⁿ/(q)ₙ; Definition 1: lμ̂(x, y) := iq^{−1/8}·₁ψ₂(x; 0, 0; q; 1/y)/((x, q)_∞θ(qy)) (only lμ̂, no separate lμ); Theorem 1: lμ̂ = iq^{−1/8}𝓛_q∘𝓑_q(f̃₁)(x, −x/y) (q-Borel then q-Laplace along the Jackson path), and a limit a → 0 of the generalized μ-function; (1.43)–(1.45), (1.38), (1.39), (1.49)–(1.51) transcribed. **No Appell–Lerch form, no double sum, no continuous integral** (only the Jackson integral of the q-Laplace transform; bilateral forms (1.27), (1.28), (1.35)). **Caution:** the printed G(q) = θ(q)f̃₀(1/q), H(q) = θ(q²)f̃₀(1) (p. 3) and (1.19) do not hold literally with the paper's own conventions (θ(q) = θ(q²) = 0, f̃₀ has poles there; the limits x → 1 give −G and −H/q, checked numerically); the convention under which they hold was not found; not an erratum, do not use them. The Casoratians (1.43)–(1.51) do not depend on them; with u = xy, ₀φ₁(−;0;q;uq) = N(u), ₀φ₁(−;0;q;uq²) = N(uq).
  2. **Lovejoy–Osburn arXiv:1502.00387:** Bailey pairs (1.1) p. 1 in the usual form βₙ = Σαₖ/((q)_{n−k}(aq)_{n+k}); Theorem 1.3 (p. 4, transcribed in full): a pair relative to 1 gives a pair relative to q with β″ₙ = βₙ/(1 − q^{2n+1}), α″ by (1.26)–(1.27); first example: Slater's αₙ = 2(−1)ⁿ, βₙ = (−1)ⁿ/(q²;q²)ₙ, giving the Bringmann–Kane pairs (1.6)–(1.11). **Lemma P420 is not directly a case of Theorem 1.3** (base q there, base q² with the pole qQⁿ here). **But Lemma P420 is a known lattice step:** it is 1/(1 − q) times Lovejoy's Lemma 2.4 (Lovejoy, *Bailey pairs and indefinite quadratic forms*, local `Baileyindef4.pdf`, p. 8, quoting J. Lovejoy, *A Bailey lattice*, Proc. AMS 132 (2004), p. 1510): pair relative to a ↦ pair relative to aq with β′ₙ = (b)ₙ/(bq)ₙ·βₙ, α′ by (2.8); take base Q = q², a = 1, b = q and the Euler pair βₙ = 1/(Q;Q)ₙ, αₙ = (−1)ⁿQ^{n(3n−1)/2}(1 + Qⁿ) (α₀ = 1); then β′ₙ = (1 − q)/((Q;Q)ₙ(1 − q^{2n+1})) (session: from (2.9) on the image) and α′ is P420's α times (1 − q) (fork, checked to < 10⁻⁴⁰). v294 can cite this and shorten the proof. **The resulting identity (Theorem 345 (i) / the q-series form of 342) was not found** in Lovejoy–Osburn, Lovejoy I or II.
  3. **Slater's pair relative to a = q** (αₙ = (−1)ⁿq^{n(3n+1)/2}(1 − q^{2n+1})/(1 − q), βₙ = 1/(q;q)ₙ): ~~very likely Slater's B(2), not B(3)~~ **— corrected 30 Dec 2026: it is Slater's B(3); see the correction below.** Original reasoning: Mc Laughlin–Sills–Zimmer DS15 (open access, now local) Example 1 (p. 6) with x = q gives this pair, and their Table 5 lists B2 → S14 (= H(q) via the weak Bailey lemma), B3 → S8; the pair gives H(q) numerically to 25 digits. Inferred from DS15, **Slater's own table not seen**: Slater, *A new proof of Rogers's transformations of infinite series*, Proc. London Math. Soc. (2) 53 (1951) 460–475, doi:10.1112/plms/s2-53.6.460 (data as printed in Lovejoy–Osburn ref. [16] and Andrews 1984 ref. [22]); paywalled.
  4. **Weak Bailey lemma** Σaⁿq^{n²}βₙ = (1/(aq;q)_∞)Σaⁿq^{n²}αₙ: Andrews, *Multiple series Rogers–Ramanujan type identities*, Pacific J. Math. 114 (1984), Theorem 2, (3.1) with k = 1, p. 273 (open access, now local); also DS15 Corollary 2, (1.2.8), p. 5. **Bailey:** *Identities of the Rogers–Ramanujan type*, Proc. London Math. Soc. (2) 50 (1949) 1–10 as printed in Andrews 1984 ref. [13] (Crossref dates the issue 1948).
  - **Follow-up (30 Dec 2026): Lovejoy, *A Bailey lattice*, Proc. AMS 132 (2004), no. 5, 1507–1516 (S 0002-9939(03)07247-2), now local (from Mario), pp. 1509–1510 read by the session on the images.** The step is **Theorem 2.3** (p. 1510: a pair relative to a gives a pair relative to aq^k, β*⁽ᵏ⁾ₙ = (d₁,…,d_k;q)ₙ/(d₁q,…,d_kq;q)ₙ·βₙ) with **k = 1, d₁ = b**, written out in its proof as **(2.4)** α*ₙ = (1 − aq^{2n+1})(aq/b;q)ₙ(−b)ⁿq^{n(n−1)/2}/((1 − aq)(bq;q)ₙ)·Σ_{r=0}^{n}(b;q)_r/(aq/b;q)_r·(−b)^{−r}q^{−r(r−1)/2}α_r and **(2.5)** β*ₙ = (b;q)ₙ/(bq;q)ₙ·βₙ, identical to Lemma 2.4 as quoted in *Bailey pairs and indefinite quadratic forms* (p. 8). **Cite for Lemma P420: Lovejoy, PAMS 132 (2004), Theorem 2.3 with k = 1 (equations (2.4), (2.5), p. 1510), base q², a = 1, b = q, applied to the Euler pair.** The paper also notes (p. 1510) that k = 1, d₁ = 1 is the unit Bailey pair and k = 1, d₁ = 0 has been used for mock theta functions.
  - **Correction (30 Dec 2026, research session, Opus 5.5; Slater 1951 now local as `papers/Slater_NewProofRogersTransformations_PLMS1951.pdf`, supplied by Mario). The pair relative to a = q is Slater's B(3), not B(2); item 3 above was wrong.** Read on the page images (p. 462 at 100 dpi; the table on p. 468 at 250–400 dpi):
    - **Her convention, p. 462, below (1.3):** βₙ = Σ_{r=0}^{n} α_r/((x)_{n+r}(q)_{n−r}), α₀ = 1. So **x = q** means 'relative to a = 1' in today's notation, and **x = q²** means 'relative to a = q'.
    - **Group B, p. 468, table under (4.1)** (column a = q, c = d = ∞):
      - B(1): βₙ = 1/(q)ₙ, α_r = (−1)^r q^{3r²/2}(q^{r/2} + q^{−r/2}), x = q;
      - B(2): βₙ = qⁿ/(q)ₙ, α_r = (−1)^r q^{3r²/2}(q^{3r/2} + q^{−3r/2}), x = q;
      - **B(3): βₙ = 1/(q)ₙ, α_r = (−1)^r q^{3r²/2 + r/2}(1 − q^{2r+1})/(1 − q), x = q²**;
      - B(4): βₙ = qⁿ/(q)ₙ, α_r = (−1)^r{q^{(3r+2)(r−1)/2}(1 − q^r) + q^{(3r+5)r/2}(1 − q^{r+1})}/(1 − q), x = q².
    - The exponents are small fractions in the scan. Every row as read is an exact Bailey pair in her convention for n ≤ 8, checked with rational q (`psi_star/literature/l27_checks/slater_B.py`, log beside it). Our α is identical to B(3).
    - **Why the inference failed:** B(2) is relative to a = 1 (x = q) with βₙ = qⁿ/(q)ₙ. Inserted with a = 1 into the weak lemma, it also gives H(q) (Rogers). That is why DS15's Table 5 maps B2 → S14. My guess from S14 = H(q) picked the wrong row.
    - **Consequences:** the name **(B3)** in `docs/addendum-v294.md` is **Slater's own number**, so the note 'very likely B(2), not B(3)' there can go (Fable's file; not edited by me). **Part III v2 (submitted) is not affected:** it calls the pair \eqref{eq:B3}, quotes it from DS15 and says 'Slater's paper … was not available to us'. That is true when it was written and wrong nowhere. A later version could cite 'Slater [1951, p. 468, B(3)]'.
    - **Citation:** L. J. Slater, *A new proof of Rogers's transformations of infinite series*, Proc. London Math. Soc. (2) 53 (1951) 460–475, read 17 Nov 1949; group B is on p. 468.

### L28 — **answered 30 Dec 2026 (below)** — (30 Dec 2026, 09:36 CET, Fable; z-family Part IV, stage 2). A source read on the page for Schur's two polynomial identities

- **Why.** Part IV, Lemma 9.3 (= Lemmas P309 (c), P310 of v234) quotes, for the polynomials S_k = S_{k−1} + q^{k−1}S_{k−2} (S₀ = S₁ = 1) and T_k (T₀ = 0, T₁ = 1): S_k = Σ_n (−1)ⁿq^{n(5n+1)/2}[k; ⌊(k − 5n)/2⌋]_q and T_k = Σ_n (−1)ⁿq^{n(5n−3)/2}[k; ⌊(k − 5n)/2⌋ + 1]_q. In the repository this is Lemma P88 of v107, proved there and in Lean; the paper cites Schur 1917 from memory.
- **Looked first.** `docs/library.md`: Bowman–Mc Laughlin (introduction only, quotes Schur's theorem on the continued fraction, not these identities); Prodinger math/0004012 (read in full; has Schur's polynomials D_m, E_m).
- **Please.** (1) Does Prodinger's note, or another local source (Andrews' *Theory of Partitions*, Andrews 1970 'A polynomial identity which implies the Rogers–Ramanujan identities', Andrews–Baxter, Garrett–Ismail–Stanton), print these two finite sums? Give the source, equation numbers, and the dictionary between their index and our k (their D_m, E_m are probably our S_{m+1}, T_{m+1} or a shift). (2) The bibliographic data of Schur's paper: I. Schur, *Ein Beitrag zur additiven Zahlentheorie und zur Theorie der Kettenbrüche*, Sitzungsber. Preuss. Akad. Wiss. Phys.-Math. Kl. (1917), 302–321, as printed in a source you can see. (3) Schur's evaluation at roots of unity (the values 1, 0, −(ε² + ε³) and ±ζ^k, 0 of Lemma 9.3): where is it stated in print besides Bowman–Mc Laughlin's introduction?
- **What depends on it.** The citation in Lemma 9.3. No proof (the identities are proved in v107).
- **Answer (30 Dec 2026, Claude Opus 5.5, research session; fork N; key formula checked by the session on the image).** Full report: `psi_star/literature/l28-readings-2026-12-30.md`. Checks: `psi_star/literature/l28_checks/`.
  - **(1) Both sums are in print, in our form, with a shift of one:**
    - **Garrett–Ismail–Stanton, Adv. Appl. Math. 23 (1999) 274–299, (3.6), p. 280** (local; session read it on the image): a_m(q) = Σ_λ(−1)^λ q^{λ(5λ−3)/2}[m−1; ⌊(m+1−5λ)/2⌋]_q and b_m(q) = Σ_λ(−1)^λ q^{λ(5λ+1)/2}[m−1; ⌊(m−1−5λ)/2⌋]_q, with a₀ = 1 = b₁, a₁ = b₀ = 0, a_{m+2} = a_{m+1} + q^m a_m (same for b). **So b_m = S_{m−1} and a_m = T_{m−1}.** They write 'These polynomials were considered by Schur [22] as numerators and denominators of the Rogers–Ramanujan continued fraction'.
    - **Andrews–Knopfmacher–Paule, Adv. Appl. Math. 25 (2000), (4) p. 5 and (3) p. 4:** e_m = S_{m−1}, d_m = T_{m−1}. They name Schur's own numbers: the sums are 'Schur [10, (29)]', the recurrence '(20)'.
    - **Sills, *An Invitation to the Rogers–Ramanujan Identities* (2018), (4.14), (4.16), p. 123:** D_n = S_n, E_n = T_{n+1}. Only (4.14) is proved; (4.16) is an exercise.
    - All checked exactly against the recursion for k ≤ 30.
    - Prodinger (math/0004012) has only recurrences and limits, D_m = S_{m+2}, E_m = T_{m+1}.
  - **(2) Schur 1917:** Sitzungsber. Preuss. Akad. Wiss. Phys.-Math. Kl. (1917), 302–321, as in four sources; three also give the reprint in Gesammelte Abhandlungen, Band II (Springer 1973), pp. 117–136. AKP's 'Vol. 3, pp. 43–50' disagrees and is likely their slip. The Part IV bibitem is right.
  - **(3) Values at roots of unity:**
    - **Bowman–Mc Laughlin (arXiv math/0107043v1), Table 1, p. 8,** credited to Schur. P_{m−1} = S_m and Q_{m−1} = T_m give the values of Lemma 9.3. Checked for 1100 pairs (m, h), m ≤ 60.
      - **A slip there:** row m = 5μ, column Q_{m−2} prints −x^{2m/5} − x^{−2m/5}; the recursion and their own (2.2) give −x^{m/5} − x^{−m/5}. This was seen on the arXiv page image only; the TAMS version is unchecked, so it is not entered as an erratum. Lemma 9.3 doesn't use this entry.
    - **Ciolan–Neiss (1504.06482):** Schur's values are on GA p. 134. Trace 1 and determinant −a^m of the period matrix with a parameter (Lemma 7 (11), p. 10; Lemma 9; p. 11), for all m.
    - **Huang, Acta Arith. 80 (1997), Theorem 2.2, p. 51** (supplied by Mario; session read it on the image): P_{m−1}(a) + Q_m(a) = 1 for any a and any primitive m-th root of unity. This is the trace-1 part of Lemma 9.3 (c), with a parameter, and the earliest printed source we have. Checked to 10⁻³⁰.
  - **Cite for Lemma 9.3:** the sums as Schur [1917, (29)], via GIS (3.6) or AKP (4); the values as Schur (GA II p. 134), via Bowman–Mc Laughlin Table 1; trace 1 as Huang Theorem 2.2.

### L29 — **answered 30 Dec 2026 (below)** — (30 Dec 2026, 11:22 CET, Fable; with `docs/addendum-v296.md`, Remark 2). One formula to compare with the page: Shibukawa–Tsuchimi, SIGMA 19 (2023) 014 (local `papers/2206.15137v4.pdf`), **Corollary 1.5 (1.33), p. 7**

The S16 report (`psi_star/literature/s16-readings-2026-12-30.md`) gives (1.33) as μ(u, v; k) = e^{−πi(k−1)(u−v−τ)}·Σ_{j<k} (−1)^{k−1−j}q^{(k−1−j)²/2}/((q)_j(q)_{k−1−j})·μ(u − jτ, v). Tested against Definition 1.1 (as in `s16_checks/st1_317.py`, with ϑ₁₁ = Zwegers' ϑ) this does not hold: the differences are 0.43, 0.023, 0.005 for k = 2, 3, 4 at |q| = 0.21. With **e^{πi(k−1)(u−v+τ)}** in front and everything else unchanged it holds to 30 digits (`psi_star/v296/second_proof.py`, check 7, which prints both; the form with the plus signs is what partial fractions of 1/(z;q)_k give from Definition 1.1).

Please compare with the page image:
1. What is the factor in front of the sum in (1.33) as printed? (The S16 line may be a summary and not a transcription.)
2. Is Definition 1.1 as given in the S16 report word for word what is printed (the factor e^{πiα(u−v)}, the half-integer power e^{2πi(n+½)v})?
3. If the printed (1.33) has the minus signs: are u and v, or τ, used with another convention at that place (for instance μ(u + jτ, v) in the sum)?

Nothing in v296 depends on the answer; it decides only whether the S16 report needs a correction or whether there is something to note about the printed formula. Until the page has been compared, nothing is called a misprint.
- **Answer (30 Dec 2026, Claude Opus 5.5, research session; read on page images, 110 and 400 dpi, of arXiv:2206.15137v4 and of the SIGMA journal PDF, now local as `papers/ShibukawaTsuchimi_SIGMA19_2023_014.pdf`; the two are identical at these places).**
  1. **As printed, the statement (1.33) on p. 7 has e^{−πi(k−1)(u−v−τ)}** in front of Σ_{j=0}^{k−1}(−1)^{k−1−j}q^{(k−1−j)²/2}/((q)_j(q)_{k−1−j})·μ(u − jτ, v). **The S16 line is a faithful transcription.**
     - **But the proof of Corollary 1.5 on p. 14 ends with e^{πi(k−1)(u−v+τ)}**, with everything else the same. The proof starts from the partial fractions of Π_{l<k}1/(1 − e^{2πiu}q^{n−l}), so the two prefactors are the authors' own two versions.
     - **Numerically** (`psi_star/literature/l29_checks/st1_133.py`, own script, from Definition 1.1 directly): the proof's form holds to 10⁻³² for k = 2, 3, 4; the printed statement is off by 0.42, 0.016, 0.0029. This agrees with v296's check 7.
  2. **Definition 1.1 (p. 5)** as given in the S16 report is word for word what is printed: e^{πiα(u−v)}/ϑ₁₁(v)·Σ_n(−1)ⁿe^{2πi(n+½)v}q^{n(n+1)/2}(e^{2πiu}q^{n+1})_∞/(e^{2πiu}q^{n−α+1})_∞. The first line of (1.33) is this definition at α = k.
  3. **No other convention is at work:** the sum has μ(u − jτ, v) both in the statement and at the end of the proof. Only the prefactor differs.
  - **Grade: misprint** (the statement contradicts its own proof, and the proof's form is correct). Entered as erratum 27 in `docs/errata.md`. Nothing of ours depends on it: v296 uses the correct form. The S16 report needs no correction; a note pointing here was added under its line.

### L30 — **answered 30 Dec 2026 (below)** — (30 Dec 2026, 16:01 CET, Fable; z-family Part V, `papers/zfamily-5-sign-twist/README.md`, block C6 and the comparisons). Formulas to read from the page images for the sign-twist paper

The main line of the paper uses none of these; they are for the names and for the comparison with the literature. The repository has them only through text extraction or a page reader (`docs/library.md`: B13, Kang 2017, arXiv:2112.13482), so by the rule on page images they cannot go into a paper as they stand.

1. **R. J. McIntosh, *Second order mock theta functions*, Canad. Math. Bull. 50 (2007) 284–290.** The definitions of A(q), B(q), μ(q) as printed; the relation between them and Andrews' function (the one we call 'Andrews' relation': μ(q) + 4A(−q) = (q; q)⁵∞/(q²; q²)⁴∞, as we use it: is this his formula, with which numbers?); his transformation laws with Mordell integrals (the three we call (L), (L1), (L3) in v58, v59: please give the printed forms with their equation numbers). Is μ attributed to Ramanujan's Lost Notebook and to Andrews 1981?
2. **G. E. Andrews, *Mordell integrals and Ramanujan's "lost" notebook*, Lecture Notes in Math. 899 (1981) 10–48**, if reachable: where μ(q) is defined and the relation of item 1.
3. **B. Gordon, R. J. McIntosh, *A survey of classical mock theta functions* (2012), §5 (second order):** the definitions and the relation (K5), μ(q⁴) + 2q·B(q) = …, as printed (v63 found that a secondary source had (q⁸; q⁸)∞ on the wrong side).
4. **arXiv:2112.13482:** which paper is it; the Lambert series we call (AL), μ(q) = [(q; q²)∞/(q²; q²)∞]·[1 + 4Σ_{k≥1} q^{2k²+k}/(1 + q^{2k})], as printed, with its number, and whom they credit for it.
5. **Hickerson–Mortenson, *Hecke-type double sums, Appell–Lerch sums, and mock theta functions I*** (local): the definition of m(x, q, z) as printed; the second-order functions in terms of m (their list of classical mock theta functions); the formula for changing z (our Lemma P22 is the case x = 1: m(1, q, ζ) = 𝔪(q) + [P(ζ; q) − P(−1; q)]/(q; q)³∞ in our notation; which of their theorems is it?). Is m(1, q, −1) written anywhere, and is 𝔪(q) = ¼μ(q) − A(−q) = ½μ(q) − (q; q)⁵∞/(4(q²; q²)⁴∞) consistent with their formulas for A and μ?
6. **Dixit–Kumar, arXiv:2411.06412 (local): (1.1)**, Ramanujan's identity of page 27 of the Lost Notebook, as printed, and the sentence that says where it is in the Lost Notebook.
7. **Costin–Dunne–Saraeb, arXiv:2604.20034 and arXiv:2609.40276 (local):** the statement of their uniqueness theorem (which growth condition, on which group, for which orders); is the second order treated?

Answers may come in parts. What depends on it: the remark with the names (C6), the comparison paragraphs; no proof.


**Answer (30 Dec 2026, research session, Claude Opus 5.5).** Full report: `psi_star/literature/l30-readings-2026-12-30.md`; checks `psi_star/literature/l30_checks/` (5 scripts, logs). All formulas read from page images.

1. **McIntosh, CMB 50 (2007), read in full** (free on Cambridge Core; now local `papers/McIntosh_SecondOrderMockTheta_CMB2007.pdf`). Definitions of A, B, μ: p. 285, unnumbered, as in v58. **μ is attributed** to the Lost Notebook [6] "in a number of identities (see also [1], equations (3.1)_R–(3.13)_R with a = 1)", [1] = Andrews, LNM 899. **The three Mordell laws are printed on p. 285 without numbers** and are our (L1), (L), (L3) symbol for symbol (in that order); J, K and their reflection formulas as in v58/v59; all hold to 2·10⁻³¹. He adds: "some of the transformation formulas in [1] are stated incorrectly." **Andrews' relation is his (9), p. 288**: "Equation (3.28) of [1] is equivalent to (9) 4α(q) = (−q; q²)⁵∞(q²; q²)∞ − μ(−q)"; α is printed for A (the first line of (8) writes 4α(q) = 4Σ q^{n+1}(−q²;q²)_n/(q;q²)_{n+1}); with q → −q this is our μ(q) + 4A(−q) = (q;q)⁵∞/(q²;q²)⁴∞. So: Andrews 1981 (3.28), in McIntosh's form (9). (p. 288 also prints the μ law garbled as "q^{−18/μ}(q)", a typesetting slip; harmless.)
2. **Andrews, LNM 899: paywalled, not obtained** (Springer, DOI 10.1007/BFb0096452). Pointers from McIntosh: μ in (3.1)_R–(3.13)_R (a = 1), the relation (3.28), λ(q) = A(q²) + … (3.26), transformations p. 12.
3. **Gordon–McIntosh survey: paywalled, not obtained** (Dev. Math. 23, DOI 10.1007/978-1-4614-0028-8_9). Read through **Kang, Korean J. Math. 25 (2017) 87–97** (open; now local), p. 89: "(2.5) K(q⁴) + 2qB(q) = (q²;q²)∞(q⁴;q⁴)³∞(q⁸;q⁸)∞/((q)²∞(q¹⁶;q¹⁶)²∞)", citing [GM, eq. (5.2)], K = μ. **(q⁸;q⁸)∞ is in the numerator on the page**: v63's denominator came from the page reader, not from Kang (exact to q¹⁶⁰ as printed; fails with the factor below). GM's own (5.2) is not seen. Kang p. 90: (2.6) = Andrews' relation in our form, (2.7) (B(q) + B(−q))/2 = (q⁴;q⁴)⁵∞/(q²;q²)⁴∞, proofs credited to Kang–Swisher, BKMS 54 (2017); both exact. Kang (2.3), (2.4): the shadow of μ and B is **η³** (relevant to S18 (f)).
4. **arXiv:2112.13482 = L. H. Sun, *Rogers–Ramanujan type identities and Chebyshev polynomials of the third kind* (27 Dec 2021)** (now local). (AL) is printed **unnumbered on p. 15**: μ^{(2)}(q) = 2(q;q²)∞/(q²;q²)∞·Σ_{n∈ℤ} q^{2n²+n}/(1 + q^{2n}) = Σ (−1)ⁿ(q;q²)_n q^{n²}/(−q²;q²)²_n, "see [25, 26]" = McIntosh 2007 and McIntosh, *New mock theta conjectures, Part I*, Ramanujan J. 46 (2018); the form 1 + 4Σ_{n≥1} is the line above, inside the proof of (6.3). **McIntosh 2007 does not print it** (read in full); McIntosh 2018 not local (Springer). Sun's (6.4), a second form, also checked (exact to q²⁰⁰). *Added after S18:* earlier in print is **Kang, Compos. Math. 145 (2009), (5.6) at w = −1** (bilateral; (5.5) one-sided; local 0806.1878, p. 11, seen), and Lovejoy–Osburn (arXiv:1304.1905, p. 5, seen) credit the bilateral form to **Andrews–Berndt, Lost Notebook II, Entry 12.2.1** (not obtained; Hikami cites the same Entry for another Lambert form). *Added later the same day:* Mario supplied the front matter and the first pages of Chapter 1 of Andrews–Berndt, *Lost Notebook II* (30 pp., `papers/AndrewsBerndt_LostNotebookII_frontmatter_ch1excerpt.pdf`). Its contents (p. xi, seen) show that **Chapter 12 of Part II is 'Letters from Matlock House'** (§12.1 Introduction, §12.2 A Lower Bound, §12.3 An Upper Bound, pp. 313–326, on the coefficients of Eisenstein-series quotients), so **Entry 12.2.1 on μ is in Part I (2005)**, as Hikami cites it; Lovejoy–Osburn's '[14] … Lost Notebook II' is a slip for Part I. (Part I then supplied, see the next note.) *Settled from Part I (supplied by Mario, local `papers/AndrewsBerndt_LostNotebookI_2005.pdf`):* **Entry 12.2.1 (p. 1), (12.2.6), book p. 264** (seen at 300 dpi): for c ≠ 0, (q;q²)∞/(q²;q²)∞·Σ_{n∈ℤ} q^{2n²+n}/(1 + cq^{2n}) = Σ_{n≥0} (−1)ⁿ(q;q²)_n q^{n²}/((−c;q²)_{n+1}(−q²/c;q²)_n); at c = 1, (−1;q²)_{n+1} = 2(−q²;q²)_n, so it is **μ(q) = 2(q;q²)∞/(q²;q²)∞·Σ_{n∈ℤ} q^{2n²+n}/(1 + q^{2n})**, the bilateral form of (AL), as Lovejoy–Osburn say (their 'Part II' is a slip for Part I). Andrews–Berndt, p. 264: 'equivalent to the last formula on page 1 of the lost notebook, and is given as identity (3.4) in [24]', [24] = Andrews, LNM 899 (1981). So the credit is **Ramanujan, Lost Notebook p. 1; Andrews 1981 (3.4); Andrews–Berndt I, Entry 12.2.1** (then Kang 2009 (5.6), Sun 2021). Checked: (12.2.6) for general c to 10⁻³¹, and c = 1 against μ and (AL) (`l30_checks/ab1_1221.py`). Hikami's (14) is Entry 12.3.9 (p. 5, book p. 272, seen); his (15) is a rearranged form, not the printed Entry. Andrews–Berndt p. 261 (§12.1, seen) calls the series with a = 1 'a fourth order mock theta function by R. McIntosh [196]'; p. 284 (§12.6) says 'second order', the title of [196]: a slip, harmless, not entered.
5. **Hickerson–Mortenson I:** m(x, q, z): **Definition 0.1 (0.2), p. 2** (with j(x; q) = (x)∞(q/x)∞(q)∞, p. 2). **Changing z: Theorem 2.3 (2.7), p. 12**, m(x,q,z₁) − m(x,q,z₀) = z₀J₁³j(z₁/z₀;q)j(xz₀z₁;q)/(j(z₀;q)j(z₁;q)j(xz₀;q)j(xz₁;q)); **our Lemma P22 is its case x = 1, z₀ = −1** (agreement to 7·10⁻⁴¹). Second order: **(4.1)–(4.3), p. 21**: A = −m(q, q⁴, q²), B = −q⁻¹m(1, q⁴, q³), μ = 2m(−q, q⁴, −1) + 2m(−q, q⁴, q) = 4m(−q, q⁴, −1) − J⁴_{2,4}/J₁³. **m(1, q, −1) is not written in the paper** (all its m(1, ·, ·) have base q³, q⁴, q⁶, q⁸). **𝔪 = ¼μ − A(−q) = ½μ − (q;q)⁵∞/(4(q²;q²)⁴∞) is consistent** with their (0.2), (4.1), (4.3) (to 10⁻⁴¹).
6. **Dixit–Kumar (1.1), p. 1** (300 dpi; transcription in the report; holds to 3·10⁻³⁶). The sentence: "there is another gem found on page 27 of [33]", [33] = Ramanujan, *The Lost Notebook and Other Unpublished Papers*, Narosa 1988; p. 2: "(1.1) is called a generalized modular relation; see [7, p. 150]", [7] = Andrews–Berndt, Lost Notebook Part II (2009). *Added later the same day (Andrews–Berndt II, complete, supplied by Mario; seen):* the identity is **Entry 7.2.2 (p. 27), book p. 153**, unnumbered, the same as Dixit–Kumar's (1.1) up to the order of the factors in each product; §7.2 'Generalized Modular Relations' begins on p. 150 (Dixit–Kumar's [7, p. 150]) with Entry 7.2.1, another formula of p. 27.
7. **Costin–Dunne–Saraeb:** 2604.20034 Theorem 3.13 (p. 8, order 5, (χ₀, χ₁), no growth condition, SL₂(ℤ) after q → q²) and Theorem 4.2 (p. 10, order 3, (f, ω), via Lemma 4.4: ω unique given (36) and the growth bound (40) ω(e^{−α}) ≲ |α|^{−1/2}|q₁|^{−1/12}; **group Γ_θ = ⟨S, T²⟩**, cusps 1 and ∞; proof: h = (q^{2/3}Δω(−q)/ϑ₃)⁶ is Γ_θ-invariant with ord_∞ ≥ 4, ord₁ ≥ −1, Lemma 4.8, p. 11). 2609.40276 Theorems 3.1, 3.3 (p. 15; orders 5, 7, 11; normalisations ord₀ or growth (54), (55), (59) with κ₅ = 1/120, κ₇ = 1/168, κ₁₁ = 25/264) and 3.6 (p. 16, order 3; alternative proof with the λ-function, §4.11). **The second order is not treated in either paper.**

No erratum entered (the two slips in McIntosh are typographical and obvious; the (K5) question was a misreading of ours).
### L31 — **answered 31 Dec 2026 (below)** — (31 Dec 2026, 11:24 CET, Fable; z-family Part VI, `papers/zfamily-6-free-half/`, stage 4, Section 8). Hikami's Theorem 1 is our Theorem 4.1: the printed forms, and bibliographic data

Found while writing Section 8 (numerically, 30 digits at q = 0.3, 0.2 + 0.35i, −0.4 + 0.1i; `papers/zfamily-6-free-half/anc/zf6_series.py`): **m(1, q², q) = −2q·h₁(q)**, with Hikami's h₁(q) = Σ_{n≥0} (−q; q)_{2n} qⁿ/(q; q²)²_{n+1} (his (12), as transcribed in the S18 report) and m in Hickerson–Mortenson's normalisation. With this and the S18 finding (the bracket of his (19) is 2𝔪(q₁²)), **Hikami's Theorem 1 (19) is the first form of Theorem 4.1 of Part VI (= Theorem 49 of v65), μ(½; τ) = R^{−1/4}𝔪(R²) − i·c·P^{−1/4}·m(1, P², P), at τ = −iπ/α** (R = q₁, P = q). The S18 report called (19) 'the nearest printed relative, not the same statement'; that compared it with Theorem 51. The draft of Part VI now says that Theorem 4.1 is Hikami's theorem in another notation, on the strength of the numerical identity. Not proved by us; no proof depends on it.

Please read from the page images of **K. Hikami, arXiv:math-ph/0604007** (local `papers/0604007.pdf`):

1. **(14)** as printed (the Lerch-type form of h₁, credited to Andrews–Berndt Entry 12.3.9). Is it, after rewriting, h₁(q) = −m(1, q², q)/(2q)? (In our notation m(1, q², q) = −(q/j(q; q²))·Σ_r (−1)^r q^{r(r+1)} q^r/(1 − q^{2r+1}).) If the printed form is a different Lambert series, the transcription is enough; I will compare.
2. **Theorem 1:** for which α is it stated (α > 0, or Re α > 0)? How is it proved, in one or two sentences (from Entries of the Lost Notebook and a known Mordell integral formula, or directly)?
3. Has the paper a **journal reference** (as printed on the arXiv page or in a later paper that cites it)? I will not put one into the bibliography from memory.
4. **Hickerson–Mortenson I**: the journal pages of the published version (Proc. London Math. Soc. (3) 109 (2014)), if they can be seen on a page; otherwise the bibliography keeps the arXiv number only.
6. The exact title of **Costin–Dunne–Saraeb, arXiv:2609.40276** as printed on its first page (`docs/library.md` has 'Resurgent rigidity of mock theta functions', the L30 report 'Resurgence and rigidity of mock theta functions'); until then the paper cites it by number only.
5. Optional: a printed source for the Lambert series φ(−q)² = 1 + 4Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}/(1 + qⁿ) (our (G); in the paper it is the case z = −1 of the partial fraction expansion of 1/j(z; q), so nothing depends on this).

What depends on it: the wording of the paragraph 'What is known' of Section 8 and of the introduction of Part VI, and the bibliography; no proof.


**Answer (31 Dec 2026, research session, Claude Opus 5.5; report `psi_star/literature/l31-readings-2026-12-31.md`, check `psi_star/literature/l31_checks/hikami14.py`; all quotations from page images):**

1. **(14), p. 3, as printed:** h₁(q) = ½·(−q)∞/(q)∞·Σ_{n∈ℤ}(−1)ⁿq^{n(n+2)}/(1 − q^{2n+1}), credited to "Ref. 3 as Entry 12.3.9 and Entry 12.2.1" (Ref. 3 = Andrews–Berndt, *Lost Notebook part I*). **This is exactly −m(1, q², q)/(2q)**: the same Lambert series, and (−q;q)∞/(q;q)∞ = 1/j(q; q²). (12) = (14) = −m(1, q², q)/(2q) to 1e-40 at three points. Your transcription of (12) is right (printed value 1 + 3q + 7q² + 14q³ + ⋯).
2. **Theorem 1 is stated "with ℜα > 0"** (q = e^{−α}, q₁ = e^{−π²/α}; h₁, h₂ "defined in (14) and (15)"). **Proof (Section 2): direct, by residues, without the Lost Notebook:** for α > 0 (then analytic continuation) he integrates π/sin(πz)·e^{−αz(z+2)}/(1 − e^{−α(2z+1)}) around the real axis; the residues give the Lerch sum of (14); on the two horizontal lines the Fourier expansion of 1/sin(πz) and a shift past the poles mπi/α − ½ give the Lambert series in q₁ and the Mordell integral times a partial theta series in q₁; the Jacobi triple product finishes. The Lost Notebook enters only through the equality of (12), (13) with (14), (15).
3. **Journal reference:** the arXiv page has no journal-ref field but gives the related DOI 10.1007/s11005-005-0039-1, which is **Lett. Math. Phys. 75 (2006), no. 1, 93–98** (Crossref). Printed so in Kang–Swisher, BKMS 54 (2017), p. 2162, [12] (seen; title there "Transformation formula of the second order mock theta functions"). Journal page itself not obtained (Springer); titles vary slightly (arXiv: "… of the "2nd" order mock theta function").
4. **Hickerson–Mortenson I: Proc. London Math. Soc. (3) 109 (2014), 382–422** (seen printed in L. Wang, JNT 229 (2021), p. 99, [34]; Crossref for DOI 10.1112/plms/pdu007 agrees, no. 2).
6. **Title of arXiv:2609.40276 (p. 1):** "Resurgent rigidity of mock theta functions: uniqueness and natural boundary crossing" (Costin, Dunne, Saraeb). The L30 report's "Resurgence and rigidity …" was my error, corrected there; the library row completed.
5. **(G):** true to 1e-40, **not located in print** (text searches of Andrews–Berndt I, II, Berndt's *Notebooks* III, Hickerson–Mortenson I and Yao 2022; weak, the formula layers are garbled). Nearest printed relative: Hikami's (15), with Σ q^{n(n+1)/2}/(1 + qⁿ) without the sign.
### L32 — **answered 31 Dec 2026 (below)** — (31 Dec 2026, 22:39 CET, Fable; paper `papers/mod4-fifth-order/`, stage 1). Page readings for the fifth-order mod-4 paper

Please read from the page images (formulas as printed, with page and number); 'look first' in the reports already in the repository. None of this is needed before stage 2 is written, but the introduction and Section 9 depend on all of it.

1. **L. Wang, J. Number Theory 229 (2021) 53–99** (local `1-s2.0-S0022314X21001657-main.pdf`; arXiv:2007.03664): the statements of the parity theorems for ψ₀, ψ₁, f₀, f₁ (in `docs/related-arithmetic.md` §4 they are cited as Thms 5.1, 5.3, 5.4 from a reading online): the exact conditions (60n − 1 = p^{4a+1}m²?), which coefficients of f₀, f₁ are covered, and the method in two sentences (which Hecke-type identities, which ring: ℤ[√15]?). Are the Hecke–Rogers sums for θ₄ψ₀ or (q)∞ψ₀/(−q)∞ printed there, and from where does he take them?
2. **Chen–Garvan, arXiv:2010.14315** (local `2010.14315v1.pdf`): one main theorem as printed, as a model of the shape (which functions, which class numbers); and the sentences of the conclusion that ask about Wang's parity results (verbatim, short). The published reference as printed somewhere (Adv. Math. 398 (2022), article number).
3. **G. E. Andrews, Trans. Amer. Math. Soc. 293 (1986) 113–134** (local `S0002-9947-1986-0814916-2.pdf`): the Hecke-type identities for ψ₀ and ψ₁ as printed (number, page). Are they (q)∞/(−q)∞ · ψ₀(q) = Σ … , i.e. the identities of Lemma P329 of v244 (see S19 item 3) after a change of summation variables? The Bailey pairs he uses for them, if stated.
4. **The relations of Ramanujan's last letter** that Lemma P311 (a) of v235 uses, stated from memory in `docs/addendum-v30.md` §1: ψ₀(q) − f₀(q) + 2 = χ₀(q²)? ψ₁(q) − f₁(q) = q·χ₁(q²)? and the two with F₀, F₁ (ψ₀(q) − F₀(q²) + 1 = q·H-type product, …). Please give them as printed in a source that can be cited: Watson, *The mock theta functions (2)*, Proc. London Math. Soc. 42 (1937), or Andrews–Garvan, Adv. Math. 73 (1989), or Andrews–Berndt, Lost Notebook Part V / the Gordon–McIntosh survey — whichever is in reach; with the definitions of χ₀, χ₁ used there. (This closes an open small item of `docs/open-questions.md`.)
5. **The tools of Lemma P330, as cited in v244 by Gemini Neon** (I have not seen the sources): (a) Hirzebruch–Zagier, Invent. Math. 36 (1976), Ch. 2, Theorem 2 (or Zagier, C. R. Acad. Sci. Paris 281 (1975)): the completion of Σ H(n)qⁿ, its formula (the constant 1/(16π√v) and the function β) and the group and multiplier; (b) Shimura, Ann. of Math. 97 (1973), Prop. 2.1: the transformation of θ(Mτ) on Γ₀(4M); (c) the statement used for 'regularised holomorphic projection at weight 2': Mertens, Res. Math. Sci. 1 (2014), Lemma 3.3 and Theorem 3.4; Imamoglu–Raum–Richter, Res. Math. Sci. 1 (2014), Prop. 3.2; Bringmann–Folsom–Ono–Rolen, *Harmonic Maass forms and mock modular forms*, Theorem 10.3 — which of them is in reach, the exact hypothesis (growth at the cusps), the coefficient formula, and what is said about weight 2 (quasimodular E₂ term). Do the citations of v244 (numbers of the propositions) agree with the pages?
6. **Bringmann–Lovejoy–Rolen, arXiv:1603.01783v3** (already read for the BLR papers): the definition of F₁(1, 1; q), F₃(1, 1; q) (their notation for k = 1) and the Hecke-type double sums they give for them, as printed — or a pointer to the report where this is already transcribed.

Papers that are not in reach: please say so; I will name them as not obtained.


**Answer (31 Dec 2026, research session, Claude Opus 5.5; two forks, integrated and re-read by the session on the images named in the report; report `psi_star/literature/l32-readings-2026-12-31.md`, checks `psi_star/literature/l32_checks/`, all exact as power series):**

1. **Wang, JNT 229 (2021), pp. 79–82.** Theorem 5.1: c(f₀; 2n + 1) odd ⇔ 120n + 59 = p^{4a+1}m²; c(f₁; 2n) likewise with 120n + 11 — only these indices; for c(f₀; 2n), c(f₁; 2n + 1) only lower bounds (5.5), (5.6), not stated as theorems. Theorems 5.3, 5.4: c(ψ₀; n) odd ⇔ 60n − 1 = p^{4a+1}m²; c(ψ₁; n) with 60n + 11. Theorem 5.5: c(F₀; n) = c(ψ₀; 2n), c(F₁; n) = c(ψ₁; 2n + 1). Method: f₀ ≡ G, f₁ ≡ H (mod 2) and Gordon's parity for f₀, f₁; for ψ₀, ψ₁ the Hecke-type series (5.10), (5.15), "Andrews [1]", reduced mod 2, completed squares, c(ψ₀; n) ≡ ½H_{ℤ[√15]}(6(60n − 1)) (5.13), a count of unit classes of elements of ℤ[√15] of given norm; Lemma 2.3 = Andrews–Dyson–Hickerson's Lemma 3; mod 2 only. (5.10) (p. 80, seen) is true; it is not Andrews's printed (6.3) but an equivalent correct form (j from −n to n − 1, no separate theta sum).
2. **Chen–Garvan, arXiv:2010.14315v1:** Theorem 3.2, p. 11 (verbatim in the report): N_A(n) odd ⇔ 8n − 1 = p^{4a+1}m²; N_A(n) ≡ 2 (mod 4) ⇔ 8n − 1 = p₁^{4a+1}p₂^{4b+1}m² with (p₁/p₂) = −1; "Remark. Wang [42, Theorem 3.1] proved (1) by a different method." Conclusion, pp. 37–38: "…the parity of these was determined very recently by Wang [42]. It would be interesting to determine whether the methods of this paper can be used to extend Wang's parity results to mod 4 results for other mock theta functions." Published: **Adv. Math. 398 (2022) 108235** (printed in Punia–Kumar arXiv:2610.18319v1 p. 31 [25]; Crossref, DOI 10.1016/j.aim.2022.108235).
3. **Andrews, Trans. AMS 293 (1986), Theorem 9, p. 125:** (6.3) 1 + 2ψ₀(q) = Σ(−1; q)ₙq^{C(n+1,2)} = (−q)∞/(q)∞(1 + 2Σ_{n≥1}(−1)ⁿq^{2n²+n} − 2Σ_{n≥1, |j|<n}(−1)^j q^{n(5n−1)/2−j(3j+1)/2}(1 − qⁿ)); (6.7) ψ₁ = (−q)∞/(q)∞ Σ_{n≥0, |j|≤n}(−1)^j q^{n(5n+3)/2−j(3j+1)/2}(1 − q^{2n+1}). **(6.7) is true; (6.3) is false as printed and true with q^{n²+n} for q^{2n²+n}** (checked independently by the session, to q^120; erratum 28: Lemma 7 (5.10), p. 123, has (−1)ⁿq^{−C(n,2)}(1 + qⁿ), the proof on p. 127 copies it as q^{C(n+1,2)}). **Lemma P329 is (6.3) corrected and (6.7) with θ₄ = (q)∞/(−q)∞ moved to the left:** for ψ₀ split (1 − qⁿ): the two parts are P329's terms at (r, s) = (−n, j) and (n, j), the range of j is the cone condition, r = 0 gives nothing; for ψ₁, (r, s) = (n, j) and (−n − 1, j), |j| ≤ n. Bailey pairs: Theorems 3, 4, (4.5), (4.7)–(4.8); ψ₀ from (2.4) with ρ₁ → ∞, ρ₂ = −1, a = 1, ψ₁ 'parallel' with a = q (whether v244's α-sequences are Andrews's Aₙ not checked term by term).
4. **Last letter: Watson, PLMS (2) 42 (1937), pp. 277–279** (also Andrews–Garvan 1989 (2.12)_R–(2.21)_R, pp. 244–245; L9). χ₀ as (A₀), p. 278 (two series forms), χ₁ p. 278; (B₀), (C₀), (D₀) p. 277, (B₁), (C₁), (D₁) p. 279; with F₀, F₁: **(D₀) ψ₀(q) − F₀(q²) + 1 = qψ(q²)H(q⁴), (D₁) ψ₁(q) − qF₁(q²) = ψ(q²)G(q⁴)**. **v235's ψ₀ − f₀ + 2 = χ₀(q²), ψ₁ − f₁ = qχ₁(q²) are not printed as such**: each is (C₀), resp. (C₁), at q → −q combined with (B₀), resp. (B₁), at q². All six to q^129. Citable also: Wang (5.22), (5.23) = (D₀), (D₁), and (5.24) χ₀ = 2F₀ − φ₀(−q), χ₁ = 2F₁ + q^{−1}φ₁(−q), from Andrews–Berndt *Lost Notebook V* Entries 3.4.4, 3.4.8, 3.4.9, 3.4.11 (true to q^299).
5. **The tools of Lemma P330:** (a) **Hirzebruch–Zagier, Invent. Math. 36 (1976), Theorem 2, p. 91, Corollary p. 92** (free GDZ scan): completion, constant (1/(16π), inside their β), Γ₀(4) and multiplier agree with v244; but the expansion a + b·v^{−1/2} 'at every cusp' is v244's inference, the theorem shows it at ∞. (b) Shimura 1973 Prop. 2.1: paywalled, not obtained (not verified); Zagier CRAS 1975 not found open. (c) **Two citations are wrong:** Imamoglu–Raum–Richter is **PNAS 111 (2014) 3961–3967**, not Res. Math. Sci.; their Prop. 3.2 is only 'π_hol fixes holomorphic forms'; the result needed is **Theorem 3.3** (with Definition 3.1, p. 4, seen; **in the published PNAS numbering Proposition 4 and Theorem 5**, as cited by Ortiz–Raum–Richter, arXiv:2606.04508v2 p. 5, seen — added later the same day), which at weight 2 gives only a quasimodular form (M̃₂(ρ)); v244 excludes the E₂ term by an argument of its own. **Mertens, Res. Math. Sci. 1 (2014) (arXiv:1305.5122v3):** Lemma 3.3 is about Appell–Lerch sums (p. 9, seen), there is a Remark 3.4 and no Theorem 3.4, and the paper does not use holomorphic projection; the relevant statement is Theorem 2.4 (pp. 5–6, Zagier's completion). (Numbering of the published version not seen; bot-walled.) Bringmann–Folsom–Ono–Rolen Theorem 10.3: paywalled, not obtained. Only the citations are affected, not the argument of Lemma P330.
6. **Bringmann–Lovejoy–Rolen (1.4), p. 2:** at k = 1 (H_n = 1), F₁(1, 1; q) = Σ(−1)ⁿq^{n(n+1)/2}(q)ₙ, F₃(1, 1; q) = Σ_{n≥1}(−1)ⁿq^{n(n+1)/2}(q)_{n−1}; Hecke-type sums Proposition 3.2, (3.8), p. 15 (transcribed in the report); at k = ℓ = 1 they agree with (1.4) to q^299 (also `psi_star/literature/check_blr_full.py`).

*Addendum 1 Jan 2027 (research session): BFOR obtained* (the book, uploaded by Mario; `papers/BringmannFolsomOnoRolen_HarmonicMaassForms_AMSColloq64_2017.pdf`, AMS Colloquium Publ. 64, 2017). I read Chapter 10, pp. 177–182, on images. It closes the one point left open in item 5 (c):
- **The book has no Theorem 10.3.** Its "10.3" is **Definition 10.3 (p. 180), the regularised holomorphic projection**, followed by **Proposition 10.4**. §10.3 is the section "Kronecker-type relations for mock modular forms" (Theorems 10.5, 10.6). So v244's "Theorem 10.3" should read "Definition 10.3 and Proposition 10.4".
- **Definition 10.1 (p. 178), the ordinary projection.** f real-analytic of integer weight k ≥ 2 on Γ₀(N). Hypotheses: (i) at every cusp, f(γⱼ⁻¹w)(dτ/dw)^{k/2} = c₀^{(j)} + O(Im(w)^{−ε}); (ii) c_f(n, v) = O(v^{2−k}) as v → 0 for n > 0. Then π_hol(f) = c₀ + Σ c(n)qⁿ with c(n) = (4πn)^{k−1}/(k−2)! ∫₀^∞ c_f(n, v)e^{−4πnv}v^{k−2}dv. **Proposition 10.2 (p. 178):** (i) π_hol(f) = f for f holomorphic; (ii) π_hol(f) ∈ M_k(Γ₀(N)) for k ≥ 4, and **∈ ℂE₂ ⊕ M₂(Γ₀(N)) for k = 2**. The sketch (p. 179) treats k = 2 by Hecke's trick.
- **Definition 10.3 (p. 180), the regularised projection.** At each cusp ρ there is a polynomial H_ρ with f|_kγ_ρ⁻¹(τ) − H_ρ(q⁻¹) = v^{−ε}, printed with "=" where O(v^{−ε}) is evidently meant (errata item 30). The coefficient condition is as in Definition 10.1. π^reg_hol(f) = H_{i∞}(q⁻¹) + Σ c(n)qⁿ, with c(n) = lim_{s→0} (4πn)^{k−1}/(k−2)! ∫₀^∞ c_f(n, v)e^{−4πnv}v^{k−2−s}dv. The book credits it to Mertens–Ono, Mathematika 62 (2016) 47–66, Prop. 3.4. **Proposition 10.4:** (i) π^reg_hol(f) = f for f holomorphic on ℍ; (ii) π^reg_hol(f) ∈ M^!_k(Γ₀(N)) for k ≥ 4, and ∈ E₂M^!₀(N) ⊕ M^!₂(Γ₀(N)) for k = 2; (iii) under the hypotheses of Definition 10.1 it equals π_hol(f).
- **For Lemma P330** the function has moderate growth at the cusps (a constant term plus a decaying term), so the ordinary projection is enough: Definition 10.1 and Proposition 10.2 (ii), weight 2 with the E₂ term. The regularised one is not needed.
- **The Mertens citation, probably placed in the wrong paper.** Mertens' *other* paper, *Eichler–Selberg type identities for mixed mock modular forms*, Adv. Math. 301 (2016) 359–382 (BFOR ref. [385]; local `papers/1404.5491.pdf`, arXiv v2, p. 7 read on the image), has **Definition 4.1** (the same projection, with half-integral k ≥ 2 allowed and a_f(n, y) = O(y^{1−k+ε})) and **Proposition 4.2** ((ii): quasimodular of weight 2 if k = 2). It credits these to Sturm's and IRR's "Proposition 3.2 and Theorem 3.3". That arXiv version has no Lemma 3.3 or Theorem 3.4 on projection either: Proposition 3.3 there is IRR's Prop. 3.2 on another mapping, and Definition 3.4 defines something else. The journal numbering was not seen.
- **Citation for v244 Step 2 / Lemma P330, suggested:** BFOR Definition 10.1 and Proposition 10.2; or Mertens, Adv. Math. 301 (2016), Definition 4.1 and Proposition 4.2 (arXiv numbering); IRR, PNAS 111 (2014), as already corrected under item 5 (c). The mathematics is unaffected.

### L33 — **answered 1 Jan 2027 (below)** — (31 Dec 2026, 23:21 CET, Fable; paper `papers/mod4-fifth-order/`, stages 2 to 4). Bailey's lemma and inversion; BLR's journal; class numbers of −pq modulo 4; Vignéras

Please read from the page images where a paper is in reach, and say which are not.

1. **Bailey pairs.** In the draft (Section 3) I cite, from memory, G. E. Andrews, *Multiple series Rogers–Ramanujan type identities*, Pacific J. Math. 114 (1984) 267–283 for three things: the definition of a Bailey pair relative to a (β_n = Σ_{r≤n} α_r/((q)_{n−r}(aq)_{n+r})), Bailey's lemma with two parameters ρ₁, ρ₂, and the inversion α_n = (1 − aq^{2n})Σ_{j≤n} (aq)_{n+j−1}(−1)^{n−j}q^{C(n−j,2)}β_j/(q)_{n−j} (v244 calls it '(2.2)' and the lemma 'Theorem 1'). Is the reference right (title, volume, pages), and where exactly are these three statements (number, page)? If that paper is not in reach: the same from Andrews's CBMS lectures (*q-Series: their development and application …*, 1986, Ch. 3) or from Andrews 1986 (Trans. AMS 293, his (2.4), (2.6), which the L32 report mentions) — any printed place is enough.
2. **Bringmann–Lovejoy–Rolen**, *On some special families of q-hypergeometric Maass forms* (arXiv:1603.01783): the journal reference as printed somewhere (the bibliography has only the arXiv number).
3. **For Section 8 (stage 4).** (a) A citable statement of the formula H(D₀f²) = h(−D₀)·Π_{q^a ‖ f} (1 + Σ_{k=1}^{a} q^{k−1}(q − (−D₀/q))) for D₀ > 3 squarefree, D₀ ≡ 3 (mod 4) (Hurwitz class number in terms of the class number of the fundamental discriminant), e.g. Cohen, *A Course in Computational Algebraic Number Theory*, or Cox, *Primes of the form x² + ny²* (Theorem 7.24 with the definition of H). (b) A citable statement of: for primes p ≡ 1, q ≡ 3 (mod 4), h(−pq) ≡ 0 (mod 4) if (p/q) = +1 and h(−pq) ≡ 2 (mod 4) if (p/q) = −1 (v235 cites 'Rédei's theorem (1934)' without a place; candidates: Rédei–Reichardt, J. reine angew. Math. 170 (1934); Conner–Hurrelbrink, *Class number parity*; Brown; Pizer; Hasse); and of 2^{ω(D₀)−1} | h(−D₀) (genus theory; Cox, Theorem 6.1 / Proposition 3.11?). I can prove (b) from genus theory by hand if no place is found, but a citation is better.
4. **For Section 5 (stage 3).** I intend to prove the class number relation as the Lean proof does (`lean/MockTheta/N72Vig15.lean`, `N72Law.lean`, `N72P330.lean`): θ₄(15τ)·Ĥ(τ) − N̂(τ)/120 is holomorphic and modular of weight 2 on Γ₀(240), where N̂ is a completed indefinite theta series of the lattice (y, x), Q = 15y² − x², with a linear factor (weight 2), cone c₁ = (0, 1), c₂ = ε·c₁. For the modularity of such a series the classical source is **M.-F. Vignéras, *Séries thêta des formes quadratiques indéfinies*, in: Modular functions of one variable VI, Lecture Notes in Math. 627 (1977), 227–239**: the main theorem as printed (hypotheses on the function p, the differential equation, the weight λ + n/2, the transformation under τ → −1/τ), if in reach. Also: is there a printed statement for signature (1, 1) with a **linear** factor and the completion by ∫ e^{−πu²}-type functions (weight 2), e.g. in Zwegers's thesis (Ch. 2 treats weight 1), Bringmann–Rolen–Zwegers, Westerholt-Raum (*Indefinite theta series on cones*), Funke–Kudla, Alexandrov–Banerjee–Manschot–Pioline, or Mertens (arXiv:1404.5491, the functions Λ_{s,t})? One citable statement of the weight-2 case is what I need; I will give the precise function when Section 5 is drafted.

What depends on it: citations only; the statements are tested and formalised.


**Answer (1 Jan 2027, research session, Claude Opus 5.5).** Everything below was seen on page images. The full record is `psi_star/literature/l33-readings-2027-01-01.md`; checks are in `psi_star/literature/l33_checks/`.

1. **Andrews, Pacific J. Math. 114 (1984), no. 2, 267–283: the reference is right.** The local PDF, pp. 267–273, 278, 282–283, gives:
   - **The pair:** (2.3), p. 270, inside "BAILEY'S LEMMA" (unnumbered). The name "Bailey pair" is introduced on p. 278.
   - **Bailey's lemma with ρ₁, ρ₂:** (2.3) ⇒ (2.4), p. 270. This is the *finite* form, with N (factors 1/((q)_{N−n}(aq)_{N+n}) and (aq/ρ₁ρ₂)_{N−n}). (2.5), (2.6) give the new pair.
   - **The inversion:** (4.1), p. 278, exactly your formula. Andrews cites it as [7, p. 8, Lemma 3] = Andrews, *Connection coefficient problems and partitions*, Proc. Symp. Pure Math. 34 (1979) 1–24.
   - **v244's labels are wrong:**
     - (2.2) is the definition (a; q)ₙ = (a; q)_∞/(aqⁿ; q)_∞, p. 269. It is still worth citing, because it gives (aq)₋₁ = 1/(1 − a), which your inversion uses at r = j = 0.
     - "Theorem 1" (2.7), p. 270, is the k-fold iterate of the lemma, with q^{−N}; its case k = 1 is the lemma, by (2.8), p. 271.
   - **Your eq:bl is not printed in An84.** An84 has the N = ∞ version only in words ("(2.4) with N → ∞", p. 273) and as Theorem 2 (3.1), which is another limit. The N = ∞ form with ρ₁, ρ₂ is printed in **Andrews–Berndt, *Ramanujan's Lost Notebook, Part II* (2009), §5.2, (5.2.1) and (5.2.2), p. 97** (local), citing Bailey, Proc. London Math. Soc. (2) 50 (1948/49) 1–10, eq. (3.1). Your eq:bl is (5.2.2) with ρ₂ → ∞.
   - **Andrews 1986** (Trans. AMS 293), pp. 114–115, has the same material: notation (2.1), (2.2); "BAILEY'S LEMMA" (2.3)–(2.6) as a pair-to-pair statement; the inversion as **(2.7), p. 115**.
   - **Suggested citation:** the pair and the finite lemma from [An84, (2.3), (2.4)], the inversion from [An84, (4.1)] or [An86, (2.7)], and eq:bl from [LN II, (5.2.2)].
   - **Checked numerically** (`bailey_inversion.py`): (4.1) inverts (2.3); (2.4) holds for N ≤ 5; (5.2.2) and your eq:bl hold for two pairs, to 10⁻³⁷.
2. **Bringmann–Lovejoy–Rolen: Int. Math. Res. Not. IMRN 2018, no. 18, 5537–5561** (DOI 10.1093/imrn/rnx057). Seen printed in Bringmann–Craig–Nazaroglu, arXiv:2409.17818v2, p. 37, ref. [11]; the same in arXiv:1903.00457 and in Lovejoy's draft (ref. [10]).
3. **Class numbers.** One local paper covers (a), (b) and (c): **Chen–Garvan, arXiv:2010.14315** (Adv. Math. 398 (2022) 108235), pp. 6–7.
   - **(a) (2.1), p. 6:** "H(n) = (2h(D)/ω(D)) Σ_{d|f} μ(d)(D/d)σ₁(f/d), if n = −Df², where −D is a fundamental discriminant". They cite it as "see for example [43]" = Williams, Res. Math. Sci. 5 (2018), Paper 25.
     - With ω = 2 for D₀ > 3 and multiplicativity in f (they say so in the proof of Lemma 2.4, p. 7), the local factor is σ₁(qᵃ) − (−D₀/q)σ₁(q^{a−1}) = 1 + Σ_{k=1}^a q^{k−1}(q − (−D₀/q)), i.e. your formula.
     - Alternative: Le, arXiv:2604.21157, Proposition 3.3, (3.4), p. 10 (with L(0, χ) = h for D₀ > 3).
   - **(c) Theorem 2.1, p. 6:** "if n is square-free, n > 3 and n ≡ 3 (mod 4), then H(n) = h(−n) = 2^{t−1}k, where t is the number of distinct prime factors of n and k is the number of classes in each genus". They credit "Proposition 3.11, Corollary 3.14 and Theorem 3.15 in [Cox]". Cox itself was not seen.
   - **(b) Theorem 2.3 (2), p. 7:** for n ≡ 3 (mod 4) squarefree, "3H(n) ≡ 2 (mod 4) if and only if n = p₁p₂ is a product of two primes which satisfy (p₁/p₂) = −1". They credit Pizer, J. Number Theory 8 (1976) 184–192, Propositions 3 and 4, and "as pointed out by Pizer [p. 189], (2) is also due to Hasse", Math. Nachr. 46 (1970) 61–70.
     - For n = pq with p ≡ 1, q ≡ 3 (mod 4), (p/q) = (q/p) and h is even by (c), so this is exactly your statement.
     - Modern form of Rédei–Reichardt: Wang, arXiv:1508.06552, Theorem 2.6, p. 7 (4-rank = t − 1 − rank of the Rédei matrix); the derivation is in the report.
   - **Not obtained:** Rédei–Reichardt and Rédei, Crelle 170, 171 (1934); Pizer 1976 (Elsevier open archive, but it blocks scripts; Mario could download it); Cox and Cohen (books).
   - **Checked numerically:** (a) 780 of 780 cases, (b) 504 of 504, (c) 608 of 608.
4. **Vignéras.**
   - **LNM 627 (1977) 227–239:** paywalled, not obtained.
   - **Her own open summary** states the theorem: Séminaire Delange–Pisot–Poitou 17 (1975/76), exp. no. 20, pp. 20-01/20-02 (Numdam; local `papers/Vigneras_SDPP_1975-76_exp20.pdf`).
     - p ∈ P_λ means: p·e^{−2πq}, D(X)(…) and R(X)(…) lie in L² ∩ L¹ for D, R of degree ≤ 2; and **(E − λ)p = (Δ/4π)p**, with E the Euler operator and Δ the Laplacian of q = ½(Σ_{i≤a} x_i² − Σ_{i>a} x_i²).
     - Then θ(τ) = Σ_{X∈L} v^{−λ/2}p(X√v)e^{2πiτq(X)} is modular, non-holomorphic, of weight **λ + n/2**, level N, character (Δ/·).
     - τ → −1/τ appears only as the proof step (2): F̂(X, τ) = (−i)^{(q−p)/2}τ^{−k/2}F(X, −1/τ).
   - **Restatement with characteristics and the explicit S-law:** Alexandrov–Banerjee–Manschot–Pioline, arXiv:1606.05495, **Theorem 2.1, (2.1)–(2.4), p. 5**, with condition [B⁻¹(∂, ∂) + 2πx∂]Φ = 2πλΦ; note their convention q^{−½Q}. A second restatement is Westerholt-Raum, arXiv:1608.08874, Theorem 1.1, p. 7.
   - **The weight-2 case for signature (1,1) with a linear factor is not printed as a theorem anywhere we found.** The searches covered Zwegers's thesis, Mertens 1404.5491, Bringmann–Kane, Williams 1711.10519, Bringmann–Rolen–Zwegers 1506.07833 and Chen–Garvan; the class-number papers use holomorphic projection. Two routes are citable:
     - **(A) Vignéras/ABMP with λ = 1, n = 2, and the kernel written out.** Exact sympy check, Q = 15y² − x², linear factor B(w, X) with w = (4, 15) (the fork's choice from the Lean files; please compare with your function):
       - B(w, X)·E(B(c₁, X)/√(−Q(c₁))) alone fails the equation, because B(c₁, w) = −30 ≠ 0;
       - adding (15/π)·exp(−πB(c₁, X)²/(−Q(c₁))) makes it exact;
       - for c₂ = (1, 4), B(c₂, w) = 0, so no correction is needed. This matches `n72_vCorr2` = 0 and the factor 15 in `n72_vCorr1`.
     - **(B) Zwegers's thesis:** Definition 2.1 (pp. 26–27) and Proposition 2.7 (2), (3), (7) (p. 32), then the z-derivative at the torsion point, which has weight 1 + 1 = 2. Both c_i lie in C_Q, so ϑ is real-analytic in z.
   - **Recommendation:** cite Vignéras (LNM, with the SDPP note as the open source) plus ABMP Theorem 2.1, and state the kernel with its one-line check of the equation.


**Addendum (1 Jan 2027, Pizer supplied by Mario, local `papers/Pizer_JNT8_1976.pdf`, all 9 pages read from the images).** A. Pizer, *On the 2-part of the class number of imaginary quadratic number fields*, J. Number Theory 8 (1976) 184–192.
- **For 3(b), cite Pizer, Proposition 4, (13), (14), p. 189.** The statement reads: "If p and q are distinct primes both ≥ 5, we have the following relations for h(−pq): … p ≡ 1(4), q ≡ 3(4) and (p/q) = +1 ⇒ h(−pq) ≡ 0(4), (13); p ≡ 1(4), q ≡ 3(4) and (p/q) = −1 ⇒ h(−pq) ≡ 2(4), (14)". This is exactly your statement.
- **The case q = 3** is Proposition 3, (7), (8), p. 188: "p ≡ 1(12) ⇒ h(−3p) ≡ 0(4); p ≡ 5(12) ⇒ h(−3p) ≡ 2(4)". For p ≡ 1 (mod 4), (p/3) = +1 exactly when p ≡ 1 (mod 12), so together the two propositions cover every q ≡ 3 (mod 4).
- **How they are proved:** by type-number formulas for Eichler orders in quaternion algebras (his [7, Theorem B], restated on pp. 185–187). The proofs on p. 189 name the formulas T used.
- **Hasse:** the Remark on p. 189 says "The results (13) and (14) are contained in Hasse's paper [6]". His [6] (p. 192) is H. Hasse, *Über die Teilbarkeit durch 2³ der Klassenzahl imaginärquadratischer Zahlkörper mit genau zwei verschiedenen Diskriminantenprimteilern*, J. Reine Angew. Math. 241 (1970). Chen–Garvan [27] cite instead a Hasse paper in Math. Nachr. 46 (1970) 61–70, with a slightly different title ("der quadratischen Zahlkörper"). These may be two papers; neither was seen.
- **Rédei–Reichardt:** Pizer's [8] is Rédei–Reichardt, J. Reine Angew. Math. 170 (1934) 69–74, cited only for the three-prime case (Proposition 6).
- **Suggested citation for 3(b):** [Pizer, Propositions 3 (7), (8) and 4 (13), (14)], optionally with [Chen–Garvan, Theorem 2.3 (2)].
### L34 — **answered 1 Jan 2027 (below)** — (1 Jan 2027, 11:06 CET, Fable; paper `papers/mod4-fifth-order/`, stage 3). Bibliographic data and two statements for Sections 5 and 6

Small; nothing in the proofs depends on it.

1. **Bibliographic data that are in the draft from memory** — please confirm or correct from a printed place (first page or a reference list): (a) F. Hirzebruch, D. Zagier, *Intersection numbers of curves on Hilbert modular surfaces and modular forms of Nebentypus*, Invent. Math. 36 (1976), 57–113; (b) S. Alexandrov, S. Banerjee, J. Manschot, B. Pioline, arXiv:1606.05495: title (*Indefinite theta series and generalized error functions*?) and journal; (c) M. Westerholt-Raum, arXiv:1608.08874: title (*Indefinite theta series on cones*?) and journal; (d) M.-F. Vignéras, Lecture Notes in Math. 627 (1977), 227–239, and the Séminaire Delange–Pisot–Poitou exposé: title and year as printed; (e) Mertens, Adv. Math. 301 (2016): the pages; (f) Imamoglu–Raum–Richter: title as printed.
2. **Vignéras's theorem, the fine print.** In Proposition 5.4 I use it for the two lattices L₁ = ℤ² and L₂ = {y even} with Q = 15y² − x² (Gram matrices diag(−2, 30) and diag(−2, 120)) and state: Θ_L(γτ) = χ_L(d)(cτ + d)^{λ+1}Θ_L(τ) for γ ∈ Γ₀(N_L), N_L the level (60 and 240), χ_L the quadratic character of the discriminant ((60/·) and (240/·)). From the summary (pp. 20-01/20-02) or from ABMP Theorem 2.1 / Westerholt-Raum Theorem 1.1: how are 'niveau N' and 'caractère (Δ/·)' defined there (is N the level of the quadratic form in the usual sense, N·A⁻¹ even integral; is Δ = (−1)^{n/2}·det A), and is the theorem stated for q integral on L or for even lattices only? (Our forms are even: Q = ½·B with B(X, X) ∈ 2ℤ.) The law itself is tested numerically and proved in Lean; I only want the statement of the paper to match the printed one.
3. **Genus theory for all fundamental discriminants.** Lemma 6.1 uses: if the fundamental discriminant −d₀ < 0 has t distinct prime divisors (2 included), then 2^{t−1} | h(−d₀). Chen–Garvan's Theorem 2.1 states it for squarefree n ≡ 3 (mod 4) only and refers to Cox, Proposition 3.11, Corollary 3.14, Theorem 3.15. Is there a printed statement in reach that covers even discriminants as well (Cox, Theorem 6.1 or Proposition 3.11; V. Y. Wang's arXiv:1508.06552, p. 4, 'the 2-rank is t − 1 by genus theory'; any textbook)?
4. Does Chen–Garvan's (2.1) cover every fundamental discriminant (also −4m), as I use it in (6.1) for even d₀? (My check confirms the formula numerically for 1933 pairs (d₀, f), even d₀ included.)

**Answer (research session, 1 Jan 2027).** Full report: `psi_star/literature/l34-readings-2027-01-01.md`; check `psi_star/literature/l34_checks/l34_check.py` + log. Everything quoted below was read on page images unless marked otherwise.

**1. Bibliographic data.**
- (a) **Hirzebruch–Zagier: correct.** The first page (GDZ scan, `papers/HirzebruchZagier_InventMath36_1976.pdf`, PDF p. 2) prints "Inventiones math. 36, 57 – 113 (1976)" and the title *Intersection Numbers of Curves on Hilbert Modular Surfaces and Modular Forms of Nebentypus*, by F. Hirzebruch and D. Zagier (both Bonn). The last page is 113 (PDF p. 58).
- (b) **ABMP:** the title *Indefinite theta series and generalized error functions* is correct (arXiv v3, p. 1). Journal: **Selecta Math. (N.S.) 24 (2018), no. 5, 3927–3972**, DOI 10.1007/s00029-018-0444-9. This is printed in Males–Mono–Rolen, arXiv:2101.04991 (Forum Math. 33 (2021)), ref. [2], p. 9. Crossref and the arXiv journal-ref agree. The journal version itself was not seen.
- (c) **Westerholt-Raum:** arXiv v2 (16 Jan 2017), p. 1 prints *Indefinite Theta Series on Cones*. v1 (Aug 2016) was titled *Indefinite Theta Series on Tetrahedral Cones* (arXiv abstract page), which is how ABMP v3 ref. [39] (p. 32) cites it. **No journal version found:** the arXiv record has no journal-ref or DOI, and a Crossref title search returns nothing. Cite as the arXiv:1608.08874 preprint (2016), titled as in v2.
- (d) **Vignéras:**
  - *Séminaire note.* The Numdam cover prints "*Séries thêta des formes quadratiques indéfinies*, Séminaire Delange-Pisot-Poitou. Théorie des nombres, tome 17, n° 1 (1975-1976), exp. n° 20, p. 1-3". The header of p. 20-01 prints "Séminaire DELANGE-PISOT-POITOU (Théorie des nombres) 17e année, 1975/76, n° 20, 3 p.", with the talk date "1er mars 1976". The last page prints "Texte reçu le 6 décembre 1976". Westerholt-Raum's reference list (p. 18) gives the imprint as "Fasc. 1, Exp. No. 20. Secrétariat Math., Paris, 1977". Suggested form: *Sém. Delange–Pisot–Poitou (Théorie des nombres) 17 (1975/76), fasc. 1, exp. no. 20, 3 pp.*
  - *Lecture Notes paper.* The title is the same, *Séries thêta des formes quadratiques indéfinies*, in *Modular Functions of One Variable VI*, Lecture Notes in Math. 627, Springer, Berlin–Heidelberg, 1977, pp. 227–239, DOI 10.1007/BFb0065303. Source: Crossref. ABMP ref. [37], p. 32, prints "Springer Lecture Notes, 627:227 – 239, 1977". The chapter itself is paywalled and not obtained, and the editors are not verified. Your [Vi] and [Vi2] match.
  - Aside: the Séminaire note's own bibliography [1] announces the long version as "Lecture Note Anvers n° 5 (à paraître)".
- (e) **Mertens, Adv. Math. 301 (2016): pp. 359–382,** DOI 10.1016/j.aim.2016.06.016. This is printed in Le, arXiv:2604.21157, ref. [15], p. 21. Crossref and the arXiv journal-ref agree.
- (f) **Imamoğlu–Raum–Richter:** the title is *Holomorphic projections and Ramanujan's mock theta functions*.
  - The arXiv v2 title page prints it in capitals.
  - PNAS 111 (2014), **no. 11**, 3961–3967, DOI 10.1073/pnas.1311621111. Source: Crossref, and PMC3964039's citation metadata (which gives the same title).
  - The printed PNAS PDF was not obtained (the PMC PDF is behind a bot wall). Your [IRR] matches; "no. 11" can be added.

**2. Vignéras's theorem, the fine print.**
- **What the Séminaire note says** (pp. 20-01, 20-02):
  - Setup: "Soit L un réseau de ℝⁿ, et q : L → ℤ une forme quadratique entière sur L. On définit comme en [2] le symbole de Legendre (c/d), le triplet (n/2, N, (Δ/·)), où N est le niveau de q et Δ son discriminant." **The note does not define N or Δ itself.** It refers to [2] = Vignéras, "Méthodes analytiques", *Conférences sur les formes quadratiques* [1976, Kingston], which was not seen and not obtained.
  - Definition of "modulaire, de poids k/2, de niveau N, de caractère (Δ/·)": (a) for every γ ∈ SL₂(ℤ) with c ≡ 0 (mod N), f(γτ) = (Δ/d) v(γ)(cτ + d)^{k/2} f(τ). Here v(γ) = 1 if k is even, and v(γ) = (c/d)(−4/d)^{−n/2} if k is odd. (b) is a finiteness condition at the cusps. f is not assumed holomorphic.
  - P_λ: the functions with 1° (integrability) and 2° (E − λ)p = (Δ/4π)p, where Δ = Σ_{i≤a}∂ᵢ² − Σ_{i>a}∂ᵢ² in coordinates with q(X) = ½[Σ_{i≤a}xᵢ² − Σ_{i>a}xᵢ²].
  - THÉORÈME: for q : L → ℤ of triplet (n/2, N, (Δ/·)) and every p ∈ P_λ, θ(τ) = Σ_{X∈L} v^{−λ/2} p(X√v) [corrected 1 Jan 2027 under L35: first written here as p(X/√v), a misreading; the page, seen at 900 dpi, has p(X√v)] exp(2iπτq(X)) is a non-holomorphic modular form "de poids λ + (n/2), de niveau N, de caractère (Δ/·)".
- **Integral or even?** The bilinear form is ⟨X, Y⟩ = q(X + Y) − q(X) − q(Y) (p. 20-02), so ⟨X, X⟩ = 2q(X). The hypothesis "q integral on L" is therefore exactly "L is even for ⟨ , ⟩", which is your situation (Q = ½B, B(X, X) ∈ 2ℤ).
- **Shape of the law.** For n = 2 the weight is λ + 1, so k = 2λ + 2 is even and v = 1. The printed law then reads Θ(γτ) = (Δ/d)(cτ + d)^{λ+1} Θ(τ) for γ ∈ Γ₀(N). This is the shape of your Proposition 5.4.
- **ABMP Theorem 2.1 (p. 5) and Westerholt-Raum Theorem 1.1 (p. 7) define no level and no character.** Both are vector-valued statements for the full group.
  - ABMP uses Q(x) = B(x, x) (no ½), integer-valued. The lattice may be odd; this is handled by a characteristic vector p with Q(k) + B(k, p) ∈ 2ℤ. The condition is (2.3), [B⁻¹(∂ₓ, ∂ₓ) + 2πx∂ₓ]Φ = 2πλΦ, and the transformation law is (2.4), with (−iτ)^{λ+n/2}/√|Λ*/Λ|. Note ABMP's sign convention: a negative-definite Q gives the convergent series (footnote 1, p. 1).
  - Westerholt-Raum §§1.4–1.6 (pp. 6–7) assume L "integral" (the term is not defined further on pp. 5–7). The condition is (1.6), Δh/4π = (E − k₀)h, and the conclusion is a real-analytic Jacobi form of weight k₀ + (d⁺ + d⁻)/2, index L, type ρ_L. He cites the Séminaire note ([Vig77], p. 18), not LNM 627.
- **Your N and Δ under the usual convention.** The usual definitions are: N is the least N with N·A⁻¹ even (A the Gram matrix of B), and Δ = (−1)^{n/2} det A.
  - diag(−2, 30): A⁻¹ = diag(−½, 1/30), so N = 60 and Δ = 60.
  - diag(−2, 120): N = 240 and Δ = 240.

  This matches your 60, 240, (60/·) and (240/·). **But this is the usual convention, not a definition I saw printed in Vignéras**: the note defers to [2]. Suggested wording: "[Vi2, p. 20-01], with N the level and Δ = (−1)^{n/2} det A the discriminant of the even lattice (the note refers to [2] for these definitions)". I found no printed local source for the scalar Γ₀(N) form with these definitions; I can search for one on request.

**3. Genus theory for every imaginary fundamental discriminant.** V. Y. Wang, arXiv:1508.06552v3, §2, pp. 4–5, states it for every quadratic field, even discriminants included: "Recall that for any quadratic number field K with discriminant Δ_K … and t (finite) ramified primes, we have a unique factorization Δ_K = p₁* ⋯ p_t* into t pairwise coprime prime (power) discriminants pᵢ* (defined so that 2* ∈ {+8, −8, −4} and p* = (−1)^{(p−1)/2}p ≡ 1 (mod 4) for odd primes p). By Gauss' principal genus theorem, the 2-ranks of the narrow and wide class groups are simply d₂Cl⁺(K) = t − 1 and d₂Cl(K) = t − 1 − [Δ_K > 0 and pᵢ* < 0 for some i]". For Δ_K < 0 the indicator is 0, so d₂Cl(K) = t − 1 and hence 2^{t−1} | h(Δ_K). Here t counts the ramified primes, 2 included. Cox was not obtained (not in the library), so Cox Theorem 6.1 and Proposition 3.11 were not seen. Check: all 911 fundamental D < 0 with |D| ≤ 3000 (302 of them even) satisfy 2^{t−1} | h(D).

**4. Chen–Garvan (2.1) covers every fundamental discriminant.** The statement, p. 6: "H(n) = 2h(D)/ω(D) Σ_{d|f} μ(d)(D/d)σ₁(f/d), if n = −Df², where −D is a fundamental discriminant, h(D) is the class number of ℚ(√D), … ω(D) is the number of units in the ring of integers of ℚ(√D)". It cites [43], with no restriction on the parity of the discriminant.
- **Wording slip.** Since n > 0, the formula forces D < 0, with ℚ(√D) imaginary. So the intended fundamental discriminant is D itself, and "−D is a fundamental discriminant" should be read as "D". (2.2), H(−D) = 2h(D)/ω(D), confirms this reading. This is cosmetic, not an erratum worth an email, and it is not entered in `docs/errata.md`.
- **Check:** all 750 n ≤ 1500 with n ≡ 0, 3 (mod 4) (251 of them with even D) agree exactly, with H(n) counted from reduced forms with the weights ½ and ⅓.

### L35 — **answered 1 Jan 2027 (below)** — (1 Jan 2027, 15:11 CET, Fable; paper `papers/mod4-fifth-order/`, Section 5). Vignéras's theorem: one reading and one printed source

Small; no proof depends on it (the law of Proposition 5.4 is proved in Lean without the theorem and tested numerically).

1. **One character on the page.** The two reports transcribe the theta series of the Séminaire note (p. 20-02) differently: `l33-readings` has p(X√v), `l34-readings` has p(X/√v). Which is printed? The paper uses p(X√v) (with v^{−λ/2} in front); this is the form that the numerical test confirms (relative error 10⁻²² for three matrices of Γ₀(240)).
2. **A printed source for the scalar law, if one is in reach** (you offered to look). Wanted: for an even lattice of even rank n with Gram matrix A, level N (least N with N·A⁻¹ even) and Δ = (−1)^{n/2} det A, a theta series with a kernel as in Vignéras's theorem — or the component at 0 of a vector-valued form for the Weil representation — transforms under Γ₀(N) with the character (Δ/d). Look first in what the library has (the texts that ABMP and Westerholt-Raum cite for the Weil representation). The paper now says that the two definitions are 'the usual ones and not quoted'; with a printed place it would cite that instead.
3. **V. Y. Wang, arXiv:1508.06552**: is there a journal version (for the bibliography)? The paper cites Section 2 of the preprint for the 2-rank t − 1.

**Answer (research session, 1 Jan 2027).** Report: `psi_star/literature/l35-readings-2027-01-01.md`. All statements below were read on page images.

**1. The printed form is p(X√v), as in `l33-readings` and the paper; my `l34-readings` transcription p(X/√v) was a misreading.**
- At 900 dpi, p. 20-02 (1) shows "θ(τ) = Σ_{X∈L} v^{−λ/2} p(X√v) exp(2iπτq(X)), τ = u + iv, v > 0". The mark between X and v is the hook of the radical, whose bar covers v; there is no slash.
- The same form is printed by Stopple (Acta Arith. 72 (1995)): the theta kernel in Theorem 1 (p. 306) is Q(𝔩, v) = ∏ⱼ (vʲ)^{−λⱼ/2} pⱼ((lU)ʲ√vʲ), and the one-variable function on p. 305 is 𝓗_m(τ, x) = v^{(t−ε(m))/2} 𝓗_m(x√v) exp(πiq(x)u).
- The L34 answer and `l34-readings` are corrected in place, with a note.

**2. A printed source for the scalar law.**

What I found, best first:
- **(a) Schoeneberg, Math. Ann. 116 (1939) 511–523 (local, `papers/Schoeneberg1939_MathAnn116_511.pdf`), (16), p. 519.** This is the scalar Γ₀(N) law with exactly your N and Δ, but only for *positive-definite* forms, with a spherical harmonic P_k.
  - The setting (p. 512): 𝔄 = (a_ik) is the integral matrix of a positive-definite form in 2r variables, D = |a_ik|, with a_ii ≡ 0 (mod 2) ("Die Voraussetzung a_ii ≡ 0 (mod 2) muß nötigenfalls durch Multiplikation mit 2 erreicht werden").
  - The level (p. 514): N = D/K, where K = gcd(A₁₁/2, …, A_{2r,2r}/2, A_ik) and the A_ik are the (2r − 1)-rowed minors. Then N·𝔄⁻¹ = adj(𝔄)/K is integral with even diagonal, and no smaller multiple is. **So Schoeneberg's N is your "least N with N·A⁻¹ even".**
  - The series is (10), p. 515: ϑ(τ; 𝔥, 𝔄, P_k) = Σ_{𝔫 ≡ 𝔥 (mod N)} P_k(𝔫) e^{2πiτ·½𝔄(𝔫,𝔫)/N²}. For 𝔥 = 0, substituting 𝔫 = N𝔪 gives N^k Σ_𝔪 P_k(𝔪) e^{πiτ𝔄(𝔪,𝔪)}, i.e. the ordinary theta series with P_k.
  - The law, (16), p. 519: "Für jede Modulsubstitution (a, b; c, d) mit c ≡ 0 (mod N) ist: ϑ((aτ+b)/(cτ+d); 𝔥, 𝔄, P_k)/(cτ+d)^{r+k} = χ(d) e^{2πi ab·½𝔄(𝔥,𝔥)/N²} ϑ(τ; a𝔥, 𝔄, P_k)". For 𝔥 = 0 this is ϑ(γτ) = χ(d)(cτ+d)^{r+k}ϑ(τ).
  - The character (p. 519): χ(n) = ((−1)^r D/n) for (n, D) = 1, n > 0, and χ(n) = (−1)^r χ(−n) for n < 0. With n = 2r this is **(Δ/d), Δ = (−1)^{n/2} det A**. It comes out of the Gauss sum S(d) (pp. 518–519: "S(d) = ((−1)^r D/p_d)"). The derivation of (15)/(16) itself starts from the theta inversion for the positive-definite form (pp. 512–515).
  - The Berichtigung (Math. Ann. 116, p. 780) changes nothing in (15) or (16) (already read under L12).
  - Zhu (below, Remark 7.3) calls Schoeneberg (16) the first explicit formula for ρ_L(A, 1)_{w,v} with N | c.
- **(b) X.-J. Zhu, arXiv:2512.15334v1 (local): Theorem 7.2, p. 42.** This is the same law in Weil-representation form, again for positive-definite lattices.
  - The statement: "Let L = (L, B) be a positive definite even integral lattice of rank n … Q(x) = ½B(x, x). Let A = (a b; c d) ∈ SL₂(ℤ) with N | c > 0, where N is the level of L. Then for w, v ∈ L♯/L we have ρ_L(A, 1)_{w,v} = δ_{aw,v} · μ_G(a, c) · e(abQ(w))". μ_G is given by (1.6), p. 3; for 2 ∤ a it is ((−sgn(a)c)/|a|)^n (D/a) e(n·sgn(a)(1 − a)/8), and for 2 | a it is (a/D).
  - The level, p. 3 (Theorem 1.1) and p. 10: "the least positive integer such that N·G⁻¹ is even integral".
  - The component at 0 is μ_G(a, c), written in terms of a and c, not (Δ/d). Remark 7.3 says that the equivalence with Schoeneberg's and Cohen–Strömberg's forms "is not very obvious". It also names Cohen–Strömberg, *Modular Forms: A Classical Approach*, GSM 179, Theorem 14.3.11, which is not local and not obtained. It further notes that Richter's results "on symplectic theta series associated with possibly indefinite lattices can also be applied to obtain a formula for ρ_L(A, 1)_{w,v}".
- **(c) Indefinite, with a Vignéras kernel: Stopple, *Theta series for indefinite quadratic forms over real number fields*, Acta Arith. 72 (1995) 299–309** (free ICM scan, now `papers/Stopple_ActaArith72_1995.pdf`, read in full).
  - Theorem 1, p. 306: "Suppose the functions p_j satisfy the differential equation (3.6) (E − λ_j)p_j(x) = Δp_j(x)/(4π), and also (4.1) p_j(x^j) exp(−πq(x^j)) ∈ L²(ℝ^{2k}) … Then θ(τ, 𝔯) = Σ_{𝔩∈𝔏+𝔯} Q(𝔩, v) exp(πi tr(τq(𝔩))) is an automorphic form of weight (…, λ_j + k, …). **The level and character are as in Eichler [2]**. (See also Walling [8] for details on the character at dyadic primes.)"
  - Stopple's normalisation (p. 300): q(𝔳) = ⟨𝔳, 𝔳⟩, with exp(πiτq), i.e. q = 2Q in yours.
  - The proof is a summary: Eichler's derivation from (2.1) and (2.3).
- **(d) Eichler, *On theta functions of real algebraic number fields*, Acta Arith. 33 (1977) 269–292** (free ICM scan, now `papers/Eichler_ActaArith33_1977.pdf`; §§1–4, pp. 269–279, read).
  - Eichler assumes q "totally positive" (p. 270) and P a spherical harmonic.
  - The level is Lemma 2, p. 273: 𝔫(𝔏) = N(𝔏)⁻¹N(𝔏̃)⁻¹𝔡⁻², with N(𝔏) = ½(g.c.d. q(𝔵)), "mind the factor ½". Over ℚ, with q = 2Q and N(𝔏) = 1, this gives 2/gcd_{𝔏̃} q = your N; for diag(−2, 30) it gives 60.
  - Theorem 1, p. 278, is the law (9) for γ ∈ 𝔫(𝔏) with the character "a Gaussian sum w(δ) = i^{−mn/2}/(n(γ)^{m/2}√Φ) Σ_{𝔵∈𝔏/δ𝔏} e^{πi tr(δ⁻¹q(𝔵))} … It is quadratic character modulo the level and is equal to 1 if the discriminant of 𝔏 is a square in k". On p. 277 he says only that it "can be evaluated by well known means".
  - **No explicit (Δ/d).**
- **Not obtained:**
  - O. K. Richter, *Theta functions of indefinite quadratic forms over real number fields*, Proc. AMS 128 (2000) 701–708, DOI 10.1090/S0002-9939-99-05619-1. The AMS "Verifying your connection" challenge blocks it, even in the real browser through the bridge. Judging by its title and Zhu's remark, this is the most likely printed indefinite statement with an explicit character. If Mario downloads it into `papers/` by hand, I'll read it.
  - Cohen–Strömberg Theorem 14.3.11 (book).

**Suggestion for the paper.** Cite Schoeneberg (16) (with the definitions of N on p. 514 and χ on p. 519) for the level and the character (Δ/d) in the positive-definite case, and Stopple's Theorem 1 with Eichler's Theorem 1 for the indefinite case with a Vignéras kernel (character "a quadratic character modulo the level", given as a Gauss sum). The explicit identification (Δ/d) for an indefinite lattice then remains "the usual one". Nothing within reach prints it for the indefinite case, unless Richter does.

**3. Wang: J. Number Theory 160 (2016) 492–515,** DOI 10.1016/j.jnt.2015.09.022, with the same title, *On Hilbert 2-class fields and 2-towers of imaginary quadratic number fields*. Source: Crossref, and the arXiv journal-ref "J. Number Theory 160 (2016), 492--515". The v3 comment reads "incorporated final referee suggestions and corrections". The JNT PDF was not obtained (ScienceDirect bot wall), so the section number in the journal version is not verified. In v3 it is §2, pp. 4–5.

**Addendum (1 Jan 2027): Richter, supplied by Mario.** O. K. Richter, *Theta functions of indefinite quadratic forms over real number fields*, Proc. Amer. Math. Soc. 128 (2000), no. 3, 701–708 (electronically published 27 Sep 1999). It is filed as `papers/Richter_PAMS128_2000.pdf` and all 8 pages were read on the images. **This is the printed indefinite source with the explicit character.**
- **Level, p. 703.** This is word for word the paper's definition. "Let Q be a symmetric n × n matrix defining the quadratic form Q[x] = ᵗxQx … If Q has entries in 𝔒_K and diagonal entries which are divisible by 2, we say that Q is of level N (N ∈ 𝔒_K) whenever the following two conditions are satisfied: a) The matrix NQ⁻¹ has entries in 𝔒_K, and 2 divides the diagonal entries of NQ⁻¹. b) For any M ∈ 𝔒_K, N divides M whenever MQ⁻¹ has entries in 𝔒_K and 2 divides the diagonal entries of MQ⁻¹." Richter's Q is your Gram matrix A of B (Q[x] = B(x, x) = 2·your Q).
- **The series, Definition 1, (3), p. 704.** The series is of Siegel type, with majorants R_j (R_jQ^{(j)−1}R_j = Q^{(j)}, p. 703). For K = ℚ and u = v = 0 it is Θ_Q(z) = y^{q/2} Σ_{λ∈𝔍ⁿ} exp{πi[Q[λ]x + iR[λ]y]}, where (p, q) is the signature. **The kernel is the Siegel majorant Gaussian, not a Vignéras kernel.**
- **The law, (8), p. 706, and the conclusion, p. 707.** For (α β; γ δ) ∈ Γ₀(𝔍²δ_K N) the law is Θ_Q(M∘z, M(u; v)) = χ(M, Q) 𝒩(γz + δ)^{(p−q)/2} Θ_Q(z, (u; v)). "Thus, Θ_Q … is a (nonanalytic) Hilbert modular form on Γ₀(𝔍²δ_K N) of weight (p − q)/2." For K = ℚ and 𝔍 = ℤ we have δ_K = 1, so the group is **Γ₀(N)**.
- **The character, Theorem 2, (9)–(10), p. 707.** The character is evaluated via Stark's theorem (Theorem 1, p. 702) for δ ≫ 0 a first-degree prime of norm d (d an odd prime): χ = ε_d^{−n}((dδ⁻¹2γ)ⁿ det(Q)/δ). For n even, (13), p. 708, reads **"χ((α β; γ δ), Q) = ((−1)^{n/2} det(Q)/δ)"**, i.e. (Δ/d) with Δ = (−1)^{n/2} det A.
- **Other values of δ.** Other δ are reduced to this case by (11), p. 707, which says χ(M(1 t; 0 1)) = χ(M): δ may be replaced by γt + δ. Hecke's theorem then supplies a prime in the progression. For ℚ this gives χ(M) = (Δ/p) for a prime p ≡ d (mod c).
- **My remark, not printed there.** This equals (Δ/d) because N | c and (Δ/·) is periodic mod N. For your lattices, (60/·) has period 60 and (240/·) has period 60 | 240.
- **Suggestion.** For the level and the character (Δ/d) of an indefinite even lattice, cite Richter, p. 703 (definition of level), Theorem 2 and (13), p. 708. His series uses the Siegel majorant kernel. Vignéras's kernel enters only through the statement of [Vi2], which defers its N and Δ to her [2]. So Richter gives the printed character for the same lattice and group, and Vignéras gives the weight and the kernel.
- Richter's references [2] and [8] are exactly Eichler 1977 and Stopple 1995, the two indefinite sources named above.

## Done

- L8 (23 Dec 2026): answered under the request above.
- L7 (23 Dec 2026): answered under the request above.
- L5 (23 Dec 2026): answered under the request above (AKP and GIS both read).
- L4 (23 Dec 2026): answered under the request above.
- L3 (23 Dec 2026): answered under the request above.
- L2 (23 Dec 2026): answered under the request above.
- L1 (23 Dec 2026): answered under the request above.
- L6 (23 Dec 2026): answered under the request above.
