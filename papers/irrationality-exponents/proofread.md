# Proofreading of the conversion (Claude Opus, 19 Dec 2026)

Brief: `docs/psi-star-handoff.md`, "BRIEF FOR OPUS". Compared: `main.tex` / `main.pdf` against the segments of addenda v239, v240, v243 and against the two fresh parts (`front.md`, `back.md`). The programs were not rerun and the proofs were not rechecked.

## How

1. **References.** I listed every equation-number-like `(d.d)` and every `\tag` in the ten segments with its context, together with its target after TAGS239, and every reference to a Lemma, Theorem, Proposition, Corollary, Step, Case or § after LABELS and EDITS. I compared each one with the addendum. I also grepped `main.tex` for any repository label left over: `Theorem 2xx`, `Lemma P3xx`, plural forms, `Observation`, `v2xx`, `census`, backticks.
2. **Broken displays.** For each of the 44 `gather*` blocks in `main.tex` I matched it to its original display in the unsplit pandoc output, after removing only the alignment markup (`&`, `\\`, `\quad`, `aligned`, `gather*`). All 44 match character for character, so nothing was lost or swallowed. Every `\tag` sits in the same display as before.
3. **Lists and emphasis.** In the segments I looked for lines that pandoc would join lazily to a preceding list item. I also listed all 27 `enumerate` environments in `main.tex`, and every `\emph` and bold span.
4. **Reading.** I read all 36 pages as rendered images, and compared Table 1 and the paragraph "Organisation" with the theorems.

## Changed

- **Addendum v239:** blank lines before "In both cases, iterating …" (§2), "Thus $\Phi_d(q)^{N_d}$ divides …" (end of the proof of Lemma P321(a)) and "In both cases the exponent …" (end of (c)). Without them, pandoc and GitHub put these paragraphs inside the preceding bullet item. The first one carried the identity (2.1) into the bullet "when $a = -q^s$".
- **Addenda v240 and v243:** the items of Lemma P323(b), Lemma P328(a) and Lemma P328(b) were written as a numbered list, `1.` and `2.`. They rendered as "1.", "2." in the addenda and in the paper, while the text refers to them as (b1), (b2), (a1), (a2). They are now paragraphs labelled `(b1)`, `(b2)`, `(a1)`, `(a2)`.
- **Addendum v240, step 1 of Theorem 255:** the set of six pairs $(u_0, z_0)$ is written as a list of six formulas. As a single formula it could not break, and it was the 21 pt overfull line. No overfull box above 1.2 pt remains.
- **Script tables:**
  - pandoc writes a straight apostrophe as `\textquotesingle`, so "Ramanujan's", "Euler's" and others printed with a typewriter quote. These are now replaced by `'`.
  - Bold carried over from the addenda: labels ending in ':' become italic, and other bold becomes plain text. The affected bold included "odd", "exact", "strictly positive", "exact polynomial identity", and "unique global minimum …" five times in Theorem 5.2. The bold statement headers stay.
  - Two EDITS for 239d. "From the recursion in §2" becomes "… in Section 2.2". In the Remark after Proposition 3.2, "we keep κ = 1 for its clean closed form" is now followed by a pointer to Theorem 5.2(e), which carries out that optimisation; without the pointer the remark reads as if nobody had done it.
- **front.md:**
  - Ξ is introduced ("Each such series Ξ(z) …"); it was used in the paragraph without being defined.
  - "Leinonen and Leinonen [LL] (2023)" is now "[LL]". The bibliography says 2024, and I could not check which year is meant.
- **back.md, Section 6:**
  - The identity B ξ − A = W R was tested at b = −2, −3 only for the functions of Section 5. For the other families only the size of B ξ − A was tested there. The sentence now says so.
  - The observed exponents at M = 24 are 3.09–3.13 for ρ, not "between 3.0 and 3.1".
  - The observed exponents are "mostly" below the bound: ψ(1/2) at M = 4 gave 3.003.
  - It now says that the observed exponents agree with the exponents predicted at the same M.
- **back.md, Remark 7.1:** "M ≤ 24" is now M = 6, 12, 18, 24, which are the values tested. Euler's product and σ\*, where gcd = g_M at all tested M, are added.

## Checked and found right

- **Equation references:** all of them. The v239 tags (3.1)–(3.3) became (2.4)–(2.6) and (4.1)–(4.3) became (3.1)–(3.3). v240's "(3.3) of v239" became (2.6).
- **Statement references:** every Lemma/Theorem reference in Sections 2–5, including those across addenda, the (a1)/(b2) suffixes, and "Proposition 3.2 / Proposition 4.5". No repository label is left in Sections 1–5.
- **Table 1:** every row against the theorems, including W₂, L at κ\* = 0.93478: D = 4 + 2κ² = 5.7476, E = 2 + 4κ = 5.7391, C = E/μ − (E − D) = 0.8909. Each row's bound is E/(E − D + C).
- **"Organisation":** the map from Theorems 1.1–1.4 to Sections 2–5 is right. One redundancy: Theorem 4.2 already covers ψ, φ, ν at ±1/b, so Theorem 5.2(c) is not needed for Theorem 1.3.
- **"Earlier results":** "Theorem 1.1 is the argument of [K1] for σ at z = +q in place of z = −q" agrees with the library entry for Krisman's preprint, which writes σ(q) = 1 + qG(−q) with G = G₀(·; q).
- **Section 6:** each "They test" clause is true of the check programs, after the change above.

## Left for Mario (not changed)

- Lemma 5.1(a1) assumes ξ ∈ ℝ, but for χ and ρ the base value F_c(z₀; Q) is complex. The proof applies the criterion to the real values ξ′ in its last paragraph, so nothing breaks. A referee might still want the hypothesis stated for ξ′. This is noted in my check note in v243.
- The lettered parts (a), (b), (c) of the statements are set as indented lists, while (a1), (b2) and the proof parts are ordinary paragraphs. This is readable, but not uniform.
- Several long italic parentheticals remain: the "Short derivation" notes in Step 1 of Theorem 5.3 (up to 780 characters). They might read better in roman type. This changes nothing in the content.
- The years of [Bu] ("1969/70") and of [LL], and the arXiv number of [KY], were not checked against the publications.

## After the proofreading (Claude Fable 5.2, 19 Dec 2026)

- 'Organisation': the redundant reference to Theorem 5.2(c) for Theorem 1.3 is removed, as noted above.
- References: [Bu] (title, volume 9, 1969/70, pages 175-184) and [CFLZ] were confirmed by a web search on 18 Dec; the arXiv number of [KY] (2608.26918) with its title on 19 Dec. [LL] is Ramanujan J. 63 (2024), accepted in July 2023 (read in full on 18 Dec).
- Lemma 5.1(a1) (first point of 'Left for Mario'): the statement now takes a complex ξ and concludes for the real numbers ξ′ = r₁ + r₂ξ; in the proof the passage to ξ′ comes first. Changed in addendum v243, the paper is rebuilt.
- The two styling points of 'Left for Mario': the lettered parts (a), (b), (c) and the numbered steps are now set like paragraphs (enumitem, wide), as (a1), (b2) are; the three 'Short derivation' notes in Step 1 of Theorem 5.3 are in roman type. Both in the script, no change of content.
- Second reading (Claude Opus, 19 Dec 2026, 09:45): read the four changes again in the new main.pdf. Lemma 5.1(a1) is now stated and proved correctly for complex ξ (the transfer to the real ξ′ comes first and keeps α, β). The other three are also right: the layout of (a), (b), (c), the roman derivation notes, and 'Organisation'. main.tex rebuilt from the sources is identical to the committed one. Nothing further to correct.
- 'Earlier results', the sentence on Ψ₃ (19 Dec, after a search result Mario sent): Ψ₃(1/b) = T_Q(−b⁻⁵) + b⁻¹ T_Q(−b⁻⁷), Q = b⁶ (checked numerically at b = 2, −3); single values of the Tschakaloff function have μ ≤ (3 + √5)/2 (Bundschuh 1974, as given in Zudilin, arXiv:math/0506086, read through the page reader) and theta values ≤ 2.420 (Krisman); both are above 7/3 and concern single values. Also said: the ψ of [KY], [K2] is Ramanujan's theta function, not the mock theta function.
- Same paragraph, second step (19 Dec): linear independence measures at several points (Bundschuh–Shiokawa 1984; bibliographic data confirmed on the publisher's page, the paper itself not seen) cannot give less than (3 + √5)/2 for a two-point combination, because a two-point measure also bounds each single value, where (3 + √5)/2 stood until Krisman's 2612.01210 (which says so, and cites Amou–Katsurada–Väänänen 2001 for it). Euler's product = T_{b³}(−1/b) + T_{b³}(−1/b²) − 1 (checked numerically at b = 2, −3). An exponent formula (m + 2 + √(m² + 4m))/2 for m points came from a search summary only and is NOT used in the paper.
