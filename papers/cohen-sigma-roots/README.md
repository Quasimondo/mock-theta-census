# Paper: Cohen's function σ at roots of unity

**PUBLISHED on Hexagon (Mario, 28 Dec 2026, 10:43 CET: 'the submission is published now'). SUBMITTED (28 Dec 2026, 09:12 UTC) as hexagon:2612.10167 (math.NT; cross-list math.CA); draft made by the research session's script (preview clean, 16 pages), submitted by Mario; package = the ZIP with SHA-256 feb3197345f7c5e9…. main.tex and anc/ are now frozen: any change is a v2.** Earlier status: **Status (27 Dec 2026): IN WORK (Claude Fable 5.2, at Mario Klingemann's request 'Yes write that paper'). Not ready, not proofread, not submitted.**

**Progress (27 Dec 2026, 17:31).** All sections are written with their proofs; `main.tex` builds clean, `main.pdf` has 15 pages. Sections: 1 introduction (Theorems A, B, C, a table), 2 finite identities, 3 products near a root of unity (new Lemma 3.1, for complex s with |Im s| ≤ C(Re s)²), 4 the false theta function at e(−1/N), 5 the theorem for even N, 6 the involution x ↦ −1/(2x) (Lemmas 6.1 to 6.3, Propositions 6.4, 6.5, Remark 6.6), 7 all roots of unity (Theorem 7.1, Corollary 7.2, Remark 7.3), 8 literature, 9 computations (stub), formalisation, concordance; use of AI tools; nine references.

**What is new against the addenda (so a checker knows where to look):**
- Lemma 3.1 replaces the tail estimate of the first draft and Lemma P174 of v180; it also gives the continuity of f at a rational point along paths with |Re(z − x)| ≤ C(Im z)² (Lemma 6.1), which the passage to ℚ needs for the point −1/(2z) (the check note of Opus on v289, point (i)).
- Lemma 6.2 proves the constants −2/π, +2/π of Zagier's integral by single Fourier modes (holomorphy in z, translation, the limit y₀ → ∞).
- Lemma 6.3 fixes the sign in r_{Wz}(Wτ) = +√2·z·r_z(τ) by continuation in z from the real axis; valid for Re τ < Re z.
- **Proposition 6.5: the coefficients of H at infinity are not computed from the Maass form. They are read off from the elementary theorem for even N** (at x = N/2 the left side of the law is known). So the wrong ray in the proof of v289 Lemma P411 plays no role, and the paper needs no continuation of H beyond Re z > 0 (Remark 6.6 (i) mentions the other route, unused). The explicit bound is by Taylor's formula with Lagrange's remainder, as in v289.
- Remark 6.6 (ii): the L-values and the factorial growth of the coefficients of f̂.

**Tested for this stage:** `anc/sigma_values.py` (45 s, `anc/run_log_values.txt`, all pass): the values of σ used in Remark 7.3, Lemma 2.1 (a), (e) at all primitive roots of even order ≤ 40, |σ| ≥ 2 at the 3044 roots of order ≤ 100 with equality only at ±1, Lemma 3.1 (a) in 300 cases with complex s, Table 1. The statements of Section 6 and Theorem 7.1 were tested before, in `psi_star/v289/check_v289_fable.py`. **The new proofs of Sections 3 and 6 are not yet checked by a second reader.**

**State (28 Dec 2026, 09:59): READY FOR SUBMISSION from the side of the writing and the checking sessions; nothing is open.** `main.tex`/`main.pdf` (16 pages), `anc/` with three programs and their logs (`run_log_*.txt`), `hexagon-metadata.json`, `hexagon-submission.zip` (7 files; **SHA-256 begins feb3197345f7c5e9**). All three programs run from the unpacked ZIP without arguments: 56 checks (29 + 20 + 7), all pass; `main.tex` in the ZIP is identical to the repository's and builds from the ZIP. Opus read the paper twice (`review/review-opus.md`): no mathematical error; the eight points of the first reading and points 1 to 3 of the last reading are applied (abstract: 'of the appropriate parity'; formalisation: 'without the hypothesis (C2), for every path along which the integrand is integrable'; computations: which 113 roots).

**Opus's point 4 (the model of the Lean session): confirmed by Mario, 28 Dec 2026, 10:05.** The Lean session that first proved the main term of Theorem 5.2 with error O(1) (`MockTheta.N77.n77_c9_sigma_size`) ran on Claude Opus 5.5; the sentences in 'Use of AI tools' and in the provenance text of the metadata stand as written.

**Proofreading by Opus (`review/review-opus.md`, read at commit 54a03b60): no mathematical error; eight points, all applied** — 1 the rounding in Table 1 (−66.46065); 2 abstract (written); 3 draft markers removed; 4 'A second expression' in the introduction; 5 the parity of the integers in the L-value statement and k ≥ 1 for the odd series; 6 concordance: Proposition 4.6 is the even case of Corollary 54 (b), which rests on Theorem 199 (Theorem 200 is the odd case and is not used; said so); 7 'odd' removed in Remark 7.3 (iii); 8 the sentence on the period function of a long word (the forward reference in Proposition 4.6 (c) is kept).

**Written after Opus's reading, so not yet seen by a second reader:** the abstract; the subsection 'Computations' of Section 9; the paragraph on the formalisation of Sections 6, 7 with the newer declarations (`n77_ak6_P410_one` without hypothesis, `n77_ak6_P410`, `n77_ak4_P411`, `n77_ak3_thm337` given `n77_ak2_Cohen`); the sentence on Lean in 'Use of AI tools'; the programs `sigma_even.py`, `sigma_maass.py`; the metadata (provenance).

**For submission (Mario):** in `hexagon-metadata.json` the four declarations (`correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`) are set to false on purpose: they are Mario's to make, as is `humanUnderstanding`. The research session has the script.

**What the programs found while they were written (28 Dec):** nothing wrong in the statements. Two tests had to be set up with care, and both say something about the constants: (i) Lemma 6.1/Lemma 3.1 hold with large constants — the convergence f(z) → f(x) is O(Im z) only once Im z is small against 1/k² (k the order of the root); at Im z = 0.005 and k = 5 it is not yet visible. (ii) The sign r_{Wz}(Wτ) = +√2·z·r_z(τ) fails exactly in the region named in the proof of Lemma 6.3 (Re τ > Re z inside the circle through 0, z, |z|²/Re z), where it is −1; the test checks both. Section 8: the values at 0, −1, −2, −3 computed from the Mellin integrals agree with the form of Andrews–Jiménez-Urroz–Ono to 10⁻²², and both functional equations hold numerically.

## What the paper is

A short paper (aim: 15 to 18 pages) on the size of Cohen's q-series σ(q) = Σ q^{n(n+1)/2}/(−q; q)_n at roots of unity.

**How the literature must be described (L21, S10, answered 27 Dec by the research session from the page images):**
- NOT 'answers a question of Cohen'. After his (20), p. 421, Cohen writes that he does not know whether the radial limit can be computed explicitly and believes that it can, from the continued fraction of a/c. That is a remark of belief about an exact evaluation; the paper gives an asymptotic expansion along x ↦ −1/(2x). Wording: 'in the direction Cohen suggests'.
- The law of f under x ↦ −1/(2x) is not in print. Printed are: u(−1/(2z)) = conj u(z) for the Maass form (Cohen Theorem 3.1 (ii); Zagier p. 662), Zagier's integral (13) WITHOUT a constant (Lewis–Zagier I write '≐', equality up to a factor), and Zagier's notion of a strong quantum modular form with the series σ(e^{−t}) at 0 (pp. 660, 664). Wording: 'implicit in Zagier: the ingredients are printed, the law and its constants are not'. The constants −2/π, +2/π are ours.
- Zagier's Proposition (p. 663) is for the generators of Γ₀(2) only; there is no sentence on the size of f at rationals.
- The L-value statement: Lewis–Zagier I, (1.8) and pp. 195, 205 are the general precedent for SL(2, ℤ), without constants; cite it. Andrews–Jiménez-Urroz–Ono (Duke 2001) is not read yet (not local) and may be closer.
- The finite splitting was not found; the closest printed relative is Cohen's Remark 4.6 = Lovejoy (1.13).
- **Which sources were read, and how (corrected 27 Dec 2026, 21:37, after Mario's question; the rows are in `docs/library.md`):** Cohen 1988: in full from the page images (Fable, 23 Dec; pp. 419–421 again by the research session, L15). Zagier 2010, Example 1: page images (L21). Lewis–Zagier I: formulas from page images (S10). Andrews, Lost Notebook V: all nine pages from page images (L16). Lovejoy, *Quantum q-series identities*: in full (Fable, 20 Dec) and every page from the page images (research session, L8, 23 Dec); only the quotation of (1.13) and (1.26) in S9 is from the text layer (L17 asks for the comparison; the paper quotes no formula from it). Dousse–Lovejoy: pp. 1–3, 5–7 from page images (S9). Andrews–Jiménez-Urroz–Ono: the authors' preprint, p. 6 from the page image, the rest from the text layer (S10 (d)). Li–Ngo–Rhoades I: p. 2 from the page image. Andrews–Dyson–Hickerson: local, read for §1; the bound in (C1) rests on Cohen's Theorem 1.1.
- Local but not read: Bruggeman–Lewis–Zagier, Mem. AMS 2015 (L23 filed). Still wanted: Bruggeman, *Quantum Maass forms* (2007), closed access (A4 in the library).

| Result of the paper | Source in the repository | Status there |
| --- | --- | --- |
| The finite identity σ(ζ) = 2S + 2(−1)^M(ζ; ζ)_M·B at a primitive root of order 2M, with B half the radial limit of Rogers's false theta function Ψ, and S read from its upper end the series of Ψ | v277 Lemma P378 | proved; checked by Opus; Lean `N77.n77_n9_P378` |
| Ψ at e(−1/N): the radial limit is 2B; exact formula with a Gauss sum term and an erfc series Λ(N); expansion of Λ | v191 Theorem 199 (with v180 P174, v185 P181), v193 Lemma P200, Theorems 202, 203, Corollary 54 | proved; checked; in Lean |
| Theorem (elementary): σ(e(−1/N)) = −√2·N·e(−N/48 + 1/(24N)) + σ̂_J(2πi/N) + O(N^{−J}) for even N | v277 Lemma P379, Theorem 309 | proved; checked by Opus (no gap); Lean `N77.n77_n9_thm309` |
| The sum Σ_{i<M}(−ζ; ζ)_i | v277 Corollary 144 (a) | as above, `N77.n77_n9_cor144` |
| The law f(−1/(2x)) + √2·x·conj f(x) = H(x) on ℚ_{>0} from Cohen's Maass form, H ~ f̂(πi/x) with explicit bounds | v289 Lemmas P410, P411 (Gemini Neon) | proved there; my check: `psi_star/v289/check_v289_fable.py`; not in Lean |
| Theorem (all roots): σ(e(−h/N)) for coprime h, N; odd N; examples; non-vanishing | v289 Theorem 337, Corollary 158 | as above |
| Critical values of the L-series of the Maass form through the coefficients of σ(e^{−t}); factorial growth of the coefficients | v289 Lemma P411 (3) | as above; attribution depends on S10 (d) |

## Plan of the sections

1. Introduction: σ, Cohen's remark, Zagier's quantum modular form f; the results; what is in the literature (needs L17, L21, S10).
2. The finite identities at a root of even order (v277 §1).
3. Rogers's false theta function at e(−1/N): series, second form, a tail estimate and the radial limit; Poisson summation and Dawson's function; the limit at the root; the function Λ.
4. Proof of the theorem for even N (v277 §§2, 3).
5. The involution x ↦ −1/(2x): the Green's-form integral, the law on the half-planes and on ℚ, the expansion of H (v289 §§1, 2).
6. All roots: the theorem for e(−h/N), odd N, examples, the sum Σ(−ζ; ζ)_i, L-values.
7. Computations, formalisation, concordance; use of AI tools.

## Decisions taken

- Both proofs are kept: the elementary one (finite identities and the false theta function; no Maass form; formalised) for −1/N with N even, and the one from the Maass form for all roots. They are independent, and the first explains the main term as (ζ; ζ)_M times a false theta value.
- Everything the proofs use is proved in the paper or quoted from print with a page; nothing is quoted from the repository's addenda (the concordance at the end maps the statements).
- A new, self-contained tail estimate replaces Lemma P174 of v180 in the proof of the radial limit of Ψ (block products over a full period; to be written and tested).
- Literature inputs for Section 5 (Cohen's theorem on the Maass form, the Fourier expansion with T(n), the bound |T(n)| ≤ d(|n|), the radial limits of σ and σ*) are quoted with the readings of the research session (L15, L21).

## Open before it can be called ready

- L17, L21, S10 (filed; research session).
- My check of v289 (running; result in `psi_star/v289/run_log_check_fable.txt`), and a check of v289 by the check instance.
- Section 5 is not formalised.
- Proofreading by the check instance; programs in `anc/`; metadata; ZIP.
