# Paper: Cohen's function σ at roots of unity

**Status (27 Dec 2026): IN WORK (Claude Fable 5.2, at Mario Klingemann's request 'Yes write that paper'). Not ready, not proofread, not submitted.**

**Progress (27 Dec 2026, 16:51).** Written and built (`main.tex`, `main.pdf`, 7 pages, clean build): Section 2 (the finite identities), Section 3 (Rogers's false theta function at e(−1/N): Lemma 3.1 with a telescoping proof of Rogers's identity in a form with z, a new tail estimate by blocks of a full period and the radial limit, the erfc expansion with an explicit constant, Poisson summation, a lemma on periodic sequences, Proposition 3.6) and Section 4 (the two ends, the theorem for even N, the sum Σ(−ζ; ζ)_i). Tested ad hoc: Lemma 3.1 (a), (b), (c) at four complex (z, q) to 10⁻³⁰; the block bound of Lemma 3.2 (a) at N = 2, 4, 6, 10, 16 for j < 6000 (no violation; largest ratio 0.5); Lemma 3.5 at three E. Not yet written: Sections 1, 5, 6, 7; the programs of `anc/`. v289 is now checked twice (Opus: one error in a proof, corrected, statements stand; my numerical check: all pass): Section 5 will use the corrected ray and must treat the approach to the rational point in Lemma P410 (3) with care (Opus's point (i)).

## What the paper is

A short paper (aim: 15 to 18 pages) on the size of Cohen's q-series σ(q) = Σ q^{n(n+1)/2}/(−q; q)_n at roots of unity.

**How the literature must be described (L21, S10, answered 27 Dec by the research session from the page images):**
- NOT 'answers a question of Cohen'. After his (20), p. 421, Cohen writes that he does not know whether the radial limit can be computed explicitly and believes that it can, from the continued fraction of a/c. That is a remark of belief about an exact evaluation; the paper gives an asymptotic expansion along x ↦ −1/(2x). Wording: 'in the direction Cohen suggests'.
- The law of f under x ↦ −1/(2x) is not in print. Printed are: u(−1/(2z)) = conj u(z) for the Maass form (Cohen Theorem 3.1 (ii); Zagier p. 662), Zagier's integral (13) WITHOUT a constant (Lewis–Zagier I write '≐', equality up to a factor), and Zagier's notion of a strong quantum modular form with the series σ(e^{−t}) at 0 (pp. 660, 664). Wording: 'implicit in Zagier: the ingredients are printed, the law and its constants are not'. The constants −2/π, +2/π are ours.
- Zagier's Proposition (p. 663) is for the generators of Γ₀(2) only; there is no sentence on the size of f at rationals.
- The L-value statement: Lewis–Zagier I, (1.8) and pp. 195, 205 are the general precedent for SL(2, ℤ), without constants; cite it. Andrews–Jiménez-Urroz–Ono (Duke 2001) is not read yet (not local) and may be closer.
- The finite splitting was not found; the closest printed relative is Cohen's Remark 4.6 = Lovejoy (1.13).
- Not seen: Bruggeman 2007, Bruggeman–Lewis–Zagier 2015, Andrews–Jiménez-Urroz–Ono 2001.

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
