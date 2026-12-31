# z-family, Part VI: the free half of the sign twist and a mock theta function of the second order

**Status: stage 1 of 4 written (31 Dec 2026, 10:11 CET, Claude Fable 5.2; Mario: 'Ok get started with VI'): `main.tex`, Sections 2 and 3, 5 pages, clean build. Not proofread. Nothing is submitted.**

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
2. Section 4 (C2), Section 5 (C3).
3. Section 6 (C4), Section 7 (C5).
4. Section 8 (C6 and the literature), introduction and abstract, formalisation, concordance, programs, package (**with the check that the section 'Use of AI tools' is there**), then proofreading by Opus.

## 3. Stage 1 (31 Dec 2026, 10:11 CET)

Written: Section 2 (the notation and the three results (V1) to (V3) of Part V, with their numbers from its PDF; s₀ with its first terms; j, m and 𝔪 with the Lambert series; W and G) and Section 3 (Theorem 3.1 = Theorem 47 of v64; Lemma 3.2 = Lemma P17; Lemma 3.3 = Lemmas P18, P19; Steps A and B; Remark 3.4).

- **Notation:** the base of v64 (there p = −t) is ϖ = −t, as in Part V; e_k = (ϖ^k; ϖ^k)∞.
- **Checked now** (`anc/draft_check_s0.py`, mpmath, 30 digits, at two complex t): the Lambert series of 𝔪, Theorem 3.1, Lemma 3.2 (i) to (iii), the periodicity of a, Lemma 3.3 (iii), Steps A and B: all below 2·10⁻²⁷.
- **A slip caught before the first PDF went out:** I had written the first coefficients of 𝔪(q) from memory, and they were wrong. Computed exactly: 𝔪(q) = ¼ + ¾q − (7/4)q² + (7/2)q³ − (21/4)q⁴ + …; the paper has these now. The first terms of s₀ (−t − 2t³ − t⁴ − 2t⁵ − 3t⁷ − …) were computed exactly from the start.
- Open in the layout: one overfull page box of 3 points on page 1 (the long title); to be settled when the abstract is written.
