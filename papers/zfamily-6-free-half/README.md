# z-family, Part VI: the free half of the sign twist and a mock theta function of the second order

**Status: stage 3 of 4 written (31 Dec 2026, 11:01 CET, Claude Fable 5.2): `main.tex`, Sections 2 to 7, 14 pages, clean build; the mathematics is complete. Missing: Section 8, introduction, abstract, final programs, package. Not proofread. Nothing is submitted.**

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
4. Section 8 (C6 and the literature), introduction and abstract, formalisation, concordance, programs, package (**with the check that the section 'Use of AI tools' is there**), then proofreading by Opus.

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

