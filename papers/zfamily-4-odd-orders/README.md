# A two-variable family containing the fifth-order mock theta functions, IV: roots of unity of odd order

**Status: stages 1 and 2 of 4 written (30 Dec 2026, 09:36 CET, Claude Fable 5.2): `main.tex` with Sections 2 to 9, 14 pages, clean build; draft, not proofread.**

Mario, 30 Dec 2026: 'Part IV'; scope chosen by him from four options: **'Odd orders'** (the other two things Part I promised for a later part, bounds uniform in z and the roots e^{2πih/k} with a fixed numerator, are left for later parts, as is the family inside the disc at an angle).

Parts I to III: hexagon:2612.07757, hexagon:2612.09360, hexagon:2612.11533 (`papers/zfamily-1-exact-formula/`, `-2-modular-group/`, `-3-other-side/`).

## 0. What the paper is about

F(z; q) = Σ zⁿq^{n(n+1)/2}(−q; q)ₙ with |z| = 1, and q → ζ = e^{2πih/m} along the radius, q = ζe^{−t}, t → 0⁺. Part I treated q = e^{2πi/X} itself with X even and growing (the volume rule). Here the root is fixed and of odd order. The story, as in §7 of the announcement `docs/draft-zfamily-v10.md` (Theorems 7 to 10 there) with the odd part of its §8:

- at odd order m the function grows like t^{−1/2}e^{R(α)/(m²t)} exactly when z^m is within a₀ = 0.10737 of a turn from 1, with an explicit finite amplitude 𝔤·A; R + i·Vol is one saddle value;
- where it is bounded, the limit is F_{[m]}(z; ζ)/(1 − 2z^m), the first m terms divided by a block ratio ('antiquantum');
- the amplitude is the solution line of a cyclic Rogers–Ramanujan system; at z = 1 Schur's evaluation gives its size and its zeros (5 | m, h ≡ ±2), which is the behaviour of ψ₁ at the cusps;
- at ζ = e^{2πi/X}, X odd, the exact formula of Part I gives the same through state integrals: the odd counterpart of Part I's finite formula, the volume rule for the first X terms, the amplitude as a combination of two state integrals, and the threshold a₀ as a Stokes line of the dual series.

## 1. Sections and sources

| § | content | source (addendum; author; checked by) |
|---|---|---|
| 1 | Introduction | — |
| 2 | Setting: ζ, α, the shape w, the saddle value V(α), R(α), a₀; statements | v231 §0, §3 |
| 3 | The terms on a block as an analytic function of the block number | v231 Lemma P300 (Fable; Opus), with Lemmas P185, P188 of v189 (if these are printed in the second odd-even paper, hexagon:2612.11089, cite them from there) |
| 4 | The summation formula; the saddle and three inequalities | v231 Lemmas P301, P302 |
| 5 | **Theorem A** (odd order: growth with the amplitude) and **Theorem B** (even order: the finite sum) | v231 Theorems 241, 242 |
| 6 | **Theorem C** (the bounded term F_{[m]}/(1 − 2z^m) + O(t); the convergent partner) | v236 Lemma P314, Theorem 247 (**Gemini Neon**; Opus checked; to be redone by hand here) |
| 7 | The amplitude as a cyclic system; Schur's polynomials; **Theorem D** (A = 0 iff T_m = 0 and S_m = −w; the size at z = 1; the zeros at z = 1 and at z = ζ) | v234 Lemmas P308–P310, Theorem 245, Corollary 99 (Fable; Opus) |
| 8 | z = 1: ψ₁, ψ₀ at the cusps of odd denominator, from the classical laws of Part I | v233 Lemma P306, P307, Theorem 244, Corollary 98 (Fable; Opus) — short, or a remark |
| 9 | ζ = e^{2πi/X}, X odd, through Part I: the block multiplier, **Theorem E** (the radial limit by state integrals), the volume rule for the first X terms, the amplitude as c_X(a), its nonvanishing for large X | v254 Lemma P344, Theorems 282, 283 (Opus; Fable); v258 Lemmas P350, P351, Theorem 288 (Fable; Opus) |
| 10 | The Stokes line of the dual series | v257 Theorem 286 with Lemmas P347–P349 (Fable; Opus). **Length to be decided at stage 3:** with proof if it fits in about four pages, otherwise stated as a result of the repository and not as a theorem of the paper |
| 11 | Formalisation, computations, the literature search, concordance | lean-status (v233, v234 have declarations; v231, v254–v258 have none), S17 |

**Not in Part IV** (to be said in the introduction): the zeros of the amplitude for general odd m (v246), the growth at a zero of the amplitude (v237, v241), the antiquantum identities for the ten fifth-order functions (v236 §§3–4), the uniform bounds (v252, v255, v256, v262, v263), the other numerators (v260, v261, v272, v273, v278), the disc at an angle (v264–v270, v279), Borel summability (v248, v276, v280).

## 2. Stages

1. §§2–5 (setting, Theorems A and B with proofs).
2. §§6–8 (Theorem C; the amplitude and Theorem D; z = 1).
3. §§9–10 (state integrals at odd X; the Stokes line).
4. §1, §11, programs, package, handoff for proofreading.

After each stage: build, fix every overfull box, commit, report.

## 3. Open before writing

- Lemma P300 rests on Lemmas P185, P188 of v189 (the product (c·q^{…}; q) with remainder bounds in a sector; Laplace's method with a complex parameter). To be read first; decide whether to quote them from the second odd-even paper or to print them.
- Literature: S17 (search and reading questions), filed today with this plan.

## 4. Stage 1 (30 Dec 2026, 09:25 CET)

`main.tex`, 7 pages, clean build (no overfull box): §2 setting and Theorems 2.1 (odd order; = Theorem 241 of v231) and 2.2 (even order; = Theorem 242), Remark 2.3 (the saddle equation; order one and the term Π of Part I; Im V = ±Vol(z^m); what the theorem does not give); §3 Lemma 3.1 (the product; Lemma P185 (b) of v189 for real τ, printed with proof) and Lemma 3.2 (= P300); §4 Lemmas 4.1 (summation formula, = P301) and 4.2 (Laplace, = P188 of v189 for real τ); §5 Lemma 5.1 (= P302); §6, §7 the two proofs. The introduction and the abstract are placeholders. Against the plan the sections are numbered differently: the proofs of the two theorems are §6 and §7, so the bounded term will be §8 and the amplitude §9 (the text already refers to 'Section 8' and 'Section 9' in words).

Changes of notation against v231: the remainder functions are ϱ, σ, E (not r, ρ, R), the Laplace lemma has g, g₀ (not A, a), R(α) for Re V_α(X*) (not Φ*), 𝔤 for 𝔤(y).

Tested while writing (scratch, not yet a program of the package): the formulas of Theorems 2.1 and 2.2 as typed, against the series: |F/leading term − 1|/t settles at 0.18, 0.27, 0.70, 2.37 for (m, h, a) = (1, 0, 0.04), (3, 1, 0.02), (5, 2, 0.21), (7, 3, 0.15); (F − finite sum)/t settles at 3.9 and 64.8 for (4, 1, 0.13) and (6, 5, 0.4).

## 5. Stage 2 (30 Dec 2026, 09:36 CET)

14 pages, clean build. New:

- **§8 The bounded term.** Lemma 8.1 (the partner f₁(z; q) at a root of odd order: block ratio 1/(2z^m), f₁(z; ζ)/(2z) = F_{[m]}/(2z^m − 1), and continuity along the radius; = Lemma P314 of v236, for |z| = 1 only), Theorem 8.2 (the bounded term F_{[m]}/(1 − 2z^m) + O(t); the value ⅓F_{[m]} at z^m = −1; the bilateral series tends to 0; = Theorem 247 of v236), Remark 8.3. **v236 is Gemini Neon's; I went through the proof line by line while writing** (the linear model e^{λx} with e^λ = 2z^m; the three difference estimates on the vertical segments; the three integrals and Euler's partial fractions; the orientation of the paths in Lemma 4.1) and found it correct. Two things are said more carefully than in v236: why the geometric series of the kernels may be integrated term by term (bounded partial sums), and where V_α and 𝔞_r are analytic (|X| ≤ 2/5).
- **§9 The amplitude.** Lemma 9.1 (the cyclic system; = P308), Lemma 9.2 (Schur's polynomials with a parameter; = P309 (a), (b), (d)), Lemma 9.3 (Schur's evaluation at a root of unity; = P309 (c) with P310; Schur's two polynomial identities are quoted, [Sch]), Theorem 9.4 (the amplitude as an eigenvector; the criterion for its zeros; the product formula; the reflection; = Theorem 245), Corollary 9.5 (z = 1: |𝔤A|, the zeros at z = 1 and at z = ζ, and |ψ₁(ζe^{−t})| at every odd root; = Corollary 99), Remark 9.6 (the cusps and v233; other zeros and v246; the growth at a zero and v237, v241: all three outside the paper).
- **Against the plan:** v233 (the descent through the classical laws) is not a section; it is Remark 9.6 (a), because Corollary 9.5 gives the same sizes without the transformation law. ψ₀ = q·F(q; q) is not treated (z moves with q).
- **Notation against v234:** Ω_j, Ω′_j for V_j, U_j (V is the potential); ξ for the variable of the polynomials (x is taken); 𝖬, 𝖷, 𝖸, 𝖯, 𝖭 for the operators and the matrix; ℓ⁰ for the row vector.
- **Tested while writing** (scratch, to become a program of the package in stage 4): Theorem 8.2 (a) at four points with R < 0 (the remainder divided by t settles at 5.0, 33.3, 1.87, 7.26) and at z^m = −1; Lemma 8.1 (a), (b) at two points; Lemma 9.1 (a), Lemma 9.2 (c), Theorem 9.4 (b), (d) at four points to 10⁻²⁸; Lemma 9.3 and Corollary 9.5 (a), (b) for m = 3, 5, 7, 9, 11, 13, 15, 25 and all h.
- **Reference to confirm:** Schur 1917 for the two polynomial identities (9.3): literature request L28.

## 6. S17 and L28 answered (30 Dec 2026; taken over 09:55 CET)

Reports: `psi_star/literature/s17-readings-2026-12-30.md`, `psi_star/literature/l28-readings-2026-12-30.md`. Put into `main.tex` now: after Lemma 8.1 (at z = 1 it is Bajpai–Kimport–Liang–Ma–Ricci, Theorem 1.2 (a); I confirmed the reading: ψ₁ − B(1; ·) = −½f₁ exactly, and their constant −½ − Σ_{n=1}^{m} ζ^{n(n+1)}/(−ζ; ζ)ₙ equals −F_{[m]}(1; ζ), the term n = m being ½; Folsom–Metacarpa, Proposition 1.6, for values with a continuous variable); after Lemma 9.2 (trace 1 is Huang, Theorem 2.2; Ciolan–Neiss, Lemmas 7 and 9); in Lemma 9.3 (the sums are Schur (29) in the form of Garrett–Ismail–Stanton (3.6), b_k = S_{k−1}, a_k = T_{k−1}; the values are in Bowman–Mc Laughlin, Table 1); after Theorem 9.4 (the matrix, its eigenvalues and eigenvectors are Huang, Theorem 4.4, and Ciolan–Neiss, Lemmas 7–9, Theorem 4; ours is the link with the amplitude and parts (c), (d), (e)). Six references added.

**For the introduction and the literature paragraph (stage 4), in the words the answer suggests:** Theorems 2.1, 8.2, 9.4 with a continuous z, the amplitude and the threshold a₀ were not found in print. Garoufalidis–Zagier (arXiv:1812.07690, Theorem 3.1) have the analogous theorem for Nahm sums at the positive real solution of Nahm's equation; their proof uses positive summands with a unique peak, so it does not cover F (a factor (−q; q)ₙ in the numerator, z on the circle, a complex saddle, a regime without growth); the analogy is that 𝔤 corresponds to their D_ζ^{−1/m} (Π(1 + ζ^ρ y)^{ρ/m} = D_ζ(−y)^{1/m}(1 + y)) and A to their finite sum. The other papers on radial limits (Bringmann–Rolen; Jang–Löbrich; Carroll–Corbett–Folsom–Thieu) have constants at rational points, no growth term. [BKLMR] of the announcement is Bajpai et al., not Bringmann et al.

Note on the history: commit `158e836` carries the message of this step but contains only a rebuilt PDF, because the edit script stopped on a syntax error before it changed anything; the changes are in the commit after it.

