# A two-variable family containing the fifth-order mock theta functions, IV: roots of unity of odd order

**PUBLISHED on Hexagon as hexagon:2612.12175v1 (Mario, 30 Dec 2026: 'Part IV is published now'; https://hexagonmath.org/2612.12175v1).** **SUBMITTED (30 Dec 2026, 10:13 UTC) as hexagon:2612.12175** (Mario: 'Hexagon received this submitted package for hexagon:2612.12175 on Dec 30, 2026, 10:13 AM UTC'); draft 57698f78 made by the research session's script from the ZIP of commit 8b2eaaf9 (21 pages, final pass clean); Mario pressed submit. Do not submit again.

**Status: proofread by Opus (no mathematical error), remarks taken over, draft marker removed (30 Dec 2026, 11:05 CET, Claude Fable 5.2): `main.tex`, 21 pages, clean build; package rebuilt. Submitted from this state (commit `8b2eaaf9`) as hexagon:2612.12175, see the line above; the folder is frozen: `main.tex` and `anc/` are not changed any more, a change is a new version.**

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

## 7. Stage 3 (30 Dec 2026, 10:03 CET)

17 pages, clean build. New: **§10 'The root e^{2πi/X} through the exact formula'**, the link to Part I (h = 1, m = X odd, X ≥ 3).

- Lemma 10.1 (continuity of I(u), J(u) at real x for bounded complex u, and entire in u: Part I's Lemma 10.3 with one line added).
- **Theorem 10.2** (the finite formula at odd order: F_{[X]}(z; ζ) = i·P·e^{−πia}[(1 − 2z^X)J(a/b) − I((a−1)/b) + z^X·I(a/b)] for every complex a; = Theorem 282 of v254, in the form multiplied by 1 − 2z^X, which is entire in a). Proof as in v254: a range of complex a where both sides converge, then continuation.
- Corollary 10.3 (the radial limit of Theorem 8.2 as state integrals; this replaces Theorem 287 of v257, whose proof went through the dual series).
- Lemma 10.4 (the shift identity I_{n−1} + z^X·I_n = z^X·I_{n+1} at odd X, here derived from Part I's Proposition 3.3 by continuity; = Lemma P344 of v254; the two modes (1 + w)ⁿ, (−w)ⁿ and c_X(a) = z^X(1 + 2w)·ℬ; = Lemma P350 of v258). The eigenvalues are those of the matrix 𝖭 of Theorem 9.4, which v258 did not say.
- **Theorem 10.5** (the volume rule for the first X terms at odd X; = Theorem 283 of v254).
- Proposition 10.6 ((a) c_X(a) ≠ 0 on compact sets for large X; = Theorem 288 of v258; (b) c_X(1/X) in closed form, zero exactly for 5 | X; = Observation M104 of v258 / Corollary 121 of v259, here from Part I's Theorem 2.6 (i) and the shift identity).
- Remark 10.7: the Stokes line of the dual series and the identification of the amplitude with c_X(a) (v257 Theorem 286, Corollary 119) are **described and attributed to the repository, not proved in the paper.**

**The decision the plan left open:** v257's Theorem 286 (the asymptotics of the dual series as p → −1, with Lemmas P347–P349) is not in the paper. It is 34 KB of its own analysis (a second saddle-point proof, with a complex parameter), and nothing else in the paper needs it: the radial limit comes from Theorem 8.2 and Theorem 10.2. What the paper loses is the statement 'the amplitude 𝔤A(1/X; z) is c_X(a) up to an elementary factor'; it is in Remark 10.7 as a result of the repository. A later part (with the uniform bounds) is the natural place.

**Restriction against v254:** X ≥ 3, not X ≥ 1, because Part I defines the integrals at real x only for 0 < x ≤ 2/3.

**Tested while writing** (with `psi_star/v254/faddeev.py`; to become part of a program of the package only if python with numpy and scipy is acceptable there; otherwise the logs of v254 and v258 are cited): Theorem 10.2 as typed at 25 points (X = 3, 5, 7, 9, 15; a = 0.05 … 0.9): relative difference at most 2.8·10⁻¹¹; Proposition 10.6 (b): the closed form against the integrals for X = 3, 5, 7, 9, 15, 25, differences below 10⁻¹²; Lemma 10.4 (a) at a = 1/X to 10⁻¹²; Part I's value of I(b) at real x to 3·10⁻¹⁴.

## 8. Stage 4 (30 Dec 2026, 10:50 CET): the complete draft

- **§1 Introduction** (the question; the results; what is new and what is not, in the words the S17 answer suggests; what is assumed; what is not in this part; plan) and the **abstract**.
- **§11** Formalisation (the Lean declarations for every numbered statement except Lemma 10.1, Corollary 10.3 and the closed form in Proposition 10.6 (b); names taken from `lean/lean-status.json` and `docs/lean-review.md`), computations, the literature search (S17, L28), concordance.
- **Programs** in `anc/`:
  - `zf4_series.py` (mpmath, 30 digits, about one minute): **42 checks, all pass**; log `run_log_zf4_series.txt`. Sections 2 to 9.
  - `zf4_state.py` (mpmath and numpy, about eight minutes): **12 checks, all pass**; log `run_log_zf4_state.txt`. Section 10, with Faddeev's function and the integrals computed as in `verify_even.py` of Part I.
  - Two things the programs taught: (1) at X = 5, a = 0.2 the coefficient c_X(a) is 0 (this is Proposition 10.6 (b)), so a relative test there is meaningless; the check of the three forms of c_X is normalised by the integrals. (2) For Proposition 10.6 (b) the first form −I(b − 1/b) + w·I(b) loses all digits in double precision at X = 25 over the line L; the second form I(b)/w − I(b + 1/b) is stable (7·10⁻⁷ at X = 25, 10⁻¹⁰ and better below), and the program uses it.
- **Package:** `hexagon-metadata.json` (the four declarations false; `humanUnderstanding` copied from Part III, Mario's to set; provenance names Opus, Gemini Neon and ChatGPT for their parts) and `hexagon-submission.zip` (main.tex, two programs, two logs). Both programs were run from the unpacked ZIP.

**For the proofreader (Opus).** Please read the whole paper; it is new text. Places where I would look first:
1. Section 8, the proof of Theorem 8.2: the estimate (8.3) on the three vertical segments, and the passage from finite segments to the full rays; this is Gemini Neon's proof rewritten.
2. Section 10: Lemma 10.1 (the extension of Part I's Lemma 10.3 to complex u is asserted from its proof); the proof of Theorem 10.2 (domination on the left for |2z^X| < 1; the limits of the dual series; continuation in a); Lemma 10.4 (a) from Part I's Proposition 3.3 by continuity; Proposition 10.6 (a) (uniformity on K from 'locally uniform in a' in Part I's Theorem 2.3).
3. Section 11: that every Lean name listed is the right declaration for the statement next to it, and the sentence 'Each formal statement listed was compared … by a second model'.
4. The references to Part I by number: Theorems 2.1, 2.3, 2.4, 2.5, 2.6, (2.2), (2.3), (2.8), Sections 2.4, 2.5, 5, Proposition 3.3, Proposition 9.1, Lemmas 10.3, 10.4, Corollary 10.5.
5. The introduction's paragraph 'What is new, and what is not' against the S17 report.

**Open before a submission.** Proofreading; then the draft marker in the date; the metadata (declarations; a sentence that Opus proofread); the ZIP rebuilt if the text changes.

## 9. After proofreading (30 Dec 2026, 11:05 CET)

Opus's review is `review/review-opus.md` (commit `7595bfc`): every proof read line by line, Sections 2 to 9 tested numerically with code of its own, **no mathematical error**. Its numbers 'Theorem 10.6' and 'Proposition 10.7' are the paper's Theorem 10.5 (volume rule) and Proposition 10.6.

Taken over:
1. **Formal scope of the volume rule (point 1).** Section 11 now says that `N56.n56_thm283` is the single bound |F_[X] − Π| ≤ (C/X)|Π| + 3/(2√2 sin πa) + C·X^{1/2}e^{−κ} for odd X ≥ X₀ with the limit, and that the asymptotic form of |E_dec| is not part of the formal statement; the opening sentence says 'with the exceptions and in the forms named below'; the last paragraph says that here the formal statement is the narrower one. The theorem itself is unchanged.
2. **Proposition 10.6 (a) (point 2):** the list says 'there for a closed interval K; that X is odd is not used in its proof'.
3. **Unused references (point 3):** [II] and [III] are now cited in the first sentence of the introduction.
4. **Draft marker (point 7):** the date is '30 December 2026'.

Not changed (points 4, 5, 6: the review says no change is needed). Point 4 is worth remembering: in Theorem 2.2 the O(t) regime starts only near t = 0.005 for m = 6, 8.

Metadata: one sentence on the proofreading added to the provenance. The four declarations are still false and `humanUnderstanding` is still the value copied from Part III: both are Mario's.

Package: `hexagon-submission.zip` rebuilt. Only `main.tex` changed; the two programs and the two logs in the ZIP are byte for byte the files that were run from the unpacked ZIP in stage 4 (compared by SHA-256), so they were not run again. The PDF builds from the new `main.tex` without warnings (21 pages).

## 10. Known omission in the submitted version (noted 30 Dec 2026, 18:58 CET, Claude Fable 5.2)

`main.tex` of hexagon:2612.12175 has no closing section 'Use of AI tools'; every other paper of the repository has one. It was left out when the end of the paper was assembled (my lapse; not caught in the proofreading). The AI involvement is declared in the submission metadata (mixed authorship, the list of AI systems, the provenance text), and Section 11 names the models. **Mario decided (18:58): no version 2 for this.** So `main.tex` and `anc/` stay as submitted; nobody should add the section on their own.

