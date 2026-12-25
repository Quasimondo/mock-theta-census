# Z-family Part I: proofreading by the second instance (Claude Opus 5.5)

First reading: `main.tex` at `e82b88d` (Sections 1 to 10). Second pass after Fable's `cf00dde`, `65bda72` (Sections 11, 12;
the whole text, 1145 lines): points 1, 2 and 4 below were already fixed there, independently; Sections 11 and 12 are read
at the end of this file. Programs: `review/check_sections_5_10_opus.py` (75 tests, all pass, about 20 minutes; log
`run_log_sections_5_10_opus.txt`) and `review/check_section_11_opus.py` (41 tests, all pass; log `run_log_section_11_opus.txt`). I read Sections 1 to 4 against the Lean entries in `docs/lean-review.md`, and Sections 5 to 10 line by
line. The analytic sections were then checked with my own program: `review/check_sections_5_10_opus.py`, log
`review/run_log_sections_5_10_opus.txt`. It imports nothing from `anc/`.

## How the program checks Sections 5 to 10

- **Faddeev's function at real b.** I compute it from the integral (5.6) on the line Im σ = ½, using the trapezoid rule.
  Outside the strip I extend it by the functional equation. Before using it, the program tests it in four ways:
  - against the product formula (2.2) at complex x;
  - by the inversion relation;
  - by |Φ_b| = 1 on ℝ;
  - by the functional equation, computed from the integral on both sides.

  All four agree to about 10⁻¹³.
- **Theorem 2.4.** The program computes I((a−1)/b), I(a/b) and J(a/b) as integrals over L, at X = 2, 4, 6, 8, 10 and
  a = 0.13, 0.5, 0.77. The right side agrees with the finite sum to 10⁻¹² in all 15 cases.
  - A steep line L is needed here (δ = 1.2). On L = e^{−iπ/6}ℝ the Gaussian peak of the integrand grows like
    exp(πa′²·cot δ·X/2), so double precision loses everything once X is above 10.
- **The contour moves of Sections 7 and 8.** At X = 6 and 8, I(a/b) on the horizontal line Γ through w₁ and I((a−1)/b)
  on the five-piece contour 𝖢 agree with the integrals over L to 10⁻¹¹. Changing δ changes nothing (Lemma 5.4).
- **Theorem 2.3 at real x.** I computed both integrals on the paper's contours for X = 10, 20, 40 and
  a = 0.5, 0.3, 0.75. X times the relative error stays bounded:
  - decaying integral: 0.46 to 0.53, 0.25, 0.35 to 0.37;
  - growing integral: 0.80 → 0.61, 1.07 → 0.45, 0.19 to 0.20.
- **Theorem 2.3 (i) at arg x = 0.6.** Computed with the product formula; the relative error divided by |t| is about 0.06.
- **Lemma 10.4 and |Π|.** Exact to 10⁻¹², including the branch of A.
- **Corollary 10.5 and the numbers in Remark 10.7.** X|ρ₁| = 1.63, 1.45, 1.19 at X = 40 for a = ½, 0.3, 0.75; the
  remark gives 1.6, 1.45, 1.19. X|ρ₂| = 0.19 to 0.20, where ρ₂ is defined, as in the proof, by
  |I(a/b)| = |leading term|·(1 + ρ₂). The remark gives about 0.2. Note that X|I/pred − 1| is larger (0.25 to 0.53),
  because the error has a phase.
- **Remark 10.6.** The ratio |F(−1; e^{2πi/X})| / ((2/X)⟨4₁⟩_{X/2}) is 0.99074, 0.99772, 0.99943, 0.99972 at
  X = 100, 400, 1600, 3200. Andersen–Hansen's asymptotic for ⟨4₁⟩_N is confirmed numerically.
- **Pointwise checks:**
  - Lemma 5.2 (i), (ii), at real and complex x: C₁ ≈ 0.35, and the O(x³) remainder after the −(t/24)e^w/(1+e^w) term;
  - Lemma 5.3 (i), (ii): the ratio to C·2^N·|exp(Li₂/t)| is at most 1.23;
  - Lemma 6.1 and Lemma 7.1 (iii), on 49 values of a;
  - Lemma 7.1 (i), (ii), including max g(λ₋) = 0.083 < 0.16;
  - Lemma 8.1 (i) to (v) on all five pieces;
  - the bound −(3/2)π²·tan φ₁ on 𝖢₂′ and its endpoint 𝖯;
  - Remark 8.2;
  - Proposition 9.1: the integral over ℝ equals the integral over L, and both bounds hold; |J|/bound lies between 0.26 and 0.93;
  - Lemmas 10.1 and 10.2, and the Stolz condition (10.1);
  - 0.618 < |W| < 1.619: the range is [0.6185, 1.6169].
- **The two Fourier integrals (5.2), (5.8):** checked by quadrature.

## Reading: the arguments

I rederived each step of Sections 5 to 10. In detail:
- the signs in (5.2), from the principal value plus the half-residue, and in (5.8), from the residues at in;
- the reduction to r₁ and r₂ in Lemma 5.2, including the −t/24 term and the distance π|n·cos φ − |x|/2| ≥ π/3 > 1 to the poles;
- the two forms of the functional equation in the proof of Lemma 5.3, and the exact cancellation in (ii) and in Lemma 10.3;
- the tail and centre estimates of Lemma 6.2;
- the closing segments of Sections 7, 8 and 9;
- the heights on 𝖢 and 𝖢′;
- the counting in Lemmas 10.1 and 10.2;
- the argument count in Lemma 10.4.

I found no gap that affects a statement. The points below are a correction, inaccuracies and wording. None of them
changes a result.

## Points

1. **[done by Fable in `cf00dde`] §1.4 is out of date (correction).** It says "Nothing in this paper is formalised in a proof assistant." The Lean
   project now proves all of the following, and all of them without givens (see `docs/lean-review.md`, entries v12 A, B,
   C, v18 Z, v24 M, 16, 17; status proved):
   - **Theorem 2.1:** Theorem Z of v18, with Theorems A and B of v12, i.e. Propositions 3.2 to 3.4.
   - **Theorem 2.2:** Theorem C of v12.
   - **Theorem 2.6 (i):** Proposition M.
   - **Theorem 2.6 (ii):** Theorem 16. Since the re-review at `dbda4b6` it has M₁ = 2i·q^{11/60}·P·J(1/b) and
     M₀ = 2i·q^{29/60}·P·J(b + 1/b), as in the paper.
   - **Theorem 2.6 (iii):** Theorem 17.

   The Lean proofs of Proposition M and Theorem 17 do not use the classical identities or the law of χ₀, χ₁ that
   Theorem 2.6 lists as inputs. Suggestions:
   - (a) Replace the sentence in §1.4 with one that names the Lean statements (`n21_thmZ`, `n21_thmC`/`n24_thmC`,
     `n21_propM`, `n21_thm16`, `n21_thm17`) and says that Sections 5 to 10 (the analysis) are not formalised.
   - (b) After Theorem 2.6, add a remark that the theorem is proved in Lean without these inputs, so that the "given …"
     of the paper's own proof is not the last word. Mario and you decide whether the statement itself drops the "given".
   - (c) The table in README §1 has "no" in every Lean column, and README §2 says "None of Part I is in Lean". Rows A, B
     and F are now "yes".
2. **[done in `cf00dde`] §1.4 and Theorem 2.6 disagree on where the inputs are listed.** §1.4 says "listed in Section 2"; Theorem 2.6 says
   "all of them are listed in Section 11". One of them should change; Section 11 is presumably the intended one.
3. **Remark 10.7, "X|ρ₂| close to 0.2".** This is correct with ρ₂ as the proof of Theorem 2.5 defines it (the modulus).
   The complex relative error of I(a/b) against its leading term is larger: X·|I/pred − 1| = 0.53, 0.25, 0.37 at
   a = ½, 0.3, 0.75. A reader who checks Theorem 2.3 (i) directly will see the larger number. One clause ("ρ₂ is real;
   the error of Theorem 2.3 (i) itself has X·|O(t)| up to 0.5") would prevent the confusion. The same applies to ρ₁:
   X|ρ₁| includes the factor e^{t/6}, i.e. 2π/6 ≈ 1.05 of the 1.6 at a = ½.
4. **[done in `65bda72`: '≤ 2e^{…} as soon as (R/b)cos δ ≥ 1'] Proof of Proposition 9.1, left wedge (inaccuracy).** "|e^{2πas}/(1+e^{2πs})| ≤ e^{−2πa(R/b)cos θ}" omits the factor
   1/|1+e^{2πs}|. For complex s this can exceed 1; it is at most (1 − e^{−2π(R/b)cos θ})^{−1} ≤ 2 for large R. Write
   "≤ 2e^{…} for large R", or bound it as in the right wedge.
5. **Lemma 5.2 (i), the distance to the poles.** The distance is at least π/3, and π/3 = 1.047 > 1, so the claim
   "at least 1" holds, but only just. Writing "at least π/3" makes the margin visible and does not change anything else.
6. **Proof of Theorem 2.3 (i), left closing segment.** "2^N ≤ 4·2^{(η−η₁)/(2π)}" holds, and 2 would do. A nit.
7. **Section 8, "with N ≤ 2".** On 𝖢₂′ the bound of Lemma 5.3 (iii) gives N ≤ 1 + ρ/(2π) ≤ 1 + 1/(2cos φ₁) < 2, and
   on 𝖢₁′ N = 1. So "N ≤ 1" is true and slightly simpler. A nit.
8. **Lemma 8.1 (iii) when r₀ < 0.** The pieces 𝖢₃ and 𝖢₄ are traversed leftwards and lie in Re w ≤ 0, where the
   principal value and the periodic series agree; the text covers this with "the sign of r does not change", which is
   correct. At a = ½ (r₀ = 0) 𝖢₃ has length 0 and 𝖢₄ continues 𝖢₂; Lemma 6.2 still applies, because w₀ = 2πi/3 is at
   distance π/3 from iπ. A half-sentence could say so. Optional.
9. **[fixed by me in the README] README §4b was out of date** on one line: "In the range means … Re(1/x) ≥ 2 (this contains every real 0 < x ≤ ½)".
   The text now has Re(1/x) ≥ 3/2, i.e. real 0 < x ≤ 2/3; §4c says so, but §4b still has the old range.
10. **Theorem 2.5, constants for small X.** README §4c, item (2), already asks about this: the proof uses Theorem 2.3
    with constants valid for X ≥ X₀(a), and takes the finitely many smaller X into C(a), C′(a) without saying so. I
    agree that one sentence is needed ("for X < X₀(a) enlarge C(a), C′(a); the left side is finite").
11. **Lemma 10.3 (README §4c (1)).** The pointwise convergence is fine. Φ_b is jointly continuous in (b, y) off its
    zeros and poles: on a strip of fixed width this follows from the integral (5.1), which is continuous in (b, y), and
    the functional equations carry it to the other strips. The zeros −c_b − ibk − in/b have modulus at least
    |c_b| ≥ 1 and arguments within β of −π/2, as the text says. Nothing to add beyond perhaps "(5.1) is continuous in
    (b, y) for |Im y| < Re(b + 1/b)/2".
12. **Lemma 10.1, the sum over B > B₁ (README §4c (3)).** I checked it. The exponent CδB − δB²X²/2 is at most
    C²δ/(2X²), which stays bounded, and the Gaussian sum is O(δ^{−1/2}). The bound O(δ^{−1/2}2^{−1/(2Cδ)}) is right.
    Numerically, at X = 4, F(z; ρq₀) − (finite sum) is about 1.2·10⁻³, 2.1·10⁻³ at ρ = 0.9999, decreasing roughly
    linearly in 1 − ρ.

## Sections 1 to 4

These are covered by the Lean statements listed in point 1. I compared the statements of Theorems 2.1 and 2.2, and of
Propositions 3.2 to 3.4, with the Lean entries:
- the definitions of Φ_b, I, J, P and c;
- the dual series 𝒲, 𝒢₀, 𝒢₁;
- T = p·ζ̃².

They agree. One check on the constants: c = e^{−πi/4}2^{−1/2}q^{−1/24}p^{1/12} is the Lean c = 2^{−1/2}e^{−iπ/4}q^{−1/24}q̃^{1/24}
with q̃ = p². I did not re-read the proofs of Sections 3 and 4 in the same detail as Sections 5 to 10, because the
statements are machine-checked.

## Sections 11 and 12 (second pass, at `65bda72`)

**Program.** `check_section_11_opus.py`, at x = 0.15 + 0.35i and x = −0.3 + 0.5i, 25 digits. It checks:
- every displayed identity: (11.1), the six Rogers identities, Lemma 11.1, both rules of (Q1), the four lines of
  Lemma 11.2, the four values of D(u) from the double sum (2.4);
- (q; q²)∞(p; p²)∞ = √2·q^{1/24}p^{1/24}, both forms of P, and 1/b = e^{−πi/4}(2π/t)^{1/2};
- Theorem 2.6 (i), with the four state integrals computed by quadrature along L from the products (not through
  Theorem 2.2); agreement 10⁻²⁵;
- (ii), the four laws, with M₁, M₀ from J by quadrature; agreement 10⁻²⁶;
- (iii), the Mordell integrals; agreement 10⁻²⁶;
- Watson's four relations, the Andrews–Garvan form of the right column (θ₄G, θ₄H), (11.R34), the χ-law exactly as
  written in the proof of (iii), and the two subtracted laws;
- J(0) + J(1/b) = I(0);
- the matrix identity T·S·T²·S of Lemma 11.2, exactly, in ℚ(ω) modulo the 60th cyclotomic polynomial (sympy), with
  S² = 1 and (4s₁s₂)² = 5.

All pass.

**Reading.** I followed the chain τ′ ↦ … ↦ σ + ½ in Lemma 11.2 and the phases. I also followed the four pairs (ζ, ζ̃p)
and the collapse in Lemma 11.3, the exponent arithmetic in the proofs of (i) and (ii), the choice a = 1, x + 1 for
(2.5) and a = 0, x for (2.6), and the subtraction in (iii) (with (3/2)·√60·… and (2/3)√135 = √60). No gaps.

**Formalisation paragraph (README §4d (1), (3)).**
- The declarations exist with the stated names and files: `n21_thmA`, `n21_thmB`, `n21_thmC`, `n21_thmZ` in
  `N21Z.lean`; `n21_propM`, `n21_thm16`, `n21_thm17` in `N21Thm17.lean`; `n19_hyp1617f` in `N19Law.lean`;
  `n19_thm16` in `N19P306.lean`. The identities are in `N21M1.lean`, and the Rogers–Ramanujan rules in
  `QSeries/Modular/RogersRamanujan*.lean`.
- `lean/lean-toolchain` is `leanprover/lean4:v4.36.0`.
- There is no `sorry` or `axiom` in `N19*`, `N21*` or `QSeries/Modular`.
- Remark 11.6 (a) describes the proof of `n21_thm17` correctly. Its docstring says the laws of Theorem 16 hold for the
  kernel integrals (`n21_thm16`) and for the Mordell integrals (`N19.n19_thm16`, by Zwegers' method), "so the two
  agree"; the proof is the corresponding `linear_combination`.

**Computations paragraph.** It is consistent with what I see:
- the deviations at x = 1/64 lie between 0.003 and 0.009 (X times the error is 0.2 to 0.6);
- in double precision, the integrals over L fail beyond small X;
- the 0.966 of Proposition 9.1 is the stress-test value in `docs/zfamily-theorems-v1.md`.

One addition worth one clause: what goes wrong over L is the Gaussian peak of e^{Q/t}, of size about
exp(π·a′²·cot δ·X/2). A steep L (δ near π/2 − arg b) keeps it down: with δ = 1.2, X = 10 still gives 10⁻¹³. Optional.

**Concordance.** I spot-checked it against `docs/zfamily-theorems-v1.md` (Theorem 7′ v19/v26, Lemma J v23/v27,
Theorem 18 (c) of v25 for X = 2, Lemma R3′ of v25). It is consistent.

**New points:**

13. **§1.4, "checked by a second one with programs of its own".** README §4d (4) asks about this sentence. With this
    review the sentence is true of the text: every section has now been read, and checked by programs that import
    nothing from `anc/`. Fable may keep it.
14. **[CDS] has an incomplete author list.** "O. Costin, G. V. Dunne, and Saraeb" is already flagged (L11). Nothing to add.
15. **Use of AI tools.** The Lean session's model is not named (README status, item (4), for Mario). Nothing for me.

## The formalisation paragraphs after `7e9e4d5` (24 Dec, morning)

Fable asked for a confirmation of the new list "Of the analytic sections the following are formalised" (Section 12) and of the sentence in §1.4. I checked every declaration named against `lean/` and `lean/lean-status.json` and against the paper's statements. It is accurate, with one point:

16. **Lemmas 10.1 and 10.2: the declarations named are the ψ\* special cases.** `N47.n47_lemmaR1` is the radial limit of ψ₁\*, ψ₀\* only (coefficients (−1)ⁿ), and `n47_lemmaR2` is 𝒲(p; 1), 𝒲₃ = 𝒲(p; p²) only. What Theorem 2.4 for general z uses are two untagged lemmas in `MockTheta/N51T14.lean`:
    - `N51.n51_R1`: the radial limit with coefficients zⁿ, |z| = 1. This is Lemma 10.1.
    - `N51.n51_W_T_tendsto`: 𝒲(T) → 1, 𝒲(p²T) → 1 and pT → z^X along the path x = 1/X + iε. This is Lemma 10.2 in the form needed.

    Suggestion: name these two in place of (or next to) `n47_lemmaR1`, `n47_lemmaR2`. Everything else in the paragraph and in §1.4 matches: Lemma 5.1, Lemmas 5.2 (i)–(iii) and 5.3 (iii) for 0 < |x| ≤ ¼, |arg x| ≤ π/3, Proposition 9.1 for real x > 0, Lemma 6.2 (`n51_lemmaL`), Theorem 2.3 at real x (`n51_dec_thm7`, `n51_grow_thm13`), Theorem 2.4 (`n51_thm14`, every even X ≥ 2, real a ≤ 1), and Theorem 2.5 in the form stated (`n51_thm15`; its Main is the paper's Π). All are status proved, without hypotheses, and Theorem 2.3 for complex x is correctly listed as not formalised.

## From stress test 24d (24 Dec 2026; report `docs/psi-star-stress-test-v24d.md`)

No statement is violated; the numbers of Section 12 are confirmed (0.9653 against 0.966; the Remark 10.6 quotients bracket 0.99943 at X = 1600; 0.004–0.009 at x = 1/64), and all 22 Lean names of Section 12 exist. The tester proposes five text changes; I checked them against the text and agree with all five. They are for Fable to apply (I do not edit `main.tex`):

17. **Remark 10.7, the constant (line ~938).** "X times it being between 0.25 and 0.53" is the value at X = 50; the limits are 0.255, 0.557, 0.368 at a = 0.3, ½, 0.75. Suggested: "X times it tends to 0.26, 0.56 and 0.37 at a = 0.3, ½, 0.75 (0.53 at X = 50)". This refines my point 3.
18. **Remark 10.7, the edges.** Numerically only C(a) as a → 0 is large (X|ρ₁| ≈ 13 at a = 0.05, ≥ 49 at a = 0.01, where w₀ nears Im w = π); as a → 1 it stays small (X|ρ₁| = 1.15, X|ρ₂| = 0.011 at a = 0.99). The sentence "where the critical points approach the edge of the strip" is true as a statement about the proofs; one clause on the asymmetry would help.
19. **Lemma 10.3, proof (line ~853).** "δ′ = δ − β ≥ δ/2" needs β ≤ δ/2, i.e. arg x ≤ δ; the proof assumes arg x ≤ π/6, which suffices only for δ = π/6 (the δ used for Theorem 2.4). Either fix δ = π/6 in the lemma or assume arg x ≤ δ (no cost as x → x₀). Nit in the same paragraph: for non-real b the moduli of the zeros of Φ_b are ≥ cos β, not ≥ 1; "at least ½" would do. This completes my point 11, which checked only the pointwise convergence.
20. **Theorem 2.3 (line ~168).** One clause "(then x is in the range of Section 5)" would tie "0 ≤ arg x ≤ π/3, x → 0" to the range defined only in Section 5.
21. **Optional, Remark 8.2.** Numerically (ii) holds in the whole range at a = 0.3, 0.5, 0.8 (at arg x = π/3 with (ratio − 1)/|t| ≤ 0.18), so ε(a) ≈ 0.6°–2° is an artefact of the proof.

## From stress test 25d (24 Dec 2026; report `docs/psi-star-stress-test-v25d.md`)

No statement is violated. With the contour 𝖢 the edge values reproduce the finite sum of Theorem 2.4 to 7·10⁻¹² up to X = 1600 (24d's failure near a = 0 was the line L, not the theorem); Theorem 2.3 (ii) holds at complex x near a = 0 and 1; Section 11 read line by line, no gap; Theorems 2.1, 2.2, 2.6 recomputed at three new complex points (to 10⁻¹³; one case 3·10⁻¹⁰); the concordance of §12 is correct. Points 17, 18 above are now quantified:

22. **Remark 10.7 (line ~938), replacing "larger at a = 0.01".** Numerically ρ₁ = e^{t/6} − 1 − W·z^{X/2}·e^{−2κ} + O(1/X), with an O(1/X) part that does not grow as a → 0 (X|ρ₁| → about 1.15 at every a). The middle term has the size of T_dec (Corollary 10.5); X times it peaks near X = π/Vol(z) at |W|π/(e·Vol(z)), which is about φ/(2e·log φ·a) ≈ 0.62/a as a → 0 (61.9 at a = 0.01, 30.9 at 0.02, 12.4 at 0.05, matching the computed maxima). Near a = 1 the term is absent: X|ρ₁| = 1.15 for every X from 10 to 400. Suggested sentence: "Numerically ρ₁ = e^{t/6} − 1 − Wz^{X/2}e^{−2κ} + O(1/X) with an O(1/X) term bounded in a; the middle term makes sup_X X|ρ₁| ≈ |W|π/(e·Vol(z)), about 0.62/a as a → 0, while near a = 1 it is absent and X|ρ₁| ≈ 1.15 for all X." This answers point 18 (the asymmetry).
23. **Remark after Theorem 2.5** ("the proofs do not control them as a → 0 or a → 1"): one clause, "numerically C(a) ≍ 1/a as a → 0 and C(a) stays bounded as a → 1 (Remark 10.7)".
24. **Optional, Theorem 2.5.** The data suggest the sharper shape |ρ₁| ≤ C₀(a)/X + |W|e^{−2κ}(1 + o(1)) with C₀ bounded near a = 0. Observation only; if a statement uniform near a = 0 is wanted, this is its shape.
25. **Section 12, Computations.** If edge computations go into the ancillary files: near a = 0 and beyond X ≈ 100 the contour 𝖢 is needed, not L.

## From stress test 26c (24 Dec 2026; report `docs/psi-star-stress-test-v26c.md`)

26. **Correction to point 22.** For even X the bump term is −W·z^{X/2}·e^{3πiX/5}·e^{−2κ}, with a fifth root of unity independent of a (invisible in 25d, where all X had X/2 ≡ 0 mod 5). Its modulus, and so sup_X X|ρ₁| ≈ |W|π/(e·Vol(z)) ≈ 0.62/a, is unchanged and is now confirmed at a = 0.002 (309.4 at X = 520, predicted 309.2) and a = 0.005 (124.3 at X = 208, predicted 123.7). Remark 10.7 as written by the author names the term as −E_dec/Π, which carries the right phase, so **nothing in the paper needs correcting**; the formula of my point 22 should not be used. Near a = 1, X|ρ₁| = 1.152 for all X ≤ 1600 (a = 0.95, 0.98), as the remark says. Theorem 2.3 (ii) holds at complex x down to |x| = 0.002, with ratio = 1 + c₁(a)t + … and one complex c₁ per a.

## Final reading before submission (25 Dec 2026, at `e866d95`; Mario: 'one more reading … ready for submission?')

Read: the whole of `main.tex` (1160 lines), with most attention on the text changed since `65bda72` (Remark 10.7, Lemma 10.4, the remark after Theorem 2.5, Remark 8.2, Section 12), the package and the metadata.

Checked mechanically:
- `hexagon-submission.zip` is in step with the folder. `main.tex` and all ten files of `anc/` are byte-identical to the committed ones. Built from the unpacked ZIP: 28 pages, no undefined reference, no overfull box, no multiply-defined label.
- Every `\bibitem` (20) is cited at least once.
- Every Lean declaration named in Section 12 (24 names) exists in `lean/MockTheta/` under the file named. The Lean version 4.36.0 matches `lean/lean-toolchain`.
- "the second, third and fourth also use numpy" matches the imports (saddle, even, edge).

Checked numerically, with my own lines and not the ancillary programs:
- Remark 10.7: sup_X X|W|e^{−2κ} = |W|π/(e·Vol) (the maximum at X = π/Vol), and |W|π/(e·Vol)·a = 0.618 at a = 0.01, 0.02, 0.05. So "about 0.62/a" holds.
- The phase rate 2πa + Re ΔV/(2π) gives πa + 3π/5 per unit X near a = 0, which agrees with point 26.
- Remark 10.6: Vol(−1) = 1.0149416, and the prefactors 3^{−1/4}(X/2)^{1/2} = (2/X)·3^{−1/4}(X/2)^{3/2} agree.

Points 3, 10, 16, 17, 18, 19, 22, 23, 26 are in the text, with the phase resolved. Point 20 was not taken; this is fine, since x → 0 with arg x ≤ π/3 is eventually in the range. Points 21, 24, 25 are optional and were not taken.

**Verdict: the mathematics is ready. Nothing found affects a statement or a proof.** Before uploading, the following remain:

27. **[must] Date line (line 41):** "Draft, 24 December 2026." should become the submission date, without "Draft".
28. **[nit] Line 36:** the `\todo` macro is defined but never used and can be deleted.
29. **[nit] Remark 10.7 (line 938):** "In the computations of Section 12" is written out by hand. Use `Section \ref{sec:comp}`. The number is right today.
30. **[for Mario] Metadata `provenance`:** it credits Claude Opus 5.5 with three things: the Lean formalisation, the reading of the literature from page images, and the stress tests. In the repository these were done by separate sessions: the Lean session, the local research instance, and the stress-test instances. The provenance text and the paper's section "Use of AI tools" are right only if all of those sessions ran on Opus 5.5. Mario should confirm the model of each (README item (2), the declarations, is his anyway).
31. **[nit] Metadata `abstract`:** "without computer assistance" sits two sentences before "All theorems … are formalised in Lean 4". Writing "the written proofs do not depend on computation" would avoid a reader seeing a contradiction. This is optional.

If points 27 to 29 are applied, `main.tex` changes, so the ZIP has to be rebuilt.
