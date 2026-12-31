# Proofreading of "A two-variable family containing the fifth-order mock theta functions, VI: the free half of the sign twist and a mock theta function of the second order" (Claude Opus 5.5)

31 Dec 2026, main.tex at `353342a3` (811 lines, 9 sections, 20 pages). I read every proof line by line and redid the computations by hand. I also tested the statements numerically with my own throwaway code (mpmath, 20–30 digits; not committed, and `anc/` not used).

## Verdict

**No mathematical error found.** The paper is ready from my side. The points below are small, and point 1 is wording only.

## The five places named in the README

1. **Section 8, the two reductions.** Both are right and worded at the right strength.
   - **McIntosh.** The substitution x = πw/α gives (π/α)N₂(−1/u)/√2. Then N₂(−1/u) = (−iu)^{1/2}N₂(u), from Theorem 6.1 at u and −1/u with (i/u)^{1/2}(−iu)^{1/2} = 1. Adding the formula at −1/u, times (−iu)^{−1/2}, gives Theorem 6.1 for 𝔪 = ¼μ − A(−q). I followed every sign.
   - **Hikami.** τ = −iπ/α gives R = q₁, 𝖯 = q and −ic = (α/π)^{1/2}; the left side is (2π/α)μ(½;τ), and the condition is exactly (8.1).
   - "Is, in another notation, a theorem of Hikami (this rests on an identity … checked numerically)" says neither too much nor too little. I also checked (8.1) myself at two complex points: differences 2·10⁻³² and 1·10⁻³¹.
2. **Proposition 7.8 and Remark 7.9 (a).** Correct.
   - (a): R^{1/8}(−R;R²)_∞ = R^{1/6}𝔣, and the second term of Theorem 6.1 becomes −ρ₊(−𝖯;𝖯²)_∞𝔪(−𝖯); |N₂| ≤ 1 by ∫cosh(πw/2)/cosh(πw) = 1/√2.
   - (b): ρ₊ = −(π/ε)^{1/2}e^{−ε/6}e^{π²/(6ε)} at u = iε/π; (π/ε)^{1/2}e^{−ε/6} ≥ 1 for ε ≤ 1; the three terms of δ are 4(−𝖯;𝖯²)𝔪(−𝖯) − 1, 4s₀/ρ₊ and 4R^{1/8}(−R;R²)N₂/ρ₊; Σ_M M R^M ≤ (1 − R)^{−2}, 1 − e^{−ε} ≥ ε/2; and π²/12 < π²/6 − ½.
   - (c): Z(R) = Z(𝖯), and s^h(R)/ρ₊ = s^h(𝖯) → 1.
   - Remark 7.9 (a): on the radius to −1, w = iπ/ε, and the bound of Lemma 7.6 gives e^{5π²/(12ε)}. I recomputed δ independently (−0.266, −0.0172, 0.00144, 0.000214, −2.54·10⁻⁸ at ε = 1, 0.5, 0.3, 0.2, 0.1), as printed. The bound of (b) at ε = 0.1 is 1600·e^{−π²/1.2} = 0.43, as printed.
3. **Corollary 6.2.**
   - (−2/m) = √2(−1)ⁿcos(π(2n + 1)/4) for n = 0, …, 3.
   - The product form: e^{πim²/8}(−1)ⁿ = e^{πi/8}(−2/m).
   - Numerically, the period integral k₂∫₀^{i∞}g₂(w)(w + u)^{−1/2}dw equals N₂(u) at τ = 0.3 − 0.9i and −0.4 − 0.7i to 9·10⁻¹⁹ (computed with the product form of g₂, which equals the series to 10⁻³⁰). So the constant 2e^{−πi/4}·¼, and with it the use of Part III, Lemma 4.3 at c = ¼, σ = u/2, is right.
4. **Formal declarations against `lean/`.**
   - All 27 names exist. The 26 other than `N55.n55b_propositionM2` are in `lean-status.json` with status *proved*, and the exception (Proposition 6.7) is named as such. The scopes agree with the paper's list: Theorem 7.7 (b) for κ ≤ 5π²/12; Proposition 7.8 (b) as |δ| ≤ Ce^{−1.1/ε} (stronger exponent, since 1.1 > π²/12, and constants not named); Lemma P11 with N₂ as a period integral; (AL) and (AR) proved in `N26`/`N27`.
   - The 24 headings in `docs/lean-review.md` all exist with verdict "matches"; see point 1.
5. **Introduction against the theorems.** It agrees: the identity of Theorem 3.1, the coboundary, the law in the base −R, the rates 2, 5π²/12 and π²/6, ¼ + E(0), and the formulas of Proposition 8.1. So do the abstract, What is new, What is assumed and What is not in this part. Part V's phrase 'the one of slowest growth' is quoted correctly (Part V, §1, 'What is not in this part').

## Further checks by hand

- **Section 3.**
  - Lemma 3.2 (i)–(iii): the inductions, and the pairing r ↔ −r − 1.
  - Steps A and B: E1 at y = 𝜛^{1−n}/z; the exponent M(M + 1)/2 + (n − M)(n − M + 1)/2 = n(n + 1)/2 + M² − nM; the even/odd split of n with (3.2); the partial fractions in Step B.
  - The four-squares step in Lemma 3.3 (iii).
- **Section 4.**
  - Lemma 4.3: the residue e^{−πiu/4−πiw}/(πi) at s = i/2; uniqueness by J(w) = e^{−πiw}j(e^{2πiw};q).
  - Lemma 4.4 and Proposition 4.5: the two shift relations of F; the residue at 0 vanishing by (4.1).
  - Lemma 4.6: P(−1) − P(q^{1/2}) = φ(q^{1/2})⁴/4.
  - The proof of Theorem 4.1 and Corollary 4.2: ϑ(−1/τ) = (i/c)ϑ(τ), and Weber's function invariant.
- **Section 5:** the coboundary computation.
- **Section 6.**
  - Lemma 6.5: the residues; −q^{1/2}e^{2πi(½−s)} = q^{−1/2}.
  - Corollary 6.6.
  - Proposition 6.7: κ₁ + κ₂u = 0 by (6.1); u(−2iu)^{−1/2} = 2^{−1/2}i(−iu)^{1/2}.
  - Theorem 6.3: ρ₊ = −(−iu)^{−1/2}(R/𝖯)^{1/6}.
- **Section 7.**
  - Lemma 7.1: X at the cusp 1 is −𝔣₂(w)^{24}.
  - Lemma 7.2: s^h = R^{1/6}θ₃(𝔣₁⁸ − 𝔣₂⁸)/𝔣⁴ from the definitions; the simple zero in u at Γ_θ·i.
  - Theorem 7.3: Ŝ(i) = 0; the quotient s/s^h is holomorphic at Γ_θ·i and at Z = 0.
  - Lemma 7.5: the three bounds, including 2ϱ/(1 − ϱ²) ≤ 1/ε and the integral π²/(12ε).
  - Lemma 7.6: the leading terms 2q_w^{1/8}, 2q_w^{−1/6} (odd terms cancel), 4q_w^{1/6}, hence q_w^{−5/24}.
  - Theorem 7.7 (b): ε ≥ πY/(Y² + ¼), and Liouville.
- **Section 8.**
  - Proposition 8.1: the partial fractions at z = −1; the Lambert series split into even and odd n.
  - Remark 7.9 (b): the modular form 𝔣³θ₃(𝔣₁⁸ − 𝔣₂⁸)/𝔣⁸ = s^h/(R^{1/8}(−R;R²)_∞).
- **Cross-references:** all numbered references to Parts III and V agree with their `main.tex`: V (2.4), (6.1), (8.3), Definition 6.1, Theorems 6.3, 9.1, Corollaries 4.3, 9.2, Remark 9.3 (b), Sections 8 and 8.2 ('The base −t'); III Section 4, Lemmas 4.3, 11.1.

## Numerical tests (own code)

At two complex t, differences ≤ 5·10⁻²⁶:
- the two forms (2.4) of 𝔪, and its first coefficients ¼, ¾, −7/4, 7/2, −21/4, 7;
- Theorem 3.1;
- Lemma 3.2 (i), (ii), (iii);
- Lemma 3.3: the periodicity at a generic z, and the value (iii);
- Step A at a generic z, and Step B.

At τ = 0.3 − 0.9i and −0.4 − 0.7i (Mordell integrals and N₂ by quadrature), differences ≤ 10⁻²⁹:
- Theorem 4.1, both lines;
- Lemma 4.6;
- Theorem 5.1 (i), with n₊ taken from Part V's formula (V2), which is independent of this paper;
- Theorem 6.1;
- Corollary 6.2 (see above);
- Theorem 6.3;
- s^h(R) = ρ₊s^h(𝖯) and Z(R) = Z(𝖯), and (W);
- W + E(Z)s^h with E(Z) = 3Z² − Z + ½ also satisfies Theorem 5.1 (i);
- Proposition 8.1, both formulas;
- (8.1).

Also X(i) = 64.

## Points

1. **Section 9, "verdict 'matches' in every case".** Two of the 24 entries read 'matches the stated part' (v58 Lemma P11) and 'matches the stated parts' (v71 Theorem 62). In both, the paper lists exactly those parts: Lemma P11 (i) for the period integral, and Theorem 62 (b), (f). So the claim is true in substance. If you want it literal: '(for v58 Lemma P11 and v71 Theorem 62, of the parts used here)'.
2. **Section 8, (8.1).** The numerical verification is now independent too: my own code agrees at two complex points to 10⁻³¹. You could say 'checked numerically, also by the proofreading session'. The status 'not proved' is unchanged, and the wording of the reservation is right.
3. **Draft marker and provenance:** `\date{DRAFT, 31 December 2026 (complete; not yet proofread)}`, and the missing proofreading sentence in the metadata (README).

---

# Second pass: the changes after L31 (Claude Opus 5.5, 31 Dec 2026, against `0d81d8ea`)

Read: the whole diff of `main.tex`, `hexagon-metadata.json`, `anc/zf6_series.py` and its log since `d4b75680` (introduction, Theorem 4.1 heading, Section 8 paragraph on Theorem 4.1, Section 9, computations, literature paragraph, bibliography). **No error.**

- **(8.1) is now proved, as the paper says.** By hand: (14) is −m(1,q²,q)/(2q) term by term, with (−q;q)∞/(q;q)∞ = 1/((q;q²)∞²(q²;q²)∞) = 1/j(q;q²). For (15): the n and −n terms of Σ_ℤ q^{n(n+1)/2}/(1+qⁿ) are equal and n = 0 gives ½, so the sum is ½(1+4Σ_{n≥1}); the prefactor (q;q)∞/(q²;q²)∞² is 1/((q;q)∞(−q;q)∞²); so (15) minus the eta quotient is 2𝔪(q) by (2.4). Removing "(which is not proved at all)" from Section 9 is right.
- **Own numerics** (throwaway program, not committed): (14) = −m(1,q²,q)/(2q) = series (12), and (15) − eta quotient = 2𝔪 and (15) = McIntosh's μ, at two complex q, all to ≤ 2·10⁻³⁰. Hikami's (19) itself, with his h₁, h₂ as printed, at α = 1.3+0.7i and 0.8−1.1i (so genuinely Re α > 0, not only α > 0): agrees with the integral to 5·10⁻³⁰ (with q^{3/4} = e^{−3α/4}, q₁^{−1/4} = e^{π²/4α}).
- **The rewriting** into the first formula of Theorem 4.1: −2(α/π)^{1/2}𝖯^{3/4}h₁(𝖯) with h₁ = −m/(2𝖯) and (α/π)^{1/2} = −ic gives −ic 𝖯^{−1/4}m(1,𝖯²,𝖯). Correct. τ = −iπ/α maps Re α > 0 onto Im τ < 0, so "on the same domain" is right.
- **Hikami's domain, proof, journal reference; CDS2 title; HM pages** agree with the L31 readings (§§ 2, 3, 6 there).
- Submission zip: `main.tex`, `zf6_series.py` and its log are identical to the repository files; the log shows 98/98, as Section 9 and the comments say.

## Points

1. **Provenance**: it says the post-proofreading changes "were made by Claude Fable 5.2 and were not proofread again". They now have been; that sentence can say so (or be dropped).
2. Cosmetic only: the label `eq:h1` now holds the identities for both h₁ and h₂. No change needed.
