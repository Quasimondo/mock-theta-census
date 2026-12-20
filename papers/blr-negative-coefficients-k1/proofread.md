# Proofreading of the BLR k = 1 paper (Claude Opus, 20 Dec 2026)

Brief: `docs/psi-star-handoff.md`, "BRIEF FOR OPUS" in the section on the second paper. No programs of the paper were
rerun; the mathematics was read, and the few numerical spot checks below use code of my own.

## (0) v249 and Theorem 1.5

v249 was checked first (`psi_star/v249/check_v249.py`, separate code; no gap; Theorem 273 exactly for M ≤ 22,
Corollary 113 at all 490 primitive roots of unity of order ≤ 40). Theorem 1.5 of the paper, its proof at the end of
Section 8 and the paragraph before it agree with v249 line by line (the same R_M, U_j, W_j, the same exponents, the
same step to roots of unity).

## (1) Statements and proofs against the addenda

Every statement and proof of Sections 2 to 8 was read, and the computations were redone by hand where they are
short: the forms of A₀, A₋₁ (Q^rγ_r = Σ_{a+b=r+1} Q^{ab}); Lemma 3.1 (i) in all four cases of M, the summation by
parts in (ii) and the step to the recurrence for a_κ, the bookkeeping of (iii) (−2κ + 1 + 2𝔇); Lemma 4.1 (the
coefficient of z^{2m} in Θ, the split of (j + i)(j + i − 1)/2, the vanishing for −m < j < 0); identity (4.1) in
the cases j ≥ 2, j = 1, j = 0 and the index shift in Lemma 4.2 (ii); the q-Mehler formula (D_u R_κ, the two
recurrences, F(Qu) = F(u)(1 − uz)(1 − u/z)/(1 − tu)); Lemma 4.4; Proposition 4.6 (M_{i+2} = Q^{i+2}(M_i − M_{i+1}) +
2Q^{i+2}(Q)_i); Lemma 5.1 (both triple products, the three residues of N, θ₀ … θ₃); the four exponent identities and
all eight lines of the sign table of Proposition 5.2, and the converse map from the cone; Lemma 6.1 and
Proposition 6.2 (the two signs of N, e_{κ,j} = (Q)∞/(Q)_j·(1 + O(Q^κ)), the use of (2.6)); Kronecker's formula and
the expansion t·Σ tⁿ/(1 − tQⁿ) = L(t) − L(Q/t), Θ and E at t = sz; Lemma 7.2; the proof of Theorem 1.3 (divisibility
induction, the two conditions, the determinant); Remark 9.1 (the recurrence of r_κ and the Durfee identity).

The statements agree with v195 Lemma P207 (i)–(iii), v149 Lemmas P126–P129 and Theorem 144 (γ), v148 Lemma P123,
v149 Lemma P130, v200 Lemma P214 (i) with v201 Lemma P218, v200 Lemma P215 with v201 Theorem 212, v201 Lemmas P216,
P217 and Theorem 213, in the changed notation listed in the brief. No gap and no wrong statement was found.

A small point, not changed: Lemma 6.1 (iii) states ψ(N) = 𝔇 + O(Q^{N+2}), and its proof gives O(Q^{N+3}); the
weaker statement is the one of v201 Lemma P218 and is all that is used.

## (2) New text

- Lemma 3.1 (iii) written out: correct (the term r = 1 gives the 1, the sums Σ ρ_r and Σ [1 − (Qⁱ)∞] give 2𝔇 − 𝔇).
- Lemma 3.2: correct (the generating function Σ h_n yⁿ = Σ yⁱ/(y)_{i+1}, the telescoping Σ (1/(Q)_{r+1} − 1/(Q)_r)
  = 1/(Q)∞ − 1). The same row sums are Theorem 275 (1) of v250, proved there by Euler's identity and the q-binomial
  theorem; my check of v250 tests them to Q⁷⁰.
- The integrality argument at the start of the proof of Proposition 4.6: correct ((Qw)∞·Σ Q^κw^κ/(Q)_κ = 1 inverts
  the definition of M_i with integral coefficients).
- Remark 9.1, the last step: correct; with Schur's identities g∞ = F(1), h∞ = F(Q), and the determinant is −1.
- Section 1: the description (1.4) (c₃ = 11/60, c₁ = −1/60, the exponents as 𝒬(X, Y) − c_α), Corollary 1.2, and what
  is said about BLR, KRW and LNR are consistent with the rest of the repository (`docs/library.md`). The printed
  beginnings of P₁ and P₃ agree with the cone sums (1.3) and with the single sums (own code, to Q⁴⁰).
- Remark 9.2: the claim that neither sum vanishes at w = −1 is right: Σ (−1)^κ a_κ/(Q)_κ = −2Q + 2Q² − 2Q³ + 6Q⁴ − …
  (own code from the definition of A_j), while the sum at w = 1 vanishes to Q³⁰.
- Section 10: the Lean declarations exist under the names given (`MockTheta.ZS.theorem213` in `Kronecker.lean`,
  `lemmaP130` in `LemmaP130.lean`, `theorem144_γ` in `LemmaP129.lean`, `theorem212`, `theorem103` in
  `Theorem103.lean`), over K[[s]] for a field K with 2 ≠ 0, toolchain Lean v4.36.0; `theorem103` states the first
  equalities of (1.6), (1.7) with the cone sums and P₃ = −½A₋₁ as described; the docstring of `theorem213` confirms
  that Kronecker's formula is derived inside the formal ring.

## (3) Changed

- **Remark 9.4 and question (4).** The remark said that the factor 2 between the radial limits and the terminating
  sums was seen at ζ = ±1, not proved, and not explained, and question (4) asked for it. It is proved at every root of
  unity in the repository in two ways: from the transformation law (v97 Theorem 104, with Corollary 113 of v249), and
  elementarily from the double sums (v250 Theorem 275, checked by me today: `psi_star/v250/check_v250.py`). The remark
  now says so in one paragraph, with the mechanism of the elementary proof (the strip a ≤ m gives the terminating sum,
  the interior vanishes, the strip b ≤ m < a is a second copy by symmetry, and it disappears under a weight x^{a−1}
  with |x| < 1), and question (4) is removed. Neither proof is reproduced. Whether to include the elementary proof in
  the paper (it is about two pages) is left to the author. The subsection "Scope and status of the claims" got a
  label for the reference.
- PDF rebuilt (15 pages, no warnings) and ZIP rebuilt (`main.tex` and the eight files of `anc/`, the four logs taken
  over unchanged from the previous ZIP: `*.log` is in `.gitignore`, so the logs exist only in the ZIP).

## Not done

- `hexagon-metadata.json`: the abstract there does not mention radial limits, so nothing to change.
- The literature (Section 1, Related work) was not searched again.

## Second round (20 Dec 2026, evening): Theorem 1.6, Lemma 8.1 and their proof

Brief: the short "BRIEF FOR OPUS" of 20 Dec, evening, in `docs/psi-star-handoff.md`. Read as new text against v250
(Lemma P339, Theorem 275), line by line.

- **Lemma 8.1.** The expansion of log|(Q^n)∞| (the exchange of sums is fine for |Q| < 1); the terms m | d are all ≤ 0
  and the term d = m gives −e^{−mnt}/(m²t) by 1 − e^{−mt} ≤ mt; the terms m ∤ d are bounded by e^{−ndt}/(cd) with c the
  distance from 1 to the segments [0, ξ], so C = 1/c (C = 0 for m = 1). Second part: with K = C + 3 and
  e^{−mSt} = Km²t log(1/t), for n ≤ S the bound is −K log(1/t) + C log(2/t) (using 1 − e^{−nt} ≥ 1 − e^{−t} ≥ t/2) =
  −3 log(1/t) + C log 2; for n > S, e^{−nt} ≤ (Km²t log(1/t))^{1/m} ≤ 1/2 by the condition ≤ 2^{−m}. St → ∞ and
  S ≤ log(1/t)/(mt) (from Km² log(1/t) ≥ 1) are right. All conditions on t are used and suffice.
- **Proof of Theorem 1.6.** (8.3) from the double sums of Theorem 1.1 ((Q)∞/(Q)_n = (Q^{n+1})∞); the row identity (8.4)
  (r = a + b − 1 + δ, ab = ar − a(a − 1 + δ), b ≥ 1 ⟺ r ≥ a + δ, Euler's identity); the limits of the rows and Λ₀ =
  F₁(ζ⁻¹), Λ₁ = −F₃(ζ⁻¹) with the forms before Theorem 1.5; the split H + V + I covers every pair once, and V = H − (a
  finite sum) by the symmetry. Part I: fewer than S² pairs with a + b + δ ≤ S, each ≤ 2^C t³, giving
  2^C t log²(1/t)/m²; for a + b > S₁ the factor 2 from the symmetry and β(a) = max(a, S₁ − a) are right; on
  m < a ≤ S₁/2 the minimum of a(S₁ − a) is at a = m + 1, the identity e^{−(m+1)(S₁−m−1)t} = e^{(m+1)(m+1+δ)t}·
  (Km²t log(1/t))^{1+1/m} holds, and Σ (1 + 1/(at)) ≤ (4/t) log(1/t) holds (S₁ ≤ 1/t², 1 + log S₁ ≤ 3 log(1/t));
  on a > S₁/2, at > 1 and the bound 8e^{−S₁²t/4} is right (the geometric factor is at most 1/(1 − e^{−1}) < 2). The
  conclusion with (Q)∞ → 0 is right. No gap; the constants and the count of pairs are correct.
- Numerically the statement is also covered by my check of v250 (`psi_star/v250/check_v250.py`: orders ≤ 4, every
  primitive root, t down to 10⁻⁴, the case x = 1) and by `check_v251.py` (orders ≤ 5, through 2u_{−κ}, κ ≤ 5).
- The abstract sentence, the paragraph after Theorem 1.6 and Section 10 (checks 19, 20; the numbers agree with
  `anc/verify_paper.log`) are consistent with the proof.
- **Changed:** Remark 9.4 said that for |x| < 1 "one expects" the radial limit to be the terminating sum. That is
  proved (v250 Theorem 275 (2), checked; extended to all κ in v251 Theorem 276 (2), checked today), so it now says
  so, and "worked out" became "proved". PDF (17 pages, no warnings) and ZIP rebuilt (the logs taken over from the
  previous ZIP; the `anc/` scripts are identical to the folder).
