# Proofreading of the g₃ paper (Claude Opus, 20 Dec 2026)

Brief: `docs/psi-star-handoff.md`, "g_3 PAPER, STATE ON 20 DEC, 21:45, AND THE ONE BRIEF FOR OPUS THAT COUNTS". Read:
`main.tex` in full (all 20 pages, also as page images), against `docs/addendum-v238.md`, `-v242.md`, `-v253.md`.
Own numerical checks: `psi_star/v253/check_v253.py` (10 checks, all pass), with my earlier checks of v238 and v242.

## (1) Sections 2 to 7 against v238 and v242, display by display

All 62 indented displays of v238 were compared with their TeX in the paper, one by one (Lemma 2.1 to Corollary 5.3,
including (5.1) and (5.4), set by hand in the script): no lost exponent, prime, minus sign or bracket; the grouping is
right everywhere; fractions with a slash stay slashes, as intended. The equation numbers and the cross-references
(2.1), (3.1), (4.1)–(4.3), (5.1)–(5.8), (6.1), (6.2) are right. The displays of v242 are TeX in the addendum and are
taken over unchanged.

The mathematics was read again along the way, line by line: Lemma 2.1, Lemma 3.1 (the induction and the
telescoping), Theorem 3.2 (the four steps), Corollary 4.1 (the sign (−1)^k q^{−3k(k+1)/2} = −1, the block sums, and the
counterexample of (c): the printed left side at k = 2, q = x = ζ₆ is −1 − ζ₆); Lemma 5.1 (the decomposition, the
bound |1 − w_n| ≥ (2^{k'} − 1)^{−1}, the exponent (1/2 − ‖α‖)²/2 − 1/24 − ‖α‖²/2 = (1/6 − ‖α‖)/2, the constants ρ₀,
S₀(t), c′ of part (b)); Lemma 6.1 (the order of Φ at the three kinds of points at infinity, the shift invariance, C_m
and |C_m| = m^{m/2}; (6.1); the proof of (6.2) term by term, including R, C₀, s_A = σi√3 m and the pairing in the
tangent derivative); Lemma 7.1 (the strip, the shift y_ν, the exponent −(π²/18T)(12|α₀ − ν| − 1)); Theorem 7.2 (log P_r
to second order, ψ(s), the two Gaussian moments 1 and 2, −1 − 4/3 = −7/3). No gap and no wrong statement.

Changed (in `tools/paper_g3.py`, then regenerated):

- **Section 6 used Δ_m(x₁, x₂) without defining it** (v242 defines it in its §1, outside the segment). The opening
  paragraph of Section 6 now defines Δ_m(x₁, x₂) = (1 − x₁^m)(1 − x₂^m) and notes Δ_m(x) = Δ_m(x, x^{−1}).
- The three-line display in the proof of Lemma 5.1 (the identity from [JL, proof of Lemma 3.6]) was set as three
  separate displays, two of them beginning with '+'; it is now one aligned display (the script treats rows that
  begin with '+' as continuation rows).
- The displays of s_A and s_B in Lemma 6.1 (b) were split badly by the automatic line breaking (s_B alone on a line);
  they are now one aligned display of two lines (an edit of segment 242a).
- The remarks of Sections 4 and 5 were numbered "Remark 1, 2, 3" while those of Section 8 are 8.1–8.3: now Remark 4.2,
  5.4, 5.5.

## (2) Remark 8.2

The identification T_m(x₁, x₂) = F(0 0; x₁/q₀, x₂|q₀) is right (w(0|σ) = 1, 1/w(y|σ) = (ωy; ω)_σ), and the constraint
of F with z = ω is the Fermat curve. The limit x, u → 0 of (C.8) as printed in the remark was redone by hand: the
factors D(xu/(yvω)), D(xω), D(x/y), D(x/v) tend to 1, and u^{N(N−1)/2}D(yω/u)D(vω/u)/D(1/u) tends to
(−1)^{N(N−1)/2}ω^{(N−1)N(2N−1)/6}(yv)^{N(N−1)/2} (ω^{N(N−1)} = 1); with yv = x₁x₂/q₀ and q₀^{−m(m−1)/2} = (−1)^{m−1} this
is (8.1), sign included. From (8.1): D(q₀x₂)(1 − x₂^m) = Π(1 − x₂q₀^{i+1})^{i+1} and x₁^m(1 − x₂^m) = −x₂^m give
Lemma 6.1 (a) with −(−1)^{(m−1)(m+2)/2} = (−1)^{m(m+1)/2} and the exponents of q₀ differing by m². Right.
Numerically, with my own code: (C.8) as printed holds at random points of its constraint (N ≤ 10, every primitive
root, 6·10⁻³⁵), and so do (8.1) and T_m = F(0 0; x₁/q₀, x₂|q₀) (check 6, 7 of `check_v253.py`).

Changed (in `back.md`): D(xu/yvω) → D(xu/(yvω)) (as in `kms.py`; the printed argument was ambiguous).

Not checked: that the formulas are those of the scan (I have not seen it); they are true as printed, which is what the
paper needs.

## (3) Remark 8.1 and "Relation to [JL, §4.4]"

The wording is factual: what [JL, §4.4] does (the reduction to g₃(x, x⁶), the identity of Gordon and McIntosh, the
statement that the term vanishes), what the eta quotient does, and that the constant is right for g₃ − ½M⁺. Checked:
(x²; x²)⁴/((x; x)²(x⁶; x⁶)) = (−x; x)⁴(x; x)(x, x², x³, x⁴, x⁵; x⁶) (both written forms are the same); as
η(2τ)⁴/(η(τ)²η(6τ)) it has weight 1/2 and order 0 at the cusps of denominator 6 (Ligozat: Σ r_δ gcd(6, δ)²/δ =
−2 + 8 − 6 = 0), so it does not vanish there and grows like t^{−1/2}; the translation a/b = 0,
A = 1, B = 6, h/k = 1/(6k′) gives k′, B′ = 1, ε = +1, α = 1/6, A/B = 1/6. Nothing to change.

## (4) v253

Checked as an addendum, with a note at the top of `docs/addendum-v253.md`: Theorem 281 (steps (i)–(iv)), the
exponents in the proof of Corollary 114 and the limit of (C.8) in the note at the top, read line by line, no gap;
numerically every statement (`check_v253.py`). Not redone: the limit β → 0 of Au-Yang–Perk (32); (2.1) is true
(check 3) and is also (C.7) of KMS at x → 0, so nothing depends on it. The paper now has only Remark 8.2 on this (no
Proposition 8.2), and its sentence "two of the three sums become Σ_l (a; q₀)_l z^l and the third a quadratic Gauss sum"
is Theorem 281.

## (5) front.md, back.md, preamble.tex as new text

- Title, abstract, keywords, MSC: consistent with the body.
- **Theorem C says that X₀ is a simple pole of G_{k′}**, but Theorem 3.2 only shows that the poles can lie only
  there; that X₀ is a pole (residue ≠ 0) needs Lemma 6.1 (a): R = σi T₀/(√3 m) (proof of (6.2)) and T₀ ≠ 0 because
  the right side of 6.1 (a) does not vanish. Added one sentence after Theorem C in `front.md`.
- In the prose of `front.md` and `back.md`, "star--square", "Bazhanov--Baxter", "Appell--Lerch" came out in the PDF as
  two hyphens (pandoc turns -- into -\/-); now en dashes (the bibliography entries are raw TeX and were right).
- Remark 8.3: the threshold (3 − √3)/6 is right: with the shift y = 2π‖α‖/T in the proof of Lemma 7.1 the exponent is
  −(2π²/T)(1/6 − ‖α‖ + ‖α‖²), negative exactly for ‖α‖ < (3 − √3)/6 (and the shift stays in the strip for ‖α‖ < 1/4).
  The symmetry statement (residue changes sign, constant term does not, A ↦ B − A) is right.
- The references were not looked up again (Fable verified them against the sources today).
- Not mine to decide: the declarations in `hexagon-metadata.json`. Corrected at Mario's request: the sentence on the roles in "Use of AI tools"
  (it says Claude Opus "made the comparison with the literature on cyclic sums"; from the handoff, the reading of that
  literature today was Fable's).

PDF rebuilt (20 pages, no overfull boxes, no undefined references) and ZIP rebuilt by the script.

## Second round (20 Dec 2026, late evening): the reordered introduction and the known identities

Brief: the entries "g_3 PAPER: THE EQUALITIES IN THEOREM A ARE NOT NEW" to "g_3 PAPER REORDERED" in the handoff (the
letters there are the old ones). Read: the abstract and the whole introduction in the new order, the two paragraphs
after Theorem C, `psi_star/v253/fm.py`; checked with my own code, `psi_star/v253/check_fm.py` (7 checks, all pass).

- **The new order** is consistent: G_m is introduced before Theorem A, every forward reference ("described further in
  Theorem C below", "compared with it after its statement") points to the right place, Theorems A and B are cited
  with their new letters everywhere (introduction, Organisation, Questions); the body uses only numbered statements.
  The abstract no longer claims anything about G_m beyond what is proved, and leads with the radial limits.
- **No remaining claim of novelty** for the equalities: the body (Sections 2 to 4, from v238) says "New here" nowhere;
  the only "not new" sentences (Lemma 6.1 (a), the equalities of Theorem C) are right.
- **The paragraphs after Theorem C**, step by step: the fourth expression (FM, Prop. 3.1) equals G_m; Lovejoy's identity
  as printed holds; after q → 1/q the case b = x/q, z = x is itself the identity "fourth sum = x^m/(1 − x) · first
  sum" (I tested the specialised identity, not only its end result), and the case b = z = 1/x gives x^{1−m} times the
  third sum on the right and, on the left, the sum of (3.2) of FM with q/x for x, which is enough because G_m(q/x) =
  G_m(x). Zagier's identity holds; at a root of unity the block ratios are exactly x^m(1 − x^m) and −x^{3m} (the
  latter for m odd and even), and inserting the closed form into the fourth expression gives G_m: I matched the
  terms by hand (the x^{3n−1} terms are the second kind of terms of N_m for j = n < m, the x^{3n+1} terms the first
  kind for j = n + 1, and the n = 0 and j = m terms close up because (−1)^m q^{−m(3m+1)/2} = −1), and numerically.
- **Changed (front.md):** "hence it holds for |x| < 1 at every root of unity" was too strong: at a root of unity the
  left side Σ x^n (xq; q)_n diverges where |x^m(1 − x^m)| > 1, which happens for |x| < 1 (e.g. x^m = −0.8; check 7).
  Now: it holds for |x| small enough that both sides converge, and then, after the summation in blocks, as an
  identity of rational functions. The argument is unaffected.
- **fm.py** is sound: its eight checks test what they say; checks 5 and 6 test the end results of the two
  specialisations (not the specialised identity), which my checks 3 and 4 add.
- Not checked: that the cited equation numbers ([Lo, (2.3), (1.18)], [FM, Prop. 3.1, (3.2)], [FKVY, Theorem 1.2,
  Proposition 2.1, (3.6), (3.7)], [FM2, (2.11)]) are the right ones (I have not seen these papers).

PDF and ZIP regenerated by the script.
