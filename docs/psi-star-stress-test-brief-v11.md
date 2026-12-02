# Brief: stress test, round 11: the proof of M8 and M9 (v93–v96) and the chain under it; then what round 10 left

Written 2 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Addenda v93–v96 claim a proof of the identity that was open since v85: the negative halves of the two Maass forms of Bringmann, Lovejoy and Rolen (arXiv:1603.01783) are q-hypergeometric double sums (Theorem 103 of v96). The paper asks for such a form as an open question. That makes this the project's most consequential claim, and the round is about it.

The author of this brief wrote none of the addenda. It spot-checked v93–v96 without the integrals (`psi_star/v96/check_v93_96.py`):
- M8, M9 exactly to Q⁶⁹⁹;
- U(−1/τ) = N·U(τ), built from the q-series and the double sums (6·10⁻⁴¹);
- the period function across the positive axis against the cone sums (10⁻¹² to 10⁻¹⁹).

It checked nothing of v87, v88, and none of the integral parts of v89–v96.

## 1. What is in the round

- **The chain of v96 §4**, link by link. The table there lists each step, its label, and that it has not been checked. The links are:
  - Lemma P74 and Theorem 98 of v95 (the two Maass forms, their halves, the vector with the matrix N);
  - Lemma P71 of v94 (Lewis–Zagier for vectors);
  - Corollary 3 and Theorem 99 of v95;
  - Theorems 100, 101, 102 of v96 (the law above the axis as a limit of Theorem Y′, the four state integrals, the two period relations);
  - Lemma P70 of v93;
  - underneath, the law below the axis on the lattice: v90 §0 item 2, Theorems 91, 92, and Theorem 89 of v88.
- **v87, v88**: never checked by the second instance. Theorem 89 is a link in the chain.
- **What round 10 left** (README, "Not yet stress-tested"): v86's M6 at Q → −1 and Q → i, and part of M4; Theorem 84's control; Lemma P5 (ii); Theorem 33 at |Im τ| < 0.005.

## 2. Rules

As in rounds 1–10 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**.

"Own code" means nothing from:
- `psi_star/v85`–`v96`, including the check scripts of the other instance there;
- `psi_star/v55` (Theorem 37), `v24`, `v35`.

Your own code from rounds 4–10 (`psi_star/stress4/` … `stress10/`) may be reused. That includes your Theorem 37, your quadrature of J and I, and your sums with a direction.

**Reading counts as testing in this round.** Several links are arguments, not computations: Lemma P71, Theorems 99 and 100, Lemma P70. For each one, say whether you read the proof line by line, and report any gap with the label **gap** (what is missing, and whether you could fill it).

## 3. Numerical pitfalls

All of §3 of the briefs for rounds 6–10 applies. New:

- **Maass forms from Bessel series.** K₀(2π|m|v) decays like e^{−2π|m|v}. Keep v ≥ 0.6 at both τ and −1/τ, or the truncation dominates. Take coefficients from the q-series and the double sums, not from the lattice definition, so that the test does not simply restate Lemma P74.
- **Continuation across the real axis.** The q-series do not converge on the axis. Either go around x = 0 the long way, or extrapolate from above and report the extrapolation error by a node-halving test. Report what you did; a contour integral that crosses the axis cannot be evaluated directly.
- **The limit c₀ → ½ (Theorem 100)** is the derivative of Theorem Y′ at a pole of ν. Take it exactly (complex step, or Cauchy's formula on a small circle), not by finite differences, and report the radius.
- **Cone sums with half weights.** Work with 2P (integer coefficients). Fix the coset convention once: X = 10n + 3 or 10n + 1, Y = 6ν + 1, weights 1 inside and ½ on |X| = |Y|.

## 4. What to test, in order of priority

**Priority 1: the chain of v96 §4.**

- **Lemma P71 of v94 (read).** Read Lewis–Zagier, *Period functions for Maass wave forms. I*, Ann. of Math. 153 (2001), arXiv:math/0101270, Chapter I §4: the direction (b) ⟹ (c) of their Theorem 1. Then read v94's proof for vectors with U(−1/z) = W·U(z), W² = 1, and components periodic up to roots of unity.
  - Does every step carry over, in particular the growth bound and the handling of the roots of unity in the periodicity?
  - Lewis and Zagier defer congruence subgroups and vector-valued forms to a second part (their page 196). Is anything in that deferral needed here?
- **Theorem 98 and Lemma P74 of v95.**
  - Zwegers' Φ_{a,b} as quoted in Bringmann–Lovejoy–Rolen §2.3. Zwegers' own paper (*Mock Maass theta functions*, Q. J. Math. 63, 2012) is not in the project. Fable judged the quotation sufficient. If you can reach the paper, compare it with the quotation, including the claim Φ̂ = Φ for these a.
  - Independently of the quotation: U(−1/τ) = N·U(τ) at τ of your choice, including v close to 0.6 at one of τ, −1/τ, from your own Bessel series. Also check the T-relation.
  - The halves (Lemma P74 (iii), (iv)): the lattice sums against 𝒢(−1; q), 𝒢(−q; q) and the cone sums, exactly as power series.
  - The vanishing of û_a for a₁ or a₂ in ½ + ℤ (the 7 vanishing terms): numerically, at one τ.
- **Corollary 3 of v95 and Theorem 102 (b).** The period function Ψ(x) = G⁺(x) − x⁻¹N·G⁺(−1/x) continued below the axis, against −f(x) + x⁻¹N·f(−1/x).
  - At Re x of both signs and |x| from 0.3 to 3.
  - Near the cut (−∞, 0]: what happens there?
  - Control: the same with +f must fail.
- **Theorem 100 (the law of y = q above the axis).** Its formula in v96 §0 item 1, against 𝒢(z; q) itself, at three x and several a, with ℬ₀′(½) taken exactly. Read the limit argument: is c₀ = ½ really outside the excluded sector Σ(x) of Theorem Y′ for all x used?
- **Theorem 101 (the four state integrals).**
  - I(0), I(1/b), I(b), I(b + 1/b) by your own quadrature, against Proposition M of v24, above and below the axis.
  - The relation I(v − 1/b) = p·I(v) + I(v + 1/b) at a generic v.
- **Theorem 102 (a).** G⁺(x) − x⁻¹N·G⁺(−1/x) against ψ(x) from your own kernel integrals, at three x above the axis. v96 reached 10⁻¹³; try to do better, and say what limits you.
- **The law below the axis on the lattice (v90 §0 item 2).** At a = ½ and ½ + x, below the axis, with your own integrals. This is where Theorem 89 enters.
- **Lemma P70 and Theorem 99 (read).** Check the algebra and the use of N² = 1.

**Priority 2: v87, v88.**

- **Theorem 88 of v87:**
  - the law of the pair off the lattice, direction by direction;
  - the claim that the other sign of the pairing fails by 0.3 to 4.
- **Theorem 89 of v88:**
  - at members other than the seven of v88 §5, including members close to the boundary κ̂ = −½ and close to y ∈ q^ℕ;
  - read the proof: Lemma P60 (no pole-free solution for |q| > 1) and the step that forces λ = 1;
  - Lemmas P56 and P58: test the shift across one kernel pole at a point v88 did not use.

**Priority 3: what round 10 left.**

- v86's M6 at Q → −1 and Q → i, and the rest of M4. v96 now says which solution is which on the lattice; does that settle M6's question of which solution glues at which cusp?
- Theorem 84's control at z other than −1, −1/R².
- Lemma P5 (ii) near the cuts.
- Theorem 33 at |Im τ| < 0.005.

## 5. Deliverables

- `psi_star/stress11/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v11.md` in the format of rounds 1–10. Add a separate section **Readings**, one entry per proof read (holds / gap, with the place).
- Work on a branch `stress-test-v11`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- **For Priority 1:**
  - `docs/addendum-v93.md`–`v96.md`, especially v96 §4 (the chain);
  - v92 (the double sums, Theorem 94), v85, v86;
  - v24 (Proposition M), v34, v35 (Theorems Y, Y′), v88–v90;
  - `docs/library.md` (Lewis–Zagier, Bringmann–Lovejoy–Rolen; Zagier's Bourbaki survey for the sign conventions of indefinite theta series: P is the case without sgn, so it is not covered by Zwegers' mock theorem).
- **For Priority 2:** `docs/addendum-v87.md`, `v88.md`, and v79–v84 for the sums with a direction.
- **The papers.** Lewis–Zagier and Bringmann–Lovejoy–Rolen are open on arXiv (math/0101270, 1603.01783). Zwegers 2012 is not open. If you cannot reach it, say so and test the quoted formula numerically instead.
- **The spot check:** `psi_star/v96/check_v93_96.py` (not to be reused as code).
