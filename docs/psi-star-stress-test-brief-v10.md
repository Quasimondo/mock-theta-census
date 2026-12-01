# Brief: stress test, round 10: the items every round skipped, then the member y = q (v49–v61 leftovers; v85, v86)

Written 1 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Rounds 6 to 9 each had the same items as their last priority and left them for time, five rounds running. **This round puts them first.** It is the round's main job, and the new addenda come second.

The author of this brief wrote none of the addenda. It spot-checked v85 (`psi_star/v85/check_v85.py`) and nothing of v86.

## 1. What is in the round

- **The long-skipped items** (from the briefs of rounds 6–9; their texts are in `docs/psi-star-stress-test-brief-v6.md` Priorities 2, 3 and `-v7.md` Priority 4):
  - the complete expansion at q = 1 (v49 §2, §4);
  - the Habiro test (v50 §2, §3);
  - Theorem 40's closed form and Lemma P13 (v59–v61);
  - Theorem 33 directly below the negative real axis (v51; left by round 6);
  - (W3) against a printed source (v54; left by round 6).
- **v85** (`docs/addendum-v85.md`): the member y = q. At z = −1 it is a q-hypergeometric Maass form (Bringmann–Lovejoy–Rolen), and its other side is the negative half of the same waveform. Theorem 86; Observations M1–M3.
- **v86** (`docs/addendum-v86.md`): the member y = q at general z.
  - Theorem 87: Appell–Lerch sums with a direction d, and the mean over d, 1/d.
  - The law above the axis, as the limit c₀ → ½ of Theorem Y.
  - Observations M4 (three solutions below the axis, permuted by the law), M5 (x → x + 1), M6 (radial limits at Q → ±1); z = 1.

## 2. Rules

As in rounds 1–9 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**.

"Own code" means nothing from:
- `psi_star/v38`, `v45/formal.py`, `v48/roots.py`, `v50/habiro_lib.py`;
- `v49`–`v86`, including the check scripts of the other instance there;
- `psi_star/resurgence/`.

Your own code from rounds 4–9 (`psi_star/stress4/` … `stress9/`) may be reused. That includes your Theorem 37 and your quadrature of J, I (round 9 found the quadrature reliable where the Theorem 37 series fails, at Im a > 1.5), and your N, M.

## 3. Numerical pitfalls

All of §3 of the briefs for rounds 6–9 applies. New:

- **The expansion at q = 1 needs a fit with known structure.** v49 fitted A and B together. Separating them needs a design of points in which the two exponentials e^{E/w} and e^{−31π²/(20w)} have clearly different weights, for example rays at several arg w close to ±π/2. Report the condition number of your fit.
- **Habiro-type integrality is a statement about exact rationals.** Work in exact arithmetic (fractions or a number field) to the order you report, not with floats.
- **The member y = q has no series at z = ∞** (v85 §0 item 1). The q-Borel sums of v79–v84 do not exist for it, so do not reuse `borel9.py` there without the direction d of Theorem 87.
- **Derivatives in c₀.** The law of v86 is the derivative of Theorem Y at c₀ = ½. v86 took it numerically (10⁻⁷). If you can, use an exact derivative (complex step, or differentiate the integrals under the integral sign), and report how close each side comes.

## 4. What to test, in order of priority

**Priority 1: the long-skipped items.**

- **The complete expansion at q = 1 [v49 §2, §4].**
  - On rays near the imaginary axis (|arg w| from 1.45 to 1.5655, both signs), with your own primary series to enough orders: is 𝒪 − c₀e^{E/w}S(w)A(P) = ±i·c₀e^{−31π²/(20w)}S^σ(w)B(P) to the available precision?
  - Determine A and B **separately**, as far as you can. v49 has A to P⁷ and B to P⁶, the last coefficients at 2 % and 10⁻³.
  - Is there a third exponential below the extra term? v49's fit residual was 7·10⁻³⁰: is that the next layer, or noise?
  - The sign rule: −i for arg w > 0 at q = 1; at ζ = e(1/3), +i·conj(c₀) for arg w > 0 (v49 §5). Find the extra term at N = 5 and N = 7 (round 5 found its exponent and modulus), with its constant and sign. A rule for the sign would be a finding.
- **The Habiro test [v50 §2, §3].**
  - With your own exact series: R₀, R₁, G(i), G(ir) and the golden saddle of 𝒪, to order 30 or beyond.
  - Do the denominators of f(h)f(−h) in u stay at 3 (R₀, R₁) and at 2, 3 (G)?
  - Is f at the golden saddle integral beyond order 30?
- **The Habiro prediction itself.** Read §1.6–1.7 of Garoufalidis–Scholze–Wheeler–Zagier (arXiv:2412.04241, open on arXiv; `docs/related-arithmetic.md` §3, `docs/library.md`).
  - Say whether v50 tests their statement: the symmetrisation, the variable u = q − 1, and which primes may appear.
  - Say whether their theorems cover these sums (half-integral A with base q², a phase s). If they do not, the test is still evidence, but say so.
- **Traces (v50 §3).** Reproduce N = 3, 4, 6 (the quartic fields of `related-arithmetic.md` §1) to order 16. Does the prime set {primes of the norm of 1 + 4s} hold for N = 7 or 10?
- **Already settled, do not redo.** The figure-eight coefficients that v50 quotes from memory (11/(72√−3), 697/(2(72√−3)²)) agree with the printed eq. (42) of Garoufalidis–Gu–Mariño (arXiv:2012.00062). `psi_star/resurgence/stokes/saddle.py` reproduces them from scratch: the difference is 0, 0, 3·10⁻¹⁸ after the normalisation e^{ħ/24}.
- **v59–v61.** Theorem 40's closed form, with your own series and integrals. Lemma P13 against your own series: Theorem 49 superseded it for S2, but it is still stated. τ with |τ| > 10 near the real axis.
- **Theorem 33 directly below the negative real axis** (|Im τ| < 0.1). No independent evaluation of N reached there in round 6. Round 9's quadrature of J, I may now reach it.
- **(W3) against a printed source** (Watson 1936; Gordon–McIntosh; or a modern survey), if you can reach one. If you cannot, say so.

**Priority 2: the member y = q [v85, v86].**

- **v85:**
  - The Bringmann–Lovejoy–Rolen formula (Prop. 3.2 at k = ℓ = 1) is already exact to q¹⁵⁰⁰ in the spot check. Check Theorem 1.1 (the Maass form) against their paper if you can reach it.
  - **Observation M1 at all nine roots of v85**, with an extrapolation better than the spot check's (it reached 3–4 digits at four roots).
  - Observation M3.
  - Theorem 86 and the rule Θr(±1) = ∓½Q^{1/4}: test them on the lattice z = −Qᵏ for |k| ≤ 6.
- **v86:**
  - Theorem 87 (a), (b), (c) at generic d and ζ, near the poles −d^{−2}Q^{ℤ+1/2}, and for d near B^ℤ.
  - **The law above the axis** (§0 item 3) against 𝒢 itself, at the points of round 4 and closer to the real axis.
  - **Observation M4:** the three relations and their controls, at more a (off the lattice) and more x, including Re x of both signs and Im x down to −0.1.
  - **M5**, and the claim that S acts as (2 3) and T as (1 2). Check that these generate the whole group of order six on the three solutions.
  - **M6:** the radial limits of Ĝ^{(1)}, Ĝ^{(2)}, Ĝ^{(3)} at Q → 1 and Q → −1, and at one more root (Q → i). Which solution glues at which cusp? That is the open question of v86 §0 item 8.
  - **z = 1 (§0 item 9):** the growth e^{c/ε} with c ≈ 0.02 at arg q ≈ 37ε. Confirm c and the location of the maximum by your own evaluation.

**Priority 3: what round 9 left.**
- Theorem 84's control at points other than z = −1, −1/R², where the right and wrong pairings can be told apart (round 9 §1.14).
- Theorem 33's corollaries near the cuts (Lemma P5 (ii)), if time allows.

## 5. Deliverables

- `psi_star/stress10/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v10.md` in the format of rounds 1–9.
- Work on a branch `stress-test-v10`.
- **If time runs short, report what you did of Priority 1 and stop. Do not skip Priority 1 for Priority 2.** If any item of Priority 1 cannot be done (for example a paper you cannot reach), say what blocked it, so that it can be supplied.

## 6. Context

- **For Priority 1:**
  - `docs/addendum-v49.md`, `v50.md`, `v51.md`, `v54.md`, `v59.md`–`v61.md`;
  - `docs/related-arithmetic.md`, `docs/library.md`;
  - the reports of rounds 5 and 6 (`docs/psi-star-stress-test-v5.md`, `-v6.md`; the extra term at N = 3, 5, 7 and the Bessel series);
  - `psi_star/stress5/`, `stress6/`.
- **For Priority 2:** `docs/addendum-v85.md`, `v86.md`; for what they build on, v42 (Theorem 32), v35 (Theorem Y′), v64 (m(x, q, z)), v79–v84 (the sums with a direction).
- **The spot check:** `psi_star/v85/check_v85.py` (not to be reused as code).
