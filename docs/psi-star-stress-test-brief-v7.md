# Brief: stress test, round 7: the freedom in the laws (v67–v69), and what rounds 6 and 6b left (v49 §4, v50, v59–v61)

Written 30 Nov 2026 by Claude Opus 5.5 at Mario Klingemann's request. The author of this brief wrote none of v49–v69; it spot-checked each of them (the "Independent check" notes in the addenda). Spot checks confirm stated formulas at a few points. They do not hunt for weak places, and this round should.

**The round in one paragraph.** Round 6b (`docs/psi-star-stress-test-v6b.md`) tested the sign twist below the axis end to end with its own N and M and found no violation. It left the complete expansion at q = 1 (v49 §4) and the Habiro test (v50), both also left by round 6, and a few intermediate statements of v59–v61. Since then Fable wrote v67–v69. They no longer add formulas for the kernel integrals; they describe **all** solutions of the laws and pick out the known one by a growth condition. These are statements about modular forms on the theta group, with explicit growth rates and thresholds, which is new ground for the stress tests.

## 1. What is new (v67–v69)

- **v67** (`docs/addendum-v67.md`): Theorem 53: the free component W₁ of a solution of the continued law of the sign twist is W + E(Z)·s^h, E entire, with Z = 𝔣^{−24} and the modular form s^h = R^{1/6}θ₃(𝔣₁⁸ − 𝔣₂⁸)/𝔣⁴. Theorem 54: W is the only solution with |W₁| ≤ C·e^{κ/ε} for some κ < 5π²/12 (ε = log(1/|R|)); W itself is O(e^{κ/ε}) for every κ > 2 (Lemma P27). Remark: at R → +1 the growth of W is e^{(π²/6)/ε}, seen numerically, not proved.
- **v68** (`docs/addendum-v68.md`): Theorem 55: the same description for every scalar law y(τ) = σ(−iτ)^{−1/2}y(−1/τ) on the theta group, with threshold κ = π²e, e = δ − ¼ + 2λ; Corollaries I (Ŷ of order 2) and J (ω(−q^{1/2}), order 3, given (W3) of v54). Theorem 56: no freedom at all for 𝔪 at the nome q, for (f, ω) and for (χ₀, χ₁) (valence formula, Wronskian bound).
- **v69** (`docs/addendum-v69.md`): Theorems 57, 58: the solutions of the homogeneous law of (φ₀, φ₁) of the right shape are E₁(Z)·u + E₂(Z)·Z·ũ with two explicit generators built from the Rogers–Ramanujan functions; Φ̃ is the only solution below the rate π²/30, its own rate is (log 2)²/4.

## 2. Rules

As in rounds 1–6b (`docs/psi-star-stress-test-brief-v1.md` §2): own code; edges first; explicit constants; reproduce any violation by a second method at higher precision; do not edit the addenda or the consolidated documents; labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**.

"Own code": nothing from `psi_star/v38`, `v45/formal.py`, `v48/roots.py`, `v50/habiro_lib.py`, or `v49`–`v69` (including the check scripts of the other instance there). Your own code from earlier rounds (`psi_star/stress4/` … `stress6b/`) may be reused.

## 3. Numerical pitfalls

All of §3 of `docs/psi-star-stress-test-brief-v6.md` and `-v6b.md` applies, and round 6b's numerical notes (its report, Finding 5). New here:

- **Branches of 𝔣^a.** v68 sets 𝔣^a = R^{−a/24}(−R;R²)^a∞ with the power of the product that is 1 at R = 0, and R^a = e^{πiaτ}. Principal powers of 𝔣 itself fail once |Re τ| is large. Round 6b found that the convention for P^α matters already at Re τ = ±0.5.
- **Growth statements near |R| = 1.** The bounds of Lemma P27, Corollaries I, J and Theorem 58 (a) are tested where they are tight: near R = +1 for W (the remark of v67 §3) and wherever the series for 𝔪, ω, φ₀ converge slowly. Lambert series near |q| = 1 lose digits (round 6b: about 8 at |q| = 0.91–0.94).
- **The cusp 1.** Lemma P28 and Lemma P30 are statements at τ = 1 − 1/w, Im w large. Compute the left sides at τ (where |R| → 1), not through the transformed right sides, or the test is circular.

## 4. What to test, in order of priority

**Priority 1: the freedom and the thresholds [v67–v69].**
- Theorem 53 / 57 at many τ: the homogeneous law for E(Z)·s^h (and E₁(Z)u + E₂(Z)Zũ) with E of high degree and transcendental E, and the full law for W₁ = W + E(Z)s^h with your own N, M from round 6b.
- The thresholds. Construct a solution with E a polynomial of degree d and measure its growth near R = −1 on the radius and off it; compare with the predicted e^{π(e + 2d)·Im w}. Is 5π²/12 (v67), π²e (v68), π²/30 (v69) sharp?
- The growth of the known solutions: |W| near R = +1 against ¼|ρ₊| (the remark of v67 §3), and on the radius to −1 (v67 measured y·log|W| → 0.143); the same for 𝔪(−R), ω(−R), φ₀, φ₁. A known solution that grows faster than its threshold anywhere in the disc would break the uniqueness claims.
- Theorem 56 by reading: the valence counts in (i), (ii), the Wronskian bound in (iii), and whether the multiplier systems are consistent (a weight-½ law with the stated characters on the full group and on Γ₀(2)).

**Priority 2: the complete expansion at q = 1 [v49 §2, §4]** (left by rounds 6 and 6b). As in `docs/psi-star-stress-test-brief-v6.md`, Priority 2.

**Priority 3: the Habiro test [v50]** (left by rounds 6 and 6b). As in `docs/psi-star-stress-test-brief-v6.md`, Priority 3; Garoufalidis–Scholze–Wheeler–Zagier is in the library and read in `docs/related-arithmetic.md` §3.

**Priority 4: what round 6b left in v59–v61.** Theorem 40's closed form; Lemma P13 against your own series (Theorem 49 superseded it for S2, but it is still stated); Steps A, B of Theorem 43 against your own Theorems 20, 37; τ with |τ| > 10 near the real axis.

## 5. Deliverables

- `psi_star/stress7/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v7.md` in the format of rounds 1–6b.
- Work on a branch `stress-test-v7`. If a uniqueness claim fails beyond doubt, stop and report before going on. If time runs short, do Priority 1 and say what was left.

## 6. Context

- `docs/addendum-v67.md`–`v69.md`; for the laws they start from: v36 (Theorem 28, the pair (φ₀, φ₁)), v50–v51, v53–v54 ((W3), (Q2)), v57, v58, v65, v66 (Theorems 49–52).
- `docs/psi-star-stress-test-v6b.md` and `psi_star/stress6b/` (your own N, M and Theorems 37, 38 from last round).
- The spot checks: `psi_star/v67`–`v69` notes in the addenda; script `psi_star/v69/check_v67_69.py` (not to be reused as code).
