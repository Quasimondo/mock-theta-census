# Brief: stress test, round 23a: the z-family at the roots of unity e^{2πi/X}: the uniform volume rule, the odd X, the boundary layer, the Stokes line and the kernel term (v248, v252, v254–v259, v262, v263)

## 0. Round 23

Written 23 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. The last adversarial round (22) was on 11 Dec. Since then 65 addenda (v209–v273) have been checked by a second instance, but none has been stress-tested. Round 23 aims at the parts that are **not formalised in Lean** and that rest on analysis or on certified numerics. Five briefs:
- **23a, this one:** the z-family at e^{2πi/X} on the real line x = 1/X (v248, v252, v254–v259, v262, v263);
- **23b:** the z-family inside the disc at an angle, the certified contours (v264–v270);
- **23c:** the odd–even partitions after v213 (v214–v230, v232);
- **23d:** the volume rule at e^{2πih/k} and the zeros of 𝒲_{[h]} (v260, v261, v272, v273);
- **23e:** the congruences mod 4 and mod 8 (v235, v244, v245, v247).

Run each in a fresh session. The briefs are independent. Results that `lean/lean-status.json` lists as **proved** need no test beyond a control.

**The z-family paper is being written from this block** (`papers/zfamily-*`, Part I in progress). A problem found here saves a correction in the paper. That makes 23a and 23b the first two to run.

The author of this brief wrote none of these addenda. He checked all of them as the second instance (`check_vNNN*.py` in `psi_star/vNNN/`). Those checks read the proofs and spot-tested; they did not attack the statements on their whole domains.

## 1. Why these items

v248 and v252 were written by Gemini Neon, the rest by Claude Fable 5.2. Together they give F(z; e^{2πi/X}) for 0 < a < 1, z = e^{2πia}, X → ∞:

- **The uniform volume rule** (v252 Theorem 279, v255 Theorem 284, v262 Theorem 295, v263 Theorem 297, Corollaries 129, 130). The relative error is at most C(1/X + |W|e^{−2κ} + X^{−1/2}e^{−κ}), with one constant on all of (0, 1) and both parities.
- **The kernel term** i·P·e^{−πia}·J(a/b) = 1/(1 − 2z) + O(1/X): uniformly on 0 < a ≤ a₁ < log 2/(2π) for J − I (v262 Theorem 294), and on [a₁, 1] for J (v263 Theorem 296).
- **The boundary layer a = c/X** (v255 Corollary 116, v256 Theorem 285, Corollaries 117, 118). The relative error there is φ^{1−2c} at odd X and φ^{1−c}X^{−1/2} for the kernel.
- **The odd X:** the exact formula (v254 Theorem 282), the Stokes line θ_c of the dual series (v257 Theorems 286, 287, Corollary 119), and the coefficient c_X(a) (v258 Theorem 288, with its exact zeros at 5 | X).
- **The lattice values of the state integral** (v259 Theorems 289, 290, Corollaries 121–123).
- **All-orders Laplace asymptotics** (v248 Theorems 271, 272, Corollary 112), the second term −2πi·s̄₁/X.

Most constants are "there is C". A stress test can still find a wrong exponent, a wrong constant term (as happened with the G, H bound of v236, found by Lean on 23 Dec), or a uniformity that fails at an edge.

## 2. Rules

As in rounds 1–22 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants where the text gives them;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**, and for readings **holds** / **gap**.

"Own code" means nothing from `psi_star/v12` … `v26` and `psi_star/v248` … `v263`, including the check scripts of the second instance. Earlier stress-test code of your own may be reused; say which.

**Readings count as tests.** For each proof read, say whether you read it line by line and what it leans on that you did not re-read.

## 3. Pitfalls

- **Faddeev's Φ_b at small b = X^{−1/2}.** The integral formula of Φ_b converges slowly when b is small. Use the product formula at a complex b (Im b² > 0) and take the limit to the real line, or the representation of v12 §1. Check |Φ_b(x)Φ_b(−x)| against its closed form before you trust any integral.
- **The normalisation P = 2^{−1/2}e^{π²/(12t)+t/6}/b is huge, and the kernel term is a difference J − I of two integrals of size P⁻¹.** Compute J − I as one integral (v256 Lemma P345 gives a form), not as a difference, or you will lose all digits near a = 0.
- **Relative errors of order 1/X** need X up to a few hundred to be seen. Fit c₁/X + c₂/X² against several X, and report the fitted constant, not a single ratio.
- **The layer a = c/X** is the hardest edge: test c = 0.05, 0.5, 2, 5 at both parities. The statements change form at θ = θ_c (v257) and at a₁ = log 2/(2π) (v262); test on both sides of each.
- **"Uniform on (0, 1)"** (Corollary 130) must be tested near a = 1 as well as near a = 0. The side a → 1 is z → 1 from the other side.
- **Branches.** Li₂, the square roots in Π(a, X) and the root W of W² + W = 1/z: state the branch you use and check it against one point of the text's tables.

## 4. What to test, in order of priority

**Priority 1: the volume rule with one bound (v252, v255, v262, v263).**
- Compute the left side exactly, for X up to 400 at both parities. At even X, F(z; e^{2πi/X}) is a finite sum: the factor 1 + q^{X/2} = 0 ends it. At odd X the text's object is S_X(z), the sum of the first X terms (v254 §0, v255). Compare with the three-term formula: growing saddle + decaying saddle + 1/(1 − 2z), with the factor (1 − 2z^X)/(1 − 2z) at odd X where the text has it.
- Fit the relative error and test Corollary 130's form C(1/X + |W|e^{−2κ} + X^{−1/2}e^{−κ}) at a = 0.01, 0.05, 0.1, 0.3, 0.5, 0.7, 0.9, 0.95, 0.99. Does one C serve all a?
- The layers for the four c above: a = c/X (Corollaries 116, 117: relative error φ^{1−2c} at both parities) and a = 1 − c/X (Corollary 131: φ^{−1−2c} + O(X^{−1/2})). Test the exponents; do not take them from the text.

**Priority 2: the kernel term (v256, v262, v263).**
- Theorem 294 for 0 < a ≤ a₁ with a₁ close to log 2/(2π) = 0.1103 (take a₁ = 0.11), and Theorem 296 on [a₁, 1] including a = 1. Report how the O(1/X) constant behaves as a₁ → log 2/(2π).
- Theorem 285 in the layer: the endpoint at w = 0 and the constant κ_e. *(Corrected 24 Dec 2026, after the run: the brief also named a constant 'κ_o', which does not occur in any addendum; the odd-X layer is in Corollaries 116–118. The tester noticed and tested κ_e.)*

**Priority 3: odd X and the Stokes line (v254, v257, v258).**
- Theorem 282 (the exact formula at odd X) at five a and X ≤ 41: exact against the finite sum.
- Theorem 287: the radial limit of F at the odd roots for |θ| > θ_c, and the growth for |θ| < θ_c, at three X and on both sides of θ_c.
- Theorem 288: c_X(a) ≠ 0 on compact K ⊂ (0, 1) for large odd X, and the exact zeros at z = e^{2πi/X} when 5 | X (X = 5, 15, 25, 35, 45).

**Priority 4: v259 and v248.**
- Theorems 289, 290: I(mb + n/b) = λ_{m,n}·I(0) at 6 lattice points and three x, both in the upper half-plane and at real x (Corollary 121 (1)).
- Theorem 271: the all-orders expansion of the state integrals to four orders at two z; Theorem 272: the second term −2πi·s̄₁/X.

## 5. Deliverables

- `psi_star/stress23a/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v23a.md` in the format of round 22, with sections **Readings** and **Not tested**.
- Work on a branch `stress-test-v23a`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/zfamily-theorems-v1.md` (Parts 1–13, the notation), `docs/addendum-v12.md`, `v16`, `v19`, `v22`, `v23`, `v25` (the integrals, Lemma J, Theorem 15);
- `docs/addendum-v248.md`, `v252.md`, `v254.md` … `v259.md`, `v262.md`, `v263.md`, with the check notes at their tops;
- `docs/checking-pitfalls.md`.
