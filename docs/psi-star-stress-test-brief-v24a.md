# Brief: stress test, round 24a: the odd–even partitions at q = −1 — the Borel function, the dual factor law and the computer-assisted lemmas (v222, v223, v225–v230)

Written 24 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. This is **24a**. Run it in a fresh session.

## 0. Round 24

Round 24 has five briefs:

- **24a:** the block of the odd–even partitions at q = −1. Round 23c reached only its first priority: v222 Theorem 235 (a) and v230 Corollary 95. Lean has none of it.
- **24b:** the rest of the odd–even partitions that round 23c did not reach: the circle, the recipes for the coefficients, the remaining cut series, and n up to 10⁵.
- **24c:** the z-family at roots of unity of any order, the amplitude and its zeros. These are v231, v234, v236, v237, v241 and v246, in the parts that are not in Lean.
- **24d:** the z-family paper, Part I (`papers/zfamily-1-exact-formula/`), as a whole, adversarially, before it is submitted.
- **24e:** low priority: the observations and audits of v100–v136 and the second Bringmann–Lovejoy–Rolen family (v209), which were never stress-tested.

The five are independent of each other.

**One session per brief.** In round 23 one session ran three briefs, and the third (23c) had to stop after its first priority.

## 1. Why these items

v222–v230 (Claude Fable 5.2, 15–17 Dec) prove the behaviour of 𝒪(q) = Σ_m q^{m(m+1)/2}/(q²; q²)_m at q = −1. The ingredients are:
- the Borel function 𝔟_i;
- the series β_j;
- the two combinations K₋ (recessive) and K₊ (dominant) of the functions G(±i; q);
- the dual factor law with factorial remainders up to the imaginary axis.

Seven of the lemmas are **computer-assisted** (P281, P283, P285, P290, P293, P296, P299). The second instance reran those scripts but did not rebuild them. Nothing of this block is in Lean, and round 23c read none of it. The results feed v232 Theorem 243, the sharp form of Conjecture 1, which round 23c tested only numerically.

Notation as in v218 §0 and v222 §0:
- p, the dual nome at q = −1;
- τ = t(1 + iσ);
- V = Cl₂(π/3);
- the series Σβ_jτ^j of the saddle û = π/3;
- K₋ = o₁(p)·G(i; q) + e₁(p)·G(−i; q) (v227).

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v189` … `v232`, including the check scripts. Your own β_j from rounds 4b and 23c may be reused: their accuracy was measured there (useful to j ≈ 90). Say how you extend them if you need more.

## 3. Pitfalls

- **Branch cuts in ball arithmetic.** Round 23b found that Arb returns a finite hull of both sides when a ball straddles the cut of log(1 + e^w) or Li₂. It does not flag it. A certificate built on such a value is meaningless. Write an explicit detector for every function with a cut, and test it on boxes that you know cross the cut.
- **Rebuild, do not rerun.** From the json files or the text, take only the data that define the contours (lines, rays, heights, directions). Compute every enclosure with your own code.
- **"Uniformly up to the imaginary axis"** (v228, v229) means σ → ∞, that is arg τ → π/2. Test at arg τ = 80°, 85°, 89° as well as at 45°. This edge is where the statements could fail.
- **Lateral Borel sums** (v228 Observation M95): fix the direction of the ray and say which side of the Stokes line you are on. The two sums differ by an exponentially small term that is easy to mistake for an error.
- **The rate 0.362** (v229) and the radii 0.48 (v222) and 1.95 (v230) are claims about singularities of 𝔟_i and of the Borel function of α_j. Locate the nearest singularity numerically (ratio test, Padé or Domb–Sykes), and say how far it is from the stated radius. Inside the radius the bound holds trivially; what matters is that no singularity lies inside.

## 4. What to test, in order of priority

**Priority 1: rebuild the certificates.**
- Lemmas P281 (v222), P283 (v223), P285 (v225), P290 (v227), P293 (v228), P296 (v229), P299 (v230).
- For each, state what is certified (|f| bounds, winding numbers, lines of descent, rate inequalities), rebuild it with your own interval code, and report the sampled true margin next to the certified one.
- Test that the boxes cover the stated ranges and that the pieces meet at their end points.

**Priority 2: the statements against direct computation.**
- **Theorem 235 (b), (c) (v222):** |β_j| ≤ K·j!·0.48^{−j}. Locate the singularities of 𝔟_i. Is the nearest one outside the disc of radius 0.48, and at what radius is it?
- **Theorem 237 (v227):** K₋ has the size and leading term of the second saddle series. Compute G(±i; q) from the series at q = −e^{−τ} for |τ| from 0.3 down to 0.02 and arg τ from 0° to 89°.
- **Theorem 238 (v228):** the dual factor law with K₊. Same grid. Check 𝒪(−q) against the right side of the law, with the series cut where the text cuts it.
- **Theorem 239 (v229):** |K₊ − series cut at J| ≤ C·J²·Γ(J + ½)·(|τ|/0.362)^J. Find the C your data need at each J, and check that the error at the cut J ≈ 0.35/|τ| is of size e^{−0.362/|τ|}.
- **Theorem 236 (v225):** −2p(n) = cut series at q = −1 + S₆(n) + O(n^{−1}e^{√(Vn)/3}), against the exact p(n) to n = 33 000 (the range of round 23c) or further.
- **Theorem 240, Corollary 95 (v230):** the conjugate saddle, the radius 1.95, and the convergence of M(n). Round 23c tested Corollary 95 only through the tail of M; test the radius.
- **Corollaries 89–94.**

**Priority 3: numerical observations and readings.**
- **Observations:** M89 (v223), M93, M94 (v226), M95 (v228).
- **Readings, line by line:**
  - Lemma P291 (v227: from H to ℒ′, Phragmén–Lindelöf);
  - Lemma P294 (v228);
  - Lemma P297 (v229);
  - Lemma P298 (v230, the saddle series as a rational function of the saddle point).

## 5. Deliverables

- `psi_star/stress24a/`: one script per block, fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v24a.md` in the format of round 23 (`docs/psi-star-stress-test-v23b.md`), with sections **Readings** and **Not tested**.
- Work on a branch `stress-test-v24a`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v222.md`, `v223`, `v225` … `v230`, with the check notes at their tops;
- `docs/addendum-v210.md` (Lemmas P238, P239: ρ̂ and the convolution exponential, now proved in Lean), `v218` (Lemma P268, whose proof of (c) was corrected on 24 Dec);
- `docs/psi-star-stress-test-v23b.md` (the method used for certificates and branch cuts), `docs/psi-star-stress-test-v23c.md` (the exact coefficients, β_j accuracy);
- `docs/checking-pitfalls.md`.
