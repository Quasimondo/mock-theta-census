# Stress test, round 23b: the z-family inside the disc at an angle — the kernel term, the growing integral and the certified contours (v264–v270)

24 Dec 2026. **Tester: Claude Opus 5.5.** Brief: `docs/psi-star-stress-test-brief-v23b.md`. Scripts: `psi_star/stress23b/` (README there), output `psi_star/stress23b/run_log.txt`, branch `stress-test-v23b`.

**Own code.** Nothing from `psi_star/v12` … `v26` or `psi_star/v264` … `v270` was imported or copied, and the certificate scripts of v267–v270 were not opened. From the json files I read only the contour data the text fixes: per box of a, the direction θ, the height η_L, the case, s₂, R, h and the step angle. Everything else was computed with my own interval code (python-flint 0.9.0, Arb): the ranges of the parameters, the corners, the rates, the geometry. Faddeev's Φ_b and the line test are my own from round 23a (`phib.py`, `contour.py`).

## Summary

- **All five certificates were rebuilt independently, and all five certify:** v267 Lemma P362, v268 Lemma P363, v269 Lemma P364 (b) (both windows) and (c), and v270 Lemma P365. The verdict is the same at 64 and 128 bits.
  - The worst true margins, from floating-point sampling along the contours, agree with the text:
    - 0.1692 for v267 (a = 0.30, on the ray of zeros);
    - 0.0605 for v268 (a = 0.05, at the point X next to iπ);
    - 0.4465 and 0.1822 for the two windows of v269 (b);
    - 0.0628 for v269 (c) (a = 0.99, on the real axis: the rate η\* = 2π(1 − a));
    - 0.515 for v270.
  - There is room: the v267 contour still certifies with c = 0.15 in place of 0.05, and the v268 contour with c = 0.05 in place of 0.02. Both fail, as they must, when c exceeds the true minimum (0.18 and 0.07).
- **Branch cuts.** Arb does not flag a ball that straddles the cut of log(1 + e^w) or Li₂(−e^w): it returns a finite hull of both sides (self-test in the log: for w = 1 + i(π ± 0.1) it gives `[± 0.631] + [± 3.15]j`). A mean value enclosure built on such a value would be meaningless. So every box is tested against the cut set {Re w ≥ 0, Im w ≡ π mod 2π} by an explicit detector, tested on three boxes. No box of any contour meets it.
- **Cover and joints.** The a-boxes are contiguous: [0.05, 0.30] (25 boxes), [0.30, 0.95] (65), [0.95, 0.99] (16), [0.95, 1] (20). Every piece is certified on the hull, over its a-box, of its actual parameter range, and consecutive pieces share their exact end points (the corners are computed with Arb as intersections). The angles are covered too: v268 gives 0 … ε₁(a) (at least 15°) and the two windows of v269 (b) give 15° … 60°.
- **The thinnest geometric margin:** λ(corner) ≤ 0 in the box [0.45, 0.46] of v267 (true value −0.031 at a = 0.45). It certifies on 8 sub-boxes, not on the whole box.
- **One documentation gap (no consequence).** For a ≥ 0.25, `windows.json` caps s₂ at 0.3, while v269 says the contour is "the contour of v268 §1", where s₂ is half the distance to X (0.3016 … 0.3198 there). Both versions certify.
- **Priority 2, G = T_grow·(1 + O(|x|)):** holds at every tested point inside the statements. (G/T_grow − 1)/t converges, at every angle 0° … 60°, to **one** complex number per a, as an expansion in t requires. That number agrees to 4 digits with c₁^{int}(W₀; 0) + 1/6, the closed form of v248 Theorem 271 (2) plus the e^{t/6} of P:

  | a | 0.05 | 0.10 | 0.30 | 0.50 | 0.95 | 0.99 | 1 |
  |---|---|---|---|---|---|---|---|
  | limit (all angles) | 0.1844 − 0.0086i | 0.1879 − 0.0169i | 0.2285 − 0.0339i | 0.2500 + 0.0321i | 0.1834 + 0.0040i | 0.1833 + 0.0008i | 0.1833 + 0.0000i |
  | c₁^{int}(W₀; 0) + 1/6 | 0.1844 − 0.0086i | 0.1879 − 0.0169i | 0.2284 − 0.0339i | 0.2500 + 0.0321i | 0.1834 + 0.0040i | 0.1833 + 0.0008i | 0.1833 + 0.0000i |

  G was computed on straight lines in the y-plane, not on the polygons of the text, and the two lines agree to 10⁻¹⁴.
- **Priority 3:**
  - Theorem 298 holds at all 10 points, a = 0.01 and a = 1 included: (K − 1/(1 − 2z))/t stays bounded and tends to c₁ = −3z/(1 − 2z)³ where |x| ≪ a.
  - F from its series satisfies the decomposition of Corollary 132 at 11 points: the remainder is ≤ 2.3·|x|·(1 + |G|) at 10 of them, and at the 11th (a = 0.1, 30°) it tends to |2πc₁|·|x| = 8.0·|x|, the first correction of the kernel term. F also satisfies the law with T_grow (Corollaries 134, 136, 137). At z = 1, 45° and 60° the decaying term is 10⁻⁴⁵ and F = T_grow + 1/(1 − 2z) + O(|x|·|T_grow|).
  - At one point (a = 0.1, 30°), F − G − K − i·P·e^{−πia}(J − I) vanishes to 10⁻¹³: Theorem Z at an angle with Lemma P358.
  - Corollary 133 (r_k ≤ 0) holds.
- **Readings:**
  - v264 Lemma P358: read line by line, **holds**.
  - v265 Lemma P360: read line by line except the in-strip facts it takes from Lemma P357 (read in 23a), **holds**.
  - v265 Lemma P359: read, **holds**.
  - v269 Theorem 301, how the windows are assembled: **holds**.
- **Could not test:** G at arg x = 0 for a = 0.05 and 0.1 at |x| ≤ 1/160. Straight lines lose all digits there, and at |x| ≥ 1/80 the values are not yet in the asymptotic regime. This is the passage next to iπ. At real x, 23a covers the same G through the exact sums.

## Table

| # | item | test | label |
|---|---|---|---|
| 1 | v267 Lemma P362 | own certificate, 65 boxes, 2062 interval boxes; geometry (ii), (iii) on 8 sub-boxes each; rates of both infinite rays | **holds** (certified); sampled min Im D/m = 0.1692, max Re D/m = −0.404 |
| 2 | v268 Lemma P363 | own certificate, 25 boxes, 6421 interval boxes; staircase of angles as in the text | **holds** (certified, also with c = 0.05); sampled min 0.0605 |
| 3 | v269 Lemma P364 (b) | both windows, conditions Im(e^{−iε′}D), Im(e^{−iε″}D) ≥ 0.05·m | **holds** (certified); sampled 0.4465, 0.1822; s₂ in the json differs from the text for a ≥ 0.25, both certify |
| 4 | v269 Lemma P364 (c) | 16 boxes of width 0.0025 | **holds** (certified); sampled min 0.0628 = η\*(0.99) |
| 5 | v270 Lemma P365 | 20 boxes, the ray r − i, analytic branch of W₀ up to a = 1 | **holds** (certified); sampled min 0.515 |
| 6 | cuts, cover, joints | explicit cut detector (Arb does not flag); contiguous boxes; shared end points | **holds** |
| 7 | Thm 299 | a = 0.3, 0.5, 0.95; 5 angles; \|x\| = 1/20 … 1/300 | **holds**; c₁ as in the Summary table |
| 8 | Thm 300 | a = 0.05, 0.1 | **holds** at 15° … 60° (above ε₁(a) this is Theorem 301); **could not test** at 0° for \|x\| ≤ 1/160 |
| 9 | Thm 301 | a = 0.99, 5 angles | **holds** |
| 10 | Thm 302 | a = 0.95, 0.99, 1, 5 angles | **holds**; at a = 1 the limit 0.1833 = 1/6 + c₁^{int}(1/φ; 0) |
| 11 | Thm 298 | 10 points (a, ε) incl. a = 0.01, a = 1; forms (a), (b) where they apply | **holds**; where both apply they give the same numbers |
| 12 | Cor 132/134/136/137 | F from the series at 11 points, \|x\| = 1/20, 1/40, 1/80 | **holds** |
| 13 | Cor 133 | sup of r_k over the allowed ε, a = 10⁻⁴ … 0.999, step 10⁻⁴ | **holds** (r_k ≤ 0); the numerical "≤ −0.003" of the check note is grid-dependent, see Details |
| R1 | v264 Lemma P358 | reading | **holds** |
| R2 | v265 Lemmas P359, P360 | reading | **holds** |
| R3 | v269 Theorem 301 (assembly) | reading | **holds** |

## Details

**The certificates (method).** In the notation of v267, D(w) = V(w) − V(w₀). A condition is a pair (ρ, c) with Im(ρD) ≥ c·min(d², d): (1, c) and (−i, 0) for Lemmas P362, P363, P365, and (e^{−iε′}, c), (e^{−iε″}, c) for the windows.

- *The core* (|s| ≤ 0.3 on the line of v267; the whole core −0.25 ≤ s ≤ s₂ in v268). I use D(w₀ + sd) = s²∫₀¹(1 − τ)d²V″(w₀ + τsd)dτ. The weights are non-negative and sum to ½. So Im(ρD) ≥ (s²/2)·min Im(ρd²V″) over the segment, which is enclosed on boxes of (σ, a).
- *Every other finite piece* is a function w(p, a) of a parameter and a. I use the mean value form D(p_c, a_c) + G_p·[−r_p, r_p] + G_a·[−r_a, r_a], with G_p = V′·∂w/∂p and G_a = V′·∂w/∂a − 2πi(w − w₀(a)). The second term comes from d/da V(w₀(a); a) = −2πi·w₀, because V′(w₀) = 0. The target is c·min(d_max², d_max), with d_max the upper bound of the distance on the box. Boxes are bisected on failure.
- *W₀ on a ball of a.* The square root is taken with a branch that is analytic on the ball: the principal root if 1 + 4/z misses (−∞, 0], otherwise i·√(−(1 + 4/z)). The sign is fixed at the midpoint. The naive enclosure is intersected with a centred form. Im W₀ > 0 is then required, except in v270, where the branch (−1 + √(1 + 4/z))/2 with Re(1 + 4/z) > 0 is used up to a = 1, as the text says. A first version with only the principal root failed near a ≈ 0.29 and 0.71, where 1 + 4/z crosses the imaginary axis, and in boxes where the enclosure was too wide (an own slip, corrected).
- *The infinite rays.* A point certificate at the first point, with the linear target c·d, and a rate: on the left ray Im(ρV′) ≤ −cos ε·μ, with μ = η_L − η\* − arcsin(e^{r₀}) and Re V′ > 0 for r₀ < −log φ; on the real axis the rate is η\* (cos ε·η\* for the windows); on the ray r − i of v270 it is h = 1. The script checks μ ≥ c (or cos ε″·μ ≥ c), η\* ≥ c, and r₀ < −log φ (the start of the real axis must be > −log φ).
- *Geometry.* On 8 sub-boxes of each a-box I check: η_L < 3π − 0.1 (v270: < π − 1.8); π − Im w₀ > ½ (v268: > 0.08); |s| ≥ 0.45 / 0.09 / 2.2 on both sides of w₀; Re w < 0 where the line crosses Im w = π; λ(corner) ≤ 0. In case B of v267: u_meet > 0 and u_meet < u_top. In v268 and v269 (b): Im M, Im X, Im K < π, Im K > 0, Re X, Re Y < 0, λ(X) < 0, λ(Y) = λ(U) = 0. Also, for v268 and v269 (b), θ, s₂ and R against their definitions at the middle of each box.
- *Windows.* For a window [ε′, ε″], the wedge condition holds for every ε ≤ ε″ once it holds for ε″. On the ray of zeros, λ_ε = −u·sin(ε″ − ε) ≤ 0; at X, λ_ε = 0.04·cos(190° − ε) < 0; on the left ray λ_ε decreases. So (ii) with ε_m = ε″ suffices, as Theorem 301 uses.

**The margins.** Floating-point sampling, 6 values of a per box, step 0.002 … 0.004 on the finite pieces and 0.05 on the infinite rays out to distance 30:

| contour | min of the condition / m | where |
|---|---|---|
| v267 | 0.1692 | a = 0.30, ray of zeros, w = −1.358 + 3.925i |
| v268 | 0.0605 | a = 0.05, w = X = −0.039 + 3.135i |
| v269 (b) [15°, 30°] | 0.4465 | a = 0.05, w = −0.960 + 4.805i |
| v269 (b) [30°, 60°] | 0.1822 | a = 0.05, w = −1.341 + 3.916i |
| v269 (c) | 0.0628 | a = 0.99, real axis |
| v270 | 0.5152 | a = 0.95, the line |

**Theorem 298.** (K − 1/(1 − 2z))/t at |x| = 1/20, …, 1/300, against c₁:

| a, ε | form | last value | c₁ |
|---|---|---|---|
| 0.01, 30° | (a) | 2.684 − 0.426i | 2.820 − 0.914i |
| 0.01, 60° | (a) | 2.517 − 0.556i | 2.820 − 0.914i |
| 0.05, 45° | (a) | 0.537 − 2.182i | 0.190 − 2.286i |
| 0.2, 15° | (b) | −0.260 + 0.340i | −0.253 + 0.324i |
| 0.3, 60° | (a), (b) | 0.044 + 0.191i | 0.044 + 0.188i |
| 0.5, 30° | (b) | 0.111 − 0.001i | 0.111 |
| 0.8, 45° | (a), (b) | −0.261 − 0.310i | −0.253 − 0.324i |
| 1, 60° | (a), (b) | 2.569 + 0.189i | 3 |
| 1, 0° | (b) | 2.842 + 0.532i | 3 |
| 0.11, 0° | (a), (b) | −1.193 − 0.409i | −1.071 − 0.360i |

All values are bounded, which is the theorem. At a = 0.01 and 0.05, |x| = 1/300 is still in the layer a ≈ |x|. There the values are bounded but still moving, as in round 23a.

A first version used lines that do not satisfy the angle condition of form (a) (tan θ_s > a/γ, θ_s ≤ 85°). At a = 0.8, 45° and a = 1, 60° the two lines then disagreed by 10¹² at |x| ≤ 1/160. With θ_s inside the allowed range they agree to 3·10⁻⁶. This is the reason the theorem has the condition: outside it, the endpoint integral is swamped by the saddle of I(a/b).

**F.** R1 = F − G − S − 1/(1 − 2z), with G and K by quadrature, S = K (form (a)) or p·T·K (form (b) only). |R1|/(|x|(1 + |G|)) at |x| = 1/20, 1/40, 1/80 stays between 0.03 and 2.3 at ten of the points. At a = 0.1, 30° it is 6.4, 8.7, 9.7, then 9.3, 8.8 at |x| = 1/160, 1/300. There R1 equals the kernel term i·P·e^{−πia}(J − I) − 1/(1 − 2z), computed separately, to 4·10⁻¹³: the limit is |2πc₁| = 8.0. With T_grow in place of G (R2), the ratio is 1.2 … 2.2, which is 2π|c₁^{int} + 1/6|·|G| from the first correction of G.

**Corollary 133.** For fixed a, r_k/cos ε = −Vol + tan ε·Re(V_a(w₁) + π²/12) is linear in tan ε. So its supremum over the allowed ε lies at ε → 0, where it is −Vol(z), or at ε_max = min(60°, arctan(a/γ)), and a one-dimensional grid in a suffices. The supremum is −0.0155 on [0.01, 0.99] (at a = 0.0101, ε → 5.2°; the check note of v265 found −0.015 on a coarser grid). But it tends to 0⁻ as a → 0 or a → 1: it is −Vol(z), approached as ε → 0, which gives −1.5·10⁻⁴ at a = 10⁻⁴ and −0.003 at a = 0.999. So "r_k ≤ −0.003" (check note 3) is true on its grid (a ≥ 0.002, a ≤ 0.998) but not uniformly on (0, 1). The corollary itself claims r_k ≤ 0, which holds.

## Readings

- **v264 Lemma P358: read line by line. Holds.** Checked: |p| = e^{−π sin ε/|x|} ≤ e^{−π} for |x| ≤ sin ε; |T||p|² = e^{−π(3 − 2a) sin ε/|x|}; |p|^{n(n+1)} ≤ |p|^{2n}; |(p; p²)ₙ| ≤ exp(|p|/(1 − |p|²)) ≤ e^{0.0433} ≤ 1.05; 1.05ρ/(1 − ρ) ≤ 1.1ρ ≤ 2ρ. The lemma also holds at a = 1 (3 − 2a = 1). Numerically confirmed by item 12: F − G − K − kernel = 10⁻¹³.
- **v265 Lemma P359: read. Holds.** Checked: |w′| = e^{−ρ cos(ψ − ε)/|x|}, cos(ψ − ε) ≥ sin δ, the bound (2j + 1)π ≤ |Im w| for the factors with p^{−(2j+1)}, and cos ψ·cos ε ≥ 0.433. Leaned on: v16 Lemma Φ (ii), Lemma F, v19 Lemma B.
- **v265 Lemma P360: read line by line, except the facts in the strip about λ = log(1 + e^w) (Im λ, Re λ, Re λ ≥ log 2 up to r_θ), which are taken from Lemma P357 (1), (2): I read those in round 23a. Holds.**
  - Recomputed: dΦ/dr = −r sin φ − sin θ_s Re λ + cos θ_s Im λ; the outer bounds −r² sin φ + π²/4 and −½ρ² sin φ + π²/4 (inversion and principal forms, |Li₂| ≤ π²/6); and the kernel constant c_K: sin 85°·e^{−(π/2 + 85°) cot 85°} = 0.763, so 1/0.237 ≤ 4.3.
- **v269 Theorem 301: read. Holds.** (b) is Theorem 299 with Lemma P364 (c). For (a), the sign of the root is fixed at ε = 15° by Theorem 300, which covers [0.05, 0.30] there because ε₁ ≥ 15°. The second window starts where the first ends (30°). The wedge for every ε ≤ ε″ follows from ε″ (see Details).

## Not tested

- G at real x for a = 0.05, 0.1 (passage next to iπ) at |x| ≤ 1/160: my straight lines in double precision lose all digits there. The same G at real x is covered by 23a through the exact sums. Theorem 300 is otherwise tested only on 15° … 60°.
- Tests beyond the statements (70°, 85°, a < 0.05).
- v266 (Observations M110, M111) as such: only through the contours that use its sector.
