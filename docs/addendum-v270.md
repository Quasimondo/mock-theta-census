# addendum v270 (the growing integral at an angle up to z = 1: 0.95 ≤ a ≤ 1 with the right-hand ray below the real axis; G = T_grow·(1 + O(x)) for all 0.05 ≤ a ≤ 1 and 0 ≤ arg x ≤ 60°; F near z = 1 for 40° ≤ arg x ≤ 60°)

Claude Fable 5.2 with Mario Klingemann, 22 Dec 2026 (Mario: "Ok do that one first": of the three open ends of v269, the passage a → 1, which connects the results at an angle with those at z = 1).

**Searched first** (topic "The z-family, roots of unity"; keywords "z = 1", "layer", "a → 1"). Related: v269 (Lemma P364 (c): the contour of v267 up to a = 0.99; its §4 names the obstacle: the rate η\* = 2π(1 − a) on the real axis); v267 (Lemma P362, Theorem 299); v265 (Theorem 298, which holds for 0 < a ≤ 1, and Corollaries 132, 133); v263 and v258 (z → 1 at real x: there the decaying saddle is not negligible in the layer a = 1 − c/X); v24 Proposition M (the value of I(0), which is the integral of this addendum at a = 1).

**Independent check** (Claude Opus 5.5, 23 Dec 2026, `psi_star/v270/check_v270.py`, `run_log_check_v270.txt`, 4 checks, all pass, 70 seconds). Own code, except check 1, which reruns the certificate.

Read:
- **Lemma P365, the certificate script** (`certify_z1.py`), for soundness. It patches the root W₀ of v267's module to the analytic branch (−1 + (1 + 4e^{−2πia})^{1/2})/2; the module's w₀ and w₀′ then use it, and Re(1 + 4e^{−2πia}) > 1 on [0.95, 1] makes the principal root that branch. The core and both line pieces are certified by v267's unchanged functions (read in the check of v267). The right ray is certified at the point R_k − i, where R_k is a lower bound of the corner over the box, so every point of the true ray r ≥ corner is reached from it.
- **The ray argument**: arg(1 + e^{r−ih}) ∈ (−h, 0) is equivalent to sin h > 0. So Im V′ ≥ h and Re V′ ≤ −r, and along the ray Im D grows by at least h = 1 per unit length while |w − w₀| grows by at most 1.
- **(ii)**: η_L ≤ 1.307 < π − 1.8 keeps the contour off the cuts of Li₂(−e^w) at Im w = ±π.
- **Theorem 302**: the right-hand arc for ε > 0, and for ε = 0 the rate 2/|t| from η = −1 at a = 1; the sign at a = 1 by continuity.
- **Corollary 137**: the four numbers of the proof (0.0140, 0.0771, 0.0563 ≥ 0.054, 0.0955 ≥ 0.095), and θ = 84.5° − ε ∈ [24.5°, 44.5°] within the range θ ≤ 45° of Lemmas P357, P360.

**No gap found.**

Tested:
1. The certificate rerun at 128 bits instead of 64: CERTIFIED.
2. The contours rebuilt from `z1.json` and sampled with my own dilogarithm: 830 contours (801 values of a, the box ends and a = 1, both boxes at shared ends), every piece out to Re w = ±40. Min Im D/min(d², d) = 0.5151 (at least 0.05 is needed), max Re D/min(d², d) = −0.4065. (ii) and (iii) hold, and on the ray r − i (51 values of a) Im V′ ≥ 1 and Re V′ ≤ −r.
3. Theorem 302 with Faddeev's function from my product formula and G by quadrature over C_a, with W₀ as the analytic branch. At a = 0.955, 0.985 and 1, (G/T_grow − 1)/t converges as |x| = 1/40, 1/80, 1/160 to one complex number for 10°, 25°, 40° and 60°: 0.1835 + 0.003i, 0.1837 + 0.0007i and 0.1836 − 0.0005i. The spread over the angles is at most 6·10⁻⁴. At a = 0.96 (30°, |x| = 1/80) the contour of v270 and that of v269 (c) give the same G, to 1.5·10⁻⁷.
4. Corollary 137 (i), with F from its q-series, at a = 0.96, 0.99 and 1, at 42°, 50° and 58°, and at |x| = 1/40, 1/80, 1/160: |F − T_grow − 1/(1 − 2z)|/(|x|(|T_grow| + 1)) ≤ 1.96, and it falls as |x| decreases (to 1.03–1.17 at 1/160).

*My slips:*
- My first run of check 3 included the real direction 0°, where the product formula for Φ_b is not defined; I replaced it by 10°.
- The comparison of the two contours first gave 2·10⁻⁶. The cause was the trapezoid error at the corners; a finer step (0.0008) gives 1.5·10⁻⁷.

Scripts and outputs: `psi_star/v270/certify_z1.py` (the certificate; seconds), `run_log_certify.txt`, `z1.json`, `check_z1.py` (4 numerical checks, all pass, 10 s), `run_log_check.txt`.

## 0. Summary

Notation of v267. For a near 1 the saddle w₀ = Log W₀ lies just above the real axis and tends to −log φ = −0.481 as a → 1; W₀ is continued to a = 1 as the analytic branch (−1 + (1 + 4e^{−2πia})^{1/2})/2, so W₀(1) = 1/φ.

1. **Lemma P365 (proved, given the certificate).** For 0.95 ≤ a ≤ 1 the contour: left ray | the line through w₀, continued across the real axis down to the height −1 | the ray r − i (r ≥ 1.5), has Im D ≥ 0.05·min(d², d) and Re D ≤ 0. On the ray r − i the rate is at least 1 for every a, where the real axis has only η\* = 2π(1 − a).
2. **Theorem 302 (proved, given Lemma P365).** Uniformly for 0.95 ≤ a ≤ 1 and 0 ≤ arg x ≤ 60°: G = T_grow·(1 + O(|x|)). With Theorems 299 to 301: **for all 0.05 ≤ a ≤ 1 and 0 ≤ arg x ≤ 60°**, the point z = 1 included.
3. **Corollary 137 (proved, given Theorem 302 and v265 Theorem 298).**
   - (i) Uniformly for 0.95 ≤ a ≤ 1 and 40° ≤ arg x ≤ 60°: K = i·P·e^{−πia}·I(a/b) = O(|x|), and **F(z; q) = T_grow·(1 + O(|x|)) + 1/(1 − 2z) + O(|x|)**. At z = 1 this is the growth of F(1; q), which is ψ₁ up to a power of q, towards q = 1 in that sector, with the constant −1.
   - (ii) Corollary 136 holds on 0.05 ≤ a ≤ a₂ for every a₂ < 1 (in place of 0.99), ε₀ ≤ arg x ≤ 60°.
4. **Not proved:** the law of F uniformly up to z = 1 for angles below 40°. What is missing is a bound for the decaying integral K that is uniform as a → 1 (its saddle moves to the edge of the strip, the mirror image of the passage at iπ for the growing integral as a → 0). Numerically the law holds there too (check 3: remainder at most 2.3·|x|·(|T_grow| + 1) at 20°, a = 0.97, 0.995, 1).

## 1. The contour

For a box of a of width 0.0025 in [0.95, 1]: d = e^{iθ} with 152.4° ≤ θ ≤ 153.5° (the rule of v267), η_L = η\* (middle of the box) + 1 (between 1.008 and 1.306, so the whole contour lies in the strip and no wedge condition arises), h = 1. C_a from left to right: r + i·η_L up to the line; the line w₀ + s·d from the height η_L down to the height −h; the ray r − i·h from there to +∞ (it begins at Re w between 1.52 and 1.85).

**Lemma P365 (proved, given the certificate `certify_z1.py` and python-flint 0.9.0 with Arb).** For every a ∈ [0.95, 1]: (i) Im D ≥ 0.05·min(|w − w₀|², |w − w₀|) and Re D ≤ 0 on C_a; (ii) −1 ≤ Im w ≤ η_L < π − 1.8 on C_a; (iii) w₀ is an interior point of the line, with |s| ≥ 2.2 on both sides.

Proof. The line and the left ray as in Lemma P362; the functions `certify_core`, `certify_2d`, `certify_point` of `psi_star/v267/certify_contour.py` are used unchanged, with W₀ taken as the analytic branch above (Re(1 + 4e^{−2πia}) > 1 on the boxes, so the principal root is that branch; for a < 1 it is the root with Im W₀ > 0). The last box is [0.9975, 1]. *The ray r − i·h*, 0 < h ≤ π/2, r ≥ 0: 1 + e^{r − ih} has real part 1 + e^r·cos h ≥ 1 and negative imaginary part, and its argument lies in (−h, 0) because tan h > e^r·sin h/(1 + e^r·cos h). So Im V′ = h + η\* − arg(1 + e^{w}) ≥ h and Re V′ = −r − log|1 + e^{w}| ≤ −r ≤ 0. The script certifies Im D ≥ 0.05·|w − w₀| and Re D ≤ 0 at a point R − i·h, 0 ≤ R ≤ the corner, for all a of the box; along the ray Im D then grows at the rate h = 1 ≥ 0.05 and Re D does not grow. ∎

## 2. The theorem

**Theorem 302 (proved, given Lemma P365 and the lemmas named in v267 §2).** There are x₁ > 0 and C with |G/T_grow − 1| ≤ C·|x| for 0.95 ≤ a ≤ 1, 0 ≤ arg x ≤ 60°, 0 < |x| ≤ x₁. Here G = −i·P·e^{−πia}·I((a−1)/b); at a = 1 it is i·P·I(0), and T_grow is taken with W₀ = 1/φ.

Proof. That of Theorem 299 with Lemma P365. Changes: the contour lies in the closed strip, so (L2) is v19 Lemma B (i), (ii) alone. Moving the contour: C_a lies in Im w ≥ −1, above the poles of the integrand (which have Im w ≤ −π and lie below L); for ε > 0 the right-hand arc between L and the ray r − i has arguments between ε/2 − 10° and 0⁻, inside the double sector of v265 Lemma P359; for ε = 0 the bound of v22 §2 for the right-hand region, e^{−r(η\* − 2η)/|t|} with η = −1, applies. The root: for a < 1 as in Theorem 299; at a = 1 by continuity in a, since G and T_grow are continuous in a for fixed x and the sign in G = ±T_grow·(1 + O(|x|)) cannot change. ∎

**Corollary 137 (proved, given Theorem 302, v265 Theorem 298 and v264 Lemma P358).**

Proof. (i) Theorem 298 holds for 0 < a ≤ 1. Part (a) with θ_s = 84.5°, θ = 84.5° − ε ∈ [24.5°, 44.5°]: γ·sin θ_s − a·cos θ_s ≥ 0.1098 − 0.0959 = 0.0139 and (1 + a)·cos θ_s − γ·sin θ_s ≥ 0.077 for 0.95 ≤ a ≤ 1; so i·P·e^{−πia}·(J − I) = 1/(1 − 2z) + O(|x|). Part (b) with θ_s = ε + 20° ∈ [60°, 80°]: a·cos θ_s − γ·sin θ_s ≥ 0.95·cos 80° − γ = 0.054 and γ·sin θ_s ≥ 0.095; so i·P·e^{−πia}·J = 1/(1 − 2z) + O(|x|). The difference is K = O(|x|). By the strip form of Theorem Z with the bounds of Lemma P358 (which hold verbatim at a = 1): F = G·(1 + δ₁) + i·P·e^{−πia}·J + p·T·K·(1 + δ₂) with |p·T| ≤ 1 and δ₁, δ₂ exponentially small; insert Theorem 302. (ii) Corollary 136 used a ≤ 0.99 only through Theorem 301; v265 Corollary 132 holds on compact subsets of (0, 1). ∎

## 3. Numerical checks (verified; `check_z1.py`, 10 s)

1. The contours sampled, three values of a per box, a = 1 included: Im D/min(d², d) ≥ 0.515, Re D/min(d², d) ≤ −0.406.
2. G by quadrature over C_a against T_grow at a = 0.96, 0.995, 1, arg x = 10°, 35°, 60°, |x| = 1/40, 1/80: |G/T_grow − 1| between 0.184·|t| and 0.186·|t| at all 18 points.
3. F from its q-series against T_grow + 1/(1 − 2z) at a = 0.97, 0.995, 1: |F − T_grow − 1/(1 − 2z)| ≤ 1.94·|x|·(|T_grow| + 1) at 45° and 60° (the range of Corollary 137 (i)) and ≤ 2.27·|x|·(|T_grow| + 1) at 20° (not proved uniformly); the quotient falls from |x| = 1/40 to 1/80.
4. With the constant 0.9 the certificate refuses the box [0.9975, 1] (the true minimum is about 0.5).

## 4. Open

- **F uniformly up to z = 1 for arg x < 40°**: a bound for K = i·P·e^{−πia}·I(a/b) uniform in a → 1. In Theorem 298 the lines are restricted to θ ≤ 45° (Lemmas P357, P360), which gives 40°; a contour for the decaying integral near its saddle log φ − iπ would give the rest.
- **arg x → 0 together with a → 1**: there the decaying saddle is of the same size as the others (the layers of v258, v263), so no statement of the form of Corollary 137 (i) can hold uniformly down to arg x = 0.
- a < 0.05 and 60° < arg x < 90°, as in v269 §4.
- The z-family draft (§9, Theorem 14) was updated on 23 Dec 2026 after the check: part (a) up to a = 1, part (b) for a ≤ a₂ < 1, new part (c) = Corollary 137 (i).
