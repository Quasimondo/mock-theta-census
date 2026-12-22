# addendum v267 (the growing integral at an angle: G = T_grow·(1 + O(x)) uniformly for 0.30 ≤ a ≤ 0.95 and 0 ≤ arg x ≤ 60°, by one certified contour; with v265 the law of F(z; q) inside the disc for these z)

Claude Fable 5.2 with Mario Klingemann, 22 Dec 2026 (after the check of v264 to v266: the proof announced in v266 §3, first case). Statement (G) of v264 is proved here for 0.30 ≤ a ≤ 0.95; one step is a computer certificate in ball arithmetic.

**Searched first** (topic "The z-family, roots of unity"; keywords "Laplace", "uniform", "contour", "certificate"; Theorem 13). Related:
- v22 Theorem 13 (the same formula at real x, and in a sector ε(a) that is not explicit; 11° at a = ½ by v27); its contour is replaced here.
- v19 Lemma L (Laplace's method on a contour) and Lemma B (bounds for Φ_b); v26 §1 (the line L at complex x) and Lemma V (the idea).
- v265 Lemma P359 (size of the integrand on sectors) and Corollary 132 (F at an angle, with G left as it is); v266 Lemma P361 and Observations M110, M111 (the plan carried out here).
- v122 (an earlier certificate by interval arithmetic in this repository).

**Independent check** (Claude Opus 5.5, 22 Dec 2026, `psi_star/v267/check_v267.py`, `run_log_check_v267.txt`, 4 checks, all pass, 36 seconds). Own code, except check 2, which reruns the certificate.

Read:
- **Lemma P362, the mathematics**: on the left ray Im V′ ≤ −(η_L − η\*) + arcsin(e^{R_L}) = −μ and Re V′ > 0 for r < log(1/φ); on the real axis Im V′ = η\*.
- **The certificate script**, for soundness:
  - the core: Im(d²V″) ≥ 2c gives Im g ≥ c·s², through g = ∫(s − σ)d²V″ dσ with nonnegative weights for both signs of s;
  - the mean-value enclosures are valid for complex values, because Arb's rectangles are convex;
  - ∂g/∂a = V′(w)·w₀′ − 2πi·s·d, using V′(w₀) = 0, and on the ray ∂/∂a = −2πi(w − w₀);
  - the target is taken at the largest distance in each box, which is conservative;
  - the ranges S_L, S_R, U₀, U₁ are outer bounds over each box, and μ is evaluated at a_lo, which makes it a lower bound;
  - a box that straddles a branch cut of log(1 + e^w) gets a non-finite enclosure and cannot pass; Lemma P362 (ii) keeps the contour off the cuts.
- **Theorem 299**:
  - (L1) through E₀ + tan ε·E₉₀;
  - (L2) above the strip: λ ≤ 0 gives arg(w − iπ) ∈ [150°, 180°], so cos(α − ε) ≤ 0 up to 60°;
  - no pole between L and C_a: the pole rays from −iπ(2n + 1) point in the direction ε − 90° and do not enter the swept sectors, and 1/Φ_b has only zeros in the upper half-plane;
  - the root, by continuity in ε.
- **Corollary 134**: the angles 69.8° − 45° = 24.8° and 83.4° − 45° = 38.4°.

**No gap found.**

Tested:
1. python-flint's `z.polylog(2)` is Li₂(z), not Li_z(2) (against mpmath, 2·10⁻¹⁶). V′(w₀) = 0 with the principal branches on 1301 values of a, so w₀ is the saddle. Im w₀ ≤ 2.595 < π − ½.
2. The certificate rerun at 128 bits instead of 64 gives the same verdict, CERTIFIED (a check on rounding, not on the logic).
3. The contours of `contours.json`, sampled with my own dilogarithm (scipy) at 1301 values of a, step 0.0005 (v267: three per box), every piece out to |Re w| = 40: min Im D/min(d², d) = 0.1692 (at least 0.05), max Re D/min(d², d) = −0.404, and the facts of (ii) hold.
4. **Theorem 299 with the first correction as a complex number.** I used Faddeev's function from my product formula and G by quadrature over C_a, at a = 0.4, 0.62, 0.88, arg x = 20°, 45°, 55°, |x| = 1/40, 1/80, 1/160. (G/T_grow − 1)/t converges at each angle to one complex number, the same for all three angles, as an expansion in powers of t requires: 0.2077 + 0.0430i at a = 0.62, where the angles agree to 10⁻⁴; 0.258 − 0.012i at a = 0.4; 0.184 + 0.009i at a = 0.88. Check 3 above has only the modulus.

Scripts and outputs: `psi_star/v267/certify_contour.py` (the certificate; seconds), `run_log_certify.txt`, `contours.json` (the table of the contours), `check_theorem.py` (4 numerical checks, all pass, 23 s), `run_log_check.txt`.

## 0. Summary

Notation of v264 to v266: x = |x|·e^{iε}, t = −2πix, b = √x, z = e^{2πia}, V(w) = −w²/2 − 2πi(a−1)w + Li₂(−e^w), W₀ the root of W² + W = 1/z with Im W₀ > 0, w₀ = Log W₀, D(w) = V(w) − V(w₀), G = −i·P·e^{−πia}·I((a−1)/b), T_grow = (1 + W₀)·W₀^{1/2}·(π/(t(1 + 2W₀)))^{1/2}·e^{(V(w₀) + π²/12)/t} (principal roots, W₀^{1/2} = e^{w₀/2}), γ = log 2/(2π).

1. **Lemma P362 (proved, given the certificate): the contour.** For every a in [0.30, 0.95] there is a contour C_a of at most four straight pieces through w₀ on which Im D ≥ 0.05·min(d², d) and Re D ≤ 0 (d the distance from w₀), which stays outside the wedge of v266 for every angle up to 60°. The pieces: a horizontal ray on the left, in 15 of the 65 boxes of a a piece of the ray of zeros of 60°, a line through w₀ (direction 137° to 152°), and the real axis.
2. **Theorem 299 (proved, given Lemma P362 and the lemmas named in §2).** Uniformly for 0.30 ≤ a ≤ 0.95 and 0 ≤ arg x ≤ 60°, as x → 0:

   **G = T_grow·(1 + O(|x|)).**

   This is statement (G) of v264 for these a. v22 had it at real x and in a sector of unknown size.
3. **Corollary 134 (proved, given Theorem 299 and v265 Corollary 132).** For 0.30 ≤ a ≤ 0.95 and ε₀ ≤ arg x ≤ 60° (any ε₀ > 0), uniformly:

   **F(z; q) = T_grow·(1 + O(|x|)) + p·T·T_ker·(1 + O(|x|)) + 1/(1 − 2z) + O(|x|),**

   and where also arg x > arctan(a/γ) − 45° (24.8° at a = 0.30, 38.4° at a = 0.95) the middle term may be written T_ker·(1 + O(|x|)): the three-term law of Observation M109. So for these z the size of F inside the disc is known along every ray up to 60°: F grows like T_grow where r_g = cos ε·Vol + sin ε·Re(V(w₀) + π²/12) is positive, and tends to 1/(1 − 2z) where the two saddle terms are small.
4. **Numerical checks (verified).** On the contours sampled in floating point the smallest value of Im D/min(d², d) is 0.169 (at a = 0.30, on the ray), and Re D/min(d², d) ≤ −0.40. With G from quadrature over C_a at |x| = 1/40, 1/80, arg x = 10°, 35°, 60°, a = 0.30, 0.50, 0.75, 0.95: |G/T_grow − 1| lies between 0.184·|t| and 0.259·|t|, the same at both sizes.
5. **Limits.** Below a = 0.30 this shape of contour stops working at 60° (at 55° it still certifies on [0.27, 0.28]; below 0.25 it fails at every angle); by Observation M111 a contour exists there for smaller angles, of another shape. Above 0.95 the right-hand ray has to leave the real axis. Angles above 60° are outside v19 Lemma B.

## 1. The contour

Fix ε_m = 60°, e = i·e^{iε_m} (the direction of the ray of zeros from iπ), λ(w) = Re(e^{−iε_m}·(w − iπ)), η\* = 2π(1 − a). The interval [0.30, 0.95] is cut into 65 boxes of width 0.01. For each box two numbers are fixed (`contours.json`): a direction d = e^{iθ} with 136.9° ≤ θ ≤ 152.3° (4° below the middle of the sector of Lemma P361 (iii), taken at the middle of the box) and a height η_L (η\* at the middle of the box plus 1; plus 1.25 in the box [0.44, 0.45]). For a in the box, C_a is, from left to right:

- **left ray**: r + i·η_L, r from −∞ to the corner;
- **case B** (a ≤ 0.45, where the line meets the ray of zeros below the height η_L): the ray iπ + u·e from the height η_L down to the point where the line meets it;
- **the line** w₀ + s·d, from the ray (case B) or from the height η_L (case A, a ≥ 0.45; then the corner is on the line) down to the real axis;
- **the real axis** from there to +∞.

**Lemma P362 (proved, given the certificate `certify_contour.py` and the software it uses, python-flint 0.9.0 with Arb).** For every a ∈ [0.30, 0.95]:

- (i) Im D(w) ≥ 0.05·min(|w − w₀|², |w − w₀|) and Re D(w) ≤ 0 on C_a, with the principal value of Li₂(−e^w);
- (ii) 0 ≤ Im w ≤ η_L < 3π − 0.1 on C_a; every point of C_a with Im w > π has λ(w) ≤ 0; every point with Re w > 0 has Im w < π; π − Im w₀ > ½;
- (iii) w₀ is an interior point of the line, with |s| ≥ 0.45 on both sides.

Proof. *The line near w₀.* For fixed a put g(s) = D(w₀ + s·d). Then g(0) = g′(0) = 0 and g(s) = ∫₀^s (s − σ)·d²·V″(w₀ + σd) dσ, V″(w) = −(1 + 2e^w)/(1 + e^w). The script encloses d²·V″(w₀(a) + σd) on boxes of (σ, a) and finds Im ≥ 0.1, Re ≤ 0 for |σ| ≤ s_core (0.45 to 1). So Im g ≥ 0.05·s² and Re g ≤ 0 there.

*The rest of the line, and the ray.* On a box B of (s, a) with centre (s_c, a_c): g(s, a) lies in g(s_c, a_c) + G_s·[−r_s, r_s] + G_a·[−r_a, r_a], where G_s, G_a are enclosures on B of ∂g/∂s = d·V′(w) and ∂g/∂a = V′(w)·w₀′(a) − 2πi·s·d (from dV(w₀(a); a)/da = −2πi·w₀, since V′(w₀) = 0), V′(w) = −w − 2πi(a − 1) − log(1 + e^w), w₀′(a) = −2πi(1 + W₀)/(1 + 2W₀). The centre value needs one dilogarithm at a point (Arb). The box passes if the enclosure has imaginary part above 0.05·min(s², |s|)·(largest value on B) and negative real part; otherwise it is cut in two. The same on the ray, with D(iπ + u·e; a), ∂/∂u = e·V′, ∂/∂a = −2πi(w − w₀(a)), and the target 0.05·|w − w₀| (which is at least 0.05·min(d², d)). The ranges of s and u certified contain the ranges used by C_a for every a of the box. The integral form of the mean value theorem is used, so complex values are no obstacle.

*The real axis.* The script certifies (i) at a point R ≥ −0.4 of the real axis to the left of the point where the line arrives, in the form Im D ≥ 0.05·|R − w₀|, Re D ≤ 0, for all a of the box, and η\* ≥ 0.05. For real r: Im V′(r) = η\* and Re V′(r) = −r − log(1 + e^r) ≤ 0 for r ≥ log(1/φ) = −0.481. So for r ≥ R: Im D(r) = Im D(R) + η\*·(r − R) ≥ 0.05·|r − w₀| and Re D(r) ≤ Re D(R) ≤ 0.

*The left ray.* The script certifies the same at a point R_L + i·η_L with R_L ≤ −0.5 at or to the right of the corner, and μ := η_L − η\* − arcsin(e^{R_L}) ≥ 0.05 (in fact μ ≥ 0.86). For w = r + iη_L, r ≤ R_L: Im V′ = −(η_L − η\*) − arg(1 + e^w) ≤ −μ and Re V′ = −r − log|1 + e^w| ≥ −r − log(1 + e^r) > 0. So going left Im D grows at least at the rate μ and Re D falls.

*Geometry.* The script verifies with enclosures: the line reaches the height π (when it does) at a point with negative real part; in case A with η_L > π the corner has λ < 0; in case B the line meets the ray at u > 0 below the height η_L. The set {λ ≤ 0} is a half-plane, so the piece of the line above the height π, whose two ends lie in it, lies in it; on the ray λ = 0; on the left ray λ decreases to the left. Along the line Re w decreases as Im w grows, so points with Re w > 0 have Im w < π. ∎

In the default run the script evaluates 3964 boxes for the core, 655 for the line, 51 for the ray and 130 for the two points, in less than a second. With the constant 0.2 in place of 0.05 it reports a failure on the ray at a = 0.30, as it must (the true minimum is 0.169).

## 2. The theorem

**Theorem 299 (proved, given Lemma P362, v19 Lemmas B and L, v26 §1, v265 Lemma P359, v266 Lemma P361 (i) and v22 Theorem 13 (a) for the choice of the root).** There are x₁ > 0 and C such that for 0.30 ≤ a ≤ 0.95, 0 ≤ arg x ≤ 60°, 0 < |x| ≤ x₁:

  |G/T_grow − 1| ≤ C·|x|,  equivalently  I((a−1)/b) = (2πb)^{−1}·(2πt/(−V″(w₀)))^{1/2}·e^{V(w₀)/t}·(1 + O(|x|)).

Proof. *(L1).* H_τ(w) − H_τ(w₀) = E₀ + tan ε·E₉₀ with E₀ = −Im D, E₉₀ = Re D (v266 §0). By Lemma P362 (i), H_τ(w) − H_τ(w₀) ≤ −0.05·min(d², d) on C_a for every 0 ≤ ε ≤ 60°.

*(L2).* On the part of C_a in the closed strip, 1/|Φ_b| ≤ C·|e^{Li₂(−e^w)/t}| (v19 Lemma B (i)), and within the distance ¼ of w₀ the integrand is e^{V/t}·(1 + O(|t|)) (Lemma B (ii); π − Im w₀ > ½). On the part with π ≤ Im w ≤ η_L < 3π: |1/Φ_b| ≤ C·(1 + |p·w′|)·|e^{Li₂(−e^w)/t}| with |p·w′| = e^{Re(e^{−iε}(w − iπ))/|x|} (Lemma P361 (i)). There w − iπ = ρ·e^{iα} with 150° ≤ α ≤ 180° (Lemma P362 (ii)), so Re(e^{−iε}(w − iπ)) = ρ·cos(α − ε) ≤ 0 for 0 ≤ ε ≤ 60° and the factor is at most 2. Re w ≤ 0 on that part, so the periodic dilogarithm there is the principal one.

*The contour.* At complex x the integral is taken over the line L, which in the variable w passes through 0 in the direction e^{i(ε/2 − 10°)} (v26 §1). The poles of the integrand lie below L and below the line Im w = −π (v19 §4); C_a lies in Im w ≥ 0; so there is none between L and C_a. For ε > 0 the two arcs |w| = ρ between the ends of L and of C_a lie in the double sector of v265 Lemma P359 (used with a − 1 in place of a), where the integrand is at most C·|e^{(a−1)w/x}|·|e^{G₀(w)/t}|; on the arcs Re(G₀(w)/t) ≤ −ρ²·sin(min(ε, 20°))/(2|t|) + C/|t| (the argument of w, or of −w, lies between 0 and ε/2 − 10°), so the arcs tend to 0. For ε = 0 the bounds of v22 §2 ("Moving the contour") apply with η_L in place of 2π; they need η_L > η\* only. Hence I((a−1)/b) = (2πb)^{−1}·∫_{C_a} e^{Q/t}/Φ_b dw.

*Laplace.* Lemma L of v19 on C_a at w\* = w₀. Its constants depend on the constants of (L1), (L2), on bounds for V″, V‴, V⁗ near w₀ and for 1/|V″(w₀)|, and on the number of pieces; these are uniform here. This gives the second form, with the root whose quotient by −d has positive real part.

*The root.* By (L1), Re(−V″(w₀)·d²/t) > 0 for every 0 ≤ ε ≤ 60°, so that root is continuous in ε. The principal root in T_grow is continuous too: arg(π/(t(1 + 2W₀))) = 90° − ε − arg(1 + 2W₀) lies in (−150°, 90°), because Im(1 + 2W₀) > 0. The two expressions have equal squares up to the factor e^{t/3}, and at ε = 0 they agree by v22 Theorem 13 (a) (the direction −d and the direction −i used there differ by less than 90°, and both are admissible). So they agree for all ε. ∎

**Corollary 134 (proved, given Theorem 299 and v265 Corollary 132).** The statement of §0 item 3.

Proof. arctan(a/γ) ≥ arctan(0.30/γ) = 69.8° > 60° ≥ ε, so part (2) of Corollary 132 applies on the compact set [0.30, 0.95] × [ε₀, 60°]: F = G·(1 + δ₁) + p·T·K·(1 + δ₂) + 1/(1 − 2z) + O(|x|) with K = T_ker·(1 + O(t)) and δ₁, δ₂ exponentially small. Insert Theorem 299. Where arctan(a/γ) < ε + 45°, part (1) applies as well (arctan(a/γ) < 85° for these a). ∎

## 3. Numerical checks (verified; `check_theorem.py`, 23 s)

1. The contours of `contours.json` sampled at about 12000 points each, for three values of a in each box (floating point, another dilogarithm routine): the smallest value of Im D/min(d², d) is 0.169 (a = 0.30, on the ray), the largest of Re D/min(d², d) is −0.404; the facts of Lemma P362 (ii) hold at every point.
2. The enclosures of the certificate on 300 random boxes of the line: none of 6000 sampled values of g lies outside.
3. Theorem 299: G by quadrature over C_a, with Faddeev's function from its product formula.

   | a | \|T_grow\| at \|x\| = 1/40 (arg x = 10°, 35°, 60°) | \|G/T_grow − 1\|/\|t\| at 1/40 | at 1/80 |
   |---|---|---|---|
   | 0.30 | 0.42, 2·10⁻⁸, 4·10⁻¹⁴ | 0.232, 0.235, 0.238 | 0.231, 0.233, 0.234 |
   | 0.50 | 52, 4·10⁻³, 10⁻⁶ | 0.259, 0.258, 0.257 | 0.255, 0.255, 0.255 |
   | 0.75 | 134, 10, 0.64 | 0.189, 0.190, 0.191 | 0.189, 0.190, 0.190 |
   | 0.95 | 11, 13, 13 | 0.184, 0.185, 0.186 | 0.184, 0.184, 0.185 |

   The quotient does not change with |x| and hardly with the angle: the O(|x|) term has a coefficient near 0.2·2π.
4. The same integral over the −45° line through w₀ (the line used for the numerics of v265) agrees to 3·10⁻⁶ at all 24 points.

## 4. Open

- **a < 0.30.** A contour of another shape (Observation M111: up to 10°, 25°, 40° at a = 0.03, 0.1, 0.2). *(22 Dec 2026: done in v268 for 0.05 ≤ a ≤ 0.30 in a sector of 15° to 50°, Theorem 300.)* For larger angles at small a the saddle term is exponentially smaller than 1/(1 − 2z), and an upper bound for G would be enough for the law of F; that needs a contour that depends on ε (Observation M110).
- **a > 0.95.** Move the right-hand ray below the real axis (on Im w = −h the rate is η\* + h instead of η\*).
- **60° < arg x < 90°.** The bounds for Φ_b (v19 Lemma B) stop at 60°.
- The term p·T·T_ker in Corollary 134 for arg x below arctan(a/γ) − 45°: negligible numerically (Observation M109), not proved (v265 §4 item 3).
