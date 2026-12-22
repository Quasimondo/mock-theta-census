# addendum v268 (the growing integral at an angle for 0.05 ≤ a ≤ 0.30: a contour of another shape, past the branch point iπ and up the ray of zeros; G = T_grow·(1 + O(x)) in a sector of 15° to 50°; with v267 the sector contains every direction in which the growing saddle grows, for 0.05 ≤ a ≤ 0.95)

Claude Fable 5.2 with Mario Klingemann, 22 Dec 2026 (Mario: "Okay do 1": the first of the two ideas for a < 0.30, aim at the foot of the ray and climb it).

**Searched first**: the same topic and keywords as for v267, an hour earlier. Related: v267 (Lemma P362, Theorem 299: the same statement for a ≥ 0.30, with a contour that stops working below about 0.27); v266 (Lemma P361; Observation M111: how far one contour can reach, 15°, 25°, 30°, 40°, 55° at a = 0.05, 0.1, 0.15, 0.2, 0.25); v22 §2, §3 (a contour through iπ and along a tilted ray, at real x and small angles); v265 Corollary 132.

**Independent check** (Claude Opus 5.5, 22 Dec 2026, `psi_star/v268/check_v268.py`, `run_log_check_v268.txt`, 4 checks, all pass, 50 seconds; one script for v268 and v269, whose window contours have this shape). Own code, except check 1, which reruns the certificates.

Read:
- **Lemma P363, the certificate script** (`certify_contour2.py`), for soundness: the core as in v267; on the segments with a moving end, ∂D/∂a = V′(w)·(1 − u)·w₀′(a) − 2πi(w − w₀) and ∂D/∂u = V′(w)·(B − w₀ − σd); the targets at the largest distance in each box.
- **The geometry**: Y → X has λ ≤ 0 and Re w < 0, so it crosses Im w = π where −e^w ∈ (0, 1), off the cut. The pieces X → M, the core and K → R stay below π by convexity. The starting points of the rays are certified at the outer bounds R_L ≤ −0.5 and R ≥ −0.4, with μ ≥ c and η\* ≥ c.
- **Theorem 300**: (L2) above π with α ∈ [90° + ε_m, 180°]; the root through the direction −d of the core.
- **Corollary 135**: arctan(a′/γ) = 24.4°, 42.2°, 53.7°, 61.1°, 66.2° on the steps.

**No gap found.**

Tested:
1. The certificate rerun at 128 bits instead of 64: CERTIFIED.
2. `contours2.json` sampled with my own dilogarithm at 501 values of a, every piece out to |Re w| = 40, both boxes at the ends of the steps: min Im D/min(d², d) = 0.0605 (at least 0.02), max Re D/min(d², d) = −0.117; the facts of (ii) hold.
3. Theorem 300 with Faddeev's function from my product formula, G by quadrature over C_a: at a = 0.08 (8°) and 0.18 (12°, 28°), (G/T_grow − 1)/t converges as |x| = 1/40, 1/80, 1/160, to the same complex number as at the larger angles of v269 (0.186 − 0.014i at a = 0.08, 0.199 − 0.029i at a = 0.18; spread over the angles ≤ 8·10⁻⁴). At 15°, where this contour and the first window contour of v269 both apply, the two give the same G (2·10⁻⁷ at a = 0.12, |x| = 1/80).

Scripts and outputs: `psi_star/v268/certify_contour2.py` (the certificate; 1 s), `run_log_certify.txt`, `contours2.json`, `check_theorem2.py` (3 numerical checks, all pass, 14 s), `run_log_check.txt`.

## 0. Summary

Notation of v267. Let ε₁(a) be the staircase

| a | [0.05, 0.10] | [0.10, 0.15] | [0.15, 0.20] | [0.20, 0.25] | [0.25, 0.30] | [0.30, 0.95] (v267) |
|---|---|---|---|---|---|---|
| ε₁(a) | 15° | 20° | 30° | 40° | 50° | 60° |
| angle where T_grow stops growing (v266) | ≤ 1.8° | ≤ 2.9° | ≤ 4.1° | ≤ 5.6° | ≤ 7.3° | 7.3° … 90° |

(at a common end point of two steps the larger angle holds).

1. **Lemma P363 (proved, given the certificate): the contour.** For 0.05 ≤ a ≤ 0.30 there is a contour C_a of seven straight pieces through w₀ on which Im D ≥ 0.02·min(d², d) and Re D ≤ 0, outside the wedge of the angle ε₁(a). From the saddle it runs to a point just below and to the left of the branch point iπ (at the distance 0.04), steps onto the ray of zeros and follows it up; on the other side it bends down to the real axis.
2. **Theorem 300 (proved, given Lemma P363 and the lemmas named in v267 §2).** Uniformly for 0.05 ≤ a ≤ 0.30 and 0 ≤ arg x ≤ ε₁(a): **G = T_grow·(1 + O(|x|)).**
3. **Corollary 135 (proved, given Theorems 299, 300 and v265 Corollary 132).** For 0.05 ≤ a ≤ 0.95 and ε₀ ≤ arg x ≤ ε₁(a): F(z; q) = T_grow·(1 + O(|x|)) + p·T·T_ker·(1 + O(|x|)) + 1/(1 − 2z) + O(|x|), uniformly. The sector contains every direction in which T_grow grows (second row of the table; for a ≥ 0.30 up to 60°).
4. **Numerical checks (verified).** Smallest value of Im D/min(d², d) on the sampled contours: 0.060 (a = 0.05, next to iπ); 0.12 to 0.14 on the other steps (on the ray). |G/T_grow − 1| between 0.18·|t| and 0.23·|t| at twelve points, the same at |x| = 1/40 and 1/80.
5. **Limits.** One contour cannot do more than Observation M111 allows (25°, 40°, 55° at a = 0.1, 0.2, 0.25); the staircase stays a little below. For larger angles a contour for each window of angles is needed (the second idea; not done). Below a = 0.05 the passage next to iπ closes: its margin is of the size of the volume, which tends to 0 with a (in floating point this shape fails at a = 0.03, 5°).

## 1. The contour

For a box of a of width 0.01 inside a step with the angle ε_m, put e = i·e^{iε_m} and fix (`contours2.json`):

- X = iπ + 0.04·e^{190°·i} and Y = iπ + 0.15·e (on the ray of zeros);
- d = the direction from w₀ at the middle of the box to X (170° at a = 0.05, 124° at a = 0.30; inside the sector of Lemma P361 (iii)), s₂ = half the distance from that w₀ to X (0.26 to 0.32), s₁ = 0.25;
- R = the point of the real axis seen from w₀ − s₁d (middle of the box) in the direction −30° (4.6 to 5.9);
- η_L = η\* (middle of the box) + 1, and U = the point of the ray at the height η_L.

C_a from left to right: the left ray r + i·η_L (r ≤ Re U); the ray from U down to Y; the segment Y → X; the segment X → M(a) = w₀ + s₂d; **the core** w₀ + s·d, s from s₂ down to −s₁; the segment K(a) = w₀ − s₁d → R; the real axis from R.

**Lemma P363 (proved, given the certificate `certify_contour2.py` and python-flint 0.9.0 with Arb).** For every a ∈ [0.05, 0.30], with ε_m the angle of its step:

- (i) Im D ≥ 0.02·min(|w − w₀|², |w − w₀|) and Re D ≤ 0 on C_a (principal dilogarithm);
- (ii) 0 ≤ Im w ≤ η_L < 3π − 0.1 on C_a; every point with Im w ≥ π has Re(e^{−iε_m}(w − iπ)) ≤ 0 and Re w < 0; π − Im w₀ > 0.08;
- (iii) w₀ is an interior point of the core.

Proof. The method of Lemma P362. *The core*: Im(d²·V″) ≥ 0.04 and Re(d²·V″) ≤ 0 on the set swept by the core, enclosed on boxes of (s, a); hence Im g ≥ 0.02·s², Re g ≤ 0. *The two fixed segments* U → Y and Y → X: w = (1 − u)·A + u·B, mean value enclosures on boxes of (u, a) with ∂D/∂u = V′(w)·(B − A) and ∂D/∂a = −2πi(w − w₀(a)). *The two segments with a moving end*, X ← M(a) and K(a) → R: w = (1 − u)·(w₀(a) + σd) + u·B with σ = s₂ or −s₁; ∂D/∂u = V′(w)·(B − w₀(a) − σd), ∂D/∂a = V′(w)·(1 − u)·w₀′(a) − 2πi(w − w₀(a)). The target on a box is 0.02·min(d², d) at the largest distance d on the box. *The two infinite rays*: the inequalities at their first points (U, which has Re U ≤ −0.95, and R ≥ 4.6) and monotonicity as in Lemma P362; here μ ≥ 0.57 and η\* ≥ 4.4. *Geometry*, verified with enclosures: Im w < π at M(a), X, K(a), so the three pieces between X and R lie below the height π (convexity); Re X < 0 and Re Y < 0, so Y → X lies in Re w < 0; λ(X) < 0 and λ(Y) = 0, so Y → X lies in the half-plane λ ≤ 0; the ray has λ = 0 and the left ray λ < 0; Im K(a) > 0. ∎

The script evaluates 2137 boxes for the core, 458 for the fixed segments, 20754 for the moving ones and 50 for the points, in one second.

## 2. The theorem

**Theorem 300 (proved, given Lemma P363, v19 Lemmas B and L, v26 §1, v265 Lemma P359, v266 Lemma P361 (i), v22 Theorem 13 (a)).** There are x₁ > 0 and C such that for 0.05 ≤ a ≤ 0.30, 0 ≤ arg x ≤ ε₁(a), 0 < |x| ≤ x₁: |G/T_grow − 1| ≤ C·|x|.

Proof. As for Theorem 299, with these changes. (L1): by Lemma P363 (i) with the constant 0.02, for 0 ≤ ε ≤ ε_m (Lemma P361 (ii)). (L2): near w₀, v19 Lemma B (ii) with ε₁ = 0.04 and the radius 0.04 (π − Im w₀ > 0.08); on the pieces in the closed strip Lemma B (i), also next to the branch point; on the pieces with Im w ≥ π, w − iπ = ρ·e^{iα} with 90° + ε_m ≤ α ≤ 180°, so Re(e^{−iε}(w − iπ)) = ρ·cos(α − ε) ≤ 0 for ε ≤ ε_m and the factor of Lemma P361 (i) is at most 2; Re w < 0 there, so the dilogarithm is the principal one. The ends of C_a are of the same kind as in v267, so the contour is moved from L in the same way. The root: the direction −d of the core (between −56° and −10°) and the direction −i of v22 differ by less than 90°, and both satisfy Re(−V″(w₀)·δ²/t) > 0 at ε = 0, so they select the same root; then continuity in ε. ∎

**Corollary 135 (proved, given Theorems 299 and 300 and v265 Corollary 132).** The statement of §0 item 3.

Proof. For a ≥ 0.30 this is Corollary 134. On a step [a′, a″] of the staircase arctan(a/γ) ≥ arctan(a′/γ) = 24.4°, 42.2°, 53.7°, 61.1°, 66.2°, which is above ε_m = 15°, 20°, 30°, 40°, 50°. So part (2) of v265 Corollary 132 applies on the compact set [a′, a″] × [ε₀, ε_m]; insert Theorem 300. ∎

## 3. Numerical checks (verified; `check_theorem2.py`, 14 s)

1. The contours sampled at about 15000 points, three values of a per box: the smallest value of Im D/min(d², d) is 0.060 (a = 0.05, on Y → X); per step 0.060, 0.128, 0.115, 0.116, 0.137; the largest value of Re D/min(d², d) is −0.117; the facts of Lemma P363 (ii) hold at every point.
2. Theorem 300, G by quadrature over C_a:

   | a, arg x | 0.05, 6° | 0.05, 15° | 0.10, 20° | 0.17, 30° | 0.22, 40° | 0.27, 50° |
   |---|---|---|---|---|---|---|
   | \|G/T_grow − 1\|/\|t\| at \|x\| = 1/40 | 0.181 | 0.185 | 0.189 | 0.200 | 0.212 | 0.227 |
   | at 1/80 | 0.185 | 0.185 | 0.189 | 0.199 | 0.210 | 0.225 |

   (\|T_grow\| ranges from 5·10⁻³ down to 4·10⁻²⁶ at these points.)
3. With the constant 0.2 in place of 0.02 the certificate refuses the box [0.05, 0.06], as it must.

## 4. Open

- **Larger angles for a < 0.30** (above ε₁(a), up to 60°; *22 Dec 2026: done in v269, Theorem 301, with the two windows [15°, 30°] and [30°, 60°]; a > 0.95 up to 0.99 is done there too*): one contour for each window of angles [ε′, ε″], inside {E_{ε′} < 0} ∩ {E_{ε″} < 0}; by Observation M110 the saddle is the pass at every angle, so such windows exist. There T_grow is exponentially smaller than 1/(1 − 2z), so this is needed only to complete the law of F, not for its leading term where F grows.
- **a < 0.05** and **a > 0.95**; **60° < arg x < 90°** (v267 §4).
