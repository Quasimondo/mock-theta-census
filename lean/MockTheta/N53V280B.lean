module

public import MockTheta.N53V280A
import Mathlib.Tactic

/-!
# v252 Theorem 280: linear-in-volume bounds on the tilted contour `C′`

Notation of v252 §4 and `N53V280A`: `T = tan φ₁ = Vol(a)/(4π²)` (`n53_vc_T`), the pieces of the
tilted contour `C′` of v22 §3 (`n53_vc_vt r η = r + iη`):

* `C₁′ = {r + 2πi : r ≤ −πT}` (`n53_vc_C1`), `C₂′ = {−(η − π)T + iη : π ≤ η ≤ 2π}`, the segment
  from `P = −πT + 2πi` to `iπ` (`n53_vc_C2`), `C₃ = {r + iπ : r between 0 and r₀}`,
  `C₄ = {r₀ + iη : 0 ≤ η ≤ π}`, `C₅ = {r : r ≥ r₀}`; `C′` is their union (`n53_vc_C`);
* `D(w) = Im V(w) + Vol(a)`, `R(w) = Re V(w) − Re V(w₀)`, `m(w) = min(d², d)`, `d = |w − w₀|`.

The facts of v22 §2–3 used in the proof are proved here from the definitions:
`Im V(r + 2πi) = −2πar` (`n53_vc_C1_im`), `Im V ≥ −π²T` on `C₂′` (`n53_vc_C2_im`),
`Im V(r + iπ) = −2πar` for `r ≥ 0` and `= −π(2a − 1)r` for `r ≤ 0` (`n53_vc_C3_im_pos`,
`n53_vc_C3_im_neg`), `Im V(r) = 2π(1 − a)r` (`n53_vc_C5_im`), and the monotonicity of `Re V` on
`C₃` and `C₅`.

* `n53_vc_theorem280_12`: Parts (1), (2) (the bounds `M₃ = M₄ = M₅ = 29` are proved as `25`);
* `n53_vc_theorem280_3`: the (L1) inequality `−D + τR ≤ −Vol·m/72` on `C′` for
  `0 ≤ τ ≤ Vol/1800 < tan φ₁`, and `arctan(Vol/1800) ≥ Vol/1801`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N53

open MockTheta.V189 MockTheta.N46

/-- `T = tan φ₁ = Vol(a)/(4π²)`. -/
def n53_vc_T (a : ℝ) : ℝ := n53_Vol a / (4 * π ^ 2)

/-- `C₁′ = {r + 2πi : r ≤ −πT}`. -/
def n53_vc_C1 (a : ℝ) : Set ℂ := {w | ∃ r : ℝ, r ≤ -(π * n53_vc_T a) ∧ w = n53_vc_vt r (2 * π)}

/-- `C₂′`: the segment from `P = −πT + 2πi` to `iπ`. -/
def n53_vc_C2 (a : ℝ) : Set ℂ :=
  {w | ∃ η ∈ Icc π (2 * π), w = n53_vc_vt (-((η - π) * n53_vc_T a)) η}

/-- `C₃ = {r + iπ : r between 0 and r₀}`. -/
def n53_vc_C3 (a : ℝ) : Set ℂ := {w | ∃ r ∈ uIcc 0 (n46_r0 a), w = n53_vc_vt r π}

/-- `C₄ = {r₀ + iη : 0 ≤ η ≤ π}`. -/
def n53_vc_C4 (a : ℝ) : Set ℂ := {w | ∃ η ∈ Icc 0 π, w = n53_vc_vt (n46_r0 a) η}

/-- `C₅ = {r : r ≥ r₀}`. -/
def n53_vc_C5 (a : ℝ) : Set ℂ := {w | ∃ r : ℝ, n46_r0 a ≤ r ∧ w = r}

/-- The tilted contour `C′ = C₁′ ∪ C₂′ ∪ C₃ ∪ C₄ ∪ C₅`. -/
def n53_vc_C (a : ℝ) : Set ℂ :=
  n53_vc_C1 a ∪ n53_vc_C2 a ∪ n53_vc_C3 a ∪ n53_vc_C4 a ∪ n53_vc_C5 a

/-! ### Numerical constants and basic facts -/

lemma n53_vc_log_gold_ge : 0.481 ≤ Real.log Real.goldenRatio := by
  rw [Real.le_log_iff_exp_le Real.goldenRatio_pos]
  have h := Real.exp_bound' (x := 0.481) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith [MockTheta.V189.gold_bounds.1]

lemma n53_vc_pi_sq : π ^ 2 < 9.8697 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]

lemma n53_vc_pi_sq_ge : 9.869 < π ^ 2 := by nlinarith [Real.pi_gt_d4, Real.pi_pos]

lemma n53_vc_dist_sq (a x y : ℝ) :
    ‖n53_vc_vt x y - n53_w0 a‖ ^ 2 = (x - n46_r0 a) ^ 2 + (y - n46_eta0 a) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, sub_im, n53_vc_vt_re, n53_vc_vt_im, n53_vv_w0_re, n53_vv_w0_im]; ring

lemma n53_vc_im_le_dist (a x y : ℝ) : |y - n46_eta0 a| ≤ ‖n53_vc_vt x y - n53_w0 a‖ := by
  have := abs_im_le_norm (n53_vc_vt x y - n53_w0 a)
  rwa [sub_im, n53_vc_vt_im, n53_vv_w0_im] at this

lemma n53_vc_m_eq (a : ℝ) (w : ℂ) {d : ℝ} (hd : ‖w - n53_w0 a‖ = d) :
    n53_vc_m a w = min (d ^ 2) d := by rw [n53_vc_m, hd]

lemma n53_vc_m_le (a : ℝ) (w : ℂ) : n53_vc_m a w ≤ ‖w - n53_w0 a‖ := min_le_right _ _

lemma n53_vc_m_le_sq (a : ℝ) (w : ℂ) : n53_vc_m a w ≤ ‖w - n53_w0 a‖ ^ 2 := min_le_left _ _

lemma n53_vc_m_nonneg (a : ℝ) (w : ℂ) : 0 ≤ n53_vc_m a w :=
  n53_vc_min_nonneg (norm_nonneg _)

lemma n53_vc_m_of_one_le (a : ℝ) (w : ℂ) (h : 1 ≤ ‖w - n53_w0 a‖) :
    n53_vc_m a w = ‖w - n53_w0 a‖ := min_eq_right (by nlinarith)

lemma n53_vc_m_ge (a : ℝ) (w : ℂ) {d : ℝ} (h0 : 0 ≤ d) (h : d ≤ ‖w - n53_w0 a‖) :
    min (d ^ 2) d ≤ n53_vc_m a w := n53_vc_min_mono h0 h

/-- Collected facts for `0 < a < 1`. -/
structure n53_vc_Facts (a : ℝ) : Prop where
  h0 : 0 < a
  h1 : a < 1
  V0 : 0 < n53_Vol a
  V1 : n53_Vol a ≤ 1.01496
  Va : 2 * n53_Vol a ≤ 2 * π * a
  Vb : 2 * n53_Vol a ≤ 2 * π * (1 - a)
  L0 : 0.481 ≤ Real.log Real.goldenRatio
  L1 : Real.log Real.goldenRatio ≤ 0.48133
  r0a : -Real.log Real.goldenRatio ≤ n46_r0 a
  r0b : n46_r0 a ≤ Real.log Real.goldenRatio
  e0 : 0 < n46_eta0 a
  e1 : n46_eta0 a < π
  T0 : 0 < n53_vc_T a
  T1 : π * n53_vc_T a ≤ 0.0808
  T2 : π ^ 2 * n53_vc_T a = n53_Vol a / 4
  reV : -(19 * π ^ 2 / 15) ≤ (n53_V a (n53_w0 a)).re
  pi0 : 3.1415 < π
  pi1 : π < 3.1416

lemma n53_vc_facts {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : n53_vc_Facts a := by
  have hV := n53_vv_Vol_pos h0 h1
  have hV1 := (n53_vv_Vol_le_half h0 h1).trans n53_vv_Cl2_le
  have hU := n53_vv_Vol_upper h0 h1
  have hL := MockTheta.V189.log_gold_le
  have hpi := Real.pi_pos
  have hpi1 := Real.pi_lt_d4
  have hpi0 := Real.pi_gt_d4
  have hmin1 : min a (1 - a) ≤ a := min_le_left _ _
  have hmin2 : min a (1 - a) ≤ 1 - a := min_le_right _ _
  have hm0 : 0 ≤ min a (1 - a) := le_min h0.le (by linarith)
  have hLm : 2 * π * Real.log Real.goldenRatio * min a (1 - a) ≤ π * min a (1 - a) := by
    nlinarith [mul_nonneg (mul_nonneg hpi.le hm0)
      (show 0 ≤ 1 - 2 * Real.log Real.goldenRatio by linarith)]
  refine ⟨h0, h1, hV, hV1, by nlinarith, by nlinarith, n53_vc_log_gold_ge, hL,
    n53_vv_r0_ge h0 h1, n53_vv_r0_le h0 h1, n53_vv_eta0_pos h0 h1, n53_vv_eta0_lt h0 h1,
    div_pos hV (by positivity), ?_, ?_, n53_vv_reV_ge h0 h1, hpi0, hpi1⟩
  · rw [n53_vc_T, show π * (n53_Vol a / (4 * π ^ 2)) = n53_Vol a / (4 * π) by field_simp,
      div_le_iff₀ (by positivity)]
    nlinarith
  · rw [n53_vc_T]; field_simp

/-! ### `C₄` in terms of `m` -/

lemma n53_vc_C4_D_m {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {η : ℝ} (hη : η ∈ Icc 0 π) :
    n53_Vol a / 36 * n53_vc_m a (n53_vc_vt (n46_r0 a) η) ≤
      n53_vc_D a (n53_vc_vt (n46_r0 a) η) := by
  have hD := n53_vc_C4_D h0 h1 hη
  have hc := n53_vc_c4_ge h0 h1
  have hm : n53_vc_m a (n53_vc_vt (n46_r0 a) η) ≤ (η - n46_eta0 a) ^ 2 := by
    rw [n53_vc_m_vt]; exact min_le_left _ _
  have hV := (n53_vv_Vol_pos h0 h1).le
  have hm0 := n53_vc_m_nonneg a (n53_vc_vt (n46_r0 a) η)
  calc n53_Vol a / 36 * n53_vc_m a (n53_vc_vt (n46_r0 a) η)
      ≤ n53_Vol a / 36 * (η - n46_eta0 a) ^ 2 := by gcongr
    _ ≤ (n46_W a).im / (3 * (1 + ‖n46_W a‖) ^ 2) * (η - n46_eta0 a) ^ 2 := by gcongr
    _ ≤ _ := hD

/-- The lower bound for `D` on `C₄` at the end points, in the form used on `C₃` and `C₅`. -/
lemma n53_vc_C4_D_sq {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {η : ℝ} (hη : η ∈ Icc 0 π) :
    n53_Vol a / 36 * (η - n46_eta0 a) ^ 2 ≤ n53_vc_D a (n53_vc_vt (n46_r0 a) η) := by
  have hD := n53_vc_C4_D h0 h1 hη
  have hc := n53_vc_c4_ge h0 h1
  nlinarith [sq_nonneg (η - n46_eta0 a)]

/-! ### `C₁′` -/

lemma n53_vc_exp_2pi (r : ℝ) : -cexp (n53_vc_vt r (2 * π)) = ((-Real.exp r : ℝ) : ℂ) := by
  rw [n53_vc_vt, Complex.exp_add, show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring,
    Complex.exp_two_pi_mul_I, mul_one, ← Complex.ofReal_exp]; push_cast; ring

lemma n53_vc_C1_im (a r : ℝ) :
    (n53_V a (n53_vc_vt r (2 * π))).im = -(2 * π * a * r) := by
  rw [n53_vv_im_V, n53_vc_exp_2pi, n53_vl_im_real (by linarith [Real.exp_pos r]), n53_vc_vt_re,
    n53_vc_vt_im]
  ring

lemma n53_vc_C1_re (a r : ℝ) (hr : r ≤ 0) (h1 : a < 1) :
    (n53_V a (n53_vc_vt r (2 * π))).re ≤ 2 * π ^ 2 + π ^ 2 / 6 := by
  rw [n53_vv_re_V, n53_vc_exp_2pi, n53_vc_vt_re, n53_vc_vt_im]
  have hL : (Li2c ((-Real.exp r : ℝ) : ℂ)).re ≤ π ^ 2 / 6 := by
    refine (Complex.re_le_norm _).trans (n53_vl_norm_le ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos r)]
    exact Real.exp_le_one_iff.2 hr
  have hpi := Real.pi_pos
  nlinarith [sq_nonneg r]

lemma n53_vc_piece1 {a : ℝ} (F : n53_vc_Facts a) {w : ℂ} (hw : w ∈ n53_vc_C1 a) :
    0.147 * n53_Vol a * n53_vc_m a w ≤ n53_vc_D a w ∧ n53_vc_R a w ≤ 11 * n53_vc_m a w := by
  obtain ⟨r, hr, rfl⟩ := hw
  have hr0 : r ≤ 0 := by nlinarith [F.T0, F.pi0]
  have hd : ‖n53_vc_vt r (2 * π) - n53_w0 a‖ ≤ -r + Real.log Real.goldenRatio + 2 * π := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [sub_re, sub_im, n53_vc_vt_re, n53_vc_vt_im, n53_vv_w0_re, n53_vv_w0_im]
    have h1 : |r - n46_r0 a| ≤ -r + Real.log Real.goldenRatio :=
      abs_le.2 ⟨by linarith [F.r0b], by linarith [F.r0a, F.L0]⟩
    rw [abs_of_nonneg (by linarith [F.e1, F.pi0] : 0 ≤ 2 * π - n46_eta0 a)]
    linarith [F.r0a, F.e0]
  have hdi : π ≤ ‖n53_vc_vt r (2 * π) - n53_w0 a‖ := by
    have := n53_vc_im_le_dist a r (2 * π)
    rw [abs_of_nonneg (by linarith [F.e1, F.pi0])] at this; linarith [F.e1]
  refine ⟨?_, ?_⟩
  · rw [n53_vc_D, n53_vc_C1_im a r]
    have hm := n53_vc_m_le a (n53_vc_vt r (2 * π))
    have hV := F.V0
    have : 0.147 * n53_Vol a * n53_vc_m a (n53_vc_vt r (2 * π)) ≤
        0.147 * n53_Vol a * (-r + Real.log Real.goldenRatio + 2 * π) := by
      have := hm.trans hd; gcongr
    nlinarith [F.Va, F.L1, F.pi1]
  · rw [n53_vc_R, n53_vc_m_of_one_le a _ (by linarith [F.pi0])]
    have h1 := n53_vc_C1_re a r hr0 F.h1
    have h2 := F.reV
    nlinarith [n53_vc_pi_sq, F.pi0]

/-! ### `C₂′` -/

lemma n53_vc_C2_data {a η : ℝ} (F : n53_vc_Facts a) (hη : η ∈ Icc π (2 * π)) :
    let x := -((η - π) * n53_vc_T a)
    x ≤ 0 ∧ -(π * n53_vc_T a) ≤ x ∧ 0 ≤ (-cexp (n53_vc_vt x η)).im ∧
      ‖-cexp (n53_vc_vt x η)‖ ≤ 1 := by
  intro x
  have hT := F.T0
  have hx0 : x ≤ 0 := by simp only [x]; nlinarith [hη.1]
  have hx1 : -(π * n53_vc_T a) ≤ x := by simp only [x]; nlinarith [hη.2]
  refine ⟨hx0, hx1, ?_, ?_⟩
  · rw [neg_im, n53_vc_exp_vt_im]
    have : Real.sin η ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hη.2]) (by linarith [hη.1])
    nlinarith [Real.exp_pos x]
  · rw [norm_neg, n53_vc_norm_exp_vt]; exact Real.exp_le_one_iff.2 hx0

lemma n53_vc_C2_im {a η : ℝ} (F : n53_vc_Facts a) (hη : η ∈ Icc π (2 * π)) :
    -(n53_Vol a / 4) ≤ (n53_V a (n53_vc_vt (-((η - π) * n53_vc_T a)) η)).im := by
  obtain ⟨hx0, hx1, him, hn⟩ := n53_vc_C2_data F hη
  set x := -((η - π) * n53_vc_T a)
  have hL := n53_vl_im_nonneg him fun _ ↦ (Complex.re_le_norm _).trans hn
  rw [n53_vv_im_V, n53_vc_vt_re, n53_vc_vt_im]
  have := F.T2
  have h1 : (-x) * (-π) ≤ (-x) * (η + 2 * π * (a - 1)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [hη.1, F.h0, Real.pi_pos]) (by linarith)
  have h2 : -(π ^ 2 * n53_vc_T a) ≤ π * x := by nlinarith [hx1, Real.pi_pos]
  nlinarith

lemma n53_vc_C2_re {a η : ℝ} (F : n53_vc_Facts a) (hη : η ∈ Icc π (2 * π)) :
    (n53_V a (n53_vc_vt (-((η - π) * n53_vc_T a)) η)).re ≤
      η ^ 2 / 2 + 2 * π * (a - 1) * η + π ^ 2 / 6 := by
  obtain ⟨_, _, _, hn⟩ := n53_vc_C2_data F hη
  set x := -((η - π) * n53_vc_T a)
  have hL := (Complex.re_le_norm _).trans (n53_vl_norm_le hn)
  rw [n53_vv_re_V, n53_vc_vt_re, n53_vc_vt_im]
  nlinarith [sq_nonneg x]

lemma n53_vc_piece2 {a : ℝ} (F : n53_vc_Facts a) {w : ℂ} (hw : w ∈ n53_vc_C2 a) :
    0.097 * n53_Vol a * n53_vc_m a w ≤ n53_vc_D a w ∧ n53_vc_R a w ≤ 48 * n53_vc_m a w := by
  obtain ⟨η, hη, rfl⟩ := hw
  obtain ⟨hx0, hx1, _, _⟩ := n53_vc_C2_data F hη
  set x := -((η - π) * n53_vc_T a)
  set w := n53_vc_vt x η
  have hdist := n53_vc_dist_sq a x η
  have hm0 := n53_vc_m_nonneg a w
  -- `d ≥ log φ` (`w ∈ Q`)
  have hQ : Real.log Real.goldenRatio ≤ ‖w - n53_w0 a‖ := by
    have := n53_vv_dist_Q F.h0 F.h1 (q := w) (by rw [n53_vc_vt_re]; exact hx0)
      (by rw [n53_vc_vt_im]; exact hη.1)
    rwa [← norm_neg, neg_sub] at this
  have hmL : 0.2313 ≤ n53_vc_m a w := by
    have := n53_vc_m_ge a w (by linarith [F.L0]) hQ
    rw [min_eq_left (by nlinarith [F.L1, F.L0])] at this
    nlinarith [F.L0]
  refine ⟨?_, ?_⟩
  · -- `D ≥ (3/4)·Vol`, `d ≤ 6.4`
    have hD : 3 / 4 * n53_Vol a ≤ n53_vc_D a w := by
      rw [n53_vc_D]; linarith [n53_vc_C2_im F hη]
    have hd : ‖w - n53_w0 a‖ ≤ 6.4 := by
      have h1 : (x - n46_r0 a) ^ 2 ≤ 0.5622 ^ 2 := by
        apply sq_le_sq' <;> nlinarith [F.T1, F.r0a, F.r0b, F.L1]
      have h2 : (η - n46_eta0 a) ^ 2 ≤ (2 * π) ^ 2 := by
        apply sq_le_sq' <;> nlinarith [hη.1, hη.2, F.e0, F.e1, F.pi0]
      have : ‖w - n53_w0 a‖ ^ 2 ≤ 6.4 ^ 2 := by nlinarith [n53_vc_pi_sq]
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 this
    have := (n53_vc_m_le a w).trans hd
    nlinarith [F.V0]
  · have hRe := n53_vc_C2_re F hη
    rw [n53_vc_R]
    rcases le_total (1 / 2) a with ha | ha
    · have hR0 := n53_vv_reV_ge_half ha F.h1
      have hdi : π / 3 ≤ ‖w - n53_w0 a‖ := by
        have h1 := n53_vc_im_le_dist a x η
        have h2 := n53_vv_eta0_le ha F.h1
        rw [abs_of_nonneg (by linarith [hη.1, F.pi0])] at h1; linarith [hη.1]
      rw [n53_vc_m_of_one_le a w (by linarith [F.pi0])]
      have h3 : (a - 1) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [F.h1])
        (by linarith [hη.1, F.pi0])
      have h4 : η ^ 2 ≤ (2 * π) ^ 2 := pow_le_pow_left₀ (by linarith [hη.1, F.pi0]) hη.2 2
      nlinarith [n53_vc_pi_sq, F.pi0, Real.pi_pos]
    rcases le_total a (1 / 4) with ha' | ha'
    · have hq : η ^ 2 / 2 + 2 * π * (a - 1) * η ≤ -π ^ 2 := by
        nlinarith [hη.1, hη.2, mul_nonneg (sub_nonneg.2 hη.1) (sub_nonneg.2 hη.2)]
      have := F.reV
      nlinarith [n53_vc_pi_sq]
    · have hq : η ^ 2 / 2 + 2 * π * (a - 1) * η ≤ 0 := by
        nlinarith [mul_nonneg (show 0 ≤ η by linarith [hη.1, F.pi0])
          (show 0 ≤ 4 * π * (1 - a) - η by nlinarith [hη.2, F.pi0])]
      have := n53_vv_reV_ge_quarter ha' F.h1
      nlinarith [n53_vc_pi_sq]

/-! ### `C₃` -/

lemma n53_vc_C3_im_pos (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (n53_V a (n53_vc_vt r π)).im = -(2 * π * a * r) := by
  rw [n53_vv_im_V, n53_vc_vt, n53_vl_neg_exp_pi, n53_vl_cut_im hr]
  simp; ring

lemma n53_vc_C3_im_neg (a : ℝ) {r : ℝ} (hr : r ≤ 0) :
    (n53_V a (n53_vc_vt r π)).im = -(π * (2 * a - 1) * r) := by
  rw [n53_vv_im_V, n53_vc_vt, n53_vl_neg_exp_pi,
    n53_vl_im_real (Real.exp_le_one_iff.2 hr)]
  simp; ring

/-- `Re V(r + iπ)` for `r ≥ 0` (on the cut). -/
def n53_vc_G (a r : ℝ) : ℝ :=
  -((r ^ 2 - π ^ 2) / 2) + 2 * π * (a - 1) * π + (π ^ 2 / 3 - r ^ 2 / 2 - Li2R (Real.exp (-r)))

lemma n53_vc_C3_re_pos (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (n53_V a (n53_vc_vt r π)).re = n53_vc_G a r := by
  rw [n53_vv_re_V, n53_vc_vt_re, n53_vc_vt_im, n53_vc_vt, n53_vl_neg_exp_pi, n53_vl_cut_re hr,
    n53_vc_G]

lemma n53_vc_gold_ineq {x : ℝ} (hx : Real.goldenRatio⁻¹ ≤ x) : 1 ≤ x ^ 2 + x := by
  have hg : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    rw [Real.inv_goldenRatio]; linarith [Real.goldenRatio_add_goldenConj]
  have hsq := Real.goldenRatio_sq
  have hφ := Real.one_lt_goldenRatio
  rw [hg] at hx
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (show 0 ≤ x + Real.goldenRatio by linarith)]

lemma n53_vc_exp_neg_L_le {r : ℝ} (hr : r ≤ Real.log Real.goldenRatio) :
    Real.goldenRatio⁻¹ ≤ Real.exp (-r) := by
  have := Real.exp_le_exp.2 (neg_le_neg hr)
  rwa [Real.exp_neg (Real.log _), Real.exp_log Real.goldenRatio_pos] at this

lemma n53_vc_G_hasDerivAt (a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (n53_vc_G a) (-2 * r - Real.log (1 - Real.exp (-r))) r := by
  have he : |Real.exp (-r)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.2 (by linarith) |>.trans_le' le_rfl
  have hL := (hasDerivAt_Li2R he).comp r ((hasDerivAt_neg r).exp)
  have hp := ((((hasDerivAt_pow 2 r).sub_const (π ^ 2)).div_const 2).neg.add_const
    (2 * π * (a - 1) * π)).add ((((hasDerivAt_pow 2 r).div_const 2).const_sub (π ^ 2 / 3)).sub hL)
  have hm := mul_Li2d he
  convert hp using 1
  · funext x; simp [n53_vc_G, Function.comp_def]
  · norm_num
    linarith

lemma n53_vc_G_mono {a : ℝ} (F : n53_vc_Facts a) :
    MonotoneOn (n53_vc_G a) (Icc 0 (max (n46_r0 a) 0)) := by
  set ρ := max (n46_r0 a) 0
  have hρ : ρ ≤ Real.log Real.goldenRatio := max_le F.r0b (by linarith [F.L0])
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ρ) ?_ ?_ ?_
  · have hc : ContinuousOn (fun r : ℝ ↦ Li2R (Real.exp (-r))) (Icc 0 ρ) := by
      refine continuousOn_Li2R.comp (by fun_prop) fun r hr ↦ ⟨?_, ?_⟩
      · linarith [Real.exp_pos (-r)]
      · exact Real.exp_le_one_iff.2 (by linarith [hr.1])
    have hp : Continuous fun r : ℝ ↦ -((r ^ 2 - π ^ 2) / 2) + 2 * π * (a - 1) * π +
        (π ^ 2 / 3 - r ^ 2 / 2) := by fun_prop
    refine (hp.continuousOn.sub hc).congr fun r _ ↦ ?_
    simp only [n53_vc_G, Pi.sub_apply]; ring
  · intro r hr
    rw [interior_Icc] at hr
    exact (n53_vc_G_hasDerivAt a hr.1).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Icc] at hr
    rw [(n53_vc_G_hasDerivAt a hr.1).deriv]
    have hx := n53_vc_exp_neg_L_le (hr.2.le.trans hρ)
    have hq := n53_vc_gold_ineq hx
    have h1 : 0 < 1 - Real.exp (-r) := by
      have := Real.exp_lt_one_iff.2 (show -r < 0 by linarith [hr.1]); linarith
    have : Real.log (1 - Real.exp (-r)) ≤ -2 * r := by
      rw [Real.log_le_iff_le_exp h1, show -2 * r = -r + -r by ring, Real.exp_add]
      nlinarith
    linarith

lemma n53_vc_piece3 {a : ℝ} (F : n53_vc_Facts a) {w : ℂ} (hw : w ∈ n53_vc_C3 a) :
    n53_Vol a / 36 * n53_vc_m a w ≤ n53_vc_D a w ∧ n53_vc_R a w ≤ 25 * n53_vc_m a w := by
  obtain ⟨r, hr, rfl⟩ := hw
  have hdist := n53_vc_dist_sq a r π
  have hm0 := n53_vc_m_nonneg a (n53_vc_vt r π)
  have hV := F.V0
  have hπη : 0 ≤ π - n46_eta0 a := by linarith [F.e1]
  have hdi : π - n46_eta0 a ≤ ‖n53_vc_vt r π - n53_w0 a‖ := by
    have := n53_vc_im_le_dist a r π; rwa [abs_of_nonneg hπη] at this
  rcases lt_or_ge a (1 / 2) with ha | ha
  · have hr0 := n53_vv_r0_nonneg F.h0 ha.le
    rw [uIcc_of_le hr0] at hr
    have hD4 := n53_vc_C4_D_sq F.h0 F.h1 (η := π) ⟨Real.pi_pos.le, le_rfl⟩
    rw [n53_vc_D, n53_vc_C3_im_pos a hr0] at hD4
    refine ⟨?_, ?_⟩
    · rw [n53_vc_D, n53_vc_C3_im_pos a hr.1]
      have hsq : (r - n46_r0 a) ^ 2 ≤ 0.49 * (n46_r0 a - r) := by
        nlinarith [hr.1, hr.2, F.r0b, F.L1]
      have hm := n53_vc_m_le_sq a (n53_vc_vt r π)
      have h2 : 2 * n53_Vol a * (n46_r0 a - r) ≤ 2 * π * a * (n46_r0 a - r) :=
        mul_le_mul_of_nonneg_right F.Va (by linarith [hr.2])
      nlinarith
    · have hmono := n53_vc_G_mono F (show r ∈ Icc 0 (max (n46_r0 a) 0) from
        ⟨hr.1, hr.2.trans (le_max_left _ _)⟩) (show n46_r0 a ∈ Icc 0 (max (n46_r0 a) 0) from
        ⟨hr0, le_max_left _ _⟩) hr.2
      rw [← n53_vc_C3_re_pos a hr.1, ← n53_vc_C3_re_pos a hr0] at hmono
      have hR4 := n53_vc_C4_R F.h0 F.h1 (η := π) ⟨Real.pi_pos.le, le_rfl⟩
      rw [n53_vc_m_vt, abs_of_nonneg hπη] at hR4
      have hmm := n53_vc_m_ge a (n53_vc_vt r π) hπη hdi
      unfold n53_vc_R at hR4 ⊢
      nlinarith
  · have hr0 := n53_vv_r0_nonpos ha F.h1
    rw [uIcc_of_ge hr0] at hr
    have he := n53_vv_eta0_le ha F.h1
    refine ⟨?_, ?_⟩
    · rw [n53_vc_D, n53_vc_C3_im_neg a hr.2]
      have hd : ‖n53_vc_vt r π - n53_w0 a‖ ≤ 3.2 := by
        have h1 : (r - n46_r0 a) ^ 2 ≤ 0.48133 ^ 2 := by
          apply sq_le_sq' <;> nlinarith [hr.1, hr.2, F.r0a, F.L1]
        have h2 : (π - n46_eta0 a) ^ 2 ≤ π ^ 2 := by nlinarith [F.e0]
        have : ‖n53_vc_vt r π - n53_w0 a‖ ^ 2 ≤ 3.2 ^ 2 := by nlinarith [n53_vc_pi_sq]
        exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 this
      have := (n53_vc_m_le a _).trans hd
      have h0 : 0 ≤ -(π * (2 * a - 1) * r) := by
        have := mul_nonneg (mul_nonneg Real.pi_pos.le (show (0 : ℝ) ≤ 2 * a - 1 by linarith))
          (show 0 ≤ -r by linarith [hr.2])
        linarith
      nlinarith
    · have hre : (n53_V a (n53_vc_vt r π)).re ≤ π ^ 2 / 2 + π ^ 2 / 6 := by
        rw [n53_vv_re_V, n53_vc_vt_re, n53_vc_vt_im, n53_vc_vt, n53_vl_neg_exp_pi]
        have hL : (Li2c ((Real.exp r : ℝ) : ℂ)).re ≤ π ^ 2 / 6 := by
          refine (Complex.re_le_norm _).trans (n53_vl_norm_le ?_)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos r)]
          exact Real.exp_le_one_iff.2 hr.2
        nlinarith [sq_nonneg r, F.h1, Real.pi_pos]
      have hR0 := n53_vv_reV_ge_half ha F.h1
      have h1 : 1 ≤ ‖n53_vc_vt r π - n53_w0 a‖ := by linarith [F.pi0]
      rw [n53_vc_R, n53_vc_m_of_one_le a _ h1]
      nlinarith [n53_vc_pi_sq]

lemma n53_vc_piece4 {a : ℝ} (F : n53_vc_Facts a) {w : ℂ} (hw : w ∈ n53_vc_C4 a) :
    n53_Vol a / 36 * n53_vc_m a w ≤ n53_vc_D a w ∧ n53_vc_R a w ≤ 25 * n53_vc_m a w ∧
    (1 / 2 ≤ a → n53_vc_R a w ≤ 2.4 * n53_vc_m a w) ∧
    (a ≤ 1 / 4 → n53_vc_R a w ≤ 9 * n53_vc_m a w) := by
  obtain ⟨η, hη, rfl⟩ := hw
  exact ⟨n53_vc_C4_D_m F.h0 F.h1 hη, n53_vc_C4_R F.h0 F.h1 hη,
    fun h ↦ n53_vc_C4_R_half h F.h1 hη, fun h ↦ n53_vc_C4_R_quarter F.h0 h hη⟩

lemma n53_vc_ofReal_vt (r : ℝ) : (r : ℂ) = n53_vc_vt r 0 := by simp [n53_vc_vt]

lemma n53_vc_C5_im (a r : ℝ) : (n53_V a (r : ℂ)).im = 2 * π * (1 - a) * r := by
  rw [n53_vv_im_V, ← Complex.ofReal_exp, ← Complex.ofReal_neg,
    n53_vl_im_real (by linarith [Real.exp_pos r])]
  simp; ring

lemma n53_vc_hasDerivAt_reV_real (a r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (n53_V a (r : ℂ)).re) (-r - Real.log (1 + Real.exp r)) r := by
  have hs : 1 + cexp (r : ℂ) ∈ slitPlane := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact mem_slitPlane_iff.2 (Or.inl (by simp only [ofReal_re]; positivity))
  have h := n46_hasDerivAt_re ((n53_vl_hasDerivAt_V a hs).comp_ofReal (z := r))
  convert h using 1
  have := n53_vc_Vp_re a (r : ℂ)
  simp only [n53_vc_Vp] at this
  rw [this]
  rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  simp

lemma n53_vc_reV_real_anti {a : ℝ} (F : n53_vc_Facts a) :
    AntitoneOn (fun r : ℝ ↦ (n53_V a (r : ℂ)).re) (Ici (n46_r0 a)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun r _ ↦ (n53_vc_hasDerivAt_reV_real a r).continuousAt.continuousWithinAt)
    (fun r _ ↦ (n53_vc_hasDerivAt_reV_real a r).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ ?_)
  rw [interior_Ici] at hr
  rw [(n53_vc_hasDerivAt_reV_real a r).deriv]
  have hx : Real.goldenRatio⁻¹ ≤ Real.exp r := by
    have := n53_vc_exp_neg_L_le (r := -r) (by linarith [F.r0a, hr.out])
    rwa [neg_neg] at this
  have hq := n53_vc_gold_ineq hx
  have : -r ≤ Real.log (1 + Real.exp r) := by
    rw [Real.le_log_iff_exp_le (by positivity), Real.exp_neg]
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos r)]; nlinarith
  linarith

lemma n53_vc_piece5 {a : ℝ} (F : n53_vc_Facts a) {w : ℂ} (hw : w ∈ n53_vc_C5 a) :
    n53_Vol a / 36 * n53_vc_m a w ≤ n53_vc_D a w ∧ n53_vc_R a w ≤ 25 * n53_vc_m a w := by
  obtain ⟨r, hr, rfl⟩ := hw
  have hV := F.V0
  have hm0 := n53_vc_m_nonneg a (r : ℂ)
  have hdist := n53_vc_dist_sq a r 0
  rw [← n53_vc_ofReal_vt] at hdist
  have hdi : n46_eta0 a ≤ ‖(r : ℂ) - n53_w0 a‖ := by
    have := n53_vc_im_le_dist a r 0
    rw [← n53_vc_ofReal_vt, zero_sub, abs_neg, abs_of_pos F.e0] at this; exact this
  refine ⟨?_, ?_⟩
  · have hD4 := n53_vc_C4_D_sq F.h0 F.h1 (η := 0) ⟨le_rfl, Real.pi_pos.le⟩
    rw [n53_vc_D, ← n53_vc_ofReal_vt, n53_vc_C5_im] at hD4
    rw [n53_vc_D, n53_vc_C5_im]
    set u := r - n46_r0 a
    have hu : 0 ≤ u := by simp only [u]; linarith
    have h2 : 2 * n53_Vol a * u ≤ 2 * π * (1 - a) * u := mul_le_mul_of_nonneg_right F.Vb hu
    rcases le_total u 1 with h | h
    · have hm := n53_vc_m_le_sq a (r : ℂ)
      have hsq : u ^ 2 ≤ u := by nlinarith
      nlinarith
    · have hd : ‖(r : ℂ) - n53_w0 a‖ ≤ u + π := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp only [sub_re, sub_im, ofReal_re, ofReal_im, n53_vv_w0_re, n53_vv_w0_im, zero_sub,
          abs_neg]
        rw [abs_of_nonneg hu, abs_of_pos F.e0]; linarith [F.e1]
      have := (n53_vc_m_le a _).trans hd
      nlinarith [F.pi1, sq_nonneg (n46_eta0 a)]
  · have hanti := n53_vc_reV_real_anti F (show n46_r0 a ∈ Ici (n46_r0 a) from le_rfl)
      (show r ∈ Ici (n46_r0 a) from hr) hr
    have hR4 := n53_vc_C4_R F.h0 F.h1 (η := 0) ⟨le_rfl, Real.pi_pos.le⟩
    rw [n53_vc_m_vt, zero_sub, abs_neg, abs_of_pos F.e0, neg_sq, ← n53_vc_ofReal_vt] at hR4
    have hmm := n53_vc_m_ge a (r : ℂ) F.e0.le hdi
    unfold n53_vc_R at hR4 ⊢
    simp only at hanti
    nlinarith

/-! ### Theorem 280 -/

/-- **v252 Theorem 280, Parts (1) and (2).** For `0 < a < 1`, `T = tan φ₁ = Vol(a)/(4π²)`,
`D(w) = Im V(w) − Im V(w₀)`, `R(w) = Re V(w) − Re V(w₀)`, `d = |w − w₀|`: on `C₁′`,
`D ≥ 0.147·Vol·min(d², d)` and `R ≤ 11·min(d², d)`; on `C₂′`, `D ≥ 0.097·Vol·min(d², d)` and
`R ≤ 48·min(d², d)`; on `C₃`, `C₄`, `C₅`, `D ≥ (Vol/36)·min(d², d)` and `R ≤ 29·min(d², d)`,
with `R ≤ 2.4·min(d², d)` on `C₄` for `a ≥ ½` and `R ≤ 9·min(d², d)` on `C₄` for `a ≤ ¼`.

[formalises: v252 Theorem 280 (1 and 2)]

Scope: the pieces `n53_vc_C1` … `n53_vc_C5` of the tilted contour of v22 §3 with
`tan φ₁ = n53_vc_T a`; `D = n53_vc_D`, `R = n53_vc_R`, `min(d², d) = n53_vc_m`. The bound 29 on
`C₃`, `C₄`, `C₅` is proved as 25 (`n53_vc_piece3`, `n53_vc_piece4`, `n53_vc_piece5`); the
facts of v22 §2–3 used are proved from the definitions. -/
theorem n53_vc_theorem280_12 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    (∀ w ∈ n53_vc_C1 a, 0.147 * n53_Vol a * n53_vc_m a w ≤ n53_vc_D a w ∧
      n53_vc_R a w ≤ 11 * n53_vc_m a w) ∧
    (∀ w ∈ n53_vc_C2 a, 0.097 * n53_Vol a * n53_vc_m a w ≤ n53_vc_D a w ∧
      n53_vc_R a w ≤ 48 * n53_vc_m a w) ∧
    (∀ w ∈ n53_vc_C3 a, n53_Vol a / 36 * n53_vc_m a w ≤ n53_vc_D a w ∧
      n53_vc_R a w ≤ 29 * n53_vc_m a w) ∧
    (∀ w ∈ n53_vc_C4 a, n53_Vol a / 36 * n53_vc_m a w ≤ n53_vc_D a w ∧
      n53_vc_R a w ≤ 29 * n53_vc_m a w ∧ (1 / 2 ≤ a → n53_vc_R a w ≤ 2.4 * n53_vc_m a w) ∧
      (a ≤ 1 / 4 → n53_vc_R a w ≤ 9 * n53_vc_m a w)) ∧
    (∀ w ∈ n53_vc_C5 a, n53_Vol a / 36 * n53_vc_m a w ≤ n53_vc_D a w ∧
      n53_vc_R a w ≤ 29 * n53_vc_m a w) := by
  have F := n53_vc_facts h0 h1
  refine ⟨fun w hw ↦ n53_vc_piece1 F hw, fun w hw ↦ n53_vc_piece2 F hw, fun w hw ↦ ?_,
    fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have h := n53_vc_piece3 F hw; have := n53_vc_m_nonneg a w
    exact ⟨h.1, by linarith [h.2]⟩
  · have h := n53_vc_piece4 F hw; have := n53_vc_m_nonneg a w
    exact ⟨h.1, by linarith [h.2.1], h.2.2.1, h.2.2.2⟩
  · have h := n53_vc_piece5 F hw; have := n53_vc_m_nonneg a w
    exact ⟨h.1, by linarith [h.2]⟩

lemma n53_vc_L1 {D R m V τ c M : ℝ} (hD : c * V * m ≤ D) (hR : R ≤ M * m) (hm : 0 ≤ m)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ V / 1800) (hV : 0 ≤ V) (hM : 0 ≤ M) (hc : 1 / 72 + M / 1800 ≤ c) :
    -D + τ * R ≤ -(1 / 72 * V * m) := by
  have h1 := mul_le_mul_of_nonneg_left hR hτ0
  have h2 := mul_le_mul_of_nonneg_right hτ (mul_nonneg hM hm)
  have h3 := mul_le_mul_of_nonneg_right hc (mul_nonneg hV hm)
  nlinarith

lemma n53_vc_arctan {u : ℝ} (h0 : 0 ≤ u) (h1 : u ^ 2 ≤ 1 / 1800) :
    1800 / 1801 * u ≤ Real.arctan u := by
  have hd : ∀ t ∈ Icc 0 u, HasDerivAt (fun t ↦ Real.arctan t - t / (1 + u ^ 2))
      (1 / (1 + t ^ 2) - 1 / (1 + u ^ 2)) t := fun t _ ↦ by
    have := (Real.hasDerivAt_arctan t).sub ((hasDerivAt_id' t).div_const (1 + u ^ 2))
    convert this using 1
  have hm := n53_vc_monoOn_Icc hd fun t ht ↦ by
    have : t ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
    rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have := hm ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  simp only [Real.arctan_zero, zero_div, sub_zero] at this
  have h2 : 1800 / 1801 * u ≤ u / (1 + u ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

/-- **v252 Theorem 280, Part (3), the (L1) inequality.** For `0 < a < 1`:
`Vol(a)/1800 < tan φ₁ = Vol(a)/(4π²)`; for every `0 ≤ τ ≤ Vol(a)/1800` and every `w ∈ C′`,
`H_τ(w) − H_τ(w₀) = −D(w) + τR(w) ≤ −(1/72)·Vol(a)·min(d², d)`; and
`ε(a) = arctan(Vol(a)/1800) ≥ Vol(a)/1801`.

[formalises: v252 Theorem 280 (3, the (L1) inequality)]

Scope: `C′ = n53_vc_C a`, `D = n53_vc_D`, `R = n53_vc_R`, `min(d², d) = n53_vc_m`; the
conclusion that v22 Theorem 13 (b) holds for `0 ≤ arg x ≤ ε(a)` is not formalised (v22
Theorem 13 and v19 Lemma L are not in Lean); Part (3) is stated as the (L1) inequality on `C′`
for `τ = tan(arg x) ∈ [0, Vol/1800]`, together with the bound on `ε(a)`. -/
theorem n53_vc_theorem280_3 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    n53_Vol a / 1800 < n53_vc_T a ∧
    (∀ τ : ℝ, 0 ≤ τ → τ ≤ n53_Vol a / 1800 → ∀ w ∈ n53_vc_C a,
      -n53_vc_D a w + τ * n53_vc_R a w ≤ -(1 / 72 * n53_Vol a * n53_vc_m a w)) ∧
    n53_Vol a / 1801 ≤ Real.arctan (n53_Vol a / 1800) := by
  have F := n53_vc_facts h0 h1
  have hV := F.V0
  refine ⟨?_, fun τ hτ0 hτ w hw ↦ ?_, ?_⟩
  · rw [n53_vc_T]
    exact div_lt_div_of_pos_left hV (by positivity) (by nlinarith [n53_vc_pi_sq])
  · have hm := n53_vc_m_nonneg a w
    rcases hw with (((hw | hw) | hw) | hw) | hw
    · obtain ⟨hD, hR⟩ := n53_vc_piece1 F hw
      exact n53_vc_L1 hD hR hm hτ0 hτ hV.le (by norm_num) (by norm_num)
    · obtain ⟨hD, hR⟩ := n53_vc_piece2 F hw
      exact n53_vc_L1 hD hR hm hτ0 hτ hV.le (by norm_num) (by norm_num)
    · obtain ⟨hD, hR⟩ := n53_vc_piece3 F hw
      exact n53_vc_L1 (c := 1 / 36) (by linarith) hR hm hτ0 hτ hV.le (by norm_num) (by norm_num)
    · obtain ⟨hD, hR, -⟩ := n53_vc_piece4 F hw
      exact n53_vc_L1 (c := 1 / 36) (by linarith) hR hm hτ0 hτ hV.le (by norm_num) (by norm_num)
    · obtain ⟨hD, hR⟩ := n53_vc_piece5 F hw
      exact n53_vc_L1 (c := 1 / 36) (by linarith) hR hm hτ0 hτ hV.le (by norm_num) (by norm_num)
  · have := n53_vc_arctan (u := n53_Vol a / 1800) (by positivity)
      (by have := F.V1; rw [div_pow]; nlinarith)
    linarith

end MockTheta.N53
