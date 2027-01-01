module

public import MockTheta.N74KLi
public import MockTheta.N74DReal
import Mathlib.Tactic

/-!
# The functions `g₁`, `g₂` and `D` of v121, v122: closed forms and elementary bounds

For `z ∈ ℂ` with `Re z = s > 0` (in v121, `z = t̂ = sin ε − i·cos ε`):

  `g₁(b) = −∫₀^b log|1 − e^{−uz}| du`,  `g₂(a) = −∫₀^a log|1 + e^{−uz}| du`
  (`n74_k_g1`, `n74_k_g2`), and `D(u) = −log(1 − e^{−su})` (`n74_k_D`).

* `n74_k_g1_eq`, `n74_k_g2_eq`: `g₁(b) = Re[(π²/6 − Li₂(e^{−bz}))/z]`,
  `g₂(a) = Re[(−π²/12 − Li₂(−e^{−az}))/z]` (from `n74_k_int_log`);
* `n74_k_intD_eq`: `∫₀^b D = (π²/6 − Li₂(e^{−sb}))/s`, with `Li₂(e^{−sb})` real and `≥ 0`;
* `n74_k_abs_log_le_D`: `|log|1 ∓ e^{−uz}|| ≤ D(u)` for `u > 0`; `D` is antitone;
* `n74_k_g_lip`: `|g(b) − g(b₀)| ≤ (b − b₀)·D(b₀)` for `0 < b₀ ≤ b` (`g = g₁, g₂`);
* `n74_k_g_le_intD`: `g(b) ≤ ∫₀^b D ≤ π²/(6s)`; `n74_k_neg_g_le`: `−g(a) ≤ a·log 2`.

We write `g_η(b) = −∫₀^b log|1 − η·e^{−uz}| du` for `|η| = 1`, so `g₁ = g_1`, `g₂ = g_{−1}`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory intervalIntegral Set
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V210

/-- `g_η(b) = −∫₀^b log|1 − η·e^{−uz}| du`. -/
def n74_k_gη (η z : ℂ) (b : ℝ) : ℝ := -∫ u in (0 : ℝ)..b, Real.log ‖1 - η * cexp (-(u * z))‖

/-- `g₁(b) = −∫₀^b log|1 − e^{−uz}| du` (v121). -/
def n74_k_g1 (z : ℂ) (b : ℝ) : ℝ := -∫ u in (0 : ℝ)..b, Real.log ‖1 - cexp (-(u * z))‖

/-- `g₂(a) = −∫₀^a log|1 + e^{−uz}| du` (v121). -/
def n74_k_g2 (z : ℂ) (a : ℝ) : ℝ := -∫ u in (0 : ℝ)..a, Real.log ‖1 + cexp (-(u * z))‖

/-- `D(u) = −log(1 − e^{−su})` (v122). -/
def n74_k_D (s u : ℝ) : ℝ := -Real.log (1 - Real.exp (-(s * u)))

lemma n74_k_g1_eq_gη (z : ℂ) : n74_k_g1 z = n74_k_gη 1 z := by
  funext b; simp [n74_k_g1, n74_k_gη]

lemma n74_k_g2_eq_gη (z : ℂ) : n74_k_g2 z = n74_k_gη (-1) z := by
  funext b; simp [n74_k_g2, n74_k_gη, sub_eq_add_neg]

/-! ### The logarithm of `1 − w` -/

lemma n74_k_norm_w {η z : ℂ} (hη : ‖η‖ = 1) (u : ℝ) :
    ‖η * cexp (-(u * z))‖ = Real.exp (-(z.re * u)) := by
  rw [norm_mul, hη, one_mul, n74_k_norm_exp_neg, mul_comm]

lemma n74_k_norm_w_lt {η z : ℂ} (hη : ‖η‖ = 1) (hz : 0 < z.re) {u : ℝ} (hu : 0 < u) :
    ‖η * cexp (-(u * z))‖ < 1 := by
  rw [n74_k_norm_w hη, Real.exp_lt_one_iff]; have := mul_pos hz hu; linarith

/-- `|log(1 − w)| ≤ −log(1 − |w|)` for `|w| < 1`. -/
lemma n74_k_norm_clog_le {w : ℂ} (hw : ‖w‖ < 1) :
    ‖Complex.log (1 - w)‖ ≤ -Real.log (1 - ‖w‖) := by
  have h1 := hasSum_log_succ hw
  have h2 : HasSum (fun n : ℕ ↦ ‖w‖ ^ (n + 1) / (n + 1)) (-Real.log (1 - ‖w‖)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg (norm_nonneg _)])
  rw [← norm_neg]
  refine h1.norm_le_of_bounded h2 fun n ↦ ?_
  rw [norm_div, norm_pow, n74_k_norm_succ]

lemma n74_k_slit {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ slitPlane := by
  left
  have := Complex.re_le_norm w
  simp only [sub_re, one_re]; linarith

/-- `1 − e^{−y} ≥ y·e^{−y/2}`, so `D(u) ≤ −log(su) + su/2`. -/
lemma n74_k_D_le {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    n74_k_D s u ≤ -Real.log s - Real.log u + s * u / 2 := by
  have h := n74_d_one_sub_exp_ge (u := s * u) (by positivity)
  have hp : 0 < s * u * Real.exp (-(s * u / 2)) := by positivity
  have := Real.log_le_log hp h
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul hs.ne' hu.ne'] at this
  unfold n74_k_D; linarith

lemma n74_k_D_nonneg {s u : ℝ} (hs : 0 < s) (hu : 0 < u) : 0 ≤ n74_k_D s u := by
  unfold n74_k_D
  have h1 : 0 < Real.exp (-(s * u)) := Real.exp_pos _
  have h2 : Real.exp (-(s * u)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have := Real.log_nonpos (by linarith : (0 : ℝ) ≤ 1 - Real.exp (-(s * u))) (by linarith)
  linarith

/-- `D` is antitone on `(0, ∞)`. -/
lemma n74_k_D_anti {s u v : ℝ} (hs : 0 < s) (hu : 0 < u) (huv : u ≤ v) :
    n74_k_D s v ≤ n74_k_D s u := by
  unfold n74_k_D
  have h1 : Real.exp (-(s * v)) ≤ Real.exp (-(s * u)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (-(s * u)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have := Real.log_le_log (by linarith) (by linarith : 1 - Real.exp (-(s * u)) ≤
    1 - Real.exp (-(s * v)))
  linarith

/-- `|log|1 − η·e^{−uz}|| ≤ D(u)` for `u > 0`, `|η| = 1`, `Re z = s > 0`. -/
lemma n74_k_abs_log_le_D {η z : ℂ} (hη : ‖η‖ = 1) (hz : 0 < z.re) {u : ℝ} (hu : 0 < u) :
    |Real.log ‖1 - η * cexp (-(u * z))‖| ≤ n74_k_D z.re u := by
  set y := Real.exp (-(z.re * u))
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y < 1 := Real.exp_lt_one_iff.2 (by have := mul_pos hz hu; linarith)
  have hw := n74_k_norm_w hη (z := z) u
  have hlo : 1 - y ≤ ‖1 - η * cexp (-(u * z))‖ := by
    have := norm_sub_norm_le (1 : ℂ) (η * cexp (-(u * z)))
    rw [norm_one, hw] at this; linarith
  have hhi : ‖1 - η * cexp (-(u * z))‖ ≤ 1 + y := by
    have := norm_sub_le (1 : ℂ) (η * cexp (-(u * z)))
    rw [norm_one, hw] at this; linarith
  have hD : n74_k_D z.re u = -Real.log (1 - y) := by
    simp only [n74_k_D, y]
  rw [hD, abs_le]
  have hl1 := Real.log_le_log (by linarith) hlo
  have hl2 := Real.log_le_log (by linarith [hlo]) hhi
  -- `log(1 + y) ≤ −log(1 − y)` since `(1 + y)(1 − y) ≤ 1`
  have hl3 : Real.log (1 + y) + Real.log (1 - y) ≤ 0 := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_nonpos (by nlinarith) (by nlinarith)
  constructor <;> linarith

/-! ### Integrability and the closed forms -/

lemma n74_k_contOn {η z : ℂ} (hη : ‖η‖ = 1) (hz : 0 < z.re) :
    ContinuousOn (fun u : ℝ ↦ Complex.log (1 - η * cexp (-(u * z)))) (Ioi 0) := by
  intro u hu
  refine (ContinuousAt.continuousWithinAt ?_)
  exact ContinuousAt.comp (g := Complex.log) (f := fun u : ℝ ↦ 1 - η * cexp (-(u * z)))
    (continuousAt_clog (n74_k_slit (n74_k_norm_w_lt hη hz hu))) (by fun_prop)

lemma n74_k_intble {η z : ℂ} (hη : ‖η‖ = 1) (hz : 0 < z.re) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun u : ℝ ↦ -Complex.log (1 - η * cexp (-(u * z)))) volume 0 b := by
  have hg : IntervalIntegrable (fun u : ℝ ↦ ‖Real.log u‖ + |Real.log z.re| + z.re * b / 2)
      volume 0 b := (intervalIntegrable_log'.norm.add intervalIntegrable_const).add
        intervalIntegrable_const
  refine hg.mono_fun' ?_ ?_
  · rw [uIoc_of_le hb]
    exact ((n74_k_contOn hη hz).mono Ioc_subset_Ioi_self).neg.aestronglyMeasurable
      measurableSet_Ioc
  · rw [uIoc_of_le hb]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hw := n74_k_norm_w_lt hη hz hu.1
    rw [norm_neg]
    refine (n74_k_norm_clog_le hw).trans ?_
    rw [n74_k_norm_w hη]
    have h1 := n74_k_D_le hz hu.1
    have h2 : z.re * u / 2 ≤ z.re * b / 2 := by nlinarith [hu.2]
    have h3 := neg_le_abs (Real.log z.re)
    have h4 := neg_le_abs (Real.log u)
    rw [Real.norm_eq_abs]
    unfold n74_k_D at h1
    linarith

lemma n74_k_re_clog (w : ℂ) : (-Complex.log (1 - w)).re = -Real.log ‖1 - w‖ := by
  simp [Complex.log_re]

lemma n74_k_intble_re {η z : ℂ} (hη : ‖η‖ = 1) (hz : 0 < z.re) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun u : ℝ ↦ Real.log ‖1 - η * cexp (-(u * z))‖) volume 0 b := by
  have := (n74_k_intble hη hz hb).neg
  refine (this.mono_fun (by
    have hc : ContinuousOn (fun u : ℝ ↦ Real.log ‖1 - η * cexp (-(u * z))‖) (Ioi 0) := by
      intro u hu
      have hne : 1 - η * cexp (-(u * z)) ≠ 0 := slitPlane_ne_zero
        (n74_k_slit (n74_k_norm_w_lt hη hz hu))
      refine ContinuousAt.continuousWithinAt ?_
      exact ContinuousAt.comp (g := Real.log) (f := fun u : ℝ ↦ ‖1 - η * cexp (-(u * z))‖)
        (Real.continuousAt_log (norm_ne_zero_iff.2 hne)) (by fun_prop)
    rw [uIoc_of_le hb]
    exact (hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_)
  refine Filter.Eventually.of_forall fun u ↦ ?_
  simp only [Pi.neg_apply, neg_neg]
  rw [Real.norm_eq_abs, ← Complex.log_re]
  exact Complex.abs_re_le_norm _

/-- **The closed form of `g_η`**: `g_η(b) = Re[(Li₂(η) − Li₂(η·e^{−bz}))/z]`. -/
theorem n74_k_gη_eq {η z : ℂ} (hη : ‖η‖ = 1) (hz : 0 < z.re) {b : ℝ} (hb : 0 ≤ b) :
    n74_k_gη η z b = ((Li2 η - Li2 (η * cexp (-(b * z)))) / z).re := by
  have hre := intervalIntegral_re (n74_k_intble hη hz hb)
  simp only [RCLike.re_to_complex] at hre
  rw [← n74_k_int_log hη hz hb, ← hre, n74_k_gη, ← intervalIntegral.integral_neg]
  congr 1
  funext u
  exact (n74_k_re_clog _).symm

theorem n74_k_g1_eq {z : ℂ} (hz : 0 < z.re) {b : ℝ} (hb : 0 ≤ b) :
    n74_k_g1 z b = (((π : ℂ) ^ 2 / 6 - Li2 (cexp (-(b * z)))) / z).re := by
  rw [n74_k_g1_eq_gη, n74_k_gη_eq (by simp) hz hb, n74_k_Li2_one, one_mul]

theorem n74_k_g2_eq {z : ℂ} (hz : 0 < z.re) {a : ℝ} (ha : 0 ≤ a) :
    n74_k_g2 z a = ((-((π : ℂ) ^ 2 / 12) - Li2 (-cexp (-(a * z)))) / z).re := by
  rw [n74_k_g2_eq_gη, n74_k_gη_eq (by simp) hz ha, n74_k_Li2_neg_one, neg_one_mul]

/-- `Li₂(x)` is real and `≥ 0` for `0 ≤ x ≤ 1`. -/
lemma n74_k_Li2_real {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (Li2 (x : ℂ)).im = 0 ∧ 0 ≤ (Li2 (x : ℂ)).re := by
  have h := n74_k_Li2_hasSum (w := (x : ℂ)) (by simp [abs_of_nonneg h0, h1])
  have hre := Complex.hasSum_re h
  have him := Complex.hasSum_im h
  refine ⟨him.unique ?_, hre.nonneg fun m ↦ ?_⟩
  · convert hasSum_zero using 1
    funext m
    rw [show (x : ℂ) ^ (m + 1) / ((m : ℂ) + 1) ^ 2 = ((x ^ (m + 1) / ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)
      by push_cast; ring, Complex.ofReal_im]
  · rw [show (x : ℂ) ^ (m + 1) / ((m : ℂ) + 1) ^ 2 = ((x ^ (m + 1) / ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)
      by push_cast; ring, Complex.ofReal_re]
    positivity

lemma n74_k_D_eq_log {s u : ℝ} :
    n74_k_D s u = -Real.log ‖1 - (1 : ℂ) * cexp (-(u * (s : ℂ)))‖ := by
  unfold n74_k_D
  have h : (1 : ℂ) * cexp (-(u * (s : ℂ))) = ((Real.exp (-(s * u)) : ℝ) : ℂ) := by
    rw [one_mul, Complex.ofReal_exp]; push_cast; ring_nf
  rw [h, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt (Real.exp (-(s * u))) 1 with h1 | h1
  · rw [abs_of_nonneg (by linarith)]
  · rw [abs_of_neg (by linarith), Real.log_neg_eq_log]

/-- **`∫₀^b D = (π²/6 − Li₂(e^{−sb}))/s`**. -/
theorem n74_k_intD_eq {s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) :
    ∫ u in (0 : ℝ)..b, n74_k_D s u = (π ^ 2 / 6 - (Li2 (Real.exp (-(s * b)) : ℂ)).re) / s := by
  have hz : 0 < (s : ℂ).re := by simpa using hs
  have h := n74_k_gη_eq (η := 1) (z := (s : ℂ)) (by simp) hz hb
  simp only [n74_k_gη] at h
  simp_rw [n74_k_D_eq_log, intervalIntegral.integral_neg]
  rw [h, n74_k_Li2_one, one_mul]
  have hw : cexp (-((b : ℂ) * (s : ℂ))) = ((Real.exp (-(s * b)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; ring_nf
  rw [hw, Complex.div_ofReal_re]
  simp only [sub_re]
  congr 2
  norm_cast

lemma n74_k_intD_le {s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) :
    ∫ u in (0 : ℝ)..b, n74_k_D s u ≤ π ^ 2 / (6 * s) := by
  rw [n74_k_intD_eq hs hb]
  have := (n74_k_Li2_real (x := Real.exp (-(s * b))) (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by nlinarith))).2
  rw [div_le_div_iff₀ hs (by positivity)]
  nlinarith

lemma n74_k_D_intble {s : ℝ} (hs : 0 < s) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (n74_k_D s) volume 0 b := by
  have hz : 0 < (s : ℂ).re := by simpa using hs
  have := (n74_k_intble_re (η := 1) (z := (s : ℂ)) (by simp) hz hb).neg
  refine this.congr fun u _ ↦ ?_
  simp only [Pi.neg_apply]
  rw [n74_k_D_eq_log]

/-! ### The bounds -/

/-- `|g_η(b) − g_η(b₀)| ≤ (b − b₀)·D(b₀)` for `0 < b₀ ≤ b`. -/
theorem n74_k_g_lip {η z : ℂ} (hη : ‖η‖ = 1) (hz : 0 < z.re) {b₀ b : ℝ} (hb₀ : 0 < b₀)
    (hb : b₀ ≤ b) : |n74_k_gη η z b - n74_k_gη η z b₀| ≤ (b - b₀) * n74_k_D z.re b₀ := by
  have h := integral_interval_sub_left (n74_k_intble_re hη hz (hb₀.le.trans hb))
    (n74_k_intble_re hη hz hb₀.le)
  have : n74_k_gη η z b - n74_k_gη η z b₀ =
      -∫ u in b₀..b, Real.log ‖1 - η * cexp (-(u * z))‖ := by
    simp only [n74_k_gη]; rw [← h]; ring
  rw [this, abs_neg, ← Real.norm_eq_abs]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u ↦ Real.log ‖1 - η * cexp (-(u * z))‖) (C := n74_k_D z.re b₀) (a := b₀) (b := b)
    (fun u hu ↦ by
      rw [uIoc_of_le hb] at hu
      rw [Real.norm_eq_abs]
      exact (n74_k_abs_log_le_D hη hz (hb₀.trans hu.1)).trans
        (n74_k_D_anti hz hb₀ hu.1.le))
  rw [abs_of_nonneg (by linarith)] at hle
  linarith

/-- `g_η(b) ≤ ∫₀^b D ≤ π²/(6s)`. -/
theorem n74_k_g_le_intD {η z : ℂ} (hη : ‖η‖ = 1) (hz : 0 < z.re) {b : ℝ} (hb : 0 ≤ b) :
    n74_k_gη η z b ≤ ∫ u in (0 : ℝ)..b, n74_k_D z.re u := by
  have h : -∫ u in (0 : ℝ)..b, Real.log ‖1 - η * cexp (-(u * z))‖ =
      ∫ u in (0 : ℝ)..b, -Real.log ‖1 - η * cexp (-(u * z))‖ :=
    (intervalIntegral.integral_neg).symm
  rw [n74_k_gη, h]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hb (n74_k_intble_re hη hz hb).neg
    (n74_k_D_intble hz hb) fun u hu ↦ ?_
  have := n74_k_abs_log_le_D hη hz hu.1
  have := neg_le_abs (Real.log ‖1 - η * cexp (-(u * z))‖)
  linarith

theorem n74_k_g_le {η z : ℂ} (hη : ‖η‖ = 1) (hz : 0 < z.re) {b : ℝ} (hb : 0 ≤ b) :
    n74_k_gη η z b ≤ π ^ 2 / (6 * z.re) :=
  (n74_k_g_le_intD hη hz hb).trans (n74_k_intD_le hz hb)

/-- `−g_η(a) ≤ a·log 2` for `a ≥ 0`. -/
theorem n74_k_neg_g_le {η z : ℂ} (hη : ‖η‖ = 1) (hz : 0 < z.re) {a : ℝ} (ha : 0 ≤ a) :
    -n74_k_gη η z a ≤ a * Real.log 2 := by
  rw [n74_k_gη, neg_neg]
  have h := intervalIntegral.integral_mono_on_of_le_Ioo ha (n74_k_intble_re hη hz ha)
    (intervalIntegrable_const (c := Real.log 2)) fun u hu ↦ by
      have hw : ‖η * cexp (-(u * z))‖ ≤ 1 := (n74_k_norm_w_lt hη hz hu.1).le
      have h1 : ‖1 - η * cexp (-(u * z))‖ ≤ 2 := by
        have := norm_sub_le (1 : ℂ) (η * cexp (-(u * z))); rw [norm_one] at this; linarith
      have hne : 1 - η * cexp (-(u * z)) ≠ 0 := slitPlane_ne_zero
        (n74_k_slit (n74_k_norm_w_lt hη hz hu.1))
      exact Real.log_le_log (norm_pos_iff.2 hne) h1
  simpa [mul_comm] using h

end MockTheta.N74
