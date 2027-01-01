module

public import MockTheta.N51GrowBound
public import MockTheta.N51GrowTaylor
public import QSeries.Analytic.LaplaceMethod
import Mathlib.Tactic

/-!
# v22 Theorem 13 (a): assembly of Lemma L on the contour `C`

Real `x`, `t = −2πix`, `w = 2πby`, `0 < a < 1`, `W² + W = e^{−2πia}`, `Im W > 0`,
`w₀ = Log W = r₀ + iη₀`, the contour `γ = n51_gGam r₀ η₀`.

* measurability of `Li2c` (`n51_gm_meas_Li2c`), continuity of `γ` (`n51_gm_gam_cont`), the
  position of `γ` (`n51_gm_gam_region`: in the strip, or above it with `Re w ≤ 0`);
* `n51_gm_main_of`: given (L1) on `C` and the identity `I((a−1)/b) = (1/(2πb))∫_C`, Lemma L
  (`QSeries.Analytic.laplace_method_rel`, on `f(s) = E(γ(s))γ′(s)/(−i)`) gives
  `|I((a−1)/b) − M(x)| ≤ C·x·|M(x)|` with
  `M(x) = (1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2}·e^{V(w₀)/t}`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N51

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N47 MockTheta.N49 QSeries.Analytic

/-! ### Measurability and continuity -/

lemma n51_gm_meas_fL : Measurable fL := by
  have : fL = Set.piecewise {0} (fun _ ↦ fL 0) (fun w ↦ -Complex.log (1 - w) / w) := by
    funext w
    by_cases h : w = 0
    · subst h; simp
    · simp [Set.piecewise, h, fL_eq h]
  rw [this]
  exact Measurable.piecewise (measurableSet_singleton 0) measurable_const (by fun_prop)

lemma n51_gm_meas_Li2c : Measurable Li2c := by
  have hF : StronglyMeasurable (Function.uncurry fun (z : ℂ) (t : ℝ) ↦ z * fL (t * z)) :=
    Measurable.stronglyMeasurable (measurable_fst.mul (n51_gm_meas_fL.comp
      ((Complex.measurable_ofReal.comp measurable_snd).mul measurable_fst)))
  have := hF.integral_prod_right (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))
  have h2 : Li2c = fun z ↦ ∫ t, z * fL (t * z) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    funext z; rw [Li2c, intervalIntegral.integral_of_le zero_le_one]
  rw [h2]; exact this.measurable

lemma n51_gm_meas_V (a : ℝ) : Measurable (n51_gV a) := by
  unfold n51_gV
  exact (by fun_prop : Measurable fun w : ℂ ↦ -(w ^ 2 / 2) - 2 * π * I * (a - 1) * w).add
    (n51_gm_meas_Li2c.comp (by fun_prop))

lemma n51_gm_gam_cont (r₀ η₀ : ℝ) : Continuous (n51_gGam r₀ η₀) := by
  have hpi := Real.pi_pos
  unfold n51_gGam
  refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (Continuous.if_le
    (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    ?_) continuous_id continuous_const ?_) continuous_id continuous_const ?_) continuous_id
    continuous_const ?_
  all_goals
    intro s hs; rw [hs]
    (try split_ifs) <;> first | (exfalso; linarith) | (push_cast; ring)

lemma n51_gm_dgam_meas (r₀ η₀ : ℝ) : Measurable (n51_gDGam r₀ η₀) := by
  unfold n51_gDGam
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    measurable_const)))

lemma n51_gm_dgam_norm (r₀ η₀ s : ℝ) : ‖n51_gDGam r₀ η₀ s‖ ≤ max 1 |r₀| := by
  unfold n51_gDGam
  split_ifs <;> simp

/-- The position of the contour: in the strip `−π < Im w ≤ π`, or `Re w ≤ 0`,
`π ≤ Im w ≤ 2π`. -/
lemma n51_gm_gam_region {r₀ η₀ : ℝ} (hη0 : 0 < η₀) (hη1 : η₀ < π) (s : ℝ) :
    (-π < (n51_gGam r₀ η₀ s).im ∧ (n51_gGam r₀ η₀ s).im ≤ π) ∨
      ((n51_gGam r₀ η₀ s).re ≤ 0 ∧ π ≤ (n51_gGam r₀ η₀ s).im ∧
        (n51_gGam r₀ η₀ s).im ≤ 2 * π) := by
  have hpi := Real.pi_pos
  unfold n51_gGam
  split_ifs with h1 h2 h3 h4
  · right; simp; constructor <;> linarith
  · right; simp; constructor <;> linarith
  · left; simp; linarith
  · left; simp; constructor <;> linarith
  · left; simp only [add_im, ofReal_im, add_zero]; constructor <;> linarith

lemma n51_gm_gam_im {r₀ η₀ : ℝ} (hη0 : 0 < η₀) (hη1 : η₀ < π) (s : ℝ) :
    -π < (n51_gGam r₀ η₀ s).im := by
  have hpi := Real.pi_pos
  rcases n51_gm_gam_region (r₀ := r₀) hη0 hη1 s with h | h
  · exact h.1
  · linarith [h.2.1]

lemma n51_gm_gam_C4 {r₀ η₀ s : ℝ} (h1 : η₀ - π < s) (h2 : s ≤ η₀) :
    n51_gGam r₀ η₀ s = (r₀ : ℂ) + ((η₀ - s : ℝ) : ℂ) * I ∧ n51_gDGam r₀ η₀ s = -I := by
  have hpi := Real.pi_pos
  unfold n51_gGam n51_gDGam
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_left h2, ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_right (by linarith), ite_eq_left h2]
  exact ⟨rfl, rfl⟩

/-- Points with `Im w > −π` are not poles of `Ψ` (real `x`). -/
lemma n51_gm_good {x : ℝ} (hx : 0 < x) {w : ℂ} (hw : -π < w.im) :
    n29_good x (w / (2 * π * z9_b x)) := by
  intro m n h
  have hxr : 0 < (x : ℂ).re := by simpa using hx
  have hb := n29_b_ne hxr
  have hb2 := n29_b_sq hxr
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have e : w = -(2 * π * I * (((m : ℂ) + 1 / 2) + ((n : ℂ) + 1 / 2) * x)) := by
    have : w = 2 * π * z9_b x * (w / (2 * π * z9_b x)) := by field_simp
    rw [this, h]
    generalize z9_b x = b at hb hb2 ⊢
    rw [← hb2]; field_simp
  have him : w.im = -(2 * π * ((m + 1 / 2) + (n + 1 / 2) * x)) := by
    rw [e]; simp
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [him] at hw
  nlinarith [Real.pi_pos, mul_nonneg hn hx.le]

lemma n51_gm_E_cont {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) (u : ℂ) {w : ℂ} (hw : -π < w.im) :
    ContinuousAt (n51_gE x u) w := by
  obtain ⟨-, -, -, hxr, hxi⟩ := n51_g_x_conds hx hx4
  have hc := n51_g_c_half hx (by linarith)
  have hP : ContinuousAt (fun y : ℂ ↦ n29_Psi x (n29_c x) y) (w / (2 * π * z9_b x)) := by
    rw [hc]
    exact (n29_continuousAt_Psi hxr (by norm_num) (by norm_num) hxi (n51_gm_good hx hw)).comp
      (f := fun y : ℂ ↦ ((x : ℂ), y)) (by fun_prop)
  unfold n51_gE
  exact ((by fun_prop : Continuous fun w : ℂ ↦ cexp (-(π * I * (w / (2 * π * z9_b x)) ^ 2) +
    2 * π * u * (w / (2 * π * z9_b x)))).continuousAt).mul
    (hP.comp (f := fun w : ℂ ↦ w / (2 * π * z9_b x)) (by fun_prop))

lemma n51_gm_E_gam_cont {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) (u : ℂ) {r₀ η₀ : ℝ}
    (hη0 : 0 < η₀) (hη1 : η₀ < π) : Continuous fun s ↦ n51_gE x u (n51_gGam r₀ η₀ s) :=
  continuous_iff_continuousAt.2 fun s ↦
    (n51_gm_E_cont hx hx4 u (n51_gm_gam_im hη0 hη1 s)).comp (n51_gm_gam_cont r₀ η₀).continuousAt

lemma n51_gm_log_W {W : ℂ} : Complex.log W = (Real.log ‖W‖ : ℂ) + (arg W : ℂ) * I := by
  apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]

lemma n51_gm_t_norm {x : ℝ} (hx : 0 < x) : ‖-2 * π * I * (x : ℂ)‖ = 2 * π * x := by
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hx.le]
  norm_num

lemma n51_gm_t_u {x : ℝ} (hx : 0 < x) :
    (((‖-2 * π * I * (x : ℂ)‖ : ℝ) : ℂ) / (-2 * π * I * x)) = I := by
  rw [n51_gm_t_norm hx]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  push_cast
  field_simp
  ring_nf
  rw [I_sq]

/-! ### The assembly -/

section W

variable {a : ℝ} {W : ℂ}

/-- **Lemma L on `C`**, given (L1) on `C` and the contour identity. -/
theorem n51_gm_main_of {δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im)
    (hL1 : ∃ c > 0, ∀ s : ℝ, c * min (s ^ 2) |s| ≤
      (n51_gV a (n51_gGam (Real.log ‖W‖) (arg W) s) - n51_gV a (Complex.log W)).im)
    (hCont : ∀ x : ℝ, 0 < x → x ≤ 1 / 4 → n29_FI δ x ((a - 1) / z9_b x) =
      1 / (2 * π * z9_b x) * ∫ s : ℝ, n51_gE x ((a - 1) / z9_b x)
        (n51_gGam (Real.log ‖W‖) (arg W) s) * n51_gDGam (Real.log ‖W‖) (arg W) s) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x ((a - 1) / z9_b x) - 1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp (n51_gV a (Complex.log W) / (-2 * π * I * x))‖ ≤
        C * x * ‖1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp (n51_gV a (Complex.log W) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  set r₀ := Real.log ‖W‖
  set η₀ := arg W
  obtain ⟨hη0, hη1⟩ := n51_gW_arg hWi
  obtain ⟨c, hc, hL1⟩ := hL1
  obtain ⟨r, hr, C₄, hC₄, A3, hTay⟩ := n51_g_taylor ha0 ha1 hW hWi
  set ε := min η₀ (π - η₀) / 2 with hε
  have hεp : 0 < ε := by simp only [ε]; exact div_pos (lt_min hη0 (by linarith)) two_pos
  have hε1 : ε ≤ η₀ / 2 := by simp only [ε]; linarith [min_le_left η₀ (π - η₀)]
  have hε2 : ε ≤ (π - η₀) / 2 := by simp only [ε]; linarith [min_le_right η₀ (π - η₀)]
  set r' := min r ε
  have hr' : 0 < r' := lt_min hr hεp
  obtain ⟨Cn, hCn, hnear⟩ := n51_g_E_near hεp
  set CL := max (2 * Real.exp (63 * π) * max 1 |r₀|) Cn
  have hCL : 0 ≤ CL := le_max_of_le_right hCn.le
  set A2 : ℂ := (1 + 2 * W) / (1 + W)
  have hA2 : A2 ≠ 0 := by
    have h1 : 1 + 2 * W ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    exact div_ne_zero h1 (n51_gW_one_ne hWi)
  have hA : 0 < ‖A2‖ := norm_pos_iff.2 hA2
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_method_rel hc hr' hC₄ (norm_nonneg A3) hCL hA
  refine ⟨2 * π * |K|, min (1 / 4) (T₀ / (2 * π)), lt_min (by norm_num) (by positivity),
    fun x hx hx1 ↦ ?_⟩
  have hx4 : x ≤ 1 / 4 := hx1.trans (min_le_left _ _)
  have hxT : x ≤ T₀ / (2 * π) := hx1.trans (min_le_right _ _)
  set t : ℂ := -2 * π * I * x with ht_def
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have ht : t ≠ 0 := by
    simp only [t]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hpi.ne'))
      I_ne_zero) hxc
  have htn : ‖t‖ = 2 * π * x := n51_gm_t_norm hx
  have htT : ‖t‖ ≤ T₀ := by
    rw [htn]; rw [le_div_iff₀ (by positivity)] at hxT; linarith
  set u : ℂ := (a - 1) / z9_b x
  set f : ℝ → ℂ := fun s ↦ n51_gE x u (n51_gGam r₀ η₀ s) * n51_gDGam r₀ η₀ s * I with hf
  set V : ℝ → ℂ := fun s ↦ n51_gV a (n51_gGam r₀ η₀ s) with hV
  set V0 := n51_gV a (Complex.log W)
  have hlogW : Complex.log W = (r₀ : ℂ) + (η₀ : ℂ) * I := n51_gm_log_W
  -- the near-saddle piece
  have hC4 : ∀ s : ℝ, |s| ≤ r' → n51_gGam r₀ η₀ s = Complex.log W - I * s ∧
      n51_gDGam r₀ η₀ s = -I := by
    intro s hs
    have hs1 : |s| ≤ ε := hs.trans (min_le_right _ _)
    rw [abs_le] at hs1
    obtain ⟨e1, e2⟩ := n51_gm_gam_C4 (r₀ := r₀) (by linarith : η₀ - π < s) (by linarith)
    refine ⟨?_, e2⟩
    rw [e1, hlogW]; push_cast; ring
  have hVm : Measurable V := (n51_gm_meas_V a).comp (n51_gm_gam_cont r₀ η₀).measurable
  have hfm : AEStronglyMeasurable f :=
    (((n51_gm_E_gam_cont hx hx4 u hη0 hη1).aestronglyMeasurable).mul
      (n51_gm_dgam_meas r₀ η₀).aestronglyMeasurable).mul aestronglyMeasurable_const
  have hTay' : ∀ s : ℝ, |s| ≤ r' → ‖V s - V0 - A2 / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4 := by
    intro s hs
    simp only [hV, (hC4 s hs).1]
    exact hTay s (hs.trans (min_le_left _ _))
  have hL1' : ∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|) := by
    intro s
    rw [n51_gm_t_u hx, mul_I_re]
    have := hL1 s
    simp only [hV]
    linarith
  have hfb : ∀ s : ℝ, ‖f s‖ ≤ CL * Real.exp (CL * |s|) * ‖cexp (V s / t)‖ := by
    intro s
    have hE := n51_g_E_bound hx hx4 a (n51_gm_gam_region (r₀ := r₀) hη0 hη1 s)
    have hD := n51_gm_dgam_norm r₀ η₀ s
    have hN := norm_nonneg (cexp (V s / t))
    have h1 : 1 ≤ Real.exp (CL * |s|) := Real.one_le_exp (by positivity)
    simp only [hf, norm_mul, Complex.norm_I, mul_one]
    calc ‖n51_gE x u (n51_gGam r₀ η₀ s)‖ * ‖n51_gDGam r₀ η₀ s‖ ≤
          (2 * Real.exp (63 * π) * ‖cexp (V s / t)‖) * max 1 |r₀| :=
          mul_le_mul hE hD (norm_nonneg _) (by positivity)
      _ = (2 * Real.exp (63 * π) * max 1 |r₀|) * ‖cexp (V s / t)‖ := by ring
      _ ≤ CL * ‖cexp (V s / t)‖ := by gcongr; exact le_max_left _ _
      _ ≤ CL * Real.exp (CL * |s|) * ‖cexp (V s / t)‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hN h1) hCL
  have hfl : ∀ s : ℝ, |s| ≤ r' → ‖f s - cexp (V s / t)‖ ≤ CL * ‖t‖ * ‖cexp (V s / t)‖ := by
    intro s hs
    obtain ⟨e1, e2⟩ := hC4 s hs
    have hs1 : |s| ≤ ε := hs.trans (min_le_right _ _)
    rw [abs_le] at hs1
    have him : |(Complex.log W - I * s).im| ≤ π - ε := by
      rw [show (Complex.log W - I * s).im = η₀ - s by simp [η₀, Complex.log_im], abs_le]
      constructor <;> linarith
    have := hnear x hx hx4 a _ him
    simp only [hf, hV, e1, e2, show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], mul_assoc,
      mul_one]
    rw [n51_gm_t_norm hx] at this
    rw [htn]
    have hCn' : Cn ≤ CL := le_max_right _ _
    have hE0 := norm_nonneg (cexp (n51_gV a (Complex.log W - I * s) / t))
    have hx2 : 0 ≤ 2 * π * x := by positivity
    have key : Cn * (2 * π * x) * ‖cexp (n51_gV a (Complex.log W - I * s) / t)‖ ≤
        CL * (2 * π * x * ‖cexp (n51_gV a (Complex.log W - I * s) / t)‖) := by
      have := mul_le_mul_of_nonneg_right hCn' (mul_nonneg hx2 hE0)
      linarith
    exact le_trans this key
  obtain ⟨-, hb⟩ := hK t ht htT V0 A2 A3 V f hA2 le_rfl le_rfl hVm hfm hTay' hL1' hfb hfl
  -- the contour identity
  have hI : n29_FI δ x u = 1 / (2 * π * z9_b x) * (-I) * ∫ s, f s := by
    rw [hCont x hx hx4]
    have : (fun s ↦ n51_gE x ((a - 1) / z9_b x) (n51_gGam r₀ η₀ s) * n51_gDGam r₀ η₀ s) =
        fun s ↦ (-I) * f s := by
      funext s; simp only [hf, u]; ring_nf; rw [I_sq]; ring
    rw [this, integral_const_mul]; ring
  set M0 := (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t)
  have hM : (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
      cexp (n51_gV a (Complex.log W) / (-2 * π * I * x)) = M0 := by
    simp only [M0, A2, t, V0, neg_div]
  have e : ∀ X Y : ℂ, 1 / (2 * π * z9_b x) * (-I) * X * Y =
      (1 / (2 * π * z9_b x) * (-I)) * (X * Y) := fun X Y ↦ by ring
  rw [hI, e, hM, ← mul_sub, norm_mul, norm_mul (1 / (2 * π * z9_b x) * (-I))]
  set N := ‖1 / (2 * π * z9_b x) * (-I)‖
  have hN : 0 ≤ N := norm_nonneg _
  rw [htn] at hb
  have hK' : K * (2 * π * x) * ‖M0‖ ≤ 2 * π * |K| * x * ‖M0‖ := by
    have : 0 ≤ ‖M0‖ := norm_nonneg _
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * x) this)
      (sub_nonneg.2 (le_abs_self K))]
  calc N * ‖(∫ s, f s) - M0‖ ≤ N * (2 * π * |K| * x * ‖M0‖) :=
        mul_le_mul_of_nonneg_left (hb.trans hK') hN
    _ = _ := by ring

end W

end MockTheta.N51
