module

public import MockTheta.N74FT1L
import Mathlib.Tactic

/-!
# v120 Theorem 123, Step 5 (cont.): the asymptotics of `T₁`

* `n74_f_f1_integral`: `∫ f₁ = i·e^{cv₊}·T₁` (the parametrisation of `L″` and Cauchy's theorem
  `n74_f_T1_cauchy`), `T₁ = ∫_{−∞}^0 E₀(s − iπ) ds`;
* `n74_f_T1_asymp`: **`T₁ = −i·e^{−cv₊}·2πκb·e^{V(v₋)/t}·(1 + O(|t|))`** uniformly for
  `0 < arg x ≤ arctan ½` (Lemma L with amplitude `e^{−ics}`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Interval

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.N49 MockTheta.N63 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C

variable {x : ℂ}

/-- `∫ f₁ = i·e^{cv₊}·T₁`. -/
theorem n74_f_f1_integral (hx0 : x ≠ 0) (hxi : 0 < x.im) (hx4 : ‖x‖ ≤ 1 / 4)
    (harg : |arg x| ≤ π / 3) (c : ℝ) (hfi : Integrable (n74_f_f1 x c)) :
    ∫ s, n74_f_f1 x c s =
      I * cexp (c * n74_f_ws) * ∫ s in Iic (0 : ℝ), n74_f_E0 x c (s + (-π : ℝ) * I) := by
  have hpi := Real.pi_pos
  rw [n74_f_T1_cauchy hx0 hxi hx4 harg c]
  set a : ℝ := -(4 * π / 3)
  set b : ℝ := π / 3
  have hab : a ≤ b := by simp only [a, b]; linarith
  rw [← intervalIntegral.integral_Iic_add_Ioi hfi.integrableOn hfi.integrableOn (b := a),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioc_subset_Ioi_self : Ioc a b ⊆ Ioi a) (fun s hs ↦ ?_)]
  swap
  · have h1 : ¬ s ≤ a := not_le.2 hs.1
    have h2 : ¬ s ≤ b := fun h ↦ hs.2 ⟨hs.1, h⟩
    simp only [n74_f_f1, a, b] at h1 h2 ⊢
    simp [h1, h2]
  have htop : ∫ s in Iic a, n74_f_f1 x c s =
      I * cexp (c * n74_f_ws) * ∫ s in Iic (0 : ℝ), n74_f_E0 x c (s + (2 * π / 3 : ℝ) * I) := by
    rw [setIntegral_congr_fun measurableSet_Iic (g := fun s ↦ I * cexp (c * n74_f_ws) *
      (fun r : ℝ ↦ n74_f_E0 x c (r + (2 * π / 3 : ℝ) * I)) (s + 4 * π / 3)) fun s hs ↦ ?_]
    · have ha0 : a + 4 * π / 3 = 0 := by simp [a]
      rw [integral_const_mul]
      congr 1
      exact (n74_f_integral_Iic_shift
        (fun r : ℝ ↦ n74_f_E0 x c (r + ((2 * π / 3 : ℝ) : ℂ) * I)) a (4 * π / 3)).trans
        (by rw [ha0])
    · have hs' : s ≤ -(4 * π / 3) := hs
      simp only [n74_f_f1, hs', ↓reduceIte, min_eq_left hs']
      congr 2
      rw [n74_f_ws_eq]; push_cast; ring
  have hvert : ∫ s in Ioc a b, n74_f_f1 x c s =
      cexp (c * n74_f_ws) * ∫ y in (-π : ℝ)..(2 * π / 3), n74_f_E0 x c ((0 : ℝ) + y * I) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun s ↦ cexp (c * n74_f_ws) *
      (fun y : ℝ ↦ n74_f_E0 x c ((0 : ℝ) + y * I)) (-(2 * π / 3) - s)) fun s hs ↦ ?_]
    · rw [integral_const_mul, ← intervalIntegral.integral_of_le hab]
      congr 1
      refine (intervalIntegral.integral_comp_sub_left
        (fun y : ℝ ↦ n74_f_E0 x c ((0 : ℝ) + y * I)) (-(2 * π / 3))).trans ?_
      congr 1 <;> simp only [a, b] <;> ring
    · have h1 : ¬ s ≤ -(4 * π / 3) := not_le.2 hs.1
      have h2 : s ≤ π / 3 := hs.2
      have h3 : max (-(4 * π / 3)) s = s := max_eq_right (by linarith [hs.1])
      simp only [n74_f_f1, h1, h2, ↓reduceIte, min_eq_left h2, h3]
  rw [htop, hvert]
  ring_nf
  rw [I_sq]
  ring

lemma n74_f_norm_exp_c_ws (c : ℝ) : ‖cexp (c * n74_f_ws)‖ = 1 := by
  rw [Complex.norm_exp, n74_f_ws_eq]; simp

lemma n74_f_E0_split (x : ℂ) (c : ℝ) (v : ℂ) :
    cexp (c * n74_f_ws) * n74_f_E0 x c v =
      cexp (fadInt x v (1 / 2)) * cexp (-(v ^ 2 / (4 * (-2 * π * I * x)))) *
        cexp (c * (v + n74_f_ws)) := by
  unfold n74_f_E0
  rw [mul_add, Complex.exp_add]; ring

/-- `|e^{cv₊}E₀(v)| ≤ C·e^{c·Re v}·|e^{V(v)/t}|` on the left half of the closed strip. -/
lemma n74_f_E0_le_V {C : ℝ} (hC : ∀ v : ℂ, v.re ≤ 0 → |v.im| ≤ π →
      ‖cexp (fadInt x v (1 / 2))‖ ≤ C * ‖cexp (-(Li2c (-cexp v)) / (-2 * π * I * x))‖)
    (c : ℝ) {v : ℂ} (hre : v.re ≤ 0) (him : |v.im| ≤ π) :
    ‖cexp (c * n74_f_ws) * n74_f_E0 x c v‖ ≤
      C * Real.exp (c * v.re) * ‖cexp (n74_f_V v / (-2 * π * I * x))‖ := by
  rw [n74_f_E0_split, norm_mul, norm_mul]
  have h1 := hC v hre him
  have hC0 : 0 ≤ C := by
    by_contra h
    push Not at h
    have := (norm_nonneg _).trans h1
    have := mul_neg_of_neg_of_pos h (norm_pos_iff.2 (Complex.exp_ne_zero
      (-(Li2c (-cexp v)) / (-2 * π * I * x))))
    linarith
  have h3 : ‖cexp (c * (v + n74_f_ws))‖ = Real.exp (c * v.re) := by
    rw [Complex.norm_exp, re_ofReal_mul, add_re, n74_f_ws_re, add_zero]
  have h4 : ‖cexp (-(Li2c (-cexp v)) / (-2 * π * I * x))‖ *
      ‖cexp (-(v ^ 2 / (4 * (-2 * π * I * x))))‖ = ‖cexp (n74_f_V v / (-2 * π * I * x))‖ := by
    rw [← norm_mul, ← Complex.exp_add, n74_f_V]
    congr 2
    ring
  rw [h3]
  calc ‖cexp (fadInt x v (1 / 2))‖ * ‖cexp (-(v ^ 2 / (4 * (-2 * π * I * x))))‖ *
        Real.exp (c * v.re)
      ≤ C * ‖cexp (-(Li2c (-cexp v)) / (-2 * π * I * x))‖ *
          ‖cexp (-(v ^ 2 / (4 * (-2 * π * I * x))))‖ * Real.exp (c * v.re) := by gcongr
    _ = _ := by rw [mul_assoc C, h4]; ring

/-- **v120 Theorem 123, Step 5**: `T₁ = −i·e^{−cv₊}·2πκb·e^{V(v₋)/t}·(1 + O(|t|))`. -/
theorem n74_f_T1_asymp (c : ℝ) : ∃ T₀ > 0, ∃ K : ℝ, ∀ x : ℂ, x ≠ 0 → 0 < arg x →
    arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ 1 / 4 → ‖-2 * π * I * x‖ ≤ T₀ →
    ‖(∫ s in Iic (0 : ℝ), n74_f_E0 x c (s + (-π : ℝ) * I)) -
        (-I) * cexp (-(c * n74_f_ws)) * (((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x *
          cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x)))‖ ≤
      K * ‖-2 * π * I * x‖ * ‖((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x *
          cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨r₁, hr₁, C₄, hC₄, A3, hTay⟩ := n74_f_taylor (w₀ := -n74_f_ws) (d := -I)
    (by rw [neg_im, n74_f_ws_im, abs_neg, abs_of_pos (by positivity)]; linarith) (by simp)
    n74_f_V1_vm
  obtain ⟨CL, hCL0, hCL⟩ := n74_f_UB_left
  obtain ⟨CA, hCA0, hCA⟩ := n74_f_fad_axis
  set r := min r₁ (min (π / 6) (1 / (|c| + 1))) with hr
  have hr0 : 0 < r := lt_min hr₁ (lt_min (by positivity) (by positivity))
  have hrπ : r ≤ π / 6 := (min_le_right _ _).trans (min_le_left _ _)
  have hrc : |c| * r ≤ 1 := by
    have : r ≤ 1 / (|c| + 1) := (min_le_right _ _).trans (min_le_right _ _)
    calc |c| * r ≤ |c| * (1 / (|c| + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hc0 := abs_nonneg c
  set C : ℝ := CL + |c| + 2 + 2 * CA with hC
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨T₁, hT₁, K, hK⟩ := laplace_amp_rel (c := 1 / 400) (r := r) (C₄ := C₄) (Φ3 := ‖A3‖)
    (C := C) (G0 := 1) (G1 := |c|) (L := c ^ 2) (A := √3 / 2) (γ := 1) (by norm_num) hr0 hC₄
    (norm_nonneg _) hC0 zero_le_one hc0 (sq_nonneg _) (by positivity) one_pos
  refine ⟨min T₁ (1 / (CA + 1)), lt_min hT₁ (by positivity), K,
    fun x hx0 h0 h1 hx4 htT ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h89, hcone⟩ := n74_f_sector hx0 h0 h1
  have htn0 := norm_nonneg (-2 * π * I * x)
  have htT₁ : ‖-2 * π * I * x‖ ≤ T₁ := htT.trans (min_le_left _ _)
  have htC : CA * ‖-2 * π * I * x‖ ≤ 1 := by
    have h := htT.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have ht0 : (-2 * π * I * x) ≠ 0 := by simp [hx0, Real.pi_ne_zero]
  have h3 : (0 : ℝ) < √3 := by positivity
  have hCLx := hCL x hx0 hx4 harg
  have hCAx := hCA x hx0 hx4 harg
  have hcx := half_lt_inv_re_cone hx0 hx4 hcone
  have hE0c := (n74_f_E0_diff hxr hcx c).continuousOn
  -- measurability
  have hVm : Measurable (n74_f_Vc1 x) := by
    unfold n74_f_Vc1
    refine Measurable.ite measurableSet_Iic ?_ (Measurable.ite measurableSet_Iic ?_ ?_)
    · refine Continuous.measurable (continuous_iff_continuousAt.2 fun s ↦ ?_)
      have h := (n74_f_hasDerivAt_V (n74_f_strip_line
        (((min s (-(4 * π / 3)) + 4 * π / 3 : ℝ)) : ℂ) (ofReal_im _))).continuousAt
      exact ContinuousAt.comp (g := n74_f_V)
        (f := fun s : ℝ ↦ n74_f_ws + (((min s (-(4 * π / 3)) + 4 * π / 3 : ℝ)) : ℂ)) h
        (by fun_prop)
    · exact (continuous_const.sub ((continuous_ofReal.comp (continuous_Cl2.comp
        (continuous_const.sub continuous_id))).mul continuous_const)).measurable
    · exact (continuous_const.sub (continuous_ofReal.mul continuous_const)).measurable
  have hfm : AEStronglyMeasurable (n74_f_f1 x c) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold n74_f_f1
    refine Measurable.ite measurableSet_Iic ?_ (Measurable.ite measurableSet_Iic ?_
      measurable_const)
    · refine Continuous.measurable (continuous_const.mul (hE0c.comp_continuous (by fun_prop)
        fun s ↦ n74_f_strip_sub hxr ?_))
      rw [add_im, n74_f_ws_im, ofReal_im, add_zero, abs_of_pos (by positivity)]; linarith
    · refine Continuous.measurable (continuous_const.mul (hE0c.comp_continuous (by fun_prop)
        fun s ↦ n74_f_strip_sub hxr ?_))
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      have h1 := le_max_left (-(4 * π / 3)) (min s (π / 3))
      have h2 := max_le (by linarith : -(4 * π / 3) ≤ π / 3) (min_le_right s (π / 3))
      exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the hypotheses of Laplace's method
  have hTay' : ∀ s : ℝ, |s| ≤ r → ‖n74_f_Vc1 x s - n74_f_V (-n74_f_ws) -
      I * ((√3 / 2 : ℝ) : ℂ) / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4 := by
    intro s hs
    have hs1 : ¬ s ≤ -(4 * π / 3) := by
      have := neg_abs_le s; intro h; linarith
    have hs2 : s ≤ π / 3 := by linarith [le_abs_self s]
    have h := hTay s (hs.trans (min_le_left _ _))
    rw [n74_f_V2_vm, neg_sq, I_sq] at h
    have hv : -n74_f_ws + (s : ℂ) * -I = ((-(2 * π / 3) - s : ℝ) : ℂ) * I := by
      rw [n74_f_ws_eq]; push_cast; ring
    rw [hv, n74_f_V_axis (by linarith [neg_abs_le s]) (by linarith)] at h
    simp only [n74_f_Vc1, hs1, hs2, ↓reduceIte]
    have e1 : π + (-(2 * π / 3) - s) = π / 3 - s := by ring
    rw [e1] at h
    convert h using 3
    ring
  have hgT : ∀ s : ℝ, |s| ≤ r → ‖cexp (-(c * s * I)) - 1 - (-(c * I)) * s‖ ≤ c ^ 2 * s ^ 2 := by
    intro s hs
    have hn : ‖-((c : ℂ) * s * I)‖ = |c| * |s| := by simp
    have h := Complex.norm_exp_sub_one_sub_id_le (x := -((c : ℂ) * s * I))
      (by rw [hn]; exact (mul_le_mul_of_nonneg_left hs hc0).trans hrc)
    rw [hn, mul_pow, sq_abs, sq_abs] at h
    convert h using 2; ring
  have hgb : ∀ s : ℝ, ‖cexp (-(c * s * I))‖ ≤ C * Real.exp (C * |s|) := by
    intro s
    have : ‖cexp (-((c : ℂ) * s * I))‖ = 1 := by
      rw [show -((c : ℂ) * s * I) = ((-(c * s) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [this]
    have := Real.one_le_exp (by positivity : 0 ≤ C * |s|)
    nlinarith
  have hfb : ∀ s : ℝ, ‖n74_f_f1 x c s‖ ≤
      C * Real.exp (C * |s|) * ‖cexp (n74_f_Vc1 x s / (-2 * π * I * x))‖ := by
    intro s
    have hE := norm_nonneg (cexp (n74_f_Vc1 x s / (-2 * π * I * x)))
    have hexp : ∀ y : ℝ, |y| ≤ |c| * |s| → CL * Real.exp y ≤ C * Real.exp (C * |s|) :=
        fun y hy ↦ by
      have : Real.exp y ≤ Real.exp (C * |s|) := Real.exp_le_exp.2 (by
        have : |c| * |s| ≤ C * |s| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg s)
        linarith [le_abs_self y])
      have : CL ≤ C := by linarith
      nlinarith [Real.exp_pos y, Real.exp_pos (C * |s|)]
    by_cases h1 : s ≤ -(4 * π / 3)
    · simp only [n74_f_f1, n74_f_Vc1, h1, ↓reduceIte, min_eq_left h1]
      rw [norm_mul, norm_mul, norm_I, one_mul, ← norm_mul]
      have hv := n74_f_E0_le_V hCLx c (v := n74_f_ws + ((s + 4 * π / 3 : ℝ) : ℂ))
        (by rw [add_re, n74_f_ws_re, ofReal_re]; linarith)
        (by rw [add_im, n74_f_ws_im, ofReal_im, add_zero, abs_of_pos (by positivity)]; linarith)
      refine hv.trans ?_
      rw [add_re, n74_f_ws_re, ofReal_re, zero_add]
      refine mul_le_mul_of_nonneg_right (hexp _ ?_) (norm_nonneg _)
      rw [abs_mul, abs_of_nonpos (by linarith : s + 4 * π / 3 ≤ 0),
        abs_of_neg (by linarith : s < 0)]
      exact mul_le_mul_of_nonneg_left (by linarith) hc0
    by_cases h2 : s ≤ π / 3
    · have h3 : max (-(4 * π / 3)) s = s := max_eq_right (by linarith)
      simp only [n74_f_f1, n74_f_Vc1, h1, h2, ↓reduceIte, min_eq_left h2, h3]
      have hv := n74_f_E0_le_V hCLx c (v := ((0 : ℝ) : ℂ) + ((-(2 * π / 3) - s : ℝ) : ℂ) * I)
        (by simp) (by simp; exact abs_le.2 ⟨by linarith, by linarith⟩)
      have hV : n74_f_V (((0 : ℝ) : ℂ) + ((-(2 * π / 3) - s : ℝ) : ℂ) * I) =
          (π : ℂ) ^ 2 / 12 - Cl2 (π / 3 - s) * I := by
        rw [ofReal_zero, zero_add, n74_f_V_axis (by linarith) (by linarith)]
        congr 3; ring
      rw [hV] at hv
      refine hv.trans (mul_le_mul_of_nonneg_right (hexp _ ?_) (norm_nonneg _))
      have h0 : (((0 : ℝ) : ℂ) + ((-(2 * π / 3) - s : ℝ) : ℂ) * I).re = 0 := by simp
      rw [h0, mul_zero, abs_zero]
      positivity
    · simp only [n74_f_f1, h1, h2, ↓reduceIte, norm_zero]
      positivity
  have hfl : ∀ s : ℝ, |s| ≤ r → ‖n74_f_f1 x c s -
      cexp (n74_f_Vc1 x s / (-2 * π * I * x)) * cexp (-(c * s * I))‖ ≤
      C * ‖-2 * π * I * x‖ * ‖cexp (n74_f_Vc1 x s / (-2 * π * I * x))‖ := by
    intro s hs
    have hs1 : ¬ s ≤ -(4 * π / 3) := by
      have := neg_abs_le s; intro h; linarith
    have hs2 : s ≤ π / 3 := by linarith [le_abs_self s]
    have h3 : max (-(4 * π / 3)) s = s := max_eq_right (by linarith)
    simp only [n74_f_f1, n74_f_Vc1, hs1, hs2, ↓reduceIte, min_eq_left hs2, h3]
    set η : ℝ := -(2 * π / 3) - s with hη
    have hη5 : |η| ≤ 5 * π / 6 := by
      rw [hη]; exact abs_le.2 ⟨by linarith [le_abs_self s], by linarith [neg_abs_le s]⟩
    set δ := fadInt x ((η : ℂ) * I) (1 / 2) + Li2c (-cexp ((η : ℂ) * I)) / (-2 * π * I * x)
    have hδ : ‖δ‖ ≤ CA * ‖-2 * π * I * x‖ := hCAx η hη5
    have hV : n74_f_V ((η : ℂ) * I) = (π : ℂ) ^ 2 / 12 - Cl2 (π / 3 - s) * I := by
      rw [n74_f_V_axis (by linarith [neg_abs_le s]) (by linarith [le_abs_self s])]
      congr 3; rw [hη]; ring
    have e : cexp (c * n74_f_ws) * n74_f_E0 x c (((0 : ℝ) : ℂ) + (η : ℂ) * I) -
        cexp (((π : ℂ) ^ 2 / 12 - Cl2 (π / 3 - s) * I) / (-2 * π * I * x)) *
          cexp (-(c * s * I)) =
        cexp (((π : ℂ) ^ 2 / 12 - Cl2 (π / 3 - s) * I) / (-2 * π * I * x)) *
          (cexp δ - 1) * cexp (-(c * s * I)) := by
      rw [n74_f_E0_split, ← hV, ofReal_zero, zero_add]
      have hw : (c : ℂ) * ((η : ℂ) * I + n74_f_ws) = -(c * s * I) := by
        rw [hη, n74_f_ws_eq]; push_cast; ring
      have hd : n74_f_V ((η : ℂ) * I) / (-2 * π * I * x) + δ =
          fadInt x ((η : ℂ) * I) (1 / 2) + -(((η : ℂ) * I) ^ 2 / (4 * (-2 * π * I * x))) := by
        simp only [δ, n74_f_V]
        field_simp
        ring
      rw [hw, mul_sub, mul_one, sub_mul, ← Complex.exp_add _ δ, hd, Complex.exp_add]
    rw [e, norm_mul, norm_mul]
    have hg1 : ‖cexp (-((c : ℂ) * s * I))‖ = 1 := by
      rw [show -((c : ℂ) * s * I) = ((-(c * s) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hg1, mul_one]
    have hδ1 : ‖δ‖ ≤ 1 := hδ.trans htC
    have h2 := (Complex.norm_exp_sub_one_le hδ1)
    have hE := norm_nonneg (cexp (((π : ℂ) ^ 2 / 12 - Cl2 (π / 3 - s) * I) / (-2 * π * I * x)))
    calc ‖cexp (((π : ℂ) ^ 2 / 12 - Cl2 (π / 3 - s) * I) / (-2 * π * I * x))‖ * ‖cexp δ - 1‖
        ≤ ‖cexp (((π : ℂ) ^ 2 / 12 - Cl2 (π / 3 - s) * I) / (-2 * π * I * x))‖ *
            (2 * (CA * ‖-2 * π * I * x‖)) :=
          mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hE
      _ ≤ _ := by
          have : 2 * CA ≤ C := by linarith
          have := mul_le_mul_of_nonneg_right this (mul_nonneg htn0 hE)
          linarith
  obtain ⟨hfi, hbd⟩ := hK (-2 * π * I * x) ht0 htT₁ (n74_f_V (-n74_f_ws))
    (I * ((√3 / 2 : ℝ) : ℂ)) A3 1 (-(c * I)) (n74_f_Vc1 x) (n74_f_f1 x c)
    (fun s ↦ cexp (-(c * s * I)))
    (by simp [h3.ne']) (by simp [abs_of_pos h3]) (by simp) le_rfl (by simp) (by simp)
    hVm (by fun_prop) hfm hTay' (n74_f_L1_T1 hx0 ha hb.le hba hab) hgT hgb hfb hfl
  rw [n74_f_root hxi, mul_one] at hbd
  rw [n74_f_f1_integral hx0 hxi hx4 harg c hfi] at hbd
  set T := ∫ s in Iic (0 : ℝ), n74_f_E0 x c (s + (-π : ℝ) * I)
  set Mm := ((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x * cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))
  have key : ∀ T Mm P Q : ℂ, Q * P = 1 → T - (-I) * Q * Mm = (-I) * Q * (I * P * T - Mm) := by
    intro T Mm P Q h
    linear_combination (I * I * T) * h + T * I_mul_I
  have e := key T Mm (cexp (c * n74_f_ws)) (cexp (-(c * n74_f_ws))) (by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero])
  rw [e, norm_mul, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_exp]
  have : (-((c : ℂ) * n74_f_ws)).re = 0 := by rw [n74_f_ws_eq]; simp
  rw [this, Real.exp_zero, one_mul]
  exact hbd

end MockTheta.N74
