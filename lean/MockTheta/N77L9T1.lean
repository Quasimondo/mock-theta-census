module

public import MockTheta.N74FT1M
public import MockTheta.N77L9C122
import Mathlib.Tactic

/-!
# v120 Theorem 123, Step 5, for `0 < arg x ≤ arctan(4/5)`: the asymptotics of `T₁`

Copies of `n74_f_L1_T1` (`MockTheta.N74FT1L`) and `n74_f_T1_asymp` (`MockTheta.N74FT1M`) for
`tan(arg x) ≤ 4/5`; the only change is (L1) on the left half-line of `L″` from
`n77_l9_L1_line` (which lies `2·Cl₂·a ≥ 1.56` below the saddle `v₋`).

* `n77_l9_L1_T1`: (L1) on `L″` with the constant `1/420`;
* `n77_l9_T1_asymp`: `T₁ = −i·e^{−cv₊}·2πκb·e^{V(v₋)/t}·(1 + O(|t|))` uniformly for
  `0 < arg x ≤ arctan(4/5)`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N49 MockTheta.N63 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C
  MockTheta.N74

variable {x : ℂ}

/-- (L1) on `L″`, constant `1/420`. -/
lemma n77_l9_L1_T1 (hx0 : x ≠ 0) (ha : 0.78 ≤ x.re / ‖x‖) (hb : 0 ≤ x.im / ‖x‖)
    (hba : x.im / ‖x‖ ≤ 4 * (x.re / ‖x‖) / 5)
    (hab : (x.re / ‖x‖) ^ 2 + (x.im / ‖x‖) ^ 2 = 1) (s : ℝ) :
    ((n74_f_Vc1 x s - n74_f_V (-n74_f_ws)) *
      (((‖-2 * π * I * x‖ : ℝ) : ℂ) / (-2 * π * I * x))).re ≤ -(1 / 420 * min (s ^ 2) |s|) := by
  have hpi := Real.pi_pos
  have hCl := n74_d_Cl2_ge
  rw [n74_f_t_ratio hx0]
  set a := x.re / ‖x‖
  set b := x.im / ‖x‖
  have hm1 := min_le_left (s ^ 2) |s|
  have hm2 := min_le_right (s ^ 2) |s|
  by_cases h1 : s ≤ -(4 * π / 3)
  · simp only [n74_f_Vc1, h1, ↓reduceIte, min_eq_left h1]
    set r := s + 4 * π / 3 with hr
    have hr0 : r ≤ 0 := by linarith
    have hL := n77_l9_L1_line ha (by nlinarith) hb hba (r := r) (by linarith)
    simp only [n74_f_phiL] at hL
    have e : n74_f_V (n74_f_ws + (r : ℂ)) - n74_f_V (-n74_f_ws) =
        (n74_f_V (n74_f_ws + r) - n74_f_V n74_f_ws) + 2 * Cl2 (π / 3) * I := by
      rw [n74_f_V_ws, n74_f_V_vm]; ring
    rw [e, add_mul, add_re]
    have h2 : ((2 * Cl2 (π / 3) * I) * ((b : ℂ) + (a : ℂ) * I)).re = -(2 * Cl2 (π / 3) * a) := by
      simp
    rw [h2]
    have hs : |s| = -r + 4 * π / 3 := by rw [abs_of_neg (by linarith)]; linarith
    have hprod : 1.56 ≤ 2 * Cl2 (π / 3) * a := by nlinarith
    have hpi3 := Real.pi_lt_d2
    rcases le_or_gt |r| 1 with hr1 | hr1
    · have : min (s ^ 2) |s| ≤ 1 + 4 * π / 3 := by
        rw [abs_of_nonpos hr0] at hr1; linarith
      have hm0 : 0 ≤ min (r ^ 2) |r| := le_min (sq_nonneg r) (abs_nonneg r)
      linarith
    · have hmin : min (r ^ 2) |r| = |r| := min_eq_right (by nlinarith [abs_nonneg r, sq_abs r])
      rw [hmin, abs_of_nonpos hr0] at hL
      rw [abs_of_nonpos hr0] at hr1
      linarith
  by_cases h2 : s ≤ π / 3
  · simp only [n74_f_Vc1, h1, h2, ↓reduceIte, n74_f_V_vm]
    have hq := n74_f_Cl2_quad (θ := π / 3 - s) (by linarith) (by linarith)
    have e : ((((π : ℂ) ^ 2 / 12 - Cl2 (π / 3 - s) * I) - ((π : ℂ) ^ 2 / 12 - Cl2 (π / 3) * I)) *
        ((b : ℂ) + (a : ℂ) * I)).re = a * (Cl2 (π / 3 - s) - Cl2 (π / 3)) := by
      simp; ring
    rw [e]
    have hsq : (π / 3 - s - π / 3) ^ 2 = s ^ 2 := by ring
    rw [hsq] at hq
    have : a * (Cl2 (π / 3 - s) - Cl2 (π / 3)) ≤ -(a * (s ^ 2 / 320)) := by
      have := mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ a); linarith
    nlinarith [sq_nonneg s]
  · have hs : π / 3 < s := not_le.1 h2
    simp only [n74_f_Vc1, h1, h2, ↓reduceIte]
    have e : ((n74_f_V (-n74_f_ws) - (s : ℂ) * ((b : ℂ) - (a : ℂ) * I) - n74_f_V (-n74_f_ws)) *
        ((b : ℂ) + (a : ℂ) * I)).re = -(s * (b ^ 2 + a ^ 2)) := by
      simp; ring
    rw [e, show b ^ 2 + a ^ 2 = 1 by linarith]
    rw [abs_of_pos (by linarith : (0 : ℝ) < s)] at hm2 ⊢
    linarith

/-- **v120 Theorem 123, Step 5**: `T₁ = −i·e^{−cv₊}·2πκb·e^{V(v₋)/t}·(1 + O(|t|))`. -/
theorem n77_l9_T1_asymp (c : ℝ) : ∃ T₀ > 0, ∃ K : ℝ, ∀ x : ℂ, x ≠ 0 → 0 < arg x →
    arg x ≤ Real.arctan (4 / 5) → ‖x‖ ≤ 1 / 4 → ‖-2 * π * I * x‖ ≤ T₀ →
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
  obtain ⟨T₁, hT₁, K, hK⟩ := laplace_amp_rel (c := 1 / 420) (r := r) (C₄ := C₄) (Φ3 := ‖A3‖)
    (C := C) (G0 := 1) (G1 := |c|) (L := c ^ 2) (A := √3 / 2) (γ := 1) (by norm_num) hr0 hC₄
    (norm_nonneg _) hC0 zero_le_one hc0 (sq_nonneg _) (by positivity) one_pos
  refine ⟨min T₁ (1 / (CA + 1)), lt_min hT₁ (by positivity), K,
    fun x hx0 h0 h1 hx4 htT ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h78, hcone⟩ := n77_l9_sector hx0 h0 h1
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
    hVm (by fun_prop) hfm hTay' (n77_l9_L1_T1 hx0 ha hb.le hba hab) hgT hgb hfb hfl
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

end MockTheta.N77
