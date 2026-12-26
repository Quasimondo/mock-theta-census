module

public import MockTheta.N74FC123e
public import MockTheta.N77L9C123d
public import MockTheta.N77L9C122
public import MockTheta.N77DP102iii
import Mathlib.Tactic

/-!
# v120 Theorem 123: the remainders `T₂` and `T₃` for `0 < arg x ≤ arctan(4/5)`

Copies of `n74_f_T2`, `n74_f_T3a` (`MockTheta.N74FC123e`) for `tan(arg x) ≤ 4/5`. For `T₂` the
bound of the text (Step 6 of v120) is used in place of the cruder one of `MockTheta.N74FC123e`:
on `Im v = −π`, `v = s − iπ`, `s ≤ 0`, the bracket `π²/6 − s²/4 − Li₂(e^s)` is at most `π²/10`
(the function `h` of Lemma P102 (iii) of v121, `n77_h_le`; the text's `1.81 = π²/12 + π²/10`),
so the height stays below the saddle height by `a·(Cl₂ − (4/5)·π²/10) ≥ 0.16`.

* `n77_l9_T2`: `T₂ = O(M·e^{−(1/7)/|t|})` under `(|c| + 1)|t| ≤ 3`;
* `n77_l9_T3a`: `∫_0^2 E₀(s − iπ)/(1 + e^{s/x}) ds = O(M·e^{−0.78/|t|})`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74

variable {x : ℂ}

/-- `π²/6 − s²/4 − Li₂(e^s) ≤ π²/10` for `s ≤ 0` (`n77_h_le`, Lemma P102 (iii) of v121). -/
lemma n77_l9_bracket_le {s : ℝ} (hs : s ≤ 0) :
    π ^ 2 / 6 - s ^ 2 / 4 - (Li2c (Real.exp s)).re ≤ π ^ 2 / 10 := by
  have hy : |Real.exp s| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos s)]; exact Real.exp_le_one_iff.2 hs
  rw [MockTheta.N53.n53_vl_ofReal hy, ofReal_re]
  rcases hs.lt_or_eq with h | h
  · have := n77_h_le (b := -s) (by linarith)
    rw [neg_neg, neg_sq] at this
    linarith
  · rw [h, Real.exp_zero, Li2R_one]
    have := Real.pi_pos
    nlinarith

/-- The numerator of the height for `T₂`, for `b ≤ 4a/5`. -/
lemma n77_l9_num_low {a b L s : ℝ} (ha : 0.78 ≤ a) (hb : 0 ≤ b) (hba : b ≤ 4 * a / 5)
    (hL : π ^ 2 / 6 - s ^ 2 / 4 - L ≤ π ^ 2 / 10) (hs : s ≤ 0) :
    b * (π ^ 2 / 6 - s ^ 2 / 4 - L) - a * (π * s / 2 + Cl2 (π / 3)) + 2 * π * s * a ≤
      -(1 / 7) + 3 * s := by
  have hCl := n74_d_Cl2_ge
  have hπ := Real.pi_lt_d2
  have hπ' := Real.pi_gt_three
  have hπ2 : π ^ 2 < 9.9225 := by nlinarith
  have e1 : b * (π ^ 2 / 6 - s ^ 2 / 4 - L) ≤ 4 * a / 5 * (π ^ 2 / 10) := by
    rcases le_or_gt 0 (π ^ 2 / 6 - s ^ 2 / 4 - L) with h | h
    · calc _ ≤ b * (π ^ 2 / 10) := mul_le_mul_of_nonneg_left hL hb
        _ ≤ _ := mul_le_mul_of_nonneg_right hba (by positivity)
    · have h1 : b * (π ^ 2 / 6 - s ^ 2 / 4 - L) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb h.le
      have h2 : 0 ≤ 4 * a / 5 * (π ^ 2 / 10) := by
        have : 0 ≤ a := by linarith
        positivity
      linarith
  have e2 : 3 * π / 2 * a * s ≤ 3 * s := by
    have : 3 ≤ 3 * π / 2 * a := by nlinarith
    exact mul_le_mul_of_nonpos_right this hs
  have e3 : a * (2 * π ^ 2 / 25 - Cl2 (π / 3)) ≤ -(1 / 7) := by
    have hX : 2 * π ^ 2 / 25 - Cl2 (π / 3) ≤ -(206 / 1000) := by linarith
    have := mul_le_mul_of_nonpos_right ha (by linarith : 2 * π ^ 2 / 25 - Cl2 (π / 3) ≤ 0)
    linarith
  have e4 : b * (π ^ 2 / 6 - s ^ 2 / 4 - L) - a * (π * s / 2 + Cl2 (π / 3)) + 2 * π * s * a =
      b * (π ^ 2 / 6 - s ^ 2 / 4 - L) + 3 * π / 2 * a * s - a * Cl2 (π / 3) := by ring
  have e5 : 4 * a / 5 * (π ^ 2 / 10) - a * Cl2 (π / 3) = a * (2 * π ^ 2 / 25 - Cl2 (π / 3)) := by
    ring
  linarith

/-- **`T₂` is exponentially small.** -/
theorem n77_l9_T2 (c : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x →
    arg x ≤ Real.arctan (4 / 5) → ‖x‖ ≤ 1 / 4 → (|c| + 1) * (2 * π * ‖x‖) ≤ 3 →
    IntegrableOn (fun s : ℝ ↦ n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) *
      (cexp (s / x) / (1 + cexp (s / x)))) (Iic 0) ∧
    ‖∫ s in Iic (0 : ℝ), n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) *
      (cexp (s / x) / (1 + cexp (s / x)))‖ ≤
      C * Real.exp (-(1 / 7) / (2 * π * ‖x‖)) *
        ‖cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨CL, hCL0, hCL⟩ := n74_f_UB_left
  refine ⟨2 * CL, by positivity, fun x hx0 h0 h1 hx4 hxc ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h78, hcone⟩ := n77_l9_sector hx0 h0 h1
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set T := 2 * π * ‖x‖ with hT
  have hT0 : 0 < T := by positivity
  set a := x.re / ‖x‖
  set b := x.im / ‖x‖
  have hir : x.im ≤ 4 * x.re / 5 := by
    have h := mul_le_mul_of_nonneg_right hba hxn.le
    have e1 : b * ‖x‖ = x.im := div_mul_cancel₀ _ hxn.ne'
    have e2 : 4 * a / 5 * ‖x‖ = 4 * x.re / 5 := by simp only [a]; field_simp
    linarith
  set M := ‖cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))‖
  have hCLx := hCL x hx0 hx4 harg
  have hcx := half_lt_inv_re_cone hx0 hx4 hcone
  have hE0c := (n74_f_E0_diff hxr hcx c).continuousOn
  set f := fun s : ℝ ↦ n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) *
    (cexp (s / x) / (1 + cexp (s / x)))
  have hfm : AEStronglyMeasurable f (volume.restrict (Iic 0)) := by
    refine Measurable.aestronglyMeasurable (Measurable.mul ?_ ?_)
    · refine Continuous.measurable (hE0c.comp_continuous (by fun_prop) fun s ↦
        n74_f_strip_sub hxr ?_)
      simp [abs_of_pos hpi]
    · exact Measurable.div (by fun_prop) (by fun_prop)
  have hpt : ∀ s : ℝ, s ≤ 0 → ‖f s‖ ≤ 2 * CL * Real.exp (-(1 / 7) / T) * M * Real.exp s := by
    intro s hs
    set v : ℂ := (s : ℂ) + ((-π : ℝ) : ℂ) * I
    have hvre : v.re = s := by simp [v]
    have hv := n74_f_E0_le_V hCLx c (v := v) (by rw [hvre]; exact hs)
      (by simp [v, abs_of_pos hpi])
    rw [norm_mul, n74_f_norm_exp_c_ws, one_mul, hvre] at hv
    have hden := n77_l9_one_add_exp_left hxi.le hir hs
    have hk : ‖cexp (s / x) / (1 + cexp (s / x))‖ ≤ 2 * ‖cexp (s / x)‖ := by
      rw [norm_div, div_le_iff₀ (by linarith [n77_l9_exp_bd])]
      have := n77_l9_exp_bd
      have hn := norm_nonneg (cexp (s / x))
      nlinarith
    -- the height
    have hQ := n74_f_Q_low a b s hs
    have hL := n74_f_Li2c_real (Real.exp_pos s).le (Real.exp_le_one_iff.2 hs)
    have hre := n74_f_re_div_t_ab hx0 (n74_f_V v - n74_f_V (-n74_f_ws))
    rw [hQ] at hre
    have hsx : ((s : ℂ) / x).re = 2 * π * s * a / T := by
      rw [n74_f_div_x_re, Complex.normSq_eq_norm_sq, hT]; simp only [a]; field_simp
    have hnum := n77_l9_num_low ha hb.le hba (n77_l9_bracket_le hs) hs
    set X := b * (π ^ 2 / 6 - s ^ 2 / 4 - (Li2c (Real.exp s)).re) -
      a * (π * s / 2 + Cl2 (π / 3)) with hX
    have hexp : c * s + (((n74_f_V v - n74_f_V (-n74_f_ws)) / (-2 * π * I * x)).re +
        ((s : ℂ) / x).re) ≤ -(1 / 7) / T + s := by
      rw [hre, hsx]
      have h4 : |c| + 1 ≤ 3 / T := by rw [le_div_iff₀ hT0]; linarith
      have hsum : X / T + 2 * π * s * a / T ≤ -(1 / 7) / T + 3 / T * s := by
        have := div_le_div_of_nonneg_right hnum hT0.le
        calc X / T + 2 * π * s * a / T = (X + 2 * π * s * a) / T := by ring
          _ ≤ (-(1 / 7) + 3 * s) / T := this
          _ = _ := by ring
      have h5 : c * s + 3 / T * s ≤ s := by
        have : 0 ≤ (c - 1 + 3 / T) := by linarith [neg_abs_le c]
        nlinarith
      linarith
    have hEV : ‖cexp (n74_f_V v / (-2 * π * I * x))‖ * ‖cexp (s / x)‖ =
        M * Real.exp (((n74_f_V v - n74_f_V (-n74_f_ws)) / (-2 * π * I * x)).re +
          ((s : ℂ) / x).re) := by
      simp only [M, Complex.norm_exp, ← Real.exp_add]
      congr 1
      rw [sub_div, sub_re]; ring
    calc ‖f s‖ = ‖n74_f_E0 x c v‖ * ‖cexp (s / x) / (1 + cexp (s / x))‖ := norm_mul _ _
      _ ≤ (CL * Real.exp (c * s) * ‖cexp (n74_f_V v / (-2 * π * I * x))‖) *
          (2 * ‖cexp (s / x)‖) := mul_le_mul hv hk (norm_nonneg _) (by positivity)
      _ = 2 * CL * Real.exp (c * s) * (‖cexp (n74_f_V v / (-2 * π * I * x))‖ *
          ‖cexp (s / x)‖) := by ring
      _ = 2 * CL * Real.exp (c * s) * (M * Real.exp
          (((n74_f_V v - n74_f_V (-n74_f_ws)) / (-2 * π * I * x)).re + ((s : ℂ) / x).re)) := by
          rw [hEV]
      _ = 2 * CL * M * Real.exp (c * s +
          (((n74_f_V v - n74_f_V (-n74_f_ws)) / (-2 * π * I * x)).re + ((s : ℂ) / x).re)) := by
          rw [Real.exp_add (c * s)]; ring
      _ ≤ 2 * CL * M * Real.exp (-(1 / 7) / T + s) := by
          gcongr
      _ = _ := by rw [Real.exp_add]; ring
  have hbi : IntegrableOn (fun s ↦ 2 * CL * Real.exp (-(1 / 7) / T) * M * Real.exp s)
      (Iic 0) := (integrableOn_exp_Iic 0).const_mul _
  have hfi : IntegrableOn f (Iic 0) :=
    hbi.mono' hfm ((ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall hpt))
  refine ⟨hfi, ?_⟩
  refine (norm_integral_le_of_norm_le hbi
    ((ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall hpt))).trans ?_
  rw [integral_const_mul, integral_exp_Iic_zero]
  ring_nf
  rfl

/-- The numerator of the height for `T₃` on the segment, for `b ≤ 4a/5`. -/
lemma n77_l9_num_up {a b L s : ℝ} (ha : 0.78 ≤ a) (hb : 0 ≤ b) (hba : b ≤ 4 * a / 5)
    (hL : L ≤ π ^ 2 / 6) (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    b * (s ^ 2 / 4 - π ^ 2 / 6 + L) - a * (-(π * s / 2) + Cl2 (π / 3)) - 2 * π * s * a ≤
      -(39 / 50) := by
  have hCl := n74_d_Cl2_ge
  have hπ' := Real.pi_gt_three
  have e1 : b * (s ^ 2 / 4 - π ^ 2 / 6 + L) ≤ 2 * a * s / 5 := by
    have h1 : s ^ 2 / 4 - π ^ 2 / 6 + L ≤ s / 2 := by nlinarith
    have h2 : 0 ≤ s / 2 := by linarith
    calc _ ≤ b * (s / 2) := mul_le_mul_of_nonneg_left h1 hb
      _ ≤ 4 * a / 5 * (s / 2) := mul_le_mul_of_nonneg_right hba h2
      _ = 2 * a * s / 5 := by ring
  have e2 : 2 * a * s / 5 ≤ 3 * π / 2 * a * s := by
    have : 0 ≤ a * s := mul_nonneg (by linarith) hs0
    nlinarith
  have e3 : 39 / 50 ≤ a * Cl2 (π / 3) := by nlinarith
  have e4 : b * (s ^ 2 / 4 - π ^ 2 / 6 + L) - a * (-(π * s / 2) + Cl2 (π / 3)) - 2 * π * s * a =
      b * (s ^ 2 / 4 - π ^ 2 / 6 + L) - 3 * π / 2 * a * s - a * Cl2 (π / 3) := by ring
  linarith

/-- **`T₃` on the segment `0 < s ≤ 2` is exponentially small.** -/
theorem n77_l9_T3a (c : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x →
    arg x ≤ Real.arctan (4 / 5) → ‖x‖ ≤ 1 / 4 →
    IntegrableOn (fun s : ℝ ↦ n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) /
      (1 + cexp (s / x))) (Ioc 0 2) ∧
    ‖∫ s in Ioc (0 : ℝ) 2, n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) / (1 + cexp (s / x))‖ ≤
      C * Real.exp (-(39 / 50) / (2 * π * ‖x‖)) *
        ‖cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨CR, hCR0, hCR⟩ := n74_f_UB_right
  refine ⟨4 * CR * Real.exp (2 * |c|), by positivity, fun x hx0 h0 h1 hx4 ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h78, hcone⟩ := n77_l9_sector hx0 h0 h1
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set T := 2 * π * ‖x‖ with hT
  have hT0 : 0 < T := by positivity
  set a := x.re / ‖x‖
  set b := x.im / ‖x‖
  have hir : x.im ≤ 4 * x.re / 5 := by
    have h := mul_le_mul_of_nonneg_right hba hxn.le
    have e1 : b * ‖x‖ = x.im := div_mul_cancel₀ _ hxn.ne'
    have e2 : 4 * a / 5 * ‖x‖ = 4 * x.re / 5 := by simp only [a]; field_simp
    linarith
  set M := ‖cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))‖
  have hCRx := hCR x hx0 hx4 harg
  have hcx := half_lt_inv_re_cone hx0 hx4 hcone
  have hE0c := (n74_f_E0_diff hxr hcx c).continuousOn
  set f := fun s : ℝ ↦ n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) / (1 + cexp (s / x))
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioc 0 2)) := by
    refine Measurable.aestronglyMeasurable (Measurable.div ?_ (by fun_prop))
    refine Continuous.measurable (hE0c.comp_continuous (by fun_prop) fun s ↦
      n74_f_strip_sub hxr ?_)
    simp [abs_of_pos hpi]
  have ht : (-2 * π * I * x) ≠ 0 := by simp [hx0, Real.pi_ne_zero]
  have hpt : ∀ s ∈ Ioc (0 : ℝ) 2, ‖f s‖ ≤ 2 * CR * Real.exp (2 * |c|) *
      Real.exp (-(39 / 50) / T) * M := by
    intro s hs
    set v : ℂ := (s : ℂ) + ((-π : ℝ) : ℂ) * I
    have hvre : v.re = s := by simp [v]
    set Z := v ^ 2 / 4 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-v))
    have hF := hCRx v (by rw [hvre]; exact hs.1.le) (by simp [v, abs_of_pos hpi])
    have hE : ‖n74_f_E0 x c v‖ ≤ CR * ‖cexp (Z / (-2 * π * I * x))‖ * Real.exp (c * s) := by
      rw [n74_f_E0, norm_mul, norm_mul]
      have h1 : ‖cexp (((v ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-v))) /
          (-2 * π * I * x)))‖ * ‖cexp (-(v ^ 2 / (4 * (-2 * π * I * x))))‖ =
          ‖cexp (Z / (-2 * π * I * x))‖ := by
        rw [← norm_mul, ← Complex.exp_add]; congr 2; simp only [Z]; field_simp; ring
      have h2 : ‖cexp (c * v)‖ = Real.exp (c * s) := by
        rw [Complex.norm_exp, re_ofReal_mul, hvre]
      rw [h2, ← h1]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
        (Real.exp_pos _).le).trans (le_of_eq (by ring))
    have hden := n77_l9_one_add_exp_right hxi.le hir hs.1.le
    have hk : 1 / ‖1 + cexp (s / x)‖ ≤ 2 * Real.exp (-((s : ℂ) / x).re) := by
      have := n77_l9_exp_bd
      have hp : 0 < (1 - Real.exp (-(5 * π / 8))) * Real.exp (((s : ℂ) / x).re) := by
        exact mul_pos (by linarith) (Real.exp_pos _)
      rw [div_le_iff₀ (hp.trans_le hden), Real.exp_neg]
      have h3 : Real.exp (((s : ℂ) / x).re) * (Real.exp (((s : ℂ) / x).re))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.exp_pos _).ne'
      have h4 := mul_le_mul_of_nonneg_left hden
        (by positivity : (0 : ℝ) ≤ 2 * (Real.exp (((s : ℂ) / x).re))⁻¹)
      nlinarith
    have hQ := n74_f_Q_up a b s hs.1.le
    have hL := n74_f_Li2c_real (Real.exp_pos (-s)).le (Real.exp_le_one_iff.2 (by linarith [hs.1]))
    have hre := n74_f_re_div_t_ab hx0 (Z - n74_f_V (-n74_f_ws))
    rw [hQ] at hre
    have hsx : ((s : ℂ) / x).re = 2 * π * s * a / T := by
      rw [n74_f_div_x_re, Complex.normSq_eq_norm_sq, hT]; simp only [a]; field_simp
    have hnum := n77_l9_num_up ha hb.le hba hL.2.2 hs.1.le hs.2
    have hexp : c * s + (((Z - n74_f_V (-n74_f_ws)) / (-2 * π * I * x)).re -
        ((s : ℂ) / x).re) ≤ 2 * |c| + -(39 / 50) / T := by
      rw [hre, hsx]
      have h1 : c * s ≤ 2 * |c| := by
        have := mul_le_mul (le_abs_self c) hs.2 hs.1.le (abs_nonneg c)
        linarith
      have h2 := div_le_div_of_nonneg_right hnum hT0.le
      have e : (b * (s ^ 2 / 4 - π ^ 2 / 6 + (Li2c (Real.exp (-s))).re) -
          a * (-(π * s / 2) + Cl2 (π / 3))) / T - 2 * π * s * a / T =
          (b * (s ^ 2 / 4 - π ^ 2 / 6 + (Li2c (Real.exp (-s))).re) -
          a * (-(π * s / 2) + Cl2 (π / 3)) - 2 * π * s * a) / T := by ring
      linarith
    have hEV : ‖cexp (Z / (-2 * π * I * x))‖ * Real.exp (-((s : ℂ) / x).re) =
        M * Real.exp (((Z - n74_f_V (-n74_f_ws)) / (-2 * π * I * x)).re -
          ((s : ℂ) / x).re) := by
      simp only [M, Complex.norm_exp, ← Real.exp_add]
      congr 1
      rw [sub_div, sub_re]; ring
    have hfs : ‖f s‖ = ‖n74_f_E0 x c v‖ * (1 / ‖1 + cexp (s / x)‖) := by
      simp only [f, norm_div]; ring
    rw [hfs]
    calc ‖n74_f_E0 x c v‖ * (1 / ‖1 + cexp (s / x)‖)
        ≤ (CR * ‖cexp (Z / (-2 * π * I * x))‖ * Real.exp (c * s)) *
          (2 * Real.exp (-((s : ℂ) / x).re)) := mul_le_mul hE hk (by positivity) (by positivity)
      _ = 2 * CR * Real.exp (c * s) * (‖cexp (Z / (-2 * π * I * x))‖ *
          Real.exp (-((s : ℂ) / x).re)) := by ring
      _ = 2 * CR * Real.exp (c * s) * (M * Real.exp
          (((Z - n74_f_V (-n74_f_ws)) / (-2 * π * I * x)).re - ((s : ℂ) / x).re)) := by
          rw [hEV]
      _ = 2 * CR * M * Real.exp (c * s +
          (((Z - n74_f_V (-n74_f_ws)) / (-2 * π * I * x)).re - ((s : ℂ) / x).re)) := by
          rw [Real.exp_add (c * s)]; ring
      _ ≤ 2 * CR * M * Real.exp (2 * |c| + -(39 / 50) / T) := by gcongr
      _ = _ := by rw [Real.exp_add]; ring
  have hfin : volume (Ioc (0 : ℝ) 2) < ⊤ := measure_Ioc_lt_top
  refine ⟨IntegrableOn.of_bound hfin hfm _
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hpt)), ?_⟩
  refine (norm_setIntegral_le_of_norm_le_const hfin hpt).trans ?_
  rw [Real.volume_real_Ioc_of_le (by norm_num)]
  ring_nf
  rfl

end MockTheta.N77
