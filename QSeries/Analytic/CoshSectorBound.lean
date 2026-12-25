module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# `1/(2·cosh z)` on the double sector `|Im z| ≤ |Re z|`

* `exp_abs_re_le_norm_two_cosh`: `e^{|Re z|} ≤ e·|2·cosh z|` when `|Im z| ≤ |Re z|`;
* `norm_inv_two_cosh_le`: `|1/(2·cosh z)| ≤ e·e^{−|Re z|}` when `|Im z| ≤ |Re z|`.
-/

@[expose] public section

open Complex

namespace QSeries.Analytic

/-- `e^{|Re z|} ≤ e·|2·cosh z|` on the double sector `|Im z| ≤ |Re z|`. -/
theorem exp_abs_re_le_norm_two_cosh {z : ℂ} (h : |z.im| ≤ |z.re|) :
    Real.exp |z.re| ≤ Real.exp 1 * ‖2 * Complex.cosh z‖ := by
  have e2 : 2 * Complex.cosh z = cexp z + cexp (-z) := by
    rw [Complex.cosh]; ring
  rw [e2]
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  set u := z.re
  rcases le_or_gt 1 |u| with hu | hu
  · -- far from the imaginary axis
    have hn : Real.exp |u| - Real.exp (-|u|) ≤ ‖cexp z + cexp (-z)‖ := by
      have k1 := norm_sub_le (cexp z + cexp (-z)) (cexp (-z))
      have k2 := norm_sub_le (cexp z + cexp (-z)) (cexp z)
      simp only [add_sub_cancel_right, add_sub_cancel_left, Complex.norm_exp, neg_re] at k1 k2
      rcases le_total 0 u with h0 | h0
      · rw [abs_of_nonneg h0]; linarith
      · rw [abs_of_nonpos h0, neg_neg]; linarith
    have h2 : Real.exp 1 * Real.exp 1 ≤ Real.exp |u| * Real.exp |u| := by
      gcongr
    have hm : Real.exp |u| * Real.exp (-|u|) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hp := Real.exp_pos |u|
    have hq := Real.exp_pos (-|u|)
    set E := Real.exp |u|
    set q := Real.exp (-|u|)
    set e := Real.exp 1
    have k3 : e ≤ (e - 1) * E * E := by nlinarith
    have k4 : E ≤ e * (E - q) := by
      have : E * E ≤ e * (E - q) * E := by nlinarith
      exact le_of_mul_le_mul_right this hp
    nlinarith
  · -- near the imaginary axis: the real part is `2·cosh u·cos v ≥ cosh u`
    have hv : |z.im| < 1 := lt_of_le_of_lt h hu
    have hcos : 1 / 2 ≤ Real.cos z.im := by
      have := Real.one_sub_sq_div_two_le_cos (x := z.im)
      have : z.im ^ 2 < 1 := by
        have := sq_abs z.im
        nlinarith [abs_nonneg z.im]
      linarith
    have hre : (cexp z + cexp (-z)).re = (Real.exp u + Real.exp (-u)) * Real.cos z.im := by
      rw [add_re, Complex.exp_re, Complex.exp_re, neg_re, neg_im, Real.cos_neg]; ring
    have hle := Complex.re_le_norm (cexp z + cexp (-z))
    rw [hre] at hle
    have hp := Real.exp_pos u
    have hq := Real.exp_pos (-u)
    have habs : Real.exp |u| ≤ Real.exp u + Real.exp (-u) := by
      rcases abs_choice u with h1 | h1 <;> rw [h1] <;> linarith
    have h3 : Real.exp u + Real.exp (-u) ≤ 2 * ‖cexp z + cexp (-z)‖ := by nlinarith
    have h4 : 2 * ‖cexp z + cexp (-z)‖ ≤ Real.exp 1 * ‖cexp z + cexp (-z)‖ :=
      mul_le_mul_of_nonneg_right he1 (norm_nonneg _)
    linarith

/-- `|1/(2·cosh z)| ≤ e·e^{−|Re z|}` on the double sector `|Im z| ≤ |Re z|`. -/
theorem norm_inv_two_cosh_le {z : ℂ} (h : |z.im| ≤ |z.re|) :
    ‖(2 * Complex.cosh z)⁻¹‖ ≤ Real.exp 1 * Real.exp (-|z.re|) := by
  have k := exp_abs_re_le_norm_two_cosh h
  have hp : 0 < ‖2 * Complex.cosh z‖ := by
    by_contra h0
    have : ‖2 * Complex.cosh z‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
    rw [this, mul_zero] at k
    linarith [Real.exp_pos |z.re|]
  rw [norm_inv, inv_le_iff_one_le_mul₀ hp, Real.exp_neg]
  have := Real.exp_pos |z.re|
  rw [show Real.exp 1 * (Real.exp |z.re|)⁻¹ * ‖2 * Complex.cosh z‖ =
    Real.exp 1 * ‖2 * Complex.cosh z‖ / Real.exp |z.re| by field_simp]
  rw [one_le_div this]
  exact k

end QSeries.Analytic
