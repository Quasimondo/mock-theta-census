module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# `1 + e^z` and `1/(2·cosh z)` on the double sector `μ·|Im z| ≤ |Re z|`

For `μ > 0` put `c_μ = min 1 (1 − e^{−μπ/2})`.

* `norm_one_add_exp_ge_of_sector`: `c_μ ≤ |1 + e^z|` when `μ·|Im z| ≤ |Re z|`;
* `norm_inv_two_cosh_le_of_sector`: `|1/(2·cosh z)| ≤ c_μ⁻¹·e^{−|Re z|}` when
  `μ·|Im z| ≤ |Re z|` (the case `μ = 1` with the constant `e` is
  `QSeries.Analytic.norm_inv_two_cosh_le`).
-/

@[expose] public section

open Complex
open scoped Real

namespace QSeries.Analytic

/-- `min 1 (1 − e^{−μπ/2}) ≤ |1 + e^z|` on the double sector `μ·|Im z| ≤ |Re z|`. -/
theorem norm_one_add_exp_ge_of_sector {z : ℂ} {μ : ℝ} (hμ : 0 < μ) (h : μ * |z.im| ≤ |z.re|) :
    min 1 (1 - Real.exp (-(μ * (π / 2)))) ≤ ‖1 + cexp z‖ := by
  have hpi := Real.pi_pos
  rcases lt_or_ge |z.im| (π / 2) with h1 | h1
  · refine (min_le_left _ _).trans ?_
    have hcos : 0 ≤ Real.cos z.im :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [neg_abs_le z.im], by linarith [le_abs_self z.im]⟩
    have : (1 + cexp z).re = 1 + Real.exp z.re * Real.cos z.im := by
      simp [Complex.exp_re]
    calc (1 : ℝ) ≤ (1 + cexp z).re := by rw [this]; nlinarith [Real.exp_pos z.re]
      _ ≤ ‖1 + cexp z‖ := re_le_norm _
  · refine (min_le_right _ _).trans ?_
    have h2 : μ * (π / 2) ≤ |z.re| := (mul_le_mul_of_nonneg_left h1 hμ.le).trans h
    have h3 : |1 - Real.exp z.re| ≤ ‖1 + cexp z‖ := by
      have := abs_norm_sub_norm_le (1 : ℂ) (-cexp z)
      rw [norm_one, norm_neg, Complex.norm_exp, sub_neg_eq_add] at this
      exact this
    refine le_trans ?_ h3
    rcases le_or_gt 0 z.re with h4 | h4
    · rw [abs_of_nonneg h4] at h2
      have h5 : Real.exp (μ * (π / 2)) ≤ Real.exp z.re := Real.exp_le_exp.2 h2
      have h6 : 1 ≤ Real.exp (μ * (π / 2)) := Real.one_le_exp (by positivity)
      have h7 : Real.exp (-(μ * (π / 2))) * Real.exp (μ * (π / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      rw [abs_of_nonpos (by linarith)]
      nlinarith [Real.exp_pos (-(μ * (π / 2)))]
    · rw [abs_of_neg h4] at h2
      have h5 : Real.exp z.re ≤ Real.exp (-(μ * (π / 2))) := Real.exp_le_exp.2 (by linarith)
      have h6 : Real.exp z.re < 1 := Real.exp_lt_one_iff.2 h4
      rw [abs_of_pos (by linarith)]
      linarith

lemma min_one_sub_exp_pos {μ : ℝ} (hμ : 0 < μ) : 0 < min 1 (1 - Real.exp (-(μ * (π / 2)))) := by
  have : Real.exp (-(μ * (π / 2))) < 1 :=
    Real.exp_lt_one_iff.2 (by have := Real.pi_pos; nlinarith)
  exact lt_min one_pos (by linarith)

/-- `|1/(2·cosh z)| ≤ c_μ⁻¹·e^{−|Re z|}` on the double sector `μ·|Im z| ≤ |Re z|`,
`c_μ = min 1 (1 − e^{−μπ/2})`. -/
theorem norm_inv_two_cosh_le_of_sector {z : ℂ} {μ : ℝ} (hμ : 0 < μ) (h : μ * |z.im| ≤ |z.re|) :
    ‖(2 * Complex.cosh z)⁻¹‖ ≤
      (min 1 (1 - Real.exp (-(μ * (π / 2)))))⁻¹ * Real.exp (-|z.re|) := by
  set c := min 1 (1 - Real.exp (-(μ * (π / 2))))
  have hc := min_one_sub_exp_pos hμ
  -- reduce to `Re z ≥ 0`
  wlog h0 : 0 ≤ z.re generalizing z
  · have h' : μ * |(-z).im| ≤ |(-z).re| := by simpa using h
    have := this h' (by simp; linarith)
    simpa [Complex.cosh_neg] using this
  have hu : μ * |(-(2 * z)).im| ≤ |(-(2 * z)).re| := by
    simp only [neg_im, neg_re, abs_neg, mul_im, mul_re, re_ofNat, im_ofNat, zero_mul, add_zero,
      sub_zero, abs_mul, abs_two]
    nlinarith
  have hk := norm_one_add_exp_ge_of_sector hμ hu
  have e2 : 2 * Complex.cosh z = cexp z * (1 + cexp (-(2 * z))) := by
    rw [Complex.cosh, mul_add, ← Complex.exp_add]; ring_nf
  rw [e2, mul_inv, norm_mul, norm_inv, norm_inv, Complex.norm_exp, abs_of_nonneg h0,
    Real.exp_neg, mul_comm]
  gcongr
