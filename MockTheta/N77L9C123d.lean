module

public import MockTheta.N74FC123d
import Mathlib.Tactic

/-!
# v120 Theorem 123: the kernel `1/(1 + e^{s/x})` for `0 ≤ Im x ≤ (4/5)·Re x`

Copies of `n74_f_div_x_im_le`, `n74_f_one_add_exp_left`, `n74_f_one_add_exp_right`
(`MockTheta.N74FC123d`) for `tan(arg x) ≤ 4/5` instead of `≤ ½`, with `e^{−5π/8}` in place of
`e^{−π}` (where `Re(s/x) > −5π/8`, `|Im(s/x)| ≤ π/2`):

* `n77_l9_one_add_exp_left`: `|1 + e^{s/x}| ≥ 1 − e^{−5π/8} ≥ ½` for `s ≤ 0`;
* `n77_l9_one_add_exp_right`: `|1 + e^{s/x}| ≥ (1 − e^{−5π/8})·e^{Re(s/x)}` for `s ≥ 0`;
* `n77_l9_exp_bd`: `e^{−5π/8} ≤ ½`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74

variable {x : ℂ}

/-- `e^{−5π/8} ≤ ½`. -/
lemma n77_l9_exp_bd : Real.exp (-(5 * π / 8)) ≤ 1 / 2 := by
  have h := Real.add_one_le_exp (5 * π / 8)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith [Real.pi_gt_three]

/-- `|(s/x).im| ≤ (4/5)|(s/x).re|` when `0 ≤ Im x ≤ (4/5)Re x`. -/
lemma n77_l9_div_x_im_le (hi : 0 ≤ x.im) (hir : x.im ≤ 4 * x.re / 5) (s : ℝ) :
    |((s : ℂ) / x).im| ≤ 4 * |((s : ℂ) / x).re| / 5 := by
  rw [n74_f_div_x_re, n74_f_div_x_im, abs_div, abs_div, abs_neg, abs_of_nonneg (normSq_nonneg x),
    abs_mul, abs_mul, abs_of_nonneg hi, abs_of_nonneg (by linarith : 0 ≤ x.re)]
  rcases (normSq_nonneg x).eq_or_lt with h | h
  · rw [← h]; simp
  · rw [show 4 * (|s| * x.re / normSq x) / 5 = 4 * (|s| * x.re) / 5 / normSq x by ring,
      div_le_div_iff_of_pos_right h]
    have := mul_le_mul_of_nonneg_left hir (abs_nonneg s)
    nlinarith

/-- `|1 + e^{s/x}| ≥ 1 − e^{−5π/8}` for `s ≤ 0`. -/
lemma n77_l9_one_add_exp_left (hi : 0 ≤ x.im) (hir : x.im ≤ 4 * x.re / 5) {s : ℝ} (hs : s ≤ 0) :
    1 - Real.exp (-(5 * π / 8)) ≤ ‖1 + cexp (s / x)‖ := by
  have hre0 : ((s : ℂ) / x).re ≤ 0 := by
    rw [n74_f_div_x_re]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs (by linarith))
      (normSq_nonneg x)
  have him := n77_l9_div_x_im_le hi hir s
  rcases le_or_gt (((s : ℂ) / x).re) (-(5 * π / 8)) with h | h
  · have hz : ‖cexp (s / x)‖ ≤ Real.exp (-(5 * π / 8)) := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.2 h
    have := norm_sub_norm_le (1 : ℂ) (-cexp (s / x))
    rw [norm_neg, norm_one, sub_neg_eq_add] at this
    linarith
  · have hφ : |((s : ℂ) / x).im| ≤ π / 2 := by
      rw [abs_of_nonpos hre0] at him; linarith
    have hcos : 0 ≤ Real.cos (((s : ℂ) / x).im) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [neg_abs_le (((s : ℂ) / x).im)],
        by linarith [le_abs_self (((s : ℂ) / x).im)]⟩
    have hre : 1 ≤ (1 + cexp (s / x)).re := by
      rw [add_re, one_re, Complex.exp_re]
      have := mul_nonneg (Real.exp_pos (((s : ℂ) / x).re)).le hcos
      linarith
    have h1 : 1 - Real.exp (-(5 * π / 8)) ≤ 1 := by linarith [Real.exp_pos (-(5 * π / 8))]
    exact h1.trans (hre.trans (re_le_norm _))

/-- `|1 + e^{s/x}| ≥ (1 − e^{−5π/8})·e^{Re(s/x)}` for `s ≥ 0`. -/
lemma n77_l9_one_add_exp_right (hi : 0 ≤ x.im) (hir : x.im ≤ 4 * x.re / 5) {s : ℝ} (hs : 0 ≤ s) :
    (1 - Real.exp (-(5 * π / 8))) * Real.exp (((s : ℂ) / x).re) ≤ ‖1 + cexp (s / x)‖ := by
  have hre0 : 0 ≤ ((s : ℂ) / x).re := by
    rw [n74_f_div_x_re]; exact div_nonneg (mul_nonneg hs (by linarith)) (normSq_nonneg x)
  have him := n77_l9_div_x_im_le hi hir s
  set σ := ((s : ℂ) / x).re
  have hz : ‖cexp (s / x)‖ = Real.exp σ := Complex.norm_exp _
  have hE := Real.exp_pos σ
  rcases le_or_gt (5 * π / 8) σ with h | h
  · have := norm_sub_norm_le (cexp (s / x)) (-1)
    rw [norm_neg, norm_one, sub_neg_eq_add, hz, add_comm] at this
    have h2 : Real.exp (-(5 * π / 8)) * Real.exp σ ≥ 1 := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    nlinarith
  · have hφ : |((s : ℂ) / x).im| ≤ π / 2 := by
      rw [abs_of_nonneg hre0] at him; linarith
    have hcos : 0 ≤ Real.cos (((s : ℂ) / x).im) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [neg_abs_le (((s : ℂ) / x).im)],
        by linarith [le_abs_self (((s : ℂ) / x).im)]⟩
    have hre : 0 ≤ (cexp (s / x)).re := by
      rw [Complex.exp_re]; exact mul_nonneg hE.le hcos
    have hsq : ‖cexp (s / x)‖ ^ 2 ≤ ‖1 + cexp (s / x)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply, add_re, add_im, one_re, one_im, zero_add]
      nlinarith
    have h1 : Real.exp σ ≤ ‖1 + cexp (s / x)‖ := by
      rw [← hz]; exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
    have : (1 - Real.exp (-(5 * π / 8))) * Real.exp σ ≤ Real.exp σ := by
      nlinarith [Real.exp_pos (-(5 * π / 8))]
    linarith

end MockTheta.N77
