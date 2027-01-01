module

public import MockTheta.N74FC123c
public import MockTheta.N53VLi2
import Mathlib.Tactic

/-!
# v120 Theorem 123: auxiliary bounds for the remainders

Notation of `MockTheta.N74FC123c`; `a = Re x/|x|`, `b = Im x/|x|`.

* `n74_f_re_div_t_ab`: `Re(z/t) = Re(z(b + ia))/(2π|x|)`;
* `n74_f_Li2c_real`: `Li₂(y)` is real with `0 ≤ Li₂(y) ≤ π²/6` for `0 ≤ y ≤ 1`;
* `n74_f_one_add_exp_left`, `n74_f_one_add_exp_right`: `|1 + e^{s/x}| ≥ 1 − e^{−π}` for `s ≤ 0`
  and `≥ (1 − e^{−π})e^{s·Re x/|x|²}` for `s ≥ 0`, when `0 ≤ Im x ≤ Re x/2`;
* `n74_f_exp_neg_le`: `e^{−y} ≤ 2/y²` for `y > 0`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C

variable {x : ℂ}

lemma n74_f_re_div_t_ab (hx0 : x ≠ 0) (z : ℂ) :
    (z / (-2 * π * I * x)).re =
      (z * (((x.im / ‖x‖ : ℝ) : ℂ) + ((x.re / ‖x‖ : ℝ) : ℂ) * I)).re / (2 * π * ‖x‖) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hpi := Real.pi_pos
  rw [n74_f_re_div_t hx0, Complex.normSq_eq_norm_sq]
  simp only [mul_re, ofReal_re, add_re, mul_im, ofReal_im, I_re, I_im, add_im]
  field_simp
  ring

lemma n74_f_Li2c_real {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    (Li2c y).im = 0 ∧ 0 ≤ (Li2c y).re ∧ (Li2c y).re ≤ π ^ 2 / 6 := by
  have e := MockTheta.N53.n53_vl_ofReal (x := y) (by rw [abs_of_nonneg h0]; exact h1)
  have hn := MockTheta.N53.n53_vl_norm_le (z := (y : ℂ))
    (by rw [Complex.norm_real, Real.norm_of_nonneg h0]; exact h1)
  refine ⟨by rw [e, ofReal_im], ?_, (re_le_norm _).trans hn⟩
  rw [e, ofReal_re]
  exact tsum_nonneg fun m ↦ by positivity

lemma n74_f_div_x_re (s : ℝ) : ((s : ℂ) / x).re = s * x.re / normSq x := by
  rw [div_re]; simp

lemma n74_f_div_x_im (s : ℝ) : ((s : ℂ) / x).im = -(s * x.im) / normSq x := by
  rw [div_im]; simp; ring

/-- `|(s/x).im| ≤ |(s/x).re|/2` when `0 ≤ Im x ≤ Re x/2`. -/
lemma n74_f_div_x_im_le (hi : 0 ≤ x.im) (hir : x.im ≤ x.re / 2) (s : ℝ) :
    |((s : ℂ) / x).im| ≤ |((s : ℂ) / x).re| / 2 := by
  rw [n74_f_div_x_re, n74_f_div_x_im, abs_div, abs_div, abs_neg, abs_of_nonneg (normSq_nonneg x),
    abs_mul, abs_mul, abs_of_nonneg hi, abs_of_nonneg (by linarith : 0 ≤ x.re)]
  rcases (normSq_nonneg x).eq_or_lt with h | h
  · rw [← h]; simp
  · rw [div_div, div_le_div_iff₀ h (by positivity)]
    have := mul_le_mul_of_nonneg_left hir (abs_nonneg s)
    have := mul_le_mul_of_nonneg_right this h.le
    nlinarith

lemma n74_f_exp_pi_bd : Real.exp (-π) ≤ 1 / 2 := by
  have h := Real.add_one_le_exp π
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith [Real.pi_gt_three]

/-- `|1 + e^{s/x}| ≥ 1 − e^{−π}` for `s ≤ 0`. -/
lemma n74_f_one_add_exp_left (hi : 0 ≤ x.im) (hir : x.im ≤ x.re / 2) {s : ℝ} (hs : s ≤ 0) :
    1 - Real.exp (-π) ≤ ‖1 + cexp (s / x)‖ := by
  have hre0 : ((s : ℂ) / x).re ≤ 0 := by
    rw [n74_f_div_x_re]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs (by linarith))
      (normSq_nonneg x)
  have him := n74_f_div_x_im_le hi hir s
  rcases le_or_gt (((s : ℂ) / x).re) (-π) with h | h
  · have hz : ‖cexp (s / x)‖ ≤ Real.exp (-π) := by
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
    have h1 : 1 - Real.exp (-π) ≤ 1 := by linarith [Real.exp_pos (-π)]
    exact h1.trans (hre.trans (re_le_norm _))

/-- `|1 + e^{s/x}| ≥ (1 − e^{−π})·e^{Re(s/x)}` for `s ≥ 0`. -/
lemma n74_f_one_add_exp_right (hi : 0 ≤ x.im) (hir : x.im ≤ x.re / 2) {s : ℝ} (hs : 0 ≤ s) :
    (1 - Real.exp (-π)) * Real.exp (((s : ℂ) / x).re) ≤ ‖1 + cexp (s / x)‖ := by
  have hre0 : 0 ≤ ((s : ℂ) / x).re := by
    rw [n74_f_div_x_re]; exact div_nonneg (mul_nonneg hs (by linarith)) (normSq_nonneg x)
  have him := n74_f_div_x_im_le hi hir s
  set σ := ((s : ℂ) / x).re
  have hz : ‖cexp (s / x)‖ = Real.exp σ := Complex.norm_exp _
  have hE := Real.exp_pos σ
  rcases le_or_gt π σ with h | h
  · have := norm_sub_norm_le (cexp (s / x)) (-1)
    rw [norm_neg, norm_one, sub_neg_eq_add, hz, add_comm] at this
    have h2 : Real.exp (-π) * Real.exp σ ≥ 1 := by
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
    have : (1 - Real.exp (-π)) * Real.exp σ ≤ Real.exp σ := by
      nlinarith [Real.exp_pos (-π)]
    linarith

/-- `e^{−y} ≤ 2/y²` for `y > 0`. -/
lemma n74_f_exp_neg_le {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 2 / y ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hy.le
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  nlinarith

end MockTheta.N74
