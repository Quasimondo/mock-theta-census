module

public import MockTheta.N71BCell
public import MockTheta.N71BAnalytic
import Mathlib.Tactic

/-!
# `|f_i′| ≤ 6` on `Ḡ_i` (v212 Lemma P248 (a))

`f_i′(u) = u + (i/2)·log w`, `w = 1 − e^{iû}`, `û = u + π/2`. On `Ḡ_i`: `|u| ≤ 1.8`,
`|w| ≥ |Im w| = e^{−Im û}·sin(Re û) ≥ e^{−1}·(1 − 2.84/π) ≥ e^{−4}` (Jordan's inequality) and
`|w| ≤ 1 + e^{1.1} ≤ e^4`, so `|log w| ≤ 4 + π` and `|f_i′| ≤ 1.8 + (4 + π)/2 < 6`.
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N71

theorem n71_b_norm_fD_le {u : ℂ} (hu : u ∈ n71_b_Gbar) : ‖n71_b_fD u‖ ≤ 6 := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  set v := u + (Real.pi : ℂ) / 2
  set q := cexp (I * v)
  have hvre : v.re = u.re + Real.pi / 2 := by simp [v]
  have hvim : v.im = u.im := by simp [v]
  have e : n71_b_fD u = u + I / 2 * Complex.log (1 - q) := by
    simp only [n71_b_fD, V189.PhiI', q, v, V211.I_mul_cexp]; ring
  have hqn : ‖q‖ = Real.exp (-u.im) := by
    rw [Complex.norm_exp]; simp [v]
  have hqim : q.im = Real.exp (-u.im) * Real.sin v.re := by
    rw [Complex.exp_im]; simp [v]
  -- `sin (Re û) ≥ 0.09`
  have hsin : 0.09 ≤ Real.sin v.re := by
    rcases le_total v.re (Real.pi / 2) with h | h
    · have := Real.mul_le_sin (by rw [hvre]; linarith) h
      have : 2 / Real.pi * v.re = 1 - 2 * 1.42 / Real.pi + 2 / Real.pi * (u.re + 1.42) := by
        rw [hvre]; field_simp; ring
      have hpos : 0 ≤ 2 / Real.pi * (u.re + 1.42) := by
        apply mul_nonneg (by positivity); linarith
      have : 2 * 1.42 / Real.pi ≤ 0.91 := by rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    · rw [← Real.sin_pi_sub]
      have := Real.mul_le_sin (x := Real.pi - v.re) (by rw [hvre]; linarith) (by linarith)
      have : 2 / Real.pi * (Real.pi - v.re) = 1 - 2 * u.re / Real.pi := by
        rw [hvre]; field_simp; ring
      have : 2 * u.re / Real.pi ≤ 2 * 0.55 / Real.pi := by gcongr
      have : 2 * 0.55 / Real.pi ≤ 0.91 := by rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
  have hex : 0.36 ≤ Real.exp (-u.im) := by
    have : Real.exp (-1) ≤ Real.exp (-u.im) := Real.exp_le_exp.2 (by linarith)
    have h' : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have : (0.36 : ℝ) ≤ (Real.exp 1)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]; linarith
    linarith
  have hex2 : Real.exp (-u.im) ≤ Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  have he4 : 54 ≤ Real.exp 4 := by
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he1.le 4]
  set w := 1 - q
  have hwlo : 0.0324 ≤ ‖w‖ := by
    have : |w.im| ≤ ‖w‖ := abs_im_le_norm w
    have hwim : w.im = -q.im := by simp [w]
    rw [hwim, abs_neg, hqim, abs_of_nonneg (by nlinarith)] at this
    nlinarith
  have hwhi : ‖w‖ ≤ 9 := by
    have := norm_sub_le (1 : ℂ) q
    rw [norm_one, hqn] at this
    nlinarith
  have hw0 : 0 < ‖w‖ := by linarith
  have hlog : |Real.log ‖w‖| ≤ 4 := by
    rw [abs_le]; constructor
    · rw [Real.le_log_iff_exp_le hw0, Real.exp_neg]
      have : (Real.exp 4)⁻¹ ≤ 1 / 54 := by rw [inv_eq_one_div]; gcongr
      linarith
    · rw [Real.log_le_iff_le_exp hw0]; linarith
  have hL : ‖Complex.log w‖ ≤ 4 + Real.pi := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.log_re, Complex.log_im]
    linarith [Complex.abs_arg_le_pi w]
  have hu : ‖u‖ ≤ 1.8 := by
    have : ‖u‖ ^ 2 ≤ 1.8 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 this
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_two]
  nlinarith

end MockTheta.N71
