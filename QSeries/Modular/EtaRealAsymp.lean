module

public import QSeries.Modular.EtaDual
public import QSeries.Analytic.QPochhammerParam
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# `(e^{−s}; e^{−s})_∞` on the positive real axis

For `s > 0`, Dedekind's `η`-transformation `η(−1/x) = (−ix)^{1/2}η(x)` at `x = is/(2π)` gives
`(e^{−s}; e^{−s})_∞ = √(2π/s)·e^{s/24 − π²/(6s)}·(e^{−4π²/s}; e^{−4π²/s})_∞`
(`qPochhammerInf_exp_neg`). For `s ≤ 8` the last factor `D(s)` satisfies
`‖D(s) − 1‖ ≤ 2e²·e^{−4π²/s} ≤ 1/2` (`norm_etaDual_sub_one_le`, `etaDual_bounds`).
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace QSeries.Modular

open QSeries.Analytic

/-- The dual factor `D(s) = (e^{−4π²/s}; e^{−4π²/s})_∞`. -/
def etaDual (s : ℝ) : ℂ :=
  qPochhammerInf ((Real.exp (-(4 * π ^ 2 / s)) : ℝ) : ℂ) ((Real.exp (-(4 * π ^ 2 / s)) : ℝ) : ℂ)

/-- `(e^{−s}; e^{−s})_∞ = √(2π/s)·e^{s/24 − π²/(6s)}·D(s)` for `s > 0`. -/
theorem qPochhammerInf_exp_neg {s : ℝ} (hs : 0 < s) :
    (((Real.exp (-s) : ℝ) : ℂ); ((Real.exp (-s) : ℝ) : ℂ))_∞ =
      ((√(2 * π / s) * Real.exp (s / 24 - π ^ 2 / (6 * s)) : ℝ) : ℂ) * etaDual s := by
  have hπ : (0 : ℝ) < π := Real.pi_pos
  set x : ℂ := I * ((s / (2 * π) : ℝ) : ℂ) with hx
  have hxim : 0 < x.im := by
    have : x.im = s / (2 * π) := by
      rw [hx, Complex.mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring
    rw [this]; positivity
  have h := qPochhammerInf_self_dual hxim
  have hπc : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have e1 : qOf x = ((Real.exp (-s) : ℝ) : ℂ) := by
    rw [qOf, hx, ofReal_exp]; congr 1; push_cast; field_simp
    rw [I_sq]
  have e2 : qOf (-1 / x) = ((Real.exp (-(4 * π ^ 2 / s)) : ℝ) : ℂ) := by
    rw [qOf, hx, ofReal_exp]; congr 1; push_cast; field_simp
    ring_nf
  have e3 : qOf (-1 / x / 24) = ((Real.exp (-(π ^ 2 / (6 * s))) : ℝ) : ℂ) := by
    rw [qOf, hx, ofReal_exp]; congr 1; push_cast; field_simp
    ring_nf
  have e4 : qOf (x / 24) = ((Real.exp (-(s / 24)) : ℝ) : ℂ) := by
    rw [qOf, hx, ofReal_exp]; congr 1; push_cast; field_simp
    rw [I_sq]
  have e5 : (-I * x) ^ (1 / 2 : ℂ) = ((√(s / (2 * π)) : ℝ) : ℂ) := by
    rw [hx, show -I * (I * ((s / (2 * π) : ℝ) : ℂ)) = ((s / (2 * π) : ℝ) : ℂ) by
      rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul],
      Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
    push_cast; rfl
  rw [e1, e2, e3, e4, e5] at h
  rw [etaDual]
  have hA : ((√(s / (2 * π)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  have hB : ((Real.exp (-(s / 24)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have key : ((√(2 * π / s) * Real.exp (s / 24 - π ^ 2 / (6 * s)) : ℝ) : ℂ) =
      ((Real.exp (-(π ^ 2 / (6 * s))) : ℝ) : ℂ) /
        (((√(s / (2 * π)) : ℝ) : ℂ) * ((Real.exp (-(s / 24)) : ℝ) : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero hA hB)]
    have hsq : √(2 * π / s) * √(s / (2 * π)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      rw [show 2 * π / s * (s / (2 * π)) = 1 by field_simp, Real.sqrt_one]
    have hex : Real.exp (s / 24 - π ^ 2 / (6 * s)) * Real.exp (-(s / 24)) =
        Real.exp (-(π ^ 2 / (6 * s))) := by rw [← Real.exp_add]; congr 1; ring
    rw [← ofReal_mul, ← ofReal_mul]
    congr 1
    calc √(2 * π / s) * Real.exp (s / 24 - π ^ 2 / (6 * s)) *
          (√(s / (2 * π)) * Real.exp (-(s / 24)))
        = (√(2 * π / s) * √(s / (2 * π))) *
          (Real.exp (s / 24 - π ^ 2 / (6 * s)) * Real.exp (-(s / 24))) := by ring
      _ = _ := by rw [hsq, hex, one_mul]
  rw [key, div_mul_eq_mul_div, h, eq_div_iff (mul_ne_zero hA hB)]
  ring

lemma exp_neg_four_pi_sq_le {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 8) :
    Real.exp (-(4 * π ^ 2 / s)) ≤ Real.exp (-4) := by
  apply Real.exp_le_exp.2
  have : 4 ≤ 4 * π ^ 2 / s := by
    rw [le_div_iff₀ hs]; nlinarith [Real.pi_gt_three]
  linarith

/-- `‖D(s) − 1‖ ≤ 2e²·e^{−4π²/s}` for `0 < s ≤ 8`. -/
theorem norm_etaDual_sub_one_le {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 8) :
    ‖etaDual s - 1‖ ≤ 2 * Real.exp 2 * Real.exp (-(4 * π ^ 2 / s)) := by
  have hQ := exp_neg_four_pi_sq_le hs hs8
  have h4 : Real.exp (-4) ≤ 1 / 2 := by
    have := Real.add_one_le_exp 4
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hn : ‖((Real.exp (-(4 * π ^ 2 / s)) : ℝ) : ℂ)‖ = Real.exp (-(4 * π ^ 2 / s)) := by
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have := norm_qPochhammerInf_sub_one_le_mul (a := ((Real.exp (-(4 * π ^ 2 / s)) : ℝ) : ℂ))
    (q := ((Real.exp (-(4 * π ^ 2 / s)) : ℝ) : ℂ)) (by rw [hn]; linarith) (by rw [hn]; linarith)
  rw [hn] at this
  exact this

/-- `1/2 ≤ ‖D(s)‖ ≤ 3/2` for `0 < s ≤ 8`. -/
theorem etaDual_bounds {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 8) :
    1 / 2 ≤ ‖etaDual s‖ ∧ ‖etaDual s‖ ≤ 3 / 2 := by
  have h := norm_etaDual_sub_one_le hs hs8
  have hQ := exp_neg_four_pi_sq_le hs hs8
  have he : 2 * Real.exp 2 * Real.exp (-4) ≤ 1 / 2 := by
    rw [mul_assoc, ← Real.exp_add]
    have e1 := Real.add_one_le_exp 1
    have this : 4 ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have h2 : Real.exp (2 + -4) = (Real.exp 2)⁻¹ := by
      rw [← Real.exp_neg]; norm_num
    rw [h2, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
  have hb : ‖etaDual s - 1‖ ≤ 1 / 2 :=
    h.trans ((mul_le_mul_of_nonneg_left hQ (by positivity)).trans he)
  constructor
  · have := norm_sub_norm_le (1 : ℂ) (etaDual s)
    rw [norm_one, norm_sub_rev] at this; linarith
  · have := norm_sub_norm_le (etaDual s) 1
    rw [norm_one] at this; linarith

end QSeries.Modular
