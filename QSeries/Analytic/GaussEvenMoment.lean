module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic

/-!
# Even Gaussian moments and the polar form of `z^{±1/2}`

* `integral_Ioi_pow_two_mul_mul_exp_neg_mul_sq`: for `b > 0`,
  `∫₀^∞ u^{2m}e^{−bu²} du = (2m)!/(m!(4b)^m)·√π/(2√b)` (from
  `integral_rpow_mul_exp_neg_mul_rpow` and `Γ(m + ½) = (2m − 1)!!√π/2^m`);
* `cpow_half_eq_polar`, `cpow_neg_half_eq_polar`: for `z ≠ 0`,
  `z^{1/2} = √|z|·e^{i·arg z/2}` and `z^{−1/2} = e^{−i·arg z/2}/√|z|` (principal branch).
-/

@[expose] public section

open Complex Set MeasureTheory
open scoped Real Nat

noncomputable section

namespace QSeries.Analytic

lemma factorial_two_mul_eq (m : ℕ) : (2 * m)! = 2 ^ m * m ! * (2 * m - 1)‼ := by
  cases m with
  | zero => simp
  | succ k =>
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.doubleFactorial_two_mul] at h
    rw [h, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

/-- `∫₀^∞ u^{2m}e^{−bu²} du = (2m)!/(m!(4b)^m)·√π/(2√b)`. -/
theorem integral_Ioi_pow_two_mul_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ∫ u in Ioi (0 : ℝ), u ^ (2 * m) * Real.exp (-b * u ^ 2) =
      (2 * m)! / (m ! * (4 * b) ^ m) * (√π / (2 * √b)) := by
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := ((2 : ℕ) : ℝ))
    (q := ((2 * m : ℕ) : ℝ))
    (by norm_num) (by have : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.cast_nonneg _; linarith) hb
  simp only [Real.rpow_natCast] at h
  rw [h]
  have e1 : (((2 * m : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) = (m : ℝ) + 1 / 2 := by push_cast; ring
  have e2 : -(((2 * m : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) = -(m : ℝ) + -(1 / 2) := by push_cast; ring
  rw [e1, e2, Real.Gamma_nat_add_half, Real.rpow_add hb, Real.rpow_neg hb.le,
    Real.rpow_neg hb.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow, factorial_two_mul_eq]
  have hs : 0 < √b := Real.sqrt_pos.2 hb
  push_cast
  rw [mul_pow]
  field_simp
  ring_nf
  rw [mul_comm m 2, pow_mul]
  norm_num

/-- `z^{1/2} = √|z|·e^{i·arg z/2}` for `z ≠ 0`. -/
theorem cpow_half_eq_polar {z : ℂ} (hz : z ≠ 0) :
    z ^ (1 / 2 : ℂ) = ((√‖z‖ : ℝ) : ℂ) * cexp (arg z / 2 * I) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [cpow_def_of_ne_zero hz, Complex.log, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn,
    ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `z^{−1/2} = e^{−i·arg z/2}/√|z|` for `z ≠ 0`. -/
theorem cpow_neg_half_eq_polar {z : ℂ} (hz : z ≠ 0) :
    z ^ (-(1 / 2) : ℂ) = ((√‖z‖ : ℝ) : ℂ)⁻¹ * cexp (-(arg z / 2 * I)) := by
  rw [cpow_neg, cpow_half_eq_polar hz, mul_inv, Complex.exp_neg]

end QSeries.Analytic
