module

public import QSeries.Analytic.QPochhammerHolo
import Mathlib.Tactic

/-!
# The zeros of `a ↦ (a; q)_∞` are simple

For `q ∈ ℂ`, `0 < |q| < 1`, the entire function `a ↦ (a; q)_∞` vanishes exactly at
`a = q^{−i}`, `i ≥ 0` (`qPochhammerInf_eq_zero_iff`), and its derivative there is
`−qⁱ·(q^{−i}; q)_i·(q; q)_∞ ≠ 0` (`deriv_qPochhammerInf_ne_zero`): the zeros are simple.
-/

@[expose] public section

namespace QSeries.Analytic

open Finset

variable {q : ℂ}

/-- `(a; q)_∞ = (1 − aqⁱ)·[(a; q)_i·(aq^{i+1}; q)_∞]`. -/
lemma qPochhammerInf_eq_one_sub_mul_pow (hq : ‖q‖ < 1) (i : ℕ) (a : ℂ) :
    qPochhammerInf a q =
      (1 - a * q ^ i) * (qPochhammer a q i * qPochhammerInf (a * q ^ (i + 1)) q) := by
  rw [qPochhammerInf_eq_qPochhammer_mul a hq (i + 1), qPochhammer, prod_range_succ,
    ← qPochhammer]
  ring

/-- The zeros of `a ↦ (a; q)_∞` are simple: the derivative at `q^{−i}` is not `0`. -/
theorem deriv_qPochhammerInf_ne_zero (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i : ℕ) :
    deriv (fun a ↦ qPochhammerInf a q) (q ^ i)⁻¹ ≠ 0 := by
  have hqi : q ^ i ≠ 0 := pow_ne_zero _ hq0
  have hr := norm_pos_iff.mpr hq0
  set w : ℂ → ℂ := fun a ↦ qPochhammer a q i * qPochhammerInf (a * q ^ (i + 1)) q
  have he : (fun a ↦ qPochhammerInf a q) = fun a ↦ (1 - a * q ^ i) * w a :=
    funext fun a ↦ qPochhammerInf_eq_one_sub_mul_pow hq i a
  have hw : DifferentiableAt ℂ w (q ^ i)⁻¹ := by
    refine DifferentiableAt.mul ?_ ((differentiable_qPochhammerInf hq).differentiableAt.comp _
      (differentiableAt_id.mul_const _))
    simp only [qPochhammer]
    exact (Differentiable.fun_finsetProd fun k _ ↦
      (differentiable_const _).sub (differentiable_id.mul_const _)).differentiableAt
  have hd : HasDerivAt (fun a ↦ (1 - a * q ^ i) * w a)
      ((-(1 * q ^ i)) * w (q ^ i)⁻¹ + (1 - (q ^ i)⁻¹ * q ^ i) * deriv w (q ^ i)⁻¹) (q ^ i)⁻¹ :=
    (((hasDerivAt_id _).mul_const _).const_sub 1).mul hw.hasDerivAt
  rw [he, hd.deriv, inv_mul_cancel₀ hqi, sub_self, zero_mul, add_zero, one_mul]
  refine mul_ne_zero (neg_ne_zero.mpr hqi) (mul_ne_zero ?_ ?_)
  · rw [qPochhammer, prod_ne_zero_iff]
    intro j hj h
    rw [mem_range] at hj
    have h1 : q ^ j = q ^ i := by
      have := sub_eq_zero.mp h
      field_simp at this
      exact this.symm
    have := congrArg norm h1
    rw [norm_pow, norm_pow] at this
    exact (pow_lt_pow_right_of_lt_one₀ hr hq hj).ne' this
  · rw [pow_succ, ← mul_assoc, inv_mul_cancel₀ hqi, one_mul]
    exact qPochhammerInf_ne_zero q hq fun k h ↦ by
      have := congrArg norm h
      rw [norm_mul, norm_pow, norm_one, ← pow_succ'] at this
      exact (pow_lt_one₀ hr.le hq (Nat.succ_ne_zero k)).ne this

end QSeries.Analytic
