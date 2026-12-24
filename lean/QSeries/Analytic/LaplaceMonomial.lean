module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# The Laplace transform of a monomial with a complex parameter

For `Re ξ > 0`: `∫₀^∞ x^k e^{−ξx} dx = k!/ξ^{k+1}` (`integral_pow_mul_cexp_neg_Ioi`), with the
integrability (`integrableOn_pow_mul_cexp_neg_Ioi`). Induction on `k` by the fundamental theorem
of calculus for `−x^{k+1}e^{−ξx}/ξ`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace QSeries.Analytic

/-- `x^k e^{−ξx}` is integrable on `(0, ∞)` for `Re ξ > 0`. -/
theorem integrableOn_pow_mul_cexp_neg_Ioi {ξ : ℂ} (hξ : 0 < ξ.re) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ k * cexp (-ξ * x)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := k) (p := 1) (b := ξ.re)
    (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith) one_pos hξ
  have hc : Continuous fun x : ℝ ↦ (x : ℂ) ^ k * cexp (-ξ * x) := by fun_prop
  refine Integrable.mono' h hc.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x (hx : 0 < x) ↦ ?_))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.norm_exp,
    Real.rpow_natCast, Real.rpow_one]
  simp [mul_comm]

/-- `∫₀^∞ x^k e^{−ξx} dx = k!/ξ^{k+1}` for `Re ξ > 0`. -/
theorem integral_pow_mul_cexp_neg_Ioi {ξ : ℂ} (hξ : 0 < ξ.re) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ k * cexp (-ξ * x) = k.factorial / ξ ^ (k + 1) := by
  have hξ0 : ξ ≠ 0 := fun h ↦ by simp [h] at hξ
  induction k with
  | zero =>
    have h := integral_exp_mul_complex_Ioi (a := -ξ) (by simpa using hξ) 0
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    rw [h]; simp [neg_div_neg_eq]
  | succ k ih =>
    set f : ℝ → ℂ := fun x ↦ -((x : ℂ) ^ (k + 1) * cexp (-ξ * x)) / ξ with hf
    set f' : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (k + 1) * cexp (-ξ * x) -
      ((k + 1 : ℂ) / ξ) * ((x : ℂ) ^ k * cexp (-ξ * x)) with hf'
    have hd : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (k + 1)) ((k + 1 : ℕ) * (x : ℂ) ^ k) x := by
        simpa using (hasDerivAt_pow (k + 1) (x : ℂ)).comp_ofReal
      have h2 : HasDerivAt (fun x : ℝ ↦ cexp (-ξ * x)) (cexp (-ξ * x) * (-ξ)) x := by
        have := ((hasDerivAt_id (x : ℂ)).const_mul (-ξ)).cexp.comp_ofReal
        simpa using this
      have := ((h1.mul h2).neg).div_const ξ
      convert this using 1
      simp only [hf']
      push_cast
      field_simp
      ring
    have hint : IntegrableOn f' (Ioi 0) :=
      (integrableOn_pow_mul_cexp_neg_Ioi hξ (k + 1)).sub
        ((integrableOn_pow_mul_cexp_neg_Ioi hξ k).const_mul _)
    have hlim : Tendsto f atTop (𝓝 0) := by
      set κ := ξ.re
      have t := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).comp
        (tendsto_id.const_mul_atTop hξ)
      have t2 := (t.const_mul (1 / (κ ^ (k + 1) * ‖ξ‖))).congr' (f₁ := fun x : ℝ ↦
        1 / (κ ^ (k + 1) * ‖ξ‖) * ((κ * x) ^ (k + 1) * Real.exp (-(κ * x)))) (by
          filter_upwards with x; rfl)
      rw [mul_zero] at t2
      refine squeeze_zero_norm' ?_ t2
      filter_upwards [eventually_ge_atTop 0] with x hx
      simp only [hf, norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hx, Complex.norm_exp]
      have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ0
      have e : (-ξ * (x : ℂ)).re = -(κ * x) := by simp [κ]
      rw [e, mul_pow]
      field_simp
      rfl
    have hmain := integral_Ioi_of_hasDerivAt_of_tendsto (f := f) (f' := f') (a := 0) (m := 0)
      (hd 0).continuousAt.continuousWithinAt (fun x _ ↦ hd x) hint hlim
    have hf0 : f 0 = 0 := by simp [hf]
    rw [hf0, sub_zero, integral_sub (integrableOn_pow_mul_cexp_neg_Ioi hξ (k + 1))
      ((integrableOn_pow_mul_cexp_neg_Ioi hξ k).const_mul _), integral_const_mul, ih,
      sub_eq_zero] at hmain
    rw [hmain, Nat.factorial_succ]
    push_cast
    field_simp
    ring

end QSeries.Analytic
