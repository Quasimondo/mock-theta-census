module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-!
# The logistic integral `∫ e^{2πas}/(1 + e^{2πs}) ds = 1/(2 sin πa)`

For `0 < a < 1`:

* `integral_Ioo_rpow_mul_one_sub_rpow`: the real Beta integral
  `∫_0^1 x^{α−1}(1 − x)^{β−1} dx = B(α, β)` for `α, β > 0`;
* `integrable_exp_mul_div_one_add_exp`, `integral_exp_mul_div_one_add_exp`:
  `s ↦ e^{2πas}/(1 + e^{2πs})` is integrable on `ℝ` with integral `1/(2 sin πa)`;
* `integrable_exp_mul_div_one_add_exp_div`, `integral_exp_mul_div_one_add_exp_div`: the scaled
  version `∫ e^{2πay/β}/(1 + e^{2πy/β}) dy = β/(2 sin πa)` for `β > 0`.

The proof substitutes the logistic map `σ(s) = e^{2πs}/(1 + e^{2πs})`, a bijection `ℝ → (0, 1)`
with `σ' = 2πσ(1 − σ)`, into the Beta integral `B(a, 1 − a) = Γ(a)Γ(1 − a) = π/sin(πa)`.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-- The real Beta integral: `∫_0^1 x^{α−1}(1 − x)^{β−1} dx = B(α, β)` for `α, β > 0`. -/
theorem integral_Ioo_rpow_mul_one_sub_rpow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ (α - 1) * (1 - x) ^ (β - 1) = ProbabilityTheory.beta α β := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal α β hα hβ, Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Ioc_eq_integral_Ioo,
    ← RCLike.re_to_complex, ← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc fun x ⟨hx1, hx2⟩ ↦ ?_
    norm_cast
    rw [← Complex.ofReal_cpow hx1.le, ← Complex.ofReal_cpow (by linarith),
      RCLike.re_to_complex, ← Complex.ofReal_mul, Complex.ofReal_re]
  have := Complex.betaIntegral_convergent (u := α) (v := β) (by simpa) (by simpa)
  rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this

/-- The logistic map `σ(s) = e^{2πs}/(1 + e^{2πs})`. -/
private def logi (s : ℝ) : ℝ := exp (2 * π * s) / (1 + exp (2 * π * s))

private lemma logi_eq (s : ℝ) : logi s = exp (2 * π * s - log (1 + exp (2 * π * s))) := by
  rw [exp_sub, exp_log (by positivity), logi]

private lemma one_sub_logi_eq (s : ℝ) : 1 - logi s = exp (-log (1 + exp (2 * π * s))) := by
  rw [exp_neg, exp_log (by positivity), logi]
  have : 0 < 1 + exp (2 * π * s) := by positivity
  field_simp
  ring

private lemma hasDerivAt_logi (s : ℝ) :
    HasDerivAt logi (2 * π * (logi s * (1 - logi s))) s := by
  have hE : HasDerivAt (fun s ↦ exp (2 * π * s)) (exp (2 * π * s) * (2 * π)) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 * π)).exp
  have h1 : 0 < 1 + exp (2 * π * s) := by positivity
  unfold logi
  convert hE.div (hE.const_add 1) h1.ne' using 1
  field_simp

private lemma strictMono_logi : StrictMono logi := by
  intro x y hxy
  unfold logi
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : exp (2 * π * x) < exp (2 * π * y) := exp_lt_exp.2 (by nlinarith [pi_pos])
  nlinarith

private lemma range_logi : logi '' univ = Ioo 0 1 := by
  ext y
  simp only [image_univ, mem_range, mem_Ioo]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨by rw [logi]; positivity, ?_⟩
    have := one_sub_logi_eq s
    have : 0 < 1 - logi s := by rw [this]; positivity
    linarith
  · rintro ⟨h0, h1⟩
    refine ⟨log (y / (1 - y)) / (2 * π), ?_⟩
    have hE : exp (2 * π * (log (y / (1 - y)) / (2 * π))) = y / (1 - y) := by
      rw [mul_div_cancel₀ _ (by positivity), exp_log (div_pos h0 (by linarith))]
    rw [logi, hE]
    have : 1 - y ≠ 0 := by linarith
    field_simp
    ring

private lemma logi_integrand (a s : ℝ) :
    |2 * π * (logi s * (1 - logi s))| • (logi s ^ (a - 1) * (1 - logi s) ^ ((1 - a) - 1)) =
      2 * π * (exp (2 * π * a * s) / (1 + exp (2 * π * s))) := by
  have hpos : 0 < 2 * π * (logi s * (1 - logi s)) := by
    rw [one_sub_logi_eq, logi_eq]; positivity
  rw [abs_of_pos hpos, smul_eq_mul, one_sub_logi_eq, logi_eq, ← exp_mul, ← exp_mul,
    div_eq_mul_inv, ← exp_log (by positivity : 0 < 1 + exp (2 * π * s)), ← exp_neg,
    log_exp]
  set L := log (1 + exp (2 * π * s))
  rw [mul_assoc, ← exp_add, ← exp_add, ← exp_add, ← exp_add]
  congr 2
  ring

private lemma beta_one_sub (a : ℝ) :
    ProbabilityTheory.beta a (1 - a) = π / sin (π * a) := by
  rw [ProbabilityTheory.beta, add_sub_cancel, Gamma_one, div_one, Gamma_mul_Gamma_one_sub]

/-- `s ↦ e^{2πas}/(1 + e^{2πs})` is integrable on `ℝ` for `0 < a < 1`. -/
theorem integrable_exp_mul_div_one_add_exp {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    Integrable (fun s : ℝ ↦ exp (2 * π * a * s) / (1 + exp (2 * π * s))) := by
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (a - 1) * (1 - x) ^ ((1 - a) - 1)) (Ioo 0 1) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_Ioo_rpow_mul_one_sub_rpow h0 (by linarith)]
    exact (ProbabilityTheory.beta_pos h0 (by linarith)).ne'
  rw [← range_logi, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ ↦ (hasDerivAt_logi x).hasDerivWithinAt) strictMono_logi.injective.injOn,
    integrableOn_univ] at hint
  simp_rw [logi_integrand] at hint
  exact (hint.const_mul (2 * π)⁻¹).congr (Filter.Eventually.of_forall fun s ↦ by
    simp only; field_simp)

/-- **The logistic integral**: `∫ e^{2πas}/(1 + e^{2πs}) ds = 1/(2 sin πa)` for `0 < a < 1`. -/
theorem integral_exp_mul_div_one_add_exp {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ∫ s : ℝ, exp (2 * π * a * s) / (1 + exp (2 * π * s)) = 1 / (2 * sin (π * a)) := by
  have h := integral_Ioo_rpow_mul_one_sub_rpow h0 (by linarith : 0 < 1 - a)
  rw [beta_one_sub a, ← range_logi, integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ (fun x _ ↦ (hasDerivAt_logi x).hasDerivWithinAt)
    strictMono_logi.injective.injOn, Measure.restrict_univ] at h
  simp_rw [logi_integrand, integral_const_mul] at h
  have hs : 0 < sin (π * a) := sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  field_simp at h ⊢
  linarith

/-- Scaled version: `y ↦ e^{2πay/β}/(1 + e^{2πy/β})` is integrable for `0 < a < 1`, `β ≠ 0`. -/
theorem integrable_exp_mul_div_one_add_exp_div {a β : ℝ} (h0 : 0 < a) (h1 : a < 1)
    (hβ : β ≠ 0) :
    Integrable (fun y : ℝ ↦ exp (2 * π * a * y / β) / (1 + exp (2 * π * y / β))) := by
  simp_rw [mul_div_assoc]
  exact (integrable_exp_mul_div_one_add_exp h0 h1).comp_div hβ

/-- **The scaled logistic integral**: `∫ e^{2πay/β}/(1 + e^{2πy/β}) dy = β/(2 sin πa)` for
`0 < a < 1` and `β > 0`. -/
theorem integral_exp_mul_div_one_add_exp_div {a β : ℝ} (h0 : 0 < a) (h1 : a < 1)
    (hβ : 0 < β) :
    ∫ y : ℝ, exp (2 * π * a * y / β) / (1 + exp (2 * π * y / β)) = β / (2 * sin (π * a)) := by
  have h := Measure.integral_comp_div (fun s : ℝ ↦ exp (2 * π * a * s) / (1 + exp (2 * π * s))) β
  rw [integral_exp_mul_div_one_add_exp h0 h1, abs_of_pos hβ, smul_eq_mul] at h
  simp_rw [mul_div_assoc]
  rw [h]
  ring

end QSeries.Analytic
