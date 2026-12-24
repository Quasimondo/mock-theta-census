module

public import QSeries.AppellLerch.MordellInt
public import QSeries.Analytic.SechFourier
import Mathlib.Tactic

/-!
# The Mordell integrals `L_a(α)` for large `|α|`

For `|a| < 1` and `Re α > 0`, with the turned ray of `mordellInt_eq_inv_ray`,

  `α·L_a(α) = ∫₀^∞ e^{−3y²/(2α)}·K_a(y) dy`,
  `K_a(y) = [cosh((a + ½)y) + cosh((a − ½)y)]/cosh(3y/2) > 0`   (`mul_mordellInt_eq`),

and `∫₀^∞ K_a = C_a = (π/3)[sec((2a + 1)π/6) + sec((2a − 1)π/6)]` (`integral_mordellKerR`, from
`QSeries.Analytic.integral_Ioi_cosh_div_cosh`). Since `|e^{−3y²/(2α)}| ≤ 1` on the new ray:

* `norm_mul_mordellInt_le`: `|α·L_a(α)| ≤ C_a`;
* `tendsto_mul_mordellInt`: `α·L_a(α) → C_a` as `|α| → ∞` with `Re α > 0` (dominated
  convergence).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace QSeries.AppellLerch

open QSeries.Analytic

/-- The real kernel `K_a(y) = [cosh((a + ½)y) + cosh((a − ½)y)]/cosh(3y/2)`. -/
def mordellKerR (a y : ℝ) : ℝ :=
  (Real.cosh ((a + 1 / 2) * y) + Real.cosh ((a - 1 / 2) * y)) / Real.cosh (3 / 2 * y)

/-- The constant `C_a = (π/3)[sec((2a + 1)π/6) + sec((2a − 1)π/6)]`. -/
def mordellC (a : ℝ) : ℝ :=
  π / 3 * (1 / Real.cos ((2 * a + 1) * π / 6) + 1 / Real.cos ((2 * a - 1) * π / 6))

lemma mordellKerR_pos (a y : ℝ) : 0 < mordellKerR a y := by
  unfold mordellKerR; positivity

/-- On the real line `2cosh(ay)/(2cosh y − 1) = K_a(y)`. -/
lemma mordellKer_ofReal (a y : ℝ) : mordellKer a (y : ℂ) = (mordellKerR a y : ℂ) := by
  have h := mordellKer_cross a (y : ℂ)
  have h1 : (2 * Complex.cosh (y : ℂ) - 1) ≠ 0 := by
    rw [← Complex.ofReal_cosh]
    have : (1 : ℝ) ≤ Real.cosh y := Real.one_le_cosh y
    exact_mod_cast (show (2 * Real.cosh y - 1 : ℝ) ≠ 0 by linarith)
  have h2 : Complex.cosh (3 * ((y : ℂ) / 2)) ≠ 0 := by
    rw [show (3 : ℂ) * ((y : ℂ) / 2) = ((3 / 2 * y : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cosh]
    exact_mod_cast (Real.cosh_pos _).ne'
  rw [mordellKer, mordellKerR, div_eq_iff h1]
  push_cast
  rw [show (3 / 2 : ℂ) * y = 3 * ((y : ℂ) / 2) by ring, div_mul_eq_mul_div, eq_div_iff h2]
  linear_combination -h

lemma abs_add_half_lt {a : ℝ} (ha : |a| < 1) : |a + 1 / 2| < 3 / 2 := by
  rw [abs_lt] at ha ⊢; constructor <;> linarith

lemma abs_sub_half_lt {a : ℝ} (ha : |a| < 1) : |a - 1 / 2| < 3 / 2 := by
  rw [abs_lt] at ha ⊢; constructor <;> linarith

/-- `K_a` is integrable on `ℝ` for `|a| < 1`. -/
lemma integrable_mordellKerR {a : ℝ} (ha : |a| < 1) : Integrable (mordellKerR a) := by
  have h1 := integrable_cosh_mul_div_cosh_mul (by norm_num : (0 : ℝ) < 3 / 2) (abs_add_half_lt ha)
  have h2 := integrable_cosh_mul_div_cosh_mul (by norm_num : (0 : ℝ) < 3 / 2) (abs_sub_half_lt ha)
  refine (h1.add h2).congr (Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.add_apply, mordellKerR]
  ring

/-- `∫₀^∞ K_a(y) dy = C_a` for `|a| < 1`. -/
theorem integral_mordellKerR {a : ℝ} (ha : |a| < 1) :
    ∫ y in Ioi (0 : ℝ), mordellKerR a y = mordellC a := by
  have h1 := integrable_cosh_mul_div_cosh_mul (by norm_num : (0 : ℝ) < 3 / 2) (abs_add_half_lt ha)
  have h2 := integrable_cosh_mul_div_cosh_mul (by norm_num : (0 : ℝ) < 3 / 2) (abs_sub_half_lt ha)
  have e : (fun y ↦ mordellKerR a y) = fun y ↦
      Real.cosh ((a + 1 / 2) * y) / Real.cosh (3 / 2 * y) +
        Real.cosh ((a - 1 / 2) * y) / Real.cosh (3 / 2 * y) := by
    funext y; simp only [mordellKerR]; ring
  rw [e, integral_add h1.integrableOn h2.integrableOn,
    integral_Ioi_cosh_div_cosh (by norm_num) (abs_add_half_lt ha),
    integral_Ioi_cosh_div_cosh (by norm_num) (abs_sub_half_lt ha), mordellC]
  rw [show π * (a + 1 / 2) / (2 * (3 / 2)) = (2 * a + 1) * π / 6 by ring,
    show π * (a - 1 / 2) / (2 * (3 / 2)) = (2 * a - 1) * π / 6 by ring]
  ring

/-- The turned ray: `α·L_a(α) = ∫₀^∞ e^{−3y²/(2α)}·K_a(y) dy`. -/
theorem mul_mordellInt_eq {a : ℝ} (ha : |a| ≤ 1) {α : ℂ} (hα : 0 < α.re) :
    α * mordellInt a α =
      ∫ y in Ioi (0 : ℝ), cexp (-(3 * (y : ℂ) ^ 2 / (2 * α))) * (mordellKerR a y : ℂ) := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  rw [mordellInt_eq_inv_ray ha hα, ← mul_assoc, mul_inv_cancel₀ hα0, one_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only
  rw [mordellKer_ofReal]
  congr 2
  field_simp

lemma norm_cexp_turned_le {α : ℂ} (hα : 0 < α.re) (y : ℝ) :
    ‖cexp (-(3 * (y : ℂ) ^ 2 / (2 * α)))‖ ≤ 1 := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have e : -(3 * (y : ℂ) ^ 2 / (2 * α)) = ((-(3 * y ^ 2 / 2) : ℝ) : ℂ) * α⁻¹ := by
    push_cast; field_simp
  rw [e, Complex.re_ofReal_mul, Complex.inv_re]
  have : 0 ≤ α.re / normSq α := div_nonneg hα.le (normSq_nonneg _)
  have : 0 ≤ 3 * y ^ 2 / 2 := by positivity
  nlinarith

/-- `|α·L_a(α)| ≤ C_a` for `|a| < 1`, `Re α > 0`. -/
theorem norm_mul_mordellInt_le {a : ℝ} (ha : |a| < 1) {α : ℂ} (hα : 0 < α.re) :
    ‖α * mordellInt a α‖ ≤ mordellC a := by
  rw [mul_mordellInt_eq ha.le hα, ← integral_mordellKerR ha]
  refine norm_integral_le_of_norm_le (integrable_mordellKerR ha).integrableOn
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mordellKerR_pos a y).le]
  exact mul_le_of_le_one_left (mordellKerR_pos a y).le (norm_cexp_turned_le hα y)

/-- `α·L_a(α) → C_a` as `|α| → ∞` with `Re α > 0`, for `|a| < 1`. -/
theorem tendsto_mul_mordellInt {a : ℝ} (ha : |a| < 1) :
    Tendsto (fun α : ℂ ↦ α * mordellInt a α)
      (comap (‖·‖) atTop ⊓ 𝓟 {α : ℂ | 0 < α.re}) (𝓝 (mordellC a : ℂ)) := by
  set F := comap (‖·‖) atTop ⊓ 𝓟 {α : ℂ | 0 < α.re}
  have hpos : ∀ᶠ α in F, 0 < α.re := inf_le_right (a := comap (‖·‖) atTop) (mem_principal_self _)
  have hinv : Tendsto (fun α : ℂ ↦ α⁻¹) F (𝓝 0) := by
    refine (tendsto_inv₀_cobounded.mono_left ?_)
    rw [← comap_norm_atTop]; exact inf_le_left
  have hlim : Tendsto (fun α : ℂ ↦ ∫ y in Ioi (0 : ℝ),
      cexp (-(3 * (y : ℂ) ^ 2 / (2 * α))) * (mordellKerR a y : ℂ)) F
      (𝓝 (∫ y in Ioi (0 : ℝ), (1 : ℂ) * (mordellKerR a y : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ mordellKerR a y) ?_ ?_
      (integrable_mordellKerR ha).integrableOn ?_
    · refine Eventually.of_forall fun α ↦ ?_
      refine Continuous.aestronglyMeasurable ?_
      have : Continuous fun y : ℝ ↦ mordellKerR a y := by
        unfold mordellKerR
        exact Continuous.div (by fun_prop) (by fun_prop) fun y ↦ (Real.cosh_pos _).ne'
      fun_prop
    · filter_upwards [hpos] with α hα
      refine Eventually.of_forall fun y ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mordellKerR_pos a y).le]
      exact mul_le_of_le_one_left (mordellKerR_pos a y).le (norm_cexp_turned_le hα y)
    · refine Eventually.of_forall fun y ↦ ?_
      have e : ∀ α : ℂ, -(3 * (y : ℂ) ^ 2 / (2 * α)) = -(3 * (y : ℂ) ^ 2 / 2) * α⁻¹ := by
        intro α; rw [div_mul_eq_div_div, div_eq_mul_inv _ α]; ring
      simp_rw [e]
      have h0 : Tendsto (fun α : ℂ ↦ cexp (-(3 * (y : ℂ) ^ 2 / 2) * α⁻¹)) F (𝓝 (cexp 0)) := by
        refine (Complex.continuous_exp.tendsto _).comp ?_
        simpa using hinv.const_mul (-(3 * (y : ℂ) ^ 2 / 2))
      rw [Complex.exp_zero] at h0
      exact h0.mul_const _
  have hval : ∫ y in Ioi (0 : ℝ), (1 : ℂ) * (mordellKerR a y : ℂ) = (mordellC a : ℂ) := by
    simp_rw [one_mul]
    rw [integral_complex_ofReal, integral_mordellKerR ha]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hpos] with α hα
  exact (mul_mordellInt_eq ha.le hα).symm

end QSeries.AppellLerch
