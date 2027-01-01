module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# The function `β(t) = ∫₁^∞ w^{−3/2} e^{−tw} dw`

`β` (`betaZ`) is the function in the non-holomorphic part of Zagier's weight-3/2 Eisenstein
series, `Ĥ(τ) − Σ H(N)q^N = (1/(16π√v)) Σ_{x∈ℤ} β(4πx²v) q^{−x²}`, and of the completion of
`Σ λ(n)qⁿ`. Here, for `t ≥ 0`:

* `integrableOn_betaZ`: the integrand is integrable on `(1, ∞)`;
* `betaZ_zero`: `β(0) = 2`;
* `betaZ_pos`, `betaZ_le`: `0 < β(t) ≤ 2e^{−t}`;
* `betaZ_antitoneOn`: `β` is decreasing on `[0, ∞)`.
-/

@[expose] public section

open MeasureTheory Set Real

namespace QSeries.ClassNumber

/-- The integrand `w^{−3/2} e^{−tw}`. -/
noncomputable def betaIntegrand (t w : ℝ) : ℝ := w ^ (-(3 : ℝ) / 2) * exp (-(t * w))

/-- `β(t) = ∫₁^∞ w^{−3/2} e^{−tw} dw`. -/
noncomputable def betaZ (t : ℝ) : ℝ := ∫ w in Ioi (1 : ℝ), betaIntegrand t w

lemma integrableOn_rpow_three_halves :
    IntegrableOn (fun w : ℝ ↦ w ^ (-(3 : ℝ) / 2)) (Ioi 1) :=
  integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos

lemma integral_rpow_three_halves : ∫ w in Ioi (1 : ℝ), w ^ (-(3 : ℝ) / 2) = 2 := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos]; norm_num

lemma betaIntegrand_nonneg (t : ℝ) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ betaIntegrand t w :=
  mul_nonneg (rpow_nonneg hw _) (exp_pos _).le

lemma betaIntegrand_le {t w : ℝ} (ht : 0 ≤ t) (hw : 1 ≤ w) :
    betaIntegrand t w ≤ exp (-t) * w ^ (-(3 : ℝ) / 2) := by
  rw [betaIntegrand, mul_comm]
  gcongr
  nlinarith

/-- The integrand of `β(t)` is integrable on `(1, ∞)` for `t ≥ 0`. -/
theorem integrableOn_betaZ {t : ℝ} (ht : 0 ≤ t) : IntegrableOn (betaIntegrand t) (Ioi 1) := by
  refine (integrableOn_rpow_three_halves.const_mul (exp (-t))).mono' ?_ ?_
  · refine (ContinuousOn.mul ?_ ?_).aestronglyMeasurable measurableSet_Ioi
    · exact fun w hw ↦ (continuousAt_rpow_const _ _ (Or.inl (by
        have : (1 : ℝ) < w := hw
        linarith))).continuousWithinAt
    · exact (continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun w hw ↦ ?_)
    have hw' : (1 : ℝ) ≤ w := le_of_lt hw
    rw [norm_of_nonneg (betaIntegrand_nonneg t (by linarith))]
    exact betaIntegrand_le ht hw'

/-- `β(0) = ∫₁^∞ w^{−3/2} dw = 2`. -/
theorem betaZ_zero : betaZ 0 = 2 := by
  simp [betaZ, betaIntegrand, integral_rpow_three_halves]

/-- `β(t) ≤ 2e^{−t}` for `t ≥ 0`. -/
theorem betaZ_le {t : ℝ} (ht : 0 ≤ t) : betaZ t ≤ 2 * exp (-t) := by
  rw [betaZ, ← integral_rpow_three_halves, mul_comm, ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_betaZ ht)
    (integrableOn_rpow_three_halves.const_mul _) measurableSet_Ioi fun w hw ↦ ?_
  rw [mul_comm (exp (-t))]
  have := betaIntegrand_le ht (le_of_lt hw)
  linarith [mul_comm (exp (-t)) (w ^ (-(3 : ℝ) / 2))]

/-- `β(t) > 0` for `t ≥ 0`. -/
theorem betaZ_pos {t : ℝ} (ht : 0 ≤ t) : 0 < betaZ t := by
  rw [betaZ, setIntegral_pos_iff_support_of_nonneg_ae _ (integrableOn_betaZ ht)]
  · have hsup : Ioi (1 : ℝ) ⊆ Function.support (betaIntegrand t) := fun w hw ↦ by
      have : (0 : ℝ) < w := lt_trans one_pos hw
      exact (mul_pos (rpow_pos_of_pos this _) (exp_pos _)).ne'
    rw [inter_eq_right.mpr hsup]
    simp
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun w hw ↦ ?_)
    exact betaIntegrand_nonneg t (le_of_lt (lt_trans one_pos hw))

/-- `β` is decreasing on `[0, ∞)`. -/
theorem betaZ_antitoneOn : AntitoneOn betaZ (Ici 0) := by
  intro s hs t ht hst
  refine setIntegral_mono_on (integrableOn_betaZ ht) (integrableOn_betaZ hs) measurableSet_Ioi
    fun w hw ↦ ?_
  have hw0 : (0 : ℝ) ≤ w := le_of_lt (lt_trans one_pos hw)
  unfold betaIntegrand
  gcongr

end QSeries.ClassNumber
