module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic

/-!
# The residue of an absolutely convergent Laurent series on a circle `|z| = R`

If `f(z) = Σ_i c_i z^{e_i}` on `|z| = R` (`R > 0`, any countable index set, integer
exponents) with `Σ‖c_i‖R^{e_i} < ∞`, then `∮_{|z|=R} f = 2πi·Σ_{e_i = −1} c_i`
(`hasSum_circleIntegral_of_laurent_radius`). This generalises
`QSeries.Analytic.hasSum_circleIntegral_of_laurent` (the unit circle) to any radius.
-/

@[expose] public section

open Complex Set Filter
open scoped Real

namespace QSeries.Analytic

/-- **Residue from a Laurent expansion on the circle `|z| = R`.** -/
theorem hasSum_circleIntegral_of_laurent_radius {ι : Type*} [Countable ι] {c : ι → ℂ}
    {e : ι → ℤ} {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hc : Summable fun i ↦ ‖c i‖ * R ^ e i)
    (hf : ∀ z : ℂ, ‖z‖ = R → HasSum (fun i ↦ c i * z ^ e i) (f z)) :
    HasSum (fun i ↦ if e i = -1 then 2 * π * I * c i else 0) (∮ z in C(0, R), f z) := by
  have hc0 : ∀ θ, circleMap 0 R θ ≠ 0 := fun θ h0 ↦ by
    have := norm_circleMap_zero R θ; rw [h0, norm_zero, abs_of_pos hR] at this; linarith
  set F : ι → C(ℝ, ℂ) := fun i ↦ ⟨fun θ ↦ deriv (circleMap 0 R) θ •
      (c i * circleMap 0 R θ ^ e i), by
    simp only [deriv_circleMap, smul_eq_mul]
    exact ((continuous_circleMap 0 R).mul continuous_const).mul (continuous_const.mul
      ((continuous_circleMap 0 R).zpow₀ _ fun θ ↦ Or.inl (hc0 θ)))⟩
  have hb : ∀ i θ, ‖F i θ‖ = R * (‖c i‖ * R ^ e i) := fun i θ ↦ by
    simp [F, norm_zpow, norm_circleMap_zero, abs_of_pos hR]
  have hsum : Summable fun i ↦
      ‖(F i).restrict (⟨uIcc 0 (2 * π), isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ :=
    (hc.mul_left R).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦
      (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ (hb i x).le
  have hI := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hsum
  have hRe : ∫ θ in (0 : ℝ)..2 * π, ∑' i, F i θ = ∮ z in C(0, R), f z := by
    rw [circleIntegral]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [F, ContinuousMap.coe_mk]
    rw [tsum_const_smul'' (deriv (circleMap 0 R) θ),
      (hf _ (by rw [norm_circleMap_zero, abs_of_pos hR])).tsum_eq]
  have hL : ∀ i, ∫ θ in (0 : ℝ)..2 * π, F i θ = if e i = -1 then 2 * π * I * c i else 0 := by
    intro i
    have h : ∫ θ in (0 : ℝ)..2 * π, F i θ = ∮ z in C(0, R), c i * (z - 0) ^ e i := by
      simp only [circleIntegral, F, ContinuousMap.coe_mk, sub_zero]
    rw [h, circleIntegral.integral_const_mul]
    split_ifs with hi
    · simp only [hi, zpow_neg_one]
      rw [circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hR)]
      ring
    · rw [circleIntegral.integral_sub_zpow_of_ne hi, mul_zero]
  rw [hRe] at hI
  exact hI.congr_fun fun i ↦ (hL i).symm

end QSeries.Analytic
