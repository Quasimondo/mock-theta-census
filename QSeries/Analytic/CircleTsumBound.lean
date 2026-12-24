module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Termwise circle integrals of a uniformly dominated series

If `F(z) = Σ_i f_i(z)` on the circle `|z − c| = R`, each `f_i` is continuous there and
`‖f_i(z)‖ ≤ M_i` with `Σ M_i < ∞` (Weierstrass' test), then
`∮ F = Σ_i ∮ f_i` (`hasSum_circleIntegral_of_bound`).
-/

@[expose] public section

open Complex Set Metric MeasureTheory
open scoped Real

namespace QSeries.Analytic

/-- **Termwise integration on a circle** under a summable uniform bound. -/
theorem hasSum_circleIntegral_of_bound {ι : Type*} [Countable ι] {f : ι → ℂ → ℂ} {F : ℂ → ℂ}
    {c : ℂ} {R : ℝ} (hR : 0 ≤ R) {M : ι → ℝ} (hf : ∀ i, ContinuousOn (f i) (sphere c R))
    (hM : ∀ i, ∀ z ∈ sphere c R, ‖f i z‖ ≤ M i) (hs : Summable M)
    (hF : ∀ z ∈ sphere c R, HasSum (fun i ↦ f i z) (F z)) :
    HasSum (fun i ↦ ∮ z in C(c, R), f i z) (∮ z in C(c, R), F z) := by
  simp only [circleIntegral]
  have hmem : ∀ θ, circleMap c R θ ∈ sphere c R := circleMap_mem_sphere c hR
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ ↦ R * M i)
    (fun i ↦ ?_) (fun i ↦ ?_) ?_ intervalIntegrable_const ?_
  · refine Continuous.aestronglyMeasurable ?_
    simp only [deriv_circleMap]
    exact ((continuous_circleMap 0 R).mul continuous_const).smul
      ((hf i).comp_continuous (continuous_circleMap c R) hmem)
  · refine ae_of_all _ fun θ _ ↦ ?_
    rw [deriv_circleMap, norm_smul, norm_mul, norm_I, mul_one, norm_circleMap_zero,
      abs_of_nonneg hR]
    exact mul_le_mul_of_nonneg_left (hM i _ (hmem θ)) hR
  · exact ae_of_all _ fun _ _ ↦ hs.mul_left R
  · exact ae_of_all _ fun θ _ ↦ (hF _ (hmem θ)).const_smul _

end QSeries.Analytic
