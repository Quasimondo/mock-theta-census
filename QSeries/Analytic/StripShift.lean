module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import QSeries.Analytic.Faddeev
import Mathlib.Tactic

/-!
# Shifting a horizontal line of integration across a strip

* `integral_horizontal_eq`: if `f` is holomorphic on the closed strip `c₁ ≤ Im z ≤ c₂` (or
  `c₂ ≤ Im z ≤ c₁`) and `‖f(t + is)‖ ≤ Ce^{−κ|t|}` there (`κ > 0`), then
  `∫_ℝ f(t + ic₁) dt = ∫_ℝ f(t + ic₂) dt`. Cauchy's theorem on the rectangles
  `[−R, R] × [c₁, c₂]` (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`), and
  `R → ∞`: the vertical sides are `O(e^{−κR})`.
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

lemma integrable_horizontal_of_bound {f : ℂ → ℂ} {c C κ : ℝ} (hκ : 0 < κ)
    (hc : Continuous fun t : ℝ ↦ f (t + c * I))
    (hb : ∀ t : ℝ, ‖f (t + c * I)‖ ≤ C * Real.exp (-(κ * |t|))) :
    Integrable fun t : ℝ ↦ f (t + c * I) :=
  ((integrable_exp_neg_mul_abs hκ).const_mul C).mono' hc.aestronglyMeasurable
    (Eventually.of_forall hb)

/-- **Shifting a horizontal line across a strip**: if `f` is holomorphic on the closed strip
between `Im z = c₁` and `Im z = c₂` and `‖f(t + is)‖ ≤ Ce^{−κ|t|}` there, `κ > 0`, then
`∫ f(t + ic₁) dt = ∫ f(t + ic₂) dt`. -/
theorem integral_horizontal_eq {f : ℂ → ℂ} {c₁ c₂ C κ : ℝ}
    (hd : ∀ z : ℂ, z.im ∈ [[c₁, c₂]] → DifferentiableAt ℂ f z) (hκ : 0 < κ)
    (hb : ∀ t : ℝ, ∀ s ∈ [[c₁, c₂]], ‖f (t + s * I)‖ ≤ C * Real.exp (-(κ * |t|))) :
    ∫ t : ℝ, f (t + c₁ * I) = ∫ t : ℝ, f (t + c₂ * I) := by
  have hcont : ∀ s ∈ [[c₁, c₂]], Continuous fun t : ℝ ↦ f (t + s * I) := fun s hs ↦
    continuous_iff_continuousAt.2 fun t ↦ (hd _ (by simpa using hs)).continuousAt.comp
      (f := fun t : ℝ ↦ (t : ℂ) + s * I) (by fun_prop)
  have hi1 := integrable_horizontal_of_bound hκ (hcont c₁ left_mem_uIcc)
    fun t ↦ hb t c₁ left_mem_uIcc
  have hi2 := integrable_horizontal_of_bound hκ (hcont c₂ right_mem_uIcc)
    fun t ↦ hb t c₂ right_mem_uIcc
  -- the rectangle identity for every `R`
  have hrect : ∀ R : ℝ, (∫ x in (-R)..R, f (x + c₁ * I)) - (∫ x in (-R)..R, f (x + c₂ * I)) +
      I • (∫ y in c₁..c₂, f (R + y * I)) - I • (∫ y in c₁..c₂, f ((-R : ℝ) + y * I)) = 0 := by
    intro R
    have h := integral_boundary_rect_eq_zero_of_differentiableOn f ((-R : ℝ) + c₁ * I)
      (R + c₂ * I) (fun z hz ↦ (hd z ?_).differentiableWithinAt)
    · simpa using h
    · have := hz.2
      simpa using this
  -- the vertical sides tend to `0`
  have hvert : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      Tendsto (fun R : ℝ ↦ ∫ y in c₁..c₂, f ((σ * R : ℝ) + y * I)) atTop (𝓝 0) := by
    intro σ hσ
    have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have hle : ∀ R : ℝ, ‖∫ y in c₁..c₂, f ((σ * R : ℝ) + y * I)‖ ≤
        C * Real.exp (-(κ * |R|)) * |c₂ - c₁| := by
      intro R
      refine norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      have := hb (σ * R) y (uIoc_subset_uIcc hy)
      rwa [abs_mul, hσa, one_mul] at this
    have ht : Tendsto (fun R : ℝ ↦ C * Real.exp (-(κ * |R|)) * |c₂ - c₁|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ Real.exp (-(κ * |R|))) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        refine tendsto_neg_atTop_atBot.comp ?_
        exact (tendsto_abs_atTop_atTop.comp tendsto_id).const_mul_atTop hκ
      simpa using (h1.const_mul C).mul_const |c₂ - c₁|
    exact squeeze_zero_norm hle ht
  have hA : Tendsto (fun R : ℝ ↦ (∫ x in (-R)..R, f (x + c₁ * I)) -
      (∫ x in (-R)..R, f (x + c₂ * I)) + I • (∫ y in c₁..c₂, f ((1 * R : ℝ) + y * I)) -
      I • (∫ y in c₁..c₂, f ((-1 * R : ℝ) + y * I))) atTop
      (𝓝 ((∫ t : ℝ, f (t + c₁ * I)) - (∫ t : ℝ, f (t + c₂ * I)) + I • 0 - I • 0)) := by
    refine (((intervalIntegral_tendsto_integral hi1 tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hi2 tendsto_neg_atTop_atBot tendsto_id)).add
      ((hvert 1 (Or.inl rfl)).const_smul I)).sub ((hvert (-1) (Or.inr rfl)).const_smul I)
  have h0 : (∫ t : ℝ, f (t + c₁ * I)) - (∫ t : ℝ, f (t + c₂ * I)) + I • (0 : ℂ) - I • 0 = 0 := by
    refine tendsto_nhds_unique hA (tendsto_const_nhds.congr fun R ↦ ?_)
    rw [← hrect R]
    simp only [one_mul, neg_mul, ofReal_neg]
  simpa [sub_eq_zero] using h0

end QSeries.Analytic
