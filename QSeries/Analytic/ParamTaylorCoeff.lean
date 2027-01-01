module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import QSeries.Analytic.ParamHolo
public import QSeries.Analytic.TaylorCoeffZero
import Mathlib.Tactic

/-!
# Taylor coefficients of a holomorphic family depend holomorphically on the parameter

* `differentiableOn_taylorCoeff_param`: if `(a, x) ↦ f a x` is holomorphic on an open
  `S ⊆ ℂ × ℂ` and `(a, 0) ∈ S` for `a ∈ U`, then `a ↦ (f a)⁽ᵏ⁾(0)/k!` is holomorphic on `U`
  (Cauchy's integral formula on a small circle and holomorphy of parametric integrals).
-/

@[expose] public section

namespace QSeries.Analytic

open Metric Set Filter Topology MeasureTheory Complex
open scoped Real

noncomputable section

/-- **Holomorphic dependence of Taylor coefficients on a parameter.** -/
theorem differentiableOn_taylorCoeff_param {f : ℂ → ℂ → ℂ} {S : Set (ℂ × ℂ)} (hS : IsOpen S)
    (hf : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ f p.1 p.2) S) {U : Set ℂ}
    (hU : ∀ a ∈ U, (a, (0 : ℂ)) ∈ S) (k : ℕ) :
    DifferentiableOn ℂ (fun a ↦ taylorCoeff (f a) k) U := by
  intro a₀ ha₀
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 hS _ (hU a₀ ha₀)
  rw [← ball_prod_same] at hεS
  set ρ := ε / 2
  have hρ : 0 < ρ := by positivity
  have hρε : ρ < ε := by simp only [ρ]; linarith
  -- holomorphy in each variable
  have hfx : ∀ a ∈ ball a₀ ε, DifferentiableOn ℂ (f a) (ball 0 ε) := fun a ha ↦
    hf.comp (f := fun x : ℂ ↦ (a, x)) (by fun_prop) fun x hx ↦ hεS ⟨ha, hx⟩
  have hfa : ∀ x ∈ ball (0 : ℂ) ε, DifferentiableOn ℂ (fun a ↦ f a x) (ball a₀ ε) := fun x hx ↦
    hf.comp (f := fun a : ℂ ↦ (a, x)) (by fun_prop) fun a ha ↦ hεS ⟨ha, hx⟩
  have hcb : closedBall (0 : ℂ) ρ ⊆ ball 0 ε := closedBall_subset_ball hρε
  have hcircle : ∀ θ : ℝ, circleMap 0 ρ θ ∈ ball (0 : ℂ) ε := fun θ ↦
    hcb (sphere_subset_closedBall (circleMap_mem_sphere 0 hρ.le θ))
  -- the Cauchy formula
  set g : ℂ → ℂ := fun a ↦ ∮ z in C(0, ρ), (1 / (z - 0) ^ (k + 1)) • f a z
  have hcf : ∀ a ∈ ball a₀ ε, taylorCoeff (f a) k = (2 * π * I)⁻¹ * g a := by
    intro a ha
    have h := Complex.circleIntegral_one_div_sub_center_pow_smul_of_differentiable_on_off_countable
      (s := ∅) hρ k countable_empty ((hfx a ha).continuousOn.mono hcb)
      fun z hz ↦ (hfx a ha).differentiableAt (isOpen_ball.mem_nhds (hcb (ball_subset_closedBall
        hz.1)))
    simp only [taylorCoeff, g]
    rw [h, smul_eq_mul]
    have h1 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have h2 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    field_simp
  -- holomorphy of `g` on `B(a₀, ρ)`
  set F : ℂ → ℝ → ℂ := fun a θ ↦
    deriv (circleMap 0 ρ) θ • ((1 / (circleMap 0 ρ θ - 0) ^ (k + 1)) • f a (circleMap 0 ρ θ))
  have hgF : ∀ a, g a = ∫ θ, F a θ ∂(volume.restrict (Ioc 0 (2 * π))) := fun a ↦ by
    simp only [g, circleIntegral, F]
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hK : IsCompact (closedBall a₀ ρ ×ˢ sphere (0 : ℂ) ρ) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hKS : closedBall a₀ ρ ×ˢ sphere (0 : ℂ) ρ ⊆ S := fun p hp ↦
    hεS ⟨closedBall_subset_ball hρε hp.1, hcb (sphere_subset_closedBall hp.2)⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKS)
  have hgd : DifferentiableOn ℂ g (ball a₀ ρ) := by
    have hd : DifferentiableOn ℂ (fun a ↦ ∫ θ, F a θ ∂(volume.restrict (Ioc 0 (2 * π))))
        (ball a₀ ρ) := by
      refine differentiableOn_integral_of_locally_bounded_complex isOpen_ball ?_ ?_ ?_
      · intro a ha
        refine Continuous.aestronglyMeasurable ?_
        have hc : Continuous fun θ ↦ f a (circleMap 0 ρ θ) :=
          (hfx a (ball_subset_ball hρε.le ha)).continuousOn.comp_continuous
            (continuous_circleMap 0 ρ) hcircle
        have h1 : Continuous fun θ ↦ (1 / (circleMap 0 ρ θ - 0) ^ (k + 1)) := by
          refine continuous_const.div ((continuous_circleMap 0 ρ).sub continuous_const |>.pow _)
            fun θ ↦ ?_
          simp [circleMap_ne_center hρ.ne']
        have h2 : Continuous fun θ ↦ deriv (circleMap 0 ρ) θ := by
          simp only [deriv_circleMap]; fun_prop
        exact h2.smul (h1.smul hc)
      · intro θ
        simp only [F, smul_eq_mul]
        have := (hfa _ (hcircle θ)).mono (ball_subset_ball hρε.le)
        exact (this.const_mul _).const_mul _
      · intro a ha
        obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 isOpen_ball a ha
        refine ⟨r, hr, fun _ ↦ ρ * (1 / ρ ^ (k + 1)) * B, integrable_const _, fun y hy θ ↦ ?_⟩
        have e : ‖F y θ‖ = ρ * (1 / ρ ^ (k + 1)) * ‖f y (circleMap 0 ρ θ)‖ := by
          simp only [F, deriv_circleMap, norm_smul, norm_mul, norm_circleMap_zero, norm_I,
            sub_zero, norm_div, norm_one, norm_pow, abs_of_pos hρ, mul_one]
          ring
        rw [e]
        have hyB := hB (y, circleMap 0 ρ θ)
          ⟨ball_subset_closedBall (hrb hy), circleMap_mem_sphere 0 hρ.le θ⟩
        exact mul_le_mul_of_nonneg_left hyB (by positivity)
    exact hd.congr fun a _ ↦ hgF a
  have hev : (fun a ↦ taylorCoeff (f a) k) =ᶠ[𝓝 a₀] fun a ↦ (2 * π * I)⁻¹ * g a := by
    filter_upwards [ball_mem_nhds a₀ hε] with a ha using hcf a ha
  exact ((hgd.const_mul _).differentiableAt (ball_mem_nhds a₀ hρ)).congr_of_eventuallyEq
    hev |>.differentiableWithinAt

end

end QSeries.Analytic
