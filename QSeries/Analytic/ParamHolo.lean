module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import QSeries.Analytic.TsumHolo
import Mathlib.Tactic

/-!
# Holomorphy of parametric integrals

For `E` a finite-dimensional normed space over `ℂ` (for example `ℂ` or `ℂ × ℂ`) and a measure
space `(α, μ)`:

* `aestronglyMeasurable_fderiv_of_differentiableOn`: if each `F z` is a.e. strongly measurable
  and each `F · t` is holomorphic on the open set `U`, then `t ↦ D(F · t)(z₀)` is a.e. strongly
  measurable for `z₀ ∈ U` (directional derivatives are limits of difference quotients, and the
  derivative is recovered from its values on a basis);
* `differentiableOn_integral_of_locally_bounded`: a parametric integral `∫ F z t dμ(t)` of
  holomorphic functions with an integrable bound on a ball around each point of `U` is
  holomorphic on `U`;
* `differentiableOn_integral_of_locally_bounded_complex`: the special case `E = ℂ`.

The proof bounds the derivatives on a smaller ball by Cauchy's estimate
`norm_fderiv_le_of_ball` and applies `hasFDerivAt_integral_of_dominated_of_fderiv_le`.
-/

@[expose] public section

namespace QSeries.Analytic

open Metric Set Filter Topology MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Directional derivatives of a parametric family are a.e. strongly measurable in the
parameter. -/
theorem aestronglyMeasurable_fderiv_apply_of_differentiableOn {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : E → α → ℂ} {U : Set E} (hU : IsOpen U)
    (hmeas : ∀ z ∈ U, AEStronglyMeasurable (F z) μ)
    (hd : ∀ t, DifferentiableOn ℂ (fun z ↦ F z t) U) {z₀ : E} (hz₀ : z₀ ∈ U) (v : E) :
    AEStronglyMeasurable (fun t ↦ fderiv ℂ (fun z ↦ F z t) z₀ v) μ := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  set δ : ℝ := ε / (2 * (‖v‖ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set c : ℕ → ℂ := fun n ↦ (δ : ℂ) * (1 / ((n : ℂ) + 1)) with hc
  have hcne : ∀ n, c n ≠ 0 := fun n ↦ by
    have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp [hc, this, hδ0.ne']
  have hcU : ∀ n, z₀ + c n • v ∈ U := fun n ↦ by
    apply hεU
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have h1 : ‖c n‖ ≤ δ := by
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
      have : ‖c n‖ = δ / ((n : ℝ) + 1) := by
        simp only [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0,
          one_div, norm_inv]
        rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
        ring
      rw [this]
      exact div_le_self hδ0.le hn
    calc ‖c n‖ * ‖v‖ ≤ δ * (‖v‖ + 1) := by gcongr; linarith [norm_nonneg v]
      _ = ε / 2 := by rw [hδ]; field_simp
      _ < ε := by linarith
  have hclim : Tendsto c atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hcne⟩
    simpa [hc] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul (δ : ℂ)
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun n t ↦ (c n)⁻¹ • (F (z₀ + c n • v) t - F z₀ t)) (fun n ↦ ?_) ?_
  · exact ((hmeas _ (hcU n)).sub (hmeas z₀ hz₀)).const_smul (c n)⁻¹
  · refine Eventually.of_forall fun t ↦ ?_
    have hfx : HasFDerivAt (fun z ↦ F z t) (fderiv ℂ (fun z ↦ F z t) z₀) (z₀ + (0 : ℂ) • v) := by
      simpa using ((hd t).differentiableAt (hU.mem_nhds hz₀)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℂ ↦ z₀ + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z₀
    have hg := (hfx.comp_hasDerivAt (0 : ℂ) hline).tendsto_slope_zero
    refine (hg.comp hclim).congr fun n ↦ ?_
    simp

variable [FiniteDimensional ℂ E]

/-- The derivative of a parametric family of holomorphic functions is a.e. strongly measurable
in the parameter. -/
theorem aestronglyMeasurable_fderiv_of_differentiableOn {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : E → α → ℂ} {U : Set E} (hU : IsOpen U)
    (hmeas : ∀ z ∈ U, AEStronglyMeasurable (F z) μ)
    (hd : ∀ t, DifferentiableOn ℂ (fun z ↦ F z t) U) {z₀ : E} (hz₀ : z₀ ∈ U) :
    AEStronglyMeasurable (fun t ↦ fderiv ℂ (fun z ↦ F z t) z₀) μ := by
  set b := Module.finBasis ℂ E
  set e : Fin (Module.finrank ℂ E) → (E →L[ℂ] ℂ) :=
    fun i ↦ LinearMap.toContinuousLinearMap (b.coord i)
  have hL : ∀ L : E →L[ℂ] ℂ, L = ∑ i, L (b i) • e i := fun L ↦ by
    ext w
    conv_lhs => rw [← b.sum_repr w]
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [e, mul_comm]
  have : (fun t ↦ fderiv ℂ (fun z ↦ F z t) z₀) =
      fun t ↦ ∑ i, fderiv ℂ (fun z ↦ F z t) z₀ (b i) • e i := funext fun t ↦ hL _
  rw [this]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
  exact (aestronglyMeasurable_fderiv_apply_of_differentiableOn hU hmeas hd hz₀ (b i)).smul_const _

/-- A parametric integral of holomorphic functions, with an integrable bound on a ball around
each point of the open set `U`, is holomorphic on `U`. -/
theorem differentiableOn_integral_of_locally_bounded {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : E → α → ℂ} {U : Set E} (hU : IsOpen U)
    (hmeas : ∀ z ∈ U, AEStronglyMeasurable (F z) μ)
    (hd : ∀ t, DifferentiableOn ℂ (fun z ↦ F z t) U)
    (hb : ∀ z ∈ U, ∃ r > 0, ∃ g : α → ℝ, Integrable g μ ∧
      ∀ y ∈ ball z r, ∀ t, ‖F y t‖ ≤ g t) :
    DifferentiableOn ℂ (fun z ↦ ∫ t, F z t ∂μ) U := by
  intro z₀ hz₀
  obtain ⟨r, hr, g, hg, hgb⟩ := hb z₀ hz₀
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  set ρ := min r ε with hρ
  have hρ0 : 0 < ρ := lt_min hr hε
  have hρ2 : 0 < ρ / 2 := by positivity
  have hsub : ∀ y ∈ ball z₀ (ρ / 2), ball y (ρ / 2) ⊆ ball z₀ ρ := fun y hy w hw ↦ by
    rw [mem_ball] at hy hw ⊢
    linarith [dist_triangle w y z₀]
  have hρr : ball z₀ ρ ⊆ ball z₀ r := ball_subset_ball (min_le_left _ _)
  have hρU : ball z₀ ρ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hεU
  have hder : ∀ t, ∀ y ∈ ball z₀ (ρ / 2),
      HasFDerivAt (fun z ↦ F z t) (fderiv ℂ (fun z ↦ F z t) y) y := fun t y hy ↦
    ((hd t).differentiableAt (hU.mem_nhds (hρU (hsub y hy (mem_ball_self hρ2))))).hasFDerivAt
  have hbd : ∀ t, ∀ y ∈ ball z₀ (ρ / 2),
      ‖fderiv ℂ (fun z ↦ F z t) y‖ ≤ 2 * g t / (ρ / 2) := fun t y hy ↦
    norm_fderiv_le_of_ball hρ2 ((hd t).mono ((hsub y hy).trans hρU))
      fun w hw ↦ hgb w (hρr (hsub y hy hw)) t
  have hF_meas : ∀ᶠ x in 𝓝 z₀, AEStronglyMeasurable (F x) μ :=
    Filter.mem_of_superset (hU.mem_nhds hz₀) fun x hx ↦ hmeas x hx
  have hF_int : Integrable (F z₀) μ :=
    hg.mono' (hmeas z₀ hz₀) (Eventually.of_forall fun t ↦ hgb z₀ (mem_ball_self hr) t)
  have := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds z₀ hρ2) hF_meas hF_int
    (aestronglyMeasurable_fderiv_of_differentiableOn hU hmeas hd hz₀)
    (Eventually.of_forall hbd) ((hg.const_mul 2).div_const (ρ / 2))
    (Eventually.of_forall hder)
  exact this.differentiableAt.differentiableWithinAt

/-- One complex variable: a parametric integral of holomorphic functions with a locally uniform
integrable bound is holomorphic. -/
theorem differentiableOn_integral_of_locally_bounded_complex {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℂ → α → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hmeas : ∀ z ∈ U, AEStronglyMeasurable (F z) μ)
    (hd : ∀ t, DifferentiableOn ℂ (fun z ↦ F z t) U)
    (hb : ∀ z ∈ U, ∃ r > 0, ∃ g : α → ℝ, Integrable g μ ∧
      ∀ y ∈ ball z r, ∀ t, ‖F y t‖ ≤ g t) :
    DifferentiableOn ℂ (fun z ↦ ∫ t, F z t ∂μ) U :=
  differentiableOn_integral_of_locally_bounded hU hmeas hd hb

end QSeries.Analytic
