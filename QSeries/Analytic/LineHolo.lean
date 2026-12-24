module

public import QSeries.Analytic.ParamHolo
public import QSeries.Analytic.GaussLine
import Mathlib.Tactic

/-!
# Holomorphy of parametric integrals with locally uniform Gaussian bounds

* `differentiableOn_integral_of_gauss_bound`: `p ↦ ∫ F(p, r) dr` is holomorphic on an open set
  `U` of a finite-dimensional complex space if `F` is jointly continuous on `U × ℝ`, holomorphic in
  `p` for each `r`, and near every point of `U` bounded by `Ce^{−κr² + L|r|}` for `|r| ≥ R₀`
  uniformly in `p`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace QSeries.Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
/-- A function continuous on `K × [−R, R]` (`K` compact) and bounded by `Ce^{−κr² + L|r|}` for
`|r| ≥ R` is bounded by one integrable Gaussian `Me^{−κr²/2}` for all parameters in `K`. -/
theorem exists_gauss_dom [ProperSpace E] {K : Set E} (hK : IsCompact K) {F : E → ℝ → ℂ}
    {C κ L R₀ : ℝ}
    (hκ : 0 < κ) (hc : ContinuousOn (fun q : E × ℝ ↦ F q.1 q.2) (K ×ˢ Icc (-|R₀|) |R₀|))
    (hb : ∀ p ∈ K, ∀ r : ℝ, R₀ ≤ |r| → ‖F p r‖ ≤ C * Real.exp (-(κ * r ^ 2) + L * |r|)) :
    ∃ M : ℝ, ∀ p ∈ K, ∀ r : ℝ, ‖F p r‖ ≤ M * Real.exp (-(κ / 2) * r ^ 2) := by
  obtain ⟨M, hM⟩ := (hK.prod (isCompact_Icc (a := -|R₀|) (b := |R₀|))).exists_bound_of_continuousOn
    hc
  have hk2 : 0 < κ / 2 := by positivity
  refine ⟨max (max M 0 * Real.exp (κ / 2 * R₀ ^ 2)) (|C| * Real.exp (L ^ 2 / (2 * κ))),
    fun p hp r ↦ ?_⟩
  rcases le_or_gt |r| |R₀| with h | h
  · have h1 : ‖F p r‖ ≤ max M 0 :=
      (hM (p, r) ⟨hp, abs_le.1 h⟩).trans (le_max_left _ _)
    have h2 : 1 ≤ Real.exp (κ / 2 * R₀ ^ 2) * Real.exp (-(κ / 2) * r ^ 2) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : r ^ 2 ≤ R₀ ^ 2 := by rw [← sq_abs r, ← sq_abs R₀]; gcongr
      nlinarith
    calc ‖F p r‖ ≤ max M 0 * (Real.exp (κ / 2 * R₀ ^ 2) * Real.exp (-(κ / 2) * r ^ 2)) := by
          nlinarith [le_max_right M 0]
      _ = max M 0 * Real.exp (κ / 2 * R₀ ^ 2) * Real.exp (-(κ / 2) * r ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hr : R₀ ≤ |r| := (le_abs_self R₀).trans h.le
    have hq := quad_abs_le (b := κ) (L := L) (t := r) hκ
    calc ‖F p r‖ ≤ |C| * Real.exp (-(κ * r ^ 2) + L * |r|) :=
          (hb p hp r hr).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
      _ ≤ |C| * Real.exp (-(κ / 2 * r ^ 2) + L ^ 2 / (2 * κ)) := by gcongr
      _ = |C| * Real.exp (L ^ 2 / (2 * κ)) * Real.exp (-(κ / 2) * r ^ 2) := by
          rw [Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- **Holomorphy of a parametric integral with locally uniform Gaussian bounds.** -/
theorem differentiableOn_integral_of_gauss_bound {U : Set E} (hU : IsOpen U) {F : E → ℝ → ℂ}
    (hc : ∀ p ∈ U, ∀ r : ℝ, ContinuousAt (fun q : E × ℝ ↦ F q.1 q.2) (p, r))
    (hd : ∀ r : ℝ, ∀ p ∈ U, DifferentiableAt ℂ (fun p' ↦ F p' r) p)
    (hb : ∀ p ∈ U, ∃ ρ > 0, ∃ C κ L R₀ : ℝ, 0 < κ ∧ ∀ q ∈ ball p ρ, ∀ r : ℝ, R₀ ≤ |r| →
      ‖F q r‖ ≤ C * Real.exp (-(κ * r ^ 2) + L * |r|)) :
    DifferentiableOn ℂ (fun p ↦ ∫ r, F p r) U := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  refine differentiableOn_integral_of_locally_bounded hU (fun p hp ↦ ?_)
    (fun r p hp ↦ (hd r p hp).differentiableWithinAt) (fun p hp ↦ ?_)
  · have : Continuous (F p) := continuous_iff_continuousAt.2 fun r ↦
      (hc p hp r).comp (f := fun r : ℝ ↦ (p, r)) (by fun_prop)
    exact this.aestronglyMeasurable
  · obtain ⟨ρ, hρ, C, κ, L, R₀, hκ, hb⟩ := hb p hp
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU p hp
    set ρ' := min ρ ε / 2
    have hρ' : 0 < ρ' := by positivity
    have hsub : closedBall p ρ' ⊆ ball p ρ ∩ U := fun q hq ↦ by
      have h1 : dist q p < min ρ ε := lt_of_le_of_lt (mem_closedBall.1 hq) (by
        simp only [ρ']; linarith [lt_min hρ hε])
      exact ⟨mem_ball.2 (lt_of_lt_of_le h1 (min_le_left _ _)),
        hεU (mem_ball.2 (lt_of_lt_of_le h1 (min_le_right _ _)))⟩
    have hcont : ContinuousOn (fun q : E × ℝ ↦ F q.1 q.2)
        (closedBall p ρ' ×ˢ Icc (-|R₀|) |R₀|) := fun q hq ↦
      (hc q.1 (hsub hq.1).2 q.2).continuousWithinAt
    obtain ⟨M, hM⟩ := exists_gauss_dom (isCompact_closedBall p ρ') hκ hcont
      fun q hq r hr ↦ hb q (hsub hq).1 r hr
    exact ⟨ρ', hρ', fun r ↦ M * Real.exp (-(κ / 2) * r ^ 2),
      (integrable_exp_neg_mul_sq (by positivity)).const_mul _,
      fun q hq r ↦ hM q (ball_subset_closedBall hq) r⟩

end QSeries.Analytic
