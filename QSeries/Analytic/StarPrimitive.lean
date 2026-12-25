module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic

/-!
# Primitives of holomorphic functions on star-convex and convex open sets

Mathlib has primitives on discs (`DifferentiableOn.isExactOn_ball`). Here:

* `exists_primitive_of_starConvex`: a function holomorphic on an open set `U` that is star-convex
  with respect to `c` has a primitive on `U`, namely
  `F(z) = ∫₀¹ f(c + s(z − c))(z − c) ds` (differentiation under the integral sign; the derivative
  `∫₀¹ [f(c + s(z − c)) + s·f′(c + s(z − c))(z − c)] ds` is `f(z)` by the fundamental theorem for
  `s ↦ s·f(c + s(z − c))`);
* `exists_primitive_of_convex`: the same for open convex sets;
* `integral_eq_prim_sub_of_countable`: the fundamental theorem along a path in `U` that is
  continuous and differentiable off a countable set: `∫_a^b f(z)z′ = F(z(b)) − F(z(a))`;
* `norm_prim_sub_le_of_path`: `‖F(z(b)) − F(z(a))‖ ≤ B·(b − a)` if `z` is differentiable on
  `[a, b]` with values in `U` and `‖f(z(s))z′(s)‖ ≤ B`.
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory Metric
open scoped Interval

/-- **Primitives on star-convex open sets.** -/
theorem exists_primitive_of_starConvex {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} (hU : IsOpen U)
    (hc : StarConvex ℝ c U) (hf : DifferentiableOn ℂ f U) :
    ∃ F : ℂ → ℂ, ∀ z ∈ U, HasDerivAt F (f z) z := by
  -- the segment points
  have hseg : ∀ z ∈ U, ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → c + (s : ℂ) * (z - c) ∈ U := by
    intro z hz s hs
    have := hc hz (sub_nonneg.2 hs.2) hs.1 (by ring : (1 - s) + s = 1)
    convert this using 1
    simp only [Complex.real_smul]; push_cast; ring
  have hfc : ContinuousOn f U := hf.continuousOn
  have hd : ∀ p ∈ U, HasDerivAt f (deriv f p) p := fun p hp ↦
    ((hf p hp).differentiableAt (hU.mem_nhds hp)).hasDerivAt
  have hdc : ContinuousOn (deriv f) U := ((hf.analyticOnNhd hU).deriv).continuousOn
  refine ⟨fun z ↦ ∫ s in (0 : ℝ)..1, f (c + (s : ℂ) * (z - c)) * (z - c), fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  set ε := r / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hcb : closedBall z₀ ε ⊆ U := (closedBall_subset_ball (by linarith)).trans hrU
  set g : ℝ × ℂ → ℂ := fun p ↦ c + (p.1 : ℂ) * (p.2 - c) with hg
  have hgc : Continuous g := by fun_prop
  set K := g '' (Icc (0 : ℝ) 1 ×ˢ closedBall z₀ ε) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall _ _)).image hgc
  have hKU : K ⊆ U := by
    rintro _ ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩
    exact hseg z (hcb hz) s hs
  have hmemK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall z₀ ε, c + (s : ℂ) * (z - c) ∈ K :=
    fun s hs z hz ↦ ⟨(s, z), ⟨hs, hz⟩, rfl⟩
  obtain ⟨Cf, hCf⟩ := hKc.exists_bound_of_continuousOn (hfc.mono hKU)
  obtain ⟨Cd, hCd⟩ := hKc.exists_bound_of_continuousOn (hdc.mono hKU)
  have hCd0 : 0 ≤ Cd := (norm_nonneg _).trans (hCd _ (hmemK 0 (by simp) z₀
    (mem_closedBall_self hε0.le)))
  set F' : ℂ → ℝ → ℂ := fun z s ↦
    f (c + (s : ℂ) * (z - c)) + s * (deriv f (c + (s : ℂ) * (z - c)) * (z - c)) with hF'
  have hIoc : Ι (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hcontF : ∀ z ∈ closedBall z₀ ε,
      ContinuousOn (fun s : ℝ ↦ f (c + (s : ℂ) * (z - c)) * (z - c)) (Icc 0 1) := by
    intro z hz
    refine ContinuousOn.mul ?_ continuousOn_const
    exact hfc.comp (by fun_prop) fun s hs ↦ hseg z (hcb hz) s hs
  have hcontF' : ∀ z ∈ closedBall z₀ ε, ContinuousOn (F' z) (Icc 0 1) := by
    intro z hz
    have h1 : ContinuousOn (fun s : ℝ ↦ c + (s : ℂ) * (z - c)) (Icc 0 1) := by fun_prop
    have hm : MapsTo (fun s : ℝ ↦ c + (s : ℂ) * (z - c)) (Icc 0 1) U :=
      fun s hs ↦ hseg z (hcb hz) s hs
    exact (hfc.comp h1 hm).add ((continuous_ofReal.continuousOn).mul
      ((hdc.comp h1 hm).mul continuousOn_const))
  have hz₀b : z₀ ∈ closedBall z₀ ε := mem_closedBall_self hε0.le
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (F := fun z s ↦ f (c + (s : ℂ) * (z - c)) * (z - c))
    (F' := F') (x₀ := z₀) (s := ball z₀ ε) (bound := fun _ ↦ Cf + Cd * (‖z₀ - c‖ + ε))
    (ball_mem_nhds z₀ hε0)
    (by
      filter_upwards [ball_mem_nhds z₀ hε0] with z hz
      exact ((hcontF z (ball_subset_closedBall hz)).mono hIoc).aestronglyMeasurable
        measurableSet_uIoc)
    ((hcontF z₀ hz₀b).intervalIntegrable_of_Icc zero_le_one)
    (((hcontF' z₀ hz₀b).mono hIoc).aestronglyMeasurable measurableSet_uIoc)
    (ae_of_all _ fun s hs z hz ↦ by
      have hs' := hIoc hs
      have hzb := ball_subset_closedBall hz
      have hp := hmemK s hs' z hzb
      have hzc : ‖z - c‖ ≤ ‖z₀ - c‖ + ε := by
        have := mem_closedBall_iff_norm.1 hzb
        calc ‖z - c‖ = ‖(z - z₀) + (z₀ - c)‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀ - c‖ := norm_add_le _ _
          _ ≤ _ := by linarith
      have hs1 : ‖(s : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hs'.1]; exact hs'.2
      calc ‖F' z s‖ ≤ ‖f (c + (s : ℂ) * (z - c))‖ +
            ‖(s : ℂ)‖ * (‖deriv f (c + (s : ℂ) * (z - c))‖ * ‖z - c‖) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul]
        _ ≤ Cf + 1 * (Cd * (‖z₀ - c‖ + ε)) := by
            gcongr
            · exact hCf _ hp
            · exact hCd _ hp
        _ = _ := by ring)
    intervalIntegrable_const
    (ae_of_all _ fun s hs z hz ↦ by
      have hs' := hIoc hs
      have hp := hKU (hmemK s hs' z (ball_subset_closedBall hz))
      have hin : HasDerivAt (fun x : ℂ ↦ c + (s : ℂ) * (x - c)) (s : ℂ) z := by
        simpa using ((hasDerivAt_id z).sub_const c).const_mul (s : ℂ) |>.const_add c
      have := ((hd _ hp).comp z hin).mul ((hasDerivAt_id z).sub_const c)
      refine this.congr_deriv ?_
      simp only [hF', id, Function.comp_apply, Pi.mul_apply]; ring)
  refine key.2.congr_deriv ?_
  -- the fundamental theorem for `s ↦ s·f(c + s(z₀ − c))`
  have hk : ∀ s ∈ [[(0 : ℝ), 1]], HasDerivAt (fun s : ℝ ↦ (s : ℂ) * f (c + (s : ℂ) * (z₀ - c)))
      (F' z₀ s) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hp := hseg z₀ hz₀ s hs
    have hin : HasDerivAt (fun w : ℂ ↦ c + w * (z₀ - c)) (z₀ - c) (s : ℂ) := by
      simpa using ((hasDerivAt_id (s : ℂ)).mul_const (z₀ - c)).const_add c
    have h2 := (hasDerivAt_id (s : ℂ)).mul ((hd _ hp).comp (s : ℂ) hin)
    have h3 := h2.comp_ofReal
    refine h3.congr_deriv ?_
    simp only [hF', id, Function.comp_apply, Pi.mul_apply]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hk
    ((hcontF' z₀ hz₀b).intervalIntegrable_of_Icc zero_le_one)]
  simp

/-- **Primitives on convex open sets.** -/
theorem exists_primitive_of_convex {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U)
    (hf : DifferentiableOn ℂ f U) : ∃ F : ℂ → ℂ, ∀ z ∈ U, HasDerivAt F (f z) z := by
  rcases U.eq_empty_or_nonempty with h | ⟨c, hcU⟩
  · exact ⟨0, by simp [h]⟩
  · exact exists_primitive_of_starConvex hU (hc hcU) hf

/-- **The fundamental theorem along a path** in an open set where `F` is a primitive of `f`
(the path is continuous and differentiable off a countable set). -/
theorem integral_eq_prim_sub_of_countable {f F : ℂ → ℂ} {U : Set ℂ}
    (hF : ∀ z ∈ U, HasDerivAt F (f z) z) {z z' : ℝ → ℂ} {a b : ℝ}
    (hzc : ContinuousOn z [[a, b]]) {C : Set ℝ} (hC : C.Countable)
    (hz : ∀ s ∈ Ioo (min a b) (max a b) \ C, HasDerivAt z (z' s) s)
    (hzs : ∀ s ∈ [[a, b]], z s ∈ U)
    (hi : IntervalIntegrable (fun s ↦ f (z s) * z' s) volume a b) :
    ∫ s in a..b, f (z s) * z' s = F (z b) - F (z a) := by
  refine integral_eq_of_hasDerivAt_off_countable (fun s ↦ F (z s)) _ hC
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) hi
  · exact (hF _ (hzs s hs)).continuousAt.comp_continuousWithinAt (hzc s hs)
  · have hs' : s ∈ [[a, b]] := Ioo_subset_Icc_self hs.1
    exact (hF _ (hzs s hs')).comp s (hz s hs)

/-- The fundamental theorem along a path that is differentiable on all of `[a, b]`, with a
continuous integrand. -/
theorem integral_eq_prim_sub {f F : ℂ → ℂ} {U : Set ℂ}
    (hF : ∀ z ∈ U, HasDerivAt F (f z) z) {z z' : ℝ → ℂ} {a b : ℝ}
    (hz : ∀ s ∈ [[a, b]], HasDerivAt z (z' s) s) (hzs : ∀ s ∈ [[a, b]], z s ∈ U)
    (hi : ContinuousOn (fun s ↦ f (z s) * z' s) [[a, b]]) :
    ∫ s in a..b, f (z s) * z' s = F (z b) - F (z a) :=
  integral_eq_prim_sub_of_countable hF (fun s hs ↦ (hz s hs).continuousAt.continuousWithinAt)
    countable_empty (fun s hs ↦ hz s (Ioo_subset_Icc_self hs.1)) hzs hi.intervalIntegrable

/-- **The length estimate along a path**: `‖F(z(b)) − F(z(a))‖ ≤ B·(b − a)` if `z` is
differentiable on `[a, b]` with values where `F′ = f`, and `‖f(z(s))z′(s)‖ ≤ B` there. -/
theorem norm_prim_sub_le_of_path {f F : ℂ → ℂ} {U : Set ℂ}
    (hF : ∀ z ∈ U, HasDerivAt F (f z) z) {z z' : ℝ → ℂ} {a b B : ℝ} (hab : a ≤ b)
    (hz : ∀ s ∈ Icc a b, HasDerivAt z (z' s) s) (hzs : ∀ s ∈ Icc a b, z s ∈ U)
    (hB : ∀ s ∈ Icc a b, ‖f (z s) * z' s‖ ≤ B) :
    ‖F (z b) - F (z a)‖ ≤ B * (b - a) := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s ↦ F (z s))
    (f' := fun s ↦ f (z s) * z' s) (C := B)
    (fun s hs ↦ ((hF _ (hzs s hs)).comp s (hz s hs)).hasDerivWithinAt)
    (fun s hs ↦ hB s (Ico_subset_Icc_self hs)) b (right_mem_Icc.2 hab)
  exact h

end QSeries.Analytic
