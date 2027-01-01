module

public import QSeries.Analytic.QuadCauchy
public import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Tactic

/-!
# Segment integrals of holomorphic functions on a disc, and shifted rays

* `exists_segInt_primitive_ball`: a function holomorphic on a disc has a primitive `F` there, and
  `segInt f a c = F c − F a` for all `a, c` in the disc;
* `setIntegral_Ioi_eq_comp_add`, `setIntegral_Iic_eq_comp_sub`: `∫_{(c,∞)} f = ∫_{(0,∞)} f(c + r)`
  and `∫_{(−∞,c]} f = ∫_{(0,∞)} f(c − r)`, with the corresponding integrability transfers
  `integrableOn_Ioi_of_comp_add`, `integrableOn_Iic_of_comp_sub`;
* `ray_integral_shift`: moving the base point of a ray integral along the ray,
  `∫₀^∞ f(g + rv)v dr = segInt f g (g + tv) + ∫₀^∞ f(g + tv + rv)v dr`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric

noncomputable section

namespace QSeries.Analytic

/-- **Segment integrals on a disc.** A function holomorphic on a disc has a primitive `F` with
`segInt f a c = F c − F a` for all `a, c` in the disc. -/
theorem exists_segInt_primitive_ball {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball z₀ R)) :
    ∃ F : ℂ → ℂ, ∀ a ∈ ball z₀ R, ∀ c ∈ ball z₀ R, segInt f a c = F c - F a := by
  obtain ⟨F, hF⟩ := hf.isExactOn_ball
  refine ⟨F, fun a ha c hc ↦ ?_⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, a + (t : ℂ) * (c - a) ∈ ball z₀ R := fun t ht ↦ by
    have := (convex_ball z₀ R).add_smul_sub_mem ha hc ht
    simpa [Complex.real_smul] using this
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ F (a + (t : ℂ) * (c - a)))
      (f (a + (t : ℂ) * (c - a)) * (c - a)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    exact (hF _ (hmem t ht)).comp t (hasDerivAt_affine a (c - a) t)
  have hcont : ContinuousOn (fun t : ℝ ↦ f (a + (t : ℂ) * (c - a)) * (c - a)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.mul ?_ continuousOn_const
    exact hf.continuousOn.comp (by fun_prop) fun t ht ↦ hmem t ht
  rw [segInt, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `∫_{(c,∞)} f = ∫_{(0,∞)} f(c + r)`. -/
theorem setIntegral_Ioi_eq_comp_add (f : ℝ → E) (c : ℝ) :
    ∫ s in Ioi c, f s = ∫ r in Ioi (0 : ℝ), f (c + r) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have : (fun r ↦ (Ioi (0 : ℝ)).indicator (fun r ↦ f (c + r)) r) =
      fun r ↦ (Ioi c).indicator f (c + r) := by
    ext r; simp only [indicator, mem_Ioi]
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; linarith)
  rw [this, integral_add_left_eq_self (μ := (volume : Measure ℝ))
    (fun s ↦ (Ioi c).indicator f s)]

/-- `∫_{(−∞,c]} f = ∫_{(0,∞)} f(c − r)`. -/
theorem setIntegral_Iic_eq_comp_sub (f : ℝ → E) (c : ℝ) :
    ∫ s in Iic c, f s = ∫ r in Ioi (0 : ℝ), f (c - r) := by
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Iic,
    ← integral_indicator measurableSet_Ici]
  have : (fun r ↦ (Ici (0 : ℝ)).indicator (fun r ↦ f (c - r)) r) =
      fun r ↦ (Iic c).indicator f (c - r) := by
    ext r; simp only [indicator, mem_Ici, mem_Iic]
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; linarith)
  rw [this, integral_sub_left_eq_self (μ := (volume : Measure ℝ))
    (fun s ↦ (Iic c).indicator f s)]

omit [NormedSpace ℝ E] in
theorem integrableOn_Ioi_of_comp_add {f : ℝ → E} {c : ℝ}
    (h : IntegrableOn (fun r ↦ f (c + r)) (Ioi 0)) : IntegrableOn f (Ioi c) := by
  rw [← integrable_indicator_iff measurableSet_Ioi] at h ⊢
  have h2 := h.comp_sub_right c
  refine h2.congr (Eventually.of_forall fun s ↦ ?_)
  simp only [indicator, mem_Ioi]
  split_ifs with h1 h3 h3 <;> first | (exfalso; linarith) | rfl | (congr 1; ring)

omit [NormedSpace ℝ E] in
theorem integrableOn_Iic_of_comp_sub {f : ℝ → E} {c : ℝ}
    (h : IntegrableOn (fun r ↦ f (c - r)) (Ioi 0)) : IntegrableOn f (Iic c) := by
  rw [← integrableOn_Ici_iff_integrableOn_Ioi' (by simp),
    ← integrable_indicator_iff measurableSet_Ici] at h
  · rw [← integrable_indicator_iff measurableSet_Iic]
    have h2 := h.comp_sub_left c
    refine h2.congr (Eventually.of_forall fun s ↦ ?_)
    simp only [indicator, mem_Ici, mem_Iic]
    split_ifs with h1 h3 h3 <;> first | (exfalso; linarith) | rfl | (congr 1; ring)

/-- **Moving the base point of a ray integral** along the ray. -/
theorem ray_integral_shift {f : ℂ → ℂ} {g v : ℂ} (t : ℝ)
    (hc : ∀ r : ℝ, ContinuousAt f (g + r * v))
    (hi : IntegrableOn (fun r : ℝ ↦ f (g + r * v) * v) (Ioi 0)) :
    IntegrableOn (fun r : ℝ ↦ f (g + t * v + r * v) * v) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), f (g + r * v) * v =
      segInt f g (g + t * v) + ∫ r in Ioi (0 : ℝ), f (g + t * v + r * v) * v := by
  set F : ℝ → ℂ := fun r ↦ f (g + r * v) * v
  have hF : Continuous F := continuous_iff_continuousAt.2 fun r ↦
    ((hc r).comp (f := fun r : ℝ ↦ g + r * v) (by fun_prop)).mul continuousAt_const
  have hit : IntegrableOn F (Ioi t) := by
    rcases le_or_gt 0 t with h | h
    · exact hi.mono_set (Ioi_subset_Ioi h)
    · have h1 : IntegrableOn F (Ioc t 0) :=
        (hF.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      exact (h1.union hi).mono_set fun r hr ↦ by
        rcases le_or_gt r 0 with h' | h'
        · exact Or.inl ⟨hr, h'⟩
        · exact Or.inr h'
  have he : ∀ r : ℝ, f (g + t * v + r * v) * v = F (t + r) := fun r ↦ by
    simp only [F]; push_cast; ring_nf
  have hshift : IntegrableOn (fun r : ℝ ↦ F (t + r)) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi] at hit ⊢
    refine (hit.comp_add_left t).congr (Eventually.of_forall fun r ↦ ?_)
    simp only [indicator, mem_Ioi]
    split_ifs with h1 h3 h3 <;> first | (exfalso; linarith) | rfl
  simp only [he]
  refine ⟨hshift, ?_⟩
  rw [← setIntegral_Ioi_eq_comp_add F t, ← intervalIntegral.integral_interval_add_Ioi hi hit,
    segInt_add_mul]
end QSeries.Analytic
