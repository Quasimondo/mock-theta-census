module

public import QSeries.Analytic.SegPrimitiveRay
import Mathlib.Tactic

/-!
# Moving the base point of a ray integral forward

`ray_integral_shift_of_nonneg`: for `t ≥ 0`, `∫₀^∞ f(g + rv)v dr = segInt f g (g + tv) +
∫₀^∞ f(g + tv + rv)v dr`, assuming continuity of `f` only on the ray itself (`r ≥ 0`), unlike
`ray_integral_shift`, which needs it on the whole line.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory

noncomputable section

namespace QSeries.Analytic

/-- **Moving the base point of a ray integral forward** along the ray (`t ≥ 0`), with continuity
only on the ray. -/
theorem ray_integral_shift_of_nonneg {f : ℂ → ℂ} {g v : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hi : IntegrableOn (fun r : ℝ ↦ f (g + r * v) * v) (Ioi 0)) :
    IntegrableOn (fun r : ℝ ↦ f (g + t * v + r * v) * v) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), f (g + r * v) * v =
      segInt f g (g + t * v) + ∫ r in Ioi (0 : ℝ), f (g + t * v + r * v) * v := by
  set F : ℝ → ℂ := fun r ↦ f (g + r * v) * v
  have hit : IntegrableOn F (Ioi t) := hi.mono_set (Ioi_subset_Ioi ht)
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
