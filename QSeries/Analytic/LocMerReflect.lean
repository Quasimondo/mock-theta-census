module

public import QSeries.Analytic.LocMer
public import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Tactic

/-!
# Reflection of locally meromorphic functions

`LocMer.reflect`: for `X` a normed space over `ℂ` with a continuous star and the anti-holomorphic
affine involution-type map `r p = v − star p`, if `f` is `LocMer U Z E` then
`p ↦ conj (f (r p))` is `LocMer (r⁻¹ U) (r⁻¹ Z) (r⁻¹ E)`.
-/

@[expose] public section

open Set Filter Topology ComplexConjugate

namespace QSeries.Analytic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [StarAddMonoid X]
  [StarModule ℂ X] [ContinuousStar X]

lemma differentiableAt_reflect {h : X → ℂ} (v : X) {p : X}
    (hh : DifferentiableAt ℂ h (v - star p)) :
    DifferentiableAt ℂ (fun q ↦ conj (h (v - star q))) p := by
  have hg : DifferentiableAt ℂ (fun u ↦ h (v - u)) (star p) :=
    hh.comp (star p) ((differentiableAt_const v).sub differentiableAt_id)
  have := hg.star_star
  rw [star_star] at this
  exact this.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [Complex.star_def])

/-- **Reflection**: `p ↦ conj (f (v − star p))` is meromorphic on the reflected set, with the
reflected pole and exceptional sets. -/
lemma LocMer.reflect {U Z E : Set X} {f : X → ℂ} (hf : LocMer U Z E f) (v : X) :
    LocMer ((fun p ↦ v - star p) ⁻¹' U) ((fun p ↦ v - star p) ⁻¹' Z)
      ((fun p ↦ v - star p) ⁻¹' E) fun p ↦ conj (f (v - star p)) := by
  have hr : Continuous fun p : X ↦ v - star p := continuous_const.sub continuous_star
  intro p hp
  obtain ⟨V, hV, g, H, hg, hH, hgH⟩ := hf _ hp
  refine ⟨(fun p ↦ v - star p) ⁻¹' interior V,
    hr.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hV),
    fun q ↦ conj (g (v - star q)), fun q ↦ conj (H (v - star q)), ?_, ?_, ?_⟩
  · intro q hq
    exact (differentiableAt_reflect v ((hg.mono interior_subset).differentiableAt
      (isOpen_interior.mem_nhds hq))).differentiableWithinAt
  · intro q hq
    exact (differentiableAt_reflect v ((hH.mono interior_subset).differentiableAt
      (isOpen_interior.mem_nhds hq))).differentiableWithinAt
  · intro q hq hU hZ
    obtain ⟨h1, h2⟩ := hgH _ (interior_subset hq) hU hZ
    refine ⟨fun h ↦ h1 (by simpa using h), fun hE ↦ ?_⟩
    simp only at h2 ⊢
    rw [h2 hE, map_mul]

end QSeries.Analytic
