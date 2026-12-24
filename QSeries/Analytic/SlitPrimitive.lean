module

public import QSeries.Analytic.HankelPath
import Mathlib.Tactic

/-!
# Primitives on the slit plane through the logarithm

If `G` is entire and `f(z)·z = G(log z)` on the slit plane `ℂ ∖ (−∞, 0]` (for example
`f(z) = e^{A/z+nz}z^{s}` with the principal power and `G(w) = e^{Ae^{−w}+ne^w}e^{(s+1)w}`), then
`F(z) = Φ(log z)`, `Φ` a primitive of `G` on `ℂ`, is a primitive of `f` on the slit plane
(`exists_slit_primitive`), and along every path in the slit plane that is continuous and
differentiable off a countable set, `∫ f(z)z' = F(z(b)) − F(z(a))`
(`integral_slit_eq_prim_sub_of_countable`).
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory
open scoped Interval

/-- A primitive on the slit plane from an entire `G` with `f(z)z = G(log z)`. -/
theorem exists_slit_primitive {f G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hfG : ∀ z ∈ slitPlane, f z * z = G (Complex.log z)) :
    ∃ F : ℂ → ℂ, ∀ z ∈ slitPlane, HasDerivAt F (f z) z := by
  obtain ⟨Φ, hΦ⟩ := hG.isExactOn_univ
  refine ⟨fun z ↦ Φ (Complex.log z), fun z hz ↦ ?_⟩
  have h0 : z ≠ 0 := slitPlane_ne_zero hz
  refine ((hΦ _ (mem_univ _)).comp z (hasDerivAt_log hz)).congr_deriv ?_
  rw [← hfG z hz]
  field_simp

/-- **The fundamental theorem along a path in the slit plane** (continuous, differentiable off a
countable set): `∫_a^b f(z)z' = F(z(b)) − F(z(a))` for a primitive `F` of `f` there. -/
theorem integral_slit_eq_prim_sub_of_countable {f F : ℂ → ℂ}
    (hF : ∀ z ∈ slitPlane, HasDerivAt F (f z) z) {z z' : ℝ → ℂ} {a b : ℝ}
    (hzc : ContinuousOn z [[a, b]]) {C : Set ℝ} (hC : C.Countable)
    (hz : ∀ s ∈ Ioo (min a b) (max a b) \ C, HasDerivAt z (z' s) s)
    (hzs : ∀ s ∈ [[a, b]], z s ∈ slitPlane)
    (hi : IntervalIntegrable (fun s ↦ f (z s) * z' s) volume a b) :
    ∫ s in a..b, f (z s) * z' s = F (z b) - F (z a) := by
  refine integral_eq_of_hasDerivAt_off_countable (fun s ↦ F (z s)) _ hC
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) hi
  · exact (hF _ (hzs s hs)).continuousAt.comp_continuousWithinAt (hzc s hs)
  · have hs' : s ∈ [[a, b]] := Ioo_subset_Icc_self hs.1
    exact (hF _ (hzs s hs')).comp s (hz s hs)

end QSeries.Analytic
