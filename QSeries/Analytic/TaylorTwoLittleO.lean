module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic

/-!
# Second-order Taylor expansion with a little-o remainder

* `norm_sub_taylor_two_le`: if `f` has derivative `f₁(z)` at every point of a disc
  `|z − z₀| < r` and `f₁` has derivative `f₂` at `z₀`, then for every `ε > 0` there is `δ > 0`
  with `|f(z₀ + w) − f(z₀) − f₁(z₀)w − f₂w²/2| ≤ ε|w|²` for `|w| < δ`.

This is the form needed for Laplace's method with an `o(1)` relative error: the exponent
`(S(u₊ + w) − S(u₊))/τ` at a saddle `u₊` (`S′(u₊) = 0`) is `S″(u₊)w²/(2τ) + o(|w|²/|τ|)`.
The proof is the mean value inequality for `w ↦ f(z₀ + w) − f₁(z₀)w − f₂w²/2` on a small disc.
-/

@[expose] public section

open Metric

noncomputable section

namespace QSeries.Analytic

/-- **Second-order Taylor expansion, little-o form.** -/
theorem norm_sub_taylor_two_le {f f₁ : ℂ → ℂ} {z₀ f₂ : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ ball z₀ r, HasDerivAt f (f₁ z) z) (hf₁ : HasDerivAt f₁ f₂ z₀) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ w : ℂ, ‖w‖ < δ →
      ‖f (z₀ + w) - f z₀ - f₁ z₀ * w - f₂ / 2 * w ^ 2‖ ≤ ε * ‖w‖ ^ 2 := by
  have ho := hf₁.isLittleO.def hε
  obtain ⟨δ₁, hδ₁, hb⟩ := Metric.eventually_nhds_iff.1 ho
  refine ⟨min r δ₁, lt_min hr hδ₁, fun w hw ↦ ?_⟩
  set R : ℂ → ℂ := fun v ↦ f (z₀ + v) - f₁ z₀ * v - f₂ / 2 * v ^ 2 with hR
  set D := closedBall (0 : ℂ) ‖w‖ with hD
  have hderiv : ∀ v ∈ D, HasDerivWithinAt R (f₁ (z₀ + v) - f₁ z₀ - f₂ * v) D v := by
    intro v hv
    have hv' : ‖v‖ < min r δ₁ := lt_of_le_of_lt (mem_closedBall_zero_iff.1 hv) hw
    have h1 : HasDerivAt f (f₁ (z₀ + v)) (z₀ + v) :=
      hf _ (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
               exact lt_of_lt_of_le hv' (min_le_left _ _))
    have h2 : HasDerivAt (fun v ↦ f (z₀ + v)) (f₁ (z₀ + v)) v := by
      exact HasDerivAt.comp_const_add z₀ v h1
    have h3 : HasDerivAt (fun v : ℂ ↦ f₁ z₀ * v) (f₁ z₀) v := by
      simpa using (hasDerivAt_id v).const_mul (f₁ z₀)
    have h4 : HasDerivAt (fun v : ℂ ↦ f₂ / 2 * v ^ 2) (f₂ * v) v := by
      have := (hasDerivAt_pow 2 v).const_mul (f₂ / 2)
      convert this using 1; push_cast; ring
    exact ((h2.sub h3).sub h4).hasDerivWithinAt
  have hbd : ∀ v ∈ D, ‖f₁ (z₀ + v) - f₁ z₀ - f₂ * v‖ ≤ ε * ‖w‖ := by
    intro v hv
    have hvw := mem_closedBall_zero_iff.1 hv
    have hv' : ‖v‖ < δ₁ := lt_of_le_of_lt hvw (lt_of_lt_of_le hw (min_le_right _ _))
    have := hb (y := z₀ + v) (by rw [dist_eq_norm, add_sub_cancel_left]; exact hv')
    simp only [add_sub_cancel_left, smul_eq_mul] at this
    calc ‖f₁ (z₀ + v) - f₁ z₀ - f₂ * v‖ = ‖f₁ (z₀ + v) - f₁ z₀ - v * f₂‖ := by ring_nf
      _ ≤ ε * ‖v‖ := this
      _ ≤ ε * ‖w‖ := by gcongr
  have hmv := (convex_closedBall (0 : ℂ) ‖w‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbd (mem_closedBall_self (norm_nonneg w)) (mem_closedBall_zero_iff.2 le_rfl)
  have e : R w - R 0 = f (z₀ + w) - f z₀ - f₁ z₀ * w - f₂ / 2 * w ^ 2 := by
    simp only [hR, add_zero, mul_zero]; ring
  rw [← e]
  refine hmv.trans (le_of_eq ?_)
  rw [sub_zero]; ring

end QSeries.Analytic
