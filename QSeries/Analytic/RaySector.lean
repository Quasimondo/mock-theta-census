module

public import QSeries.Analytic.QuadCauchy
import Mathlib.Tactic

/-!
# Rotating a ray across a sector with a Gaussian bound

* `ray_rotate_of_sector_bound`: if `f` is holomorphic on the closed sector
  `{g + av + cw : a, c ≥ 0}` and `‖f(g + av + cw)‖ ≤ Ce^{−κ(a+c)² + L(a+c)}` for `a + c ≥ R₀`
  (`κ > 0`), then the ray integrals `∫₀^∞ f(g + rv)v dr` and `∫₀^∞ f(g + rw)w dr` converge
  absolutely and are equal. This packages `integral_ray_rotate`, `integrableOn_ray_of_bound`
  and `tendsto_segInt_zero` for the common case of a bound in the "radius" `a + c`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory

noncomputable section

namespace QSeries.Analytic

/-- **Rotating a ray across a sector** with a Gaussian bound in `a + c` on the sector
`g + ℝ₊v + ℝ₊w`: both ray integrals converge absolutely and agree. -/
theorem ray_rotate_of_sector_bound {f : ℂ → ℂ} {g v w : ℂ}
    (hd : ∀ a : ℝ, 0 ≤ a → ∀ c : ℝ, 0 ≤ c → DifferentiableAt ℂ f (g + a * v + c * w))
    {C κ L R₀ : ℝ} (hκ : 0 < κ)
    (hb : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → R₀ ≤ a + c →
      ‖f (g + a * v + c * w)‖ ≤ C * Real.exp (-(κ * (a + c) ^ 2) + L * (a + c))) :
    IntegrableOn (fun r : ℝ ↦ f (g + r * v) * v) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ f (g + r * w) * w) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), f (g + r * v) * v = ∫ r in Ioi (0 : ℝ), f (g + r * w) * w := by
  have ev : ∀ r : ℝ, g + r * v = g + r * v + ((0 : ℝ) : ℂ) * w := fun r ↦ by simp
  have ew : ∀ r : ℝ, g + r * w = g + ((0 : ℝ) : ℂ) * v + r * w := fun r ↦ by simp
  have iv : IntegrableOn (fun r : ℝ ↦ f (g + r * v) * v) (Ioi 0) := by
    refine integrableOn_ray_of_bound (C := C) (L := L) (r₀ := max R₀ 0) (fun r hr ↦ ?_) hκ
      fun r hr ↦ ?_
    · rw [ev]; exact (hd r hr 0 le_rfl).continuousAt
    · have h := hb r 0 ((le_max_right _ _).trans hr) le_rfl (by
        rw [add_zero]; exact (le_max_left _ _).trans hr)
      rw [add_zero] at h
      rw [ev]; exact h
  have iw : IntegrableOn (fun r : ℝ ↦ f (g + r * w) * w) (Ioi 0) := by
    refine integrableOn_ray_of_bound (C := C) (L := L) (r₀ := max R₀ 0) (fun r hr ↦ ?_) hκ
      fun r hr ↦ ?_
    · rw [ew]; exact (hd 0 le_rfl r hr).continuousAt
    · have h := hb 0 r le_rfl ((le_max_right _ _).trans hr) (by
        rw [zero_add]; exact (le_max_left _ _).trans hr)
      rw [zero_add] at h
      rw [ew]; exact h
  refine ⟨iv, iw, integral_ray_rotate (fun a ha c hc ↦ hd a ha c hc) ?_ iv iw⟩
  refine tendsto_segInt_zero (C := C) (L := L) (K := ‖w - v‖) hκ ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with R hR
    rw [show g + R * w - (g + R * v) = (R : ℂ) * (w - v) by ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR]
    nlinarith [norm_nonneg (w - v)]
  · filter_upwards [eventually_ge_atTop (max R₀ 0)] with R hR t ht
    have hR0 : 0 ≤ R := (le_max_right _ _).trans hR
    have h1 : 0 ≤ R * (1 - t) := mul_nonneg hR0 (by linarith [ht.2])
    have h2 : 0 ≤ R * t := mul_nonneg hR0 ht.1
    have e : g + R * v + t * (g + R * w - (g + R * v)) =
        g + ((R * (1 - t) : ℝ) : ℂ) * v + ((R * t : ℝ) : ℂ) * w := by push_cast; ring
    have es : R * (1 - t) + R * t = R := by ring
    have h := hb _ _ h1 h2 (by rw [es]; exact (le_max_left _ _).trans hR)
    rw [es] at h
    rw [e]; exact h

end QSeries.Analytic
