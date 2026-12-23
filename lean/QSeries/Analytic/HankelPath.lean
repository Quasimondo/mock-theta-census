module

public import QSeries.Analytic.Hankel
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

/-!
# Piecewise `C¹` paths: the fundamental theorem along a path, and paths of infinite length

Two facts for paths `γ : ℝ → ℂ` that are continuous and have the derivative `γ'` off a countable
set (piecewise `C¹` paths, for example):

* `integral_slit_eq_logPrim_sub_of_countable`: for `g` with a primitive `Φ` of `g(e^w)e^w` (see
  `QSeries.Analytic.exists_logPrim`) and a path in the slit plane,
  `∫_a^b g(γ)γ' = Φ(log γ(b)) − Φ(log γ(a))`;
* `false_of_le_norm_of_integrable`: if `|γ(s)| → ∞` and `g(γ)γ'` is integrable, then `|g(γ(s))|`
  is not bounded below by a positive constant for all large `s` (the path has infinite length).
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Real Set Filter Topology MeasureTheory
open scoped Interval

variable {g : ℂ → ℂ}

/-- The integral along a path in the slit plane that is differentiable off a countable set:
`∫_a^b g(z)z' = Φ(log z(b)) − Φ(log z(a))`. -/
lemma integral_slit_eq_logPrim_sub_of_countable {Φ : ℂ → ℂ}
    (hΦ : ∀ w, HasDerivAt Φ (g (cexp w) * cexp w) w) {z z' : ℝ → ℂ} {a b : ℝ}
    (hzc : ContinuousOn z [[a, b]]) {C : Set ℝ} (hC : C.Countable)
    (hz : ∀ s ∈ Ioo (min a b) (max a b) \ C, HasDerivAt z (z' s) s)
    (hzs : ∀ s ∈ [[a, b]], z s ∈ slitPlane)
    (hi : IntervalIntegrable (fun s ↦ g (z s) * z' s) volume a b) :
    ∫ s in a..b, g (z s) * z' s = Φ (Complex.log (z b)) - Φ (Complex.log (z a)) := by
  refine integral_eq_of_hasDerivAt_off_countable (fun s ↦ Φ (Complex.log (z s))) _ hC
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) hi
  · exact (hΦ _).continuousAt.comp_continuousWithinAt
      ((continuousAt_clog (hzs s hs)).comp_continuousWithinAt (hzc s hs))
  · have hs' : s ∈ [[a, b]] := Ioo_subset_Icc_self hs.1
    have h := (hΦ (Complex.log (z s))).comp s ((hasDerivAt_log (hzs s hs')).comp s (hz s hs))
    have h0 : z s ≠ 0 := slitPlane_ne_zero (hzs s hs')
    refine h.congr_deriv ?_
    rw [exp_log h0]; field_simp

/-- A path with `|γ(s)| → ∞` along which `g(γ)γ'` is integrable has `|g(γ(s))| < δ` for
arbitrarily large `s`, for every `δ > 0`: otherwise `|γ′| ≤ |g(γ)γ′|/δ` would be integrable on a
half-line and `γ` bounded there. -/
lemma false_of_le_norm_of_integrable {γ γ' : ℝ → ℂ} (hγ : Continuous γ) {C : Set ℝ}
    (hC : C.Countable) (hd : ∀ s ∉ C, HasDerivAt γ (γ' s) s)
    (hinf : Tendsto (fun s ↦ ‖γ s‖) atTop atTop)
    (hi : Integrable (fun s ↦ g (γ s) * γ' s)) {δ s₀ : ℝ} (hδ : 0 < δ)
    (hge : ∀ s, s₀ ≤ s → δ ≤ ‖g (γ s)‖) : False := by
  -- `γ'` is a.e. the derivative of `γ`, hence measurable
  have hmeas : AEStronglyMeasurable γ' volume := by
    refine (measurable_deriv γ).aestronglyMeasurable.congr ?_
    filter_upwards [hC.ae_notMem volume] with s hs using (hd s hs).deriv
  set M := ∫ s, ‖g (γ s) * γ' s‖
  have hbound : ∀ S, s₀ ≤ S → ‖γ S‖ ≤ ‖γ s₀‖ + M / δ := fun S hS ↦ by
    have hle : ∀ s ∈ Ioc s₀ S, ‖γ' s‖ ≤ ‖g (γ s) * γ' s‖ / δ := fun s hs ↦ by
      rw [le_div_iff₀ hδ, norm_mul, mul_comm (‖γ' s‖)]
      exact mul_le_mul_of_nonneg_right (hge s hs.1.le) (norm_nonneg (γ' s))
    have hint : IntervalIntegrable γ' volume s₀ S := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hS]
      refine Integrable.mono' (hi.norm.div_const δ).integrableOn hmeas.restrict ?_
      exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hle)
    have hftc := integral_eq_of_hasDerivAt_off_countable_of_le γ γ' hS hC hγ.continuousOn
      (fun s hs ↦ hd s hs.2) hint
    have h1 : ‖γ S - γ s₀‖ ≤ M / δ := by
      rw [← hftc]
      refine (intervalIntegral.norm_integral_le_integral_norm hS).trans ?_
      rw [intervalIntegral.integral_of_le hS]
      calc ∫ s in Ioc s₀ S, ‖γ' s‖ ≤ ∫ s in Ioc s₀ S, ‖g (γ s) * γ' s‖ / δ := by
            refine setIntegral_mono_on (hint.norm.1) ((hi.norm.div_const δ).integrableOn)
              measurableSet_Ioc hle
        _ ≤ ∫ s, ‖g (γ s) * γ' s‖ / δ :=
            setIntegral_le_integral (hi.norm.div_const δ) (ae_of_all _ fun s ↦ by positivity)
        _ = M / δ := integral_div δ _
    have := norm_sub_norm_le (γ S) (γ s₀)
    linarith
  obtain ⟨S, hS1, hS2⟩ := ((hinf.eventually_gt_atTop (‖γ s₀‖ + M / δ)).and
    (eventually_ge_atTop s₀)).exists
  exact absurd (hbound S hS2) (not_le.2 hS1)

end QSeries.Analytic
