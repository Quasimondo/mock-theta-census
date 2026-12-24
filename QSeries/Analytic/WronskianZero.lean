module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
# A vanishing Wronskian forces proportionality

`eq_const_mul_of_wronskian_eq_zero`: if `f`, `g` are holomorphic on a connected open set `U`,
`f·g′ − g·f′ = 0` on `U` and `g(z₀) ≠ 0` at some `z₀ ∈ U`, then `f = k·g` on `U` with
`k = f(z₀)/g(z₀)`. Near `z₀` the quotient `f/g` has derivative `−W/g² = 0`, so it is constant on
a ball; the identity theorem extends `f − k·g = 0` to `U`.
-/

@[expose] public section

open Set Filter Metric
open scoped Topology

namespace QSeries.Analytic

theorem eq_const_mul_of_wronskian_eq_zero {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hW : ∀ z ∈ U, f z * deriv g z - g z * deriv f z = 0) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hg₀ : g z₀ ≠ 0) : ∀ z ∈ U, f z = f z₀ / g z₀ * g z := by
  set k := f z₀ / g z₀ with hk
  -- a ball around `z₀` inside `U` on which `g ≠ 0`
  have hV : IsOpen (U ∩ g ⁻¹' {0}ᶜ) :=
    hg.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV z₀ ⟨hz₀, hg₀⟩
  have hdiffAt : ∀ z ∈ ball z₀ r, DifferentiableAt ℂ f z ∧ DifferentiableAt ℂ g z ∧ g z ≠ 0 :=
    fun z hz ↦ ⟨hf.differentiableAt (hU.mem_nhds (hball hz).1),
      hg.differentiableAt (hU.mem_nhds (hball hz).1), (hball hz).2⟩
  have hq : DifferentiableOn ℂ (fun z ↦ f z / g z) (ball z₀ r) := fun z hz ↦
    ((hdiffAt z hz).1.div (hdiffAt z hz).2.1 (hdiffAt z hz).2.2).differentiableWithinAt
  have hq' : (ball z₀ r).EqOn (deriv fun z ↦ f z / g z) 0 := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hdiffAt z hz
    rw [deriv_fun_div h1 h2 h3, Pi.zero_apply]
    have := hW z (hball hz).1
    rw [div_eq_zero_iff]; left; linear_combination -this
  have hconst : ∀ z ∈ ball z₀ r, f z / g z = k := fun z hz ↦
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected hq hq' hz
      (mem_ball_self hr)
  have hev : (fun z ↦ f z - k * g z) =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    have h := hconst z hz
    rw [div_eq_iff (hdiffAt z hz).2.2] at h
    rw [Pi.zero_apply, h, sub_self]
  have han : AnalyticOnNhd ℂ (fun z ↦ f z - k * g z) U :=
    (hf.sub (hg.const_mul k)).analyticOnNhd hU
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz₀ hev
  intro z hz
  have h := this hz
  simp only [Pi.zero_apply] at h
  linear_combination h

end QSeries.Analytic
