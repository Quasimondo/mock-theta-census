module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
# A quotient of two functions with the same law is invariant

`comp_eq_of_quotient_law`: let `U` be open and connected, `Φ` holomorphic on `U` with
`N = Φ·D` on `U`, and `g : U → U` holomorphic. If `N(g(u)) = m(u)·N(u)` and
`D(g(u)) = m(u)·D(u)` with `m(u) ≠ 0`, and `D(z₀) ≠ 0` at one point with `D` continuous, then
`Φ ∘ g = Φ` on `U` (near `z₀` both are `N/D`; identity theorem).
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace QSeries.Analytic

theorem comp_eq_of_quotient_law {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {Φ N D g m : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ U) (hg : DifferentiableOn ℂ g U)
    (hgU : MapsTo g U U) (hND : ∀ u ∈ U, N u = Φ u * D u) (hDc : ContinuousOn D U)
    (hm : ∀ u ∈ U, m u ≠ 0) (hN : ∀ u ∈ U, N (g u) = m u * N u)
    (hD : ∀ u ∈ U, D (g u) = m u * D u) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hDz₀ : D z₀ ≠ 0) :
    ∀ u ∈ U, Φ (g u) = Φ u := by
  have hf : AnalyticOnNhd ℂ (fun u ↦ Φ (g u)) U := (hΦ.comp hg hgU).analyticOnNhd hU
  have hΦa : AnalyticOnNhd ℂ Φ U := hΦ.analyticOnNhd hU
  have hev0 : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ D z ≠ 0 :=
    Filter.Eventually.and (hU.mem_nhds hz₀)
      ((hDc.continuousAt (hU.mem_nhds hz₀)).eventually_ne hDz₀)
  intro u hu
  refine (hf.eqOn_of_preconnected_of_eventuallyEq hΦa hUc hz₀ ?_) hu
  filter_upwards [hev0] with z ⟨hzU, hDz⟩
  have hDg : D (g z) ≠ 0 := by rw [hD z hzU]; exact mul_ne_zero (hm z hzU) hDz
  have h1 := hND (g z) (hgU hzU)
  have h2 := hND z hzU
  rw [hN z hzU, hD z hzU, h2] at h1
  have := hm z hzU
  have h3 : m z * D z * (Φ z - Φ (g z)) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd h (mul_ne_zero this hDz)
  · exact (sub_eq_zero.1 h).symm

end QSeries.Analytic
