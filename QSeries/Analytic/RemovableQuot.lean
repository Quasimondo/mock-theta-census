module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
# Quotients with simple zeros in the denominator

For analytic `g`, `h` the quotient `g/h` with the value `g′/h′` at the zeros of `h`
(`removableQuot g h`, the "L'Hôpital filling"):

* `eventually_ne_zero_of_deriv_ne_zero`: a simple zero of an analytic function is isolated;
* `removableQuot_eventuallyEq`: `removableQuot g h = g/h` on a punctured neighbourhood of every
  point that is not a multiple zero of `h`;
* `analyticAt_removableQuot`: `removableQuot g h` is analytic at `x` if `h x ≠ 0`, or if
  `g x = 0` and `x` is a simple zero of `h` (removable singularity);
* `meromorphicOrderAt_div_eq_neg_one`: `g/h` has a simple pole (order `−1`) at a simple zero of
  `h` where `g ≠ 0`.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace QSeries.Analytic

/-- `g/h`, with the value `g′/h′` at the zeros of `h`. -/
def removableQuot (g h : ℂ → ℂ) (u : ℂ) : ℂ :=
  if h u = 0 then deriv g u / deriv h u else g u / h u

/-- A simple zero of an analytic function is isolated. -/
theorem eventually_ne_zero_of_deriv_ne_zero {h : ℂ → ℂ} {x : ℂ} (hh : AnalyticAt ℂ h x)
    (h0 : h x = 0) (hd : deriv h x ≠ 0) : ∀ᶠ u in 𝓝[≠] x, h u ≠ 0 := by
  have hc : ContinuousAt (dslope h x) x := (hh.dslope x).continuousAt
  have hne : ∀ᶠ u in 𝓝 x, dslope h x u ≠ 0 :=
    hc.eventually_ne (by rwa [dslope_same])
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hne] with u hu hux
  have e := sub_smul_dslope h x u
  rw [h0, sub_zero, smul_eq_mul] at e
  rw [← e]
  exact mul_ne_zero (sub_ne_zero.2 hux) hu

/-- `removableQuot g h = g/h` near `x`, off `x`, unless `x` is a multiple zero of `h`. -/
theorem removableQuot_eventuallyEq {g h : ℂ → ℂ} {x : ℂ} (hh : AnalyticAt ℂ h x)
    (hx : h x ≠ 0 ∨ deriv h x ≠ 0) :
    removableQuot g h =ᶠ[𝓝[≠] x] fun u ↦ g u / h u := by
  have hne : ∀ᶠ u in 𝓝[≠] x, h u ≠ 0 := by
    by_cases h0 : h x = 0
    · exact eventually_ne_zero_of_deriv_ne_zero hh h0 (hx.resolve_left (not_not.2 h0))
    · exact nhdsWithin_le_nhds (hh.continuousAt.eventually_ne h0)
  filter_upwards [hne] with u hu
  simp [removableQuot, hu]

/-- `removableQuot g h` is analytic at `x` if `h x ≠ 0`, or if `g x = 0` and `x` is a simple
zero of `h`. -/
theorem analyticAt_removableQuot {g h : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g x)
    (hh : AnalyticAt ℂ h x) (hx : h x ≠ 0 ∨ (g x = 0 ∧ deriv h x ≠ 0)) :
    AnalyticAt ℂ (removableQuot g h) x := by
  by_cases h0 : h x = 0
  · obtain ⟨hg0, hd⟩ := hx.resolve_left (not_not.2 h0)
    have hne := eventually_ne_zero_of_deriv_ne_zero hh h0 hd
    have hd' : dslope h x x ≠ 0 := by rwa [dslope_same]
    refine ((hg.dslope x).div (hh.dslope x) hd').congr ?_
    rw [eventually_nhdsWithin_iff] at hne
    filter_upwards [hne] with u hu
    by_cases hux : u = x
    · subst hux
      simp [removableQuot, h0, dslope_same]
    · have hu' := hu hux
      have eg := sub_smul_dslope g x u
      have eh := sub_smul_dslope h x u
      rw [hg0, sub_zero, smul_eq_mul] at eg
      rw [h0, sub_zero, smul_eq_mul] at eh
      have hs : u - x ≠ 0 := sub_ne_zero.2 hux
      simp only [removableQuot, hu', ite_false, Pi.div_apply]
      rw [← eg, ← eh, mul_div_mul_left _ _ hs]
  · refine (hg.div hh h0).congr ?_
    filter_upwards [hh.continuousAt.eventually_ne h0] with u hu
    simp [removableQuot, hu]

/-- `g/h` has a simple pole at a simple zero `x` of `h` with `g x ≠ 0`. -/
theorem meromorphicOrderAt_div_eq_neg_one {g h : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g x)
    (hh : AnalyticAt ℂ h x) (h0 : h x = 0) (hd : deriv h x ≠ 0) (hgx : g x ≠ 0) :
    meromorphicOrderAt (fun u ↦ g u / h u) x = -1 := by
  have hm : MeromorphicAt (fun u ↦ g u / h u) x := hg.meromorphicAt.div hh.meromorphicAt
  rw [show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) by rfl, meromorphicOrderAt_eq_int_iff hm]
  have hd' : dslope h x x ≠ 0 := by rwa [dslope_same]
  refine ⟨fun u ↦ g u / dslope h x u, hg.div (hh.dslope x) hd', div_ne_zero hgx hd', ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hux
  have eh := sub_smul_dslope h x u
  rw [h0, sub_zero, smul_eq_mul] at eh
  rw [← eh, zpow_neg_one, smul_eq_mul, div_eq_mul_inv, mul_inv]
  ring

/-- Away from the multiple zeros of `h`, the order of `g/h` is nonnegative wherever
`removableQuot g h` is analytic. -/
theorem meromorphicOrderAt_div_nonneg {g h : ℂ → ℂ} {x : ℂ} (hh : AnalyticAt ℂ h x)
    (hx : h x ≠ 0 ∨ deriv h x ≠ 0) (ha : AnalyticAt ℂ (removableQuot g h) x) :
    0 ≤ meromorphicOrderAt (fun u ↦ g u / h u) x := by
  rw [← meromorphicOrderAt_congr (removableQuot_eventuallyEq hh hx)]
  exact ha.meromorphicOrderAt_nonneg

end QSeries.Analytic
