module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Tactic

/-!
# Valued rings are nonarchimedean; convergence in Laurent series

* `Valued.toNonarchimedeanRing`: the topology of a valued ring has a basis of open additive
  subgroups (the open balls around `0`), so it is a `NonarchimedeanRing`. This makes the
  nonarchimedean summation lemmas (for instance the Cauchy product formula without a summability
  hypothesis on the product) available for `LaurentSeries`, `ℚ_[p]` with its valuation, and the
  completions of number fields.
* `LaurentSeries.tendsto_zero_of_valuation_le`: a family of Laurent series tends to `0` if for
  every `D` its valuations are eventually at most `exp (-D)`, that is, if its orders tend to
  infinity.
* `LaurentSeries.summable_of_valuation_le`: a sequence of Laurent series whose valuations are at
  most `exp (-n + c)` is summable (Laurent series form a complete nonarchimedean group).

This file is written to be independent of the rest of the project (a candidate for upstreaming).
-/

@[expose] public section

open Filter Topology WithZero

/-- A valued ring is a nonarchimedean ring: the open balls around `0` are open additive
subgroups and form a basis of neighbourhoods of `0`. -/
instance (priority := 100) Valued.toNonarchimedeanRing {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued R Γ₀] : NonarchimedeanRing R where
  is_nonarchimedean U hU := by
    obtain ⟨γ, -, hγ⟩ := (Valued.hasBasis_nhds_zero R Γ₀).mem_iff.mp hU
    exact ⟨⟨Valuation.ltAddSubgroup Valued.v.restrict γ, Valued.isOpen_ball R γ.1⟩, hγ⟩

namespace LaurentSeries

variable {K : Type*} [Field K]

/-- A family of Laurent series tends to `0` if, for every `D`, eventually its valuations are at
most `exp (-D)`. -/
theorem tendsto_zero_of_valuation_le {ι : Type*} {l : Filter ι} {f : ι → K⸨X⸩}
    (h : ∀ D : ℤ, ∀ᶠ n in l, Valued.v (f n) ≤ exp (-D)) : Tendsto f l (𝓝 0) := by
  rw [(Valued.hasBasis_nhds_zero K⸨X⸩ ℤᵐ⁰).tendsto_right_iff]
  intro γ _
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℤᵐ⁰, c ≠ 0 ∧
      ∀ x : K⸨X⸩, Valued.v x < c → Valued.v.restrict x < γ.1 :=
    ⟨_, (map_ne_zero _).mpr γ.ne_zero, fun _ hx ↦ (Valued.v.restrict_lt_iff_lt_embedding).2 hx⟩
  filter_upwards [h (-(log c) + 1)] with n hn
  refine hc _ (hn.trans_lt ?_)
  conv_rhs => rw [← exp_log hc0]
  rw [exp_lt_exp]
  omega

/-- A sequence of Laurent series with `v (f n) ≤ exp (-n + c)` is summable. -/
theorem summable_of_valuation_le {f : ℕ → K⸨X⸩} (c : ℤ)
    (h : ∀ n, Valued.v (f n) ≤ exp (-(n : ℤ) + c)) : Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  refine tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [eventually_ge_atTop (D + c).toNat] with n hn
  exact (h n).trans (exp_le_exp.mpr (by omega))

/-- The ultrametric inequality for a convergent series: if every term has valuation at most
`exp a`, so has the sum. -/
theorem valuation_le_of_hasSum {f : ℕ → K⸨X⸩} {s : K⸨X⸩} (hf : HasSum f s) (a : ℤ)
    (h : ∀ n, Valued.v (f n) ≤ exp a) : Valued.v s ≤ exp a := by
  have hy : Valued.v (HahnSeries.single (-a) (1 : K) : K⸨X⸩) = exp a := by
    simpa using valuation_single_zpow K (-a)
  have hC := Valued.isClosed_closedBall (Γ₀ := ℤᵐ⁰) K⸨X⸩
    (Valued.v.restrict (HahnSeries.single (-a) (1 : K) : K⸨X⸩))
  have hmem : ∀ n, ∑ i ∈ Finset.range n, f i ∈
      {x : K⸨X⸩ | Valued.v.restrict x ≤
        Valued.v.restrict (HahnSeries.single (-a) (1 : K) : K⸨X⸩)} := by
    intro n
    rw [Set.mem_ofPred_eq, Valuation.restrict_le_iff, hy]
    exact Valuation.map_sum_le _ fun i _ ↦ h i
  have := hC.mem_of_tendsto hf.tendsto_sum_nat (Eventually.of_forall hmem)
  rwa [Set.mem_ofPred_eq, Valuation.restrict_le_iff, hy] at this

end LaurentSeries
