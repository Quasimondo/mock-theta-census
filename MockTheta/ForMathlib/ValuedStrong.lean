module

public import MockTheta.ForMathlib.ValuedNonarchimedean
public import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import Mathlib.Tactic

/-!
# Valued rings are strongly nonarchimedean

`StrongNonarchimedeanRing` (from AxiomMath/RogersRamanujan) asks for open neighbourhoods `V` of `0`
with `V·V ⊆ V`. In a valued ring the balls `{v x < γ}` with `γ ≤ 1` are such. With this instance
the `q`-series results of that library (Euler's identities, the `q`-binomial theorem, the Jacobi
triple product) apply in `LaurentSeries K` with its `X`-adic valuation.

This file is written to be independent of the rest of the project (a candidate for upstreaming
to AxiomMath/RogersRamanujan).
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

theorem Valued.exists_mul_subset_self {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued R Γ₀] (U : Set R) (hU : U ∈ 𝓝 (0 : R)) :
    ∃ V : Set R, 0 ∈ V ∧ IsOpen V ∧ V ⊆ U ∧ V * V ⊆ V := by
  obtain ⟨γ, -, hγ⟩ := (Valued.hasBasis_nhds_zero R Γ₀).mem_iff.mp hU
  have o1 : IsOpen {x : R | Valued.v.restrict x < γ.1} := Valued.isOpen_ball R γ.1
  have o2 : IsOpen {x : R | Valued.v.restrict x < 1} := Valued.isOpen_ball R 1
  refine ⟨{x | Valued.v.restrict x < γ.1} ∩ {x | Valued.v.restrict x < 1}, ?_, o1.inter o2,
    fun x hx ↦ hγ hx.1, ?_⟩
  · refine ⟨?_, ?_⟩
    · change Valued.v.restrict (0 : R) < γ.1
      rw [map_zero]; exact zero_lt_iff.mpr γ.ne_zero
    · change Valued.v.restrict (0 : R) < 1
      rw [map_zero]; exact zero_lt_one
  · rintro _ ⟨x, ⟨hx, hx1⟩, y, ⟨hy, hy1⟩, rfl⟩
    have hx' : Valued.v.restrict x < γ.1 := hx
    have hx1' : Valued.v.restrict x < 1 := hx1
    have hy1' : Valued.v.restrict y < 1 := hy1
    refine ⟨?_, ?_⟩
    · change Valued.v.restrict (x * y) < γ.1
      rw [map_mul]
      calc Valued.v.restrict x * Valued.v.restrict y < γ.1 * 1 :=
            mul_lt_mul'' hx' hy1' zero_le zero_le
        _ = γ.1 := mul_one _
    · change Valued.v.restrict (x * y) < 1
      rw [map_mul]
      calc Valued.v.restrict x * Valued.v.restrict y < 1 * 1 :=
            mul_lt_mul'' hx1' hy1' zero_le zero_le
        _ = 1 := mul_one _

instance (priority := 100) Valued.toStrongNonarchimedeanRing {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued R Γ₀] : StrongNonarchimedeanRing R where
  exists_mul_subset_self := Valued.exists_mul_subset_self

namespace LaurentSeries

variable {K : Type*} [Field K]

/-- `X` is topologically nilpotent in `K⸨X⸩`. -/
theorem isTopologicallyNilpotent_single_one :
    IsTopologicallyNilpotent (HahnSeries.single 1 1 : K⸨X⸩) := by
  refine tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [eventually_ge_atTop D.toNat] with n hn
  rw [map_pow, show (HahnSeries.single 1 1 : K⸨X⸩) = HahnSeries.single (1 : ℤ) 1 from rfl,
    valuation_single_zpow, ← WithZero.exp_nsmul, WithZero.exp_le_exp]
  simp only [smul_neg, nsmul_eq_mul, mul_one, neg_le_neg_iff]
  omega

end LaurentSeries
