module

public import QSeries.Modular.ValenceIndex

/-!
# The index of `Γ(840)`

`unimodCount_840`: there are `442 368 = 840²·∏_{p ∣ 840}(1 − p⁻²)` unimodular rows mod `840`
(kernel evaluation, `decide +kernel`, about 40 s); so `[SL(2, ℤ) : Γ(840)] ≤ 371 589 120` and
`μ = [PSL(2, ℤ) : Γ̄(840)] ≤ 185 794 560` (both are equalities; only the bounds are used).
-/

@[expose] public section

open UpperHalfPlane ModularForm ModularFormClass CongruenceSubgroup
open scoped MatrixGroups

namespace QSeries.Modular

set_option maxRecDepth 100000 in
/-- `#{(a, b) mod 840 : gcd(a, b, 840) = 1} = 442 368`, by kernel evaluation. -/
theorem unimodCount_840 : unimodCount 840 840 = 442368 := by decide +kernel

/-- `[SL(2, ℤ) : Γ(840)] ≤ 371 589 120`. -/
theorem card_quot_Gamma840_le :
    Nat.card (𝒮ℒ ⧸ (Gamma 840 : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) ≤ 371589120 := by
  have h := card_quot_Gamma_le_rows 840
  rwa [← unimodCount_eq, unimodCount_840] at h

/-- `μ = [PSL(2, ℤ) : Γ̄(840)] ≤ 185 794 560`. -/
theorem index_adjoinNegOne_Gamma840_le : (Gamma 840).adjoinNegOne.index ≤ 185794560 := by
  have h := card_quot_Gamma840_le
  rw [card_quot_Gamma_eq_index, index_Gamma_eq_two_mul (by norm_num)] at h
  omega

/-- **Sturm bound on `Γ(840)` in weight one**: a modular form of weight `1` on `Γ(840)` whose
`q_840`-expansion vanishes below `q_840^{840·18433}` (that is, below `Q^{18433}`, `Q = q_840^840`)
is zero. -/
theorem eq_zero_of_qExpansion_coeff_840 (f : ModularForm (Gamma 840) 1)
    (h : ∀ n < 840 * 18433, (qExpansion 840 f).coeff n = 0) : f = 0 := by
  refine eq_zero_of_qExpansion_coeff (by norm_num) f _ ?_ h
  have := card_quot_Gamma840_le
  have e : ((1 : ℤ) * (Nat.card (𝒮ℒ ⧸ (Gamma 840 : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) :
      ℤ)).toNat = Nat.card (𝒮ℒ ⧸ (Gamma 840 : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) := by
    rw [one_mul, Int.toNat_natCast]
  rw [e]
  omega

end QSeries.Modular
