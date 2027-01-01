module

public import QSeries.Modular.ValenceSubgroup

/-!
# The index of `Γ₀(320)`

`[SL(2, ℤ) : Γ₀(320)] ≤ 576` (`index_Gamma0_threeTwenty_le`), from `#unimodRows 320 = 73728`
(kernel evaluation) and `φ(320) = 128` via `index_Gamma0_le_of`. (The index is exactly
`320·(3/2)·(6/5) = 576`.)
-/

@[expose] public section

open CongruenceSubgroup

namespace QSeries.Modular

set_option maxRecDepth 100000 in
/-- `#unimodRows 320 = 73728` (kernel evaluation). -/
lemma unimodCount_threeTwenty : unimodCount 320 320 = 73728 := by decide +kernel

/-- `φ(320) = 128`. -/
lemma totient_threeTwenty : Nat.totient 320 = 128 := by decide +kernel

/-- `[SL(2, ℤ) : Γ₀(320)] ≤ 576`. -/
theorem index_Gamma0_threeTwenty_le : (Gamma0 320).index ≤ 576 :=
  index_Gamma0_le_of unimodCount_threeTwenty totient_threeTwenty (by norm_num) (by norm_num)

end QSeries.Modular
