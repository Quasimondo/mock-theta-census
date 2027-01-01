module

public import QSeries.Modular.ValenceSubgroup

/-!
# The index of `Γ₀(400)`

`[SL(2, ℤ) : Γ₀(400)] ≤ 720` (`index_Gamma0_fourHundred_le`), from `#unimodRows 400 = 115200`
(kernel evaluation) and `φ(400) = 160` via `index_Gamma0_le_of`. (The index is exactly
`400·(3/2)·(6/5) = 720`.)
-/

@[expose] public section

open CongruenceSubgroup

namespace QSeries.Modular

set_option maxRecDepth 100000 in
/-- `#unimodRows 400 = 115200` (kernel evaluation). -/
lemma unimodCount_fourHundred : unimodCount 400 400 = 115200 := by decide +kernel

/-- `φ(400) = 160`. -/
lemma totient_fourHundred : Nat.totient 400 = 160 := by decide +kernel

/-- `[SL(2, ℤ) : Γ₀(400)] ≤ 720`. -/
theorem index_Gamma0_fourHundred_le : (Gamma0 400).index ≤ 720 :=
  index_Gamma0_le_of unimodCount_fourHundred totient_fourHundred (by norm_num) (by norm_num)

end QSeries.Modular
