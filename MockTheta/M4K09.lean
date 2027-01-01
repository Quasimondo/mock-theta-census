module

public import MockTheta.M4Data

/-!
# v106 Theorems 116, 117: kernel check of identity 9

`T₃N(1,2) − Q²T₂N(4,2) = (Q)∞(f(9) + Q·f(19))` below `Q^{18500}`, by Kronecker substitution
(`QSeries.Modular.kron`), evaluated by the kernel (`decide +kernel`, no `native_decide`).
-/

@[expose] public section

namespace MockTheta.M4

open QSeries.Modular

set_option maxRecDepth 100000 in
/-- The cheap checks for identity 9 (pieces, level `840`, shift `278`, list lengths). -/
theorem m4_chk9 : chk840 (posL m4_E9) (negL m4_E9) (278) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The Kronecker numbers of the two sides of identity 9 agree below `Q^{18500}`. -/
theorem m4_kron9 : kron 18500 (allL (posL m4_E9)) = kron 18500 (allL (negL m4_E9)) := by
  decide +kernel

end MockTheta.M4
