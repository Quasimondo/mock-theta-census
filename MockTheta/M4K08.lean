module

public import MockTheta.M4Data

/-!
# v106 Theorems 116, 117: kernel check of identity 8

`Q·T₄N(2,4) − T₁N(2,3) = (Q)∞(−f(3) + Q·f(17))` below `Q^{18500}`, by Kronecker substitution
(`QSeries.Modular.kron`), evaluated by the kernel (`decide +kernel`, no `native_decide`).
-/

@[expose] public section

namespace MockTheta.M4

open QSeries.Modular

set_option maxRecDepth 100000 in
/-- The cheap checks for identity 8 (pieces, level `840`, shift `62`, list lengths). -/
theorem m4_chk8 : chk840 (posL m4_E8) (negL m4_E8) (62) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The Kronecker numbers of the two sides of identity 8 agree below `Q^{18500}`. -/
theorem m4_kron8 : kron 18500 (allL (posL m4_E8)) = kron 18500 (allL (negL m4_E8)) := by
  decide +kernel

end MockTheta.M4
