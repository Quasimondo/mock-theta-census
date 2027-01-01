module

public import MockTheta.M4Data

/-!
# v106 Theorems 116, 117: kernel check of identity 1

`T₂N(1,1) − Q⁴T₃N(4,1) = (Q)∞(f(1) + Q³f(29))` below `Q^{18500}`, by Kronecker substitution
(`QSeries.Modular.kron`), evaluated by the kernel (`decide +kernel`, no `native_decide`).
-/

@[expose] public section

namespace MockTheta.M4

open QSeries.Modular

set_option maxRecDepth 100000 in
/-- The cheap checks for identity 1 (pieces, level `840`, shift `38`, list lengths). -/
theorem m4_chk1 : chk840 (posL m4_E1) (negL m4_E1) (38) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The Kronecker numbers of the two sides of identity 1 agree below `Q^{18500}`. -/
theorem m4_kron1 : kron 18500 (allL (posL m4_E1)) = kron 18500 (allL (negL m4_E1)) := by
  decide +kernel

end MockTheta.M4
