module

public import MockTheta.M4Data

/-!
# v106 Theorems 116, 117: kernel check of identity 5

`−T₂N(1,3) + Q·T₃N(1,4) = (Q)∞(−f(11) + Q³f(31))` below `Q^{18500}`, by Kronecker substitution
(`QSeries.Modular.kron`), evaluated by the kernel (`decide +kernel`, no `native_decide`).
-/

@[expose] public section

namespace MockTheta.M4

open QSeries.Modular

set_option maxRecDepth 100000 in
/-- The cheap checks for identity 5 (pieces, level `840`, shift `398`, list lengths). -/
theorem m4_chk5 : chk840 (posL m4_E5) (negL m4_E5) (398) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The Kronecker numbers of the two sides of identity 5 agree below `Q^{18500}`. -/
theorem m4_kron5 : kron 18500 (allL (posL m4_E5)) = kron 18500 (allL (negL m4_E5)) := by
  decide +kernel

end MockTheta.M4
