module

public import MockTheta.M4Data

/-!
# v106 Theorems 116, 117: kernel check of identity 2

`Q·T₂N(3,1) − T₃N(2,1) = −(Q)∞f(15)` below `Q^{18500}`, by Kronecker substitution
(`QSeries.Modular.kron`), evaluated by the kernel (`decide +kernel`, no `native_decide`).
-/

@[expose] public section

namespace MockTheta.M4

open QSeries.Modular

set_option maxRecDepth 100000 in
/-- The cheap checks for identity 2 (pieces, level `840`, shift `710`, list lengths). -/
theorem m4_chk2 : chk840 (posL m4_E2) (negL m4_E2) (710) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The Kronecker numbers of the two sides of identity 2 agree below `Q^{18500}`. -/
theorem m4_kron2 : kron 18500 (allL (posL m4_E2)) = kron 18500 (allL (negL m4_E2)) := by
  decide +kernel

end MockTheta.M4
