module

public import MockTheta.M4Data

/-!
# v106 Theorems 116, 117: kernel check of identity 11

`−T₁N(1,2) + Q³T₄N(4,2) = −(Q)∞f(5)` below `Q^{18500}`, by Kronecker substitution
(`QSeries.Modular.kron`), evaluated by the kernel (`decide +kernel`, no `native_decide`).
-/

@[expose] public section

namespace MockTheta.M4

open QSeries.Modular

set_option maxRecDepth 100000 in
/-- The cheap checks for identity 11 (pieces, level `840`, shift `110`, list lengths). -/
theorem m4_chk11 : chk840 (posL m4_E11) (negL m4_E11) (110) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The Kronecker numbers of the two sides of identity 11 agree below `Q^{18500}`. -/
theorem m4_kron11 : kron 18500 (allL (posL m4_E11)) = kron 18500 (allL (negL m4_E11)) := by
  decide +kernel

end MockTheta.M4
