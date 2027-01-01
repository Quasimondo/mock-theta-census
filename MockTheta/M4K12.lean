module

public import MockTheta.M4Data

/-!
# v106 Theorems 116, 117: kernel check of identity 12

`−T₁N(3,2) + T₄N(2,2) = (Q)∞(Q·f(23) + Q³f(33))` below `Q^{18500}`, by Kronecker substitution
(`QSeries.Modular.kron`), evaluated by the kernel (`decide +kernel`, no `native_decide`).
-/

@[expose] public section

namespace MockTheta.M4

open QSeries.Modular

set_option maxRecDepth 100000 in
/-- The cheap checks for identity 12 (pieces, level `840`, shift `782`, list lengths). -/
theorem m4_chk12 : chk840 (posL m4_E12) (negL m4_E12) (782) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The Kronecker numbers of the two sides of identity 12 agree below `Q^{18500}`. -/
theorem m4_kron12 : kron 18500 (allL (posL m4_E12)) = kron 18500 (allL (negL m4_E12)) := by
  decide +kernel

end MockTheta.M4
