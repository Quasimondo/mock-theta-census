module

public import MockTheta.M4Data

/-!
# v106 Theorems 116, 117: kernel check of identity 4

`T₁N(2,1) − Q²T₄N(3,1) = (Q)∞(f(13) − Q²f(27))` below `Q^{18500}`, by Kronecker substitution
(`QSeries.Modular.kron`), evaluated by the kernel (`decide +kernel`, no `native_decide`).
-/

@[expose] public section

namespace MockTheta.M4

open QSeries.Modular

set_option maxRecDepth 100000 in
/-- The cheap checks for identity 4 (pieces, level `840`, shift `542`, list lengths). -/
theorem m4_chk4 : chk840 (posL m4_E4) (negL m4_E4) (542) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The Kronecker numbers of the two sides of identity 4 agree below `Q^{18500}`. -/
theorem m4_kron4 : kron 18500 (allL (posL m4_E4)) = kron 18500 (allL (negL m4_E4)) := by
  decide +kernel

end MockTheta.M4
