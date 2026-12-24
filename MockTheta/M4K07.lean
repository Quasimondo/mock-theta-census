module

public import MockTheta.M4Data

/-!
# v106 Theorems 116, 117: kernel check of identity 7

`Q·T₄N(1,3) − Q·T₁N(1,4) = Q²(Q)∞f(25)` below `Q^{18500}`, by Kronecker substitution
(`QSeries.Modular.kron`), evaluated by the kernel (`decide +kernel`, no `native_decide`).
-/

@[expose] public section

namespace MockTheta.M4

open QSeries.Modular

set_option maxRecDepth 100000 in
/-- The cheap checks for identity 7 (pieces, level `840`, shift `230`, list lengths). -/
theorem m4_chk7 : chk840 (posL m4_E7) (negL m4_E7) (230) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The Kronecker numbers of the two sides of identity 7 agree below `Q^{18500}`. -/
theorem m4_kron7 : kron 18500 (allL (posL m4_E7)) = kron 18500 (allL (negL m4_E7)) := by
  decide +kernel

end MockTheta.M4
