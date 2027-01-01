module

public import MockTheta.M4Data

/-!
# v106 Theorems 116, 117: kernel check of identity 3

`Q⁴T₁N(4,1) − Q·T₄N(1,1) = −Q(Q)∞f(15)` below `Q^{18500}`, by Kronecker substitution
(`QSeries.Modular.kron`), evaluated by the kernel (`decide +kernel`, no `native_decide`).
-/

@[expose] public section

namespace MockTheta.M4

open QSeries.Modular

set_option maxRecDepth 100000 in
/-- The cheap checks for identity 3 (pieces, level `840`, shift `-130`, list lengths). -/
theorem m4_chk3 : chk840 (posL m4_E3) (negL m4_E3) (-130) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The Kronecker numbers of the two sides of identity 3 agree below `Q^{18500}`. -/
theorem m4_kron3 : kron 18500 (allL (posL m4_E3)) = kron 18500 (allL (negL m4_E3)) := by
  decide +kernel

end MockTheta.M4
