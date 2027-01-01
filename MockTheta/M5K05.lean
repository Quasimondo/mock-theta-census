module

public import MockTheta.M5Data

/-!
# v108 Theorem 119: kernel check of row `a = (3,3)`, column `(3,1)`

The 17 identities `35·√5·L = 5·R` in `ℤ[ζ₁₄₀]` for `(i, j) = (2, 0)` and `k = 1, 3, …, 33`
(`MockTheta.M5.m5_poly`), each reduced modulo `Φ₁₄₀` by the kernel (`decide +kernel`, no
`native_decide`).
-/

@[expose] public section

namespace MockTheta.M5

set_option maxRecDepth 100000 in
/-- The identities of row `2`, column `0` hold modulo `Φ₁₄₀`. -/
theorem m5_kron20 : m5_checkRow 2 0 = true := by decide +kernel

end MockTheta.M5
