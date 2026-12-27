module

public import MockTheta.N77R11CDefs

/-!
# `A_ε(h, k) ≠ 0` certificate, `k ∈ {45}`

One `decide +kernel` check `n77_r11_check k h x0 x1` per cusp `0 < h < k`, `gcd(h, k) = 1`, and
the bounds `x0 ≤ 2⁶⁴φ^{−1/k} ≤ x1` (`n77_r11_xok`); collected in `n77_r11_ok_k`.
-/

@[expose] public section

namespace MockTheta.N77

set_option maxRecDepth 100000 in
theorem n77_r11_x45 : n77_r11_xok 45 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_1 : n77_r11_check 45 1 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_2 : n77_r11_check 45 2 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_4 : n77_r11_check 45 4 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_7 : n77_r11_check 45 7 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_8 : n77_r11_check 45 8 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_11 : n77_r11_check 45 11 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_13 : n77_r11_check 45 13 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_14 : n77_r11_check 45 14 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_16 : n77_r11_check 45 16 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_17 : n77_r11_check 45 17 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_19 : n77_r11_check 45 19 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_22 : n77_r11_check 45 22 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_23 : n77_r11_check 45 23 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_26 : n77_r11_check 45 26 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_28 : n77_r11_check 45 28 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_29 : n77_r11_check 45 29 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_31 : n77_r11_check 45 31 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_32 : n77_r11_check 45 32 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_34 : n77_r11_check 45 34 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_37 : n77_r11_check 45 37 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_38 : n77_r11_check 45 38 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_41 : n77_r11_check 45 41 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_43 : n77_r11_check 45 43 18250533013683537961
    18250533013683537964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c45_44 : n77_r11_check 45 44 18250533013683537961
    18250533013683537964 = true := by decide +kernel

/-- The certificate at `k = 45`. -/
theorem n77_r11_ok_45 : n77_r11_xok 45 18250533013683537961 18250533013683537964 = true ∧
    ∀ h : ℕ, h < 45 → Nat.Coprime h 45 →
      n77_r11_check 45 h 18250533013683537961 18250533013683537964 = true := by
  refine ⟨n77_r11_x45, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c45_1
  · exact n77_r11_c45_2
  · exfalso; revert hc; decide
  · exact n77_r11_c45_4
  · exfalso; revert hc; decide
  · exfalso; revert hc; decide
  · exact n77_r11_c45_7
  · exact n77_r11_c45_8
  · exfalso; revert hc; decide
  · exfalso; revert hc; decide
  · exact n77_r11_c45_11
  · exfalso; revert hc; decide
  · exact n77_r11_c45_13
  · exact n77_r11_c45_14
  · exfalso; revert hc; decide
  · exact n77_r11_c45_16
  · exact n77_r11_c45_17
  · exfalso; revert hc; decide
  · exact n77_r11_c45_19
  · exfalso; revert hc; decide
  · exfalso; revert hc; decide
  · exact n77_r11_c45_22
  · exact n77_r11_c45_23
  · exfalso; revert hc; decide
  · exfalso; revert hc; decide
  · exact n77_r11_c45_26
  · exfalso; revert hc; decide
  · exact n77_r11_c45_28
  · exact n77_r11_c45_29
  · exfalso; revert hc; decide
  · exact n77_r11_c45_31
  · exact n77_r11_c45_32
  · exfalso; revert hc; decide
  · exact n77_r11_c45_34
  · exfalso; revert hc; decide
  · exfalso; revert hc; decide
  · exact n77_r11_c45_37
  · exact n77_r11_c45_38
  · exfalso; revert hc; decide
  · exfalso; revert hc; decide
  · exact n77_r11_c45_41
  · exfalso; revert hc; decide
  · exact n77_r11_c45_43
  · exact n77_r11_c45_44

end MockTheta.N77
