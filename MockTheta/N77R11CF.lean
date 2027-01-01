module

public import MockTheta.N77R11CDefs

/-!
# `A_ε(h, k) ≠ 0` certificate, `k ∈ {33, 31}`

One `decide +kernel` check `n77_r11_check k h x0 x1` per cusp `0 < h < k`, `gcd(h, k) = 1`, and
the bounds `x0 ≤ 2⁶⁴φ^{−1/k} ≤ x1` (`n77_r11_xok`); collected in `n77_r11_ok_k`.
-/

@[expose] public section

namespace MockTheta.N77

set_option maxRecDepth 100000 in
theorem n77_r11_x33 : n77_r11_xok 33 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_1 : n77_r11_check 33 1 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_2 : n77_r11_check 33 2 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_4 : n77_r11_check 33 4 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_5 : n77_r11_check 33 5 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_7 : n77_r11_check 33 7 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_8 : n77_r11_check 33 8 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_10 : n77_r11_check 33 10 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_13 : n77_r11_check 33 13 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_14 : n77_r11_check 33 14 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_16 : n77_r11_check 33 16 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_17 : n77_r11_check 33 17 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_19 : n77_r11_check 33 19 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_20 : n77_r11_check 33 20 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_23 : n77_r11_check 33 23 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_25 : n77_r11_check 33 25 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_26 : n77_r11_check 33 26 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_28 : n77_r11_check 33 28 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_29 : n77_r11_check 33 29 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_31 : n77_r11_check 33 31 18179702153634759504
    18179702153634759507 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c33_32 : n77_r11_check 33 32 18179702153634759504
    18179702153634759507 = true := by decide +kernel

/-- The certificate at `k = 33`. -/
theorem n77_r11_ok_33 : n77_r11_xok 33 18179702153634759504 18179702153634759507 = true ∧
    ∀ h : ℕ, h < 33 → Nat.Coprime h 33 →
      n77_r11_check 33 h 18179702153634759504 18179702153634759507 = true := by
  refine ⟨n77_r11_x33, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c33_1
  · exact n77_r11_c33_2
  · exfalso; revert hc; decide
  · exact n77_r11_c33_4
  · exact n77_r11_c33_5
  · exfalso; revert hc; decide
  · exact n77_r11_c33_7
  · exact n77_r11_c33_8
  · exfalso; revert hc; decide
  · exact n77_r11_c33_10
  · exfalso; revert hc; decide
  · exfalso; revert hc; decide
  · exact n77_r11_c33_13
  · exact n77_r11_c33_14
  · exfalso; revert hc; decide
  · exact n77_r11_c33_16
  · exact n77_r11_c33_17
  · exfalso; revert hc; decide
  · exact n77_r11_c33_19
  · exact n77_r11_c33_20
  · exfalso; revert hc; decide
  · exfalso; revert hc; decide
  · exact n77_r11_c33_23
  · exfalso; revert hc; decide
  · exact n77_r11_c33_25
  · exact n77_r11_c33_26
  · exfalso; revert hc; decide
  · exact n77_r11_c33_28
  · exact n77_r11_c33_29
  · exfalso; revert hc; decide
  · exact n77_r11_c33_31
  · exact n77_r11_c33_32

set_option maxRecDepth 100000 in
theorem n77_r11_x31 : n77_r11_xok 31 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_1 : n77_r11_check 31 1 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_2 : n77_r11_check 31 2 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_3 : n77_r11_check 31 3 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_4 : n77_r11_check 31 4 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_5 : n77_r11_check 31 5 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_6 : n77_r11_check 31 6 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_7 : n77_r11_check 31 7 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_8 : n77_r11_check 31 8 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_9 : n77_r11_check 31 9 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_10 : n77_r11_check 31 10 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_11 : n77_r11_check 31 11 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_12 : n77_r11_check 31 12 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_13 : n77_r11_check 31 13 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_14 : n77_r11_check 31 14 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_15 : n77_r11_check 31 15 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_16 : n77_r11_check 31 16 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_17 : n77_r11_check 31 17 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_18 : n77_r11_check 31 18 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_19 : n77_r11_check 31 19 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_20 : n77_r11_check 31 20 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_21 : n77_r11_check 31 21 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_22 : n77_r11_check 31 22 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_23 : n77_r11_check 31 23 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_24 : n77_r11_check 31 24 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_25 : n77_r11_check 31 25 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_26 : n77_r11_check 31 26 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_27 : n77_r11_check 31 27 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_28 : n77_r11_check 31 28 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_29 : n77_r11_check 31 29 18162606994668721517
    18162606994668721520 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c31_30 : n77_r11_check 31 30 18162606994668721517
    18162606994668721520 = true := by decide +kernel

/-- The certificate at `k = 31`. -/
theorem n77_r11_ok_31 : n77_r11_xok 31 18162606994668721517 18162606994668721520 = true ∧
    ∀ h : ℕ, h < 31 → Nat.Coprime h 31 →
      n77_r11_check 31 h 18162606994668721517 18162606994668721520 = true := by
  refine ⟨n77_r11_x31, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c31_1
  · exact n77_r11_c31_2
  · exact n77_r11_c31_3
  · exact n77_r11_c31_4
  · exact n77_r11_c31_5
  · exact n77_r11_c31_6
  · exact n77_r11_c31_7
  · exact n77_r11_c31_8
  · exact n77_r11_c31_9
  · exact n77_r11_c31_10
  · exact n77_r11_c31_11
  · exact n77_r11_c31_12
  · exact n77_r11_c31_13
  · exact n77_r11_c31_14
  · exact n77_r11_c31_15
  · exact n77_r11_c31_16
  · exact n77_r11_c31_17
  · exact n77_r11_c31_18
  · exact n77_r11_c31_19
  · exact n77_r11_c31_20
  · exact n77_r11_c31_21
  · exact n77_r11_c31_22
  · exact n77_r11_c31_23
  · exact n77_r11_c31_24
  · exact n77_r11_c31_25
  · exact n77_r11_c31_26
  · exact n77_r11_c31_27
  · exact n77_r11_c31_28
  · exact n77_r11_c31_29
  · exact n77_r11_c31_30

end MockTheta.N77
