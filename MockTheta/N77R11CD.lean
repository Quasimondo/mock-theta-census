module

public import MockTheta.N77R11CDefs

/-!
# `A_ε(h, k) ≠ 0` certificate, `k ∈ {39, 35}`

One `decide +kernel` check `n77_r11_check k h x0 x1` per cusp `0 < h < k`, `gcd(h, k) = 1`, and
the bounds `x0 ≤ 2⁶⁴φ^{−1/k} ≤ x1` (`n77_r11_xok`); collected in `n77_r11_ok_k`.
-/

@[expose] public section

namespace MockTheta.N77

set_option maxRecDepth 100000 in
theorem n77_r11_x39 : n77_r11_xok 39 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_1 : n77_r11_check 39 1 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_2 : n77_r11_check 39 2 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_4 : n77_r11_check 39 4 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_5 : n77_r11_check 39 5 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_7 : n77_r11_check 39 7 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_8 : n77_r11_check 39 8 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_10 : n77_r11_check 39 10 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_11 : n77_r11_check 39 11 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_14 : n77_r11_check 39 14 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_16 : n77_r11_check 39 16 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_17 : n77_r11_check 39 17 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_19 : n77_r11_check 39 19 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_20 : n77_r11_check 39 20 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_22 : n77_r11_check 39 22 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_23 : n77_r11_check 39 23 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_25 : n77_r11_check 39 25 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_28 : n77_r11_check 39 28 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_29 : n77_r11_check 39 29 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_31 : n77_r11_check 39 31 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_32 : n77_r11_check 39 32 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_34 : n77_r11_check 39 34 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_35 : n77_r11_check 39 35 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_37 : n77_r11_check 39 37 18220532493963261600
    18220532493963261603 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c39_38 : n77_r11_check 39 38 18220532493963261600
    18220532493963261603 = true := by decide +kernel

/-- The certificate at `k = 39`. -/
theorem n77_r11_ok_39 : n77_r11_xok 39 18220532493963261600 18220532493963261603 = true ∧
    ∀ h : ℕ, h < 39 → Nat.Coprime h 39 →
      n77_r11_check 39 h 18220532493963261600 18220532493963261603 = true := by
  refine ⟨n77_r11_x39, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c39_1
  · exact n77_r11_c39_2
  · exfalso; revert hc; decide
  · exact n77_r11_c39_4
  · exact n77_r11_c39_5
  · exfalso; revert hc; decide
  · exact n77_r11_c39_7
  · exact n77_r11_c39_8
  · exfalso; revert hc; decide
  · exact n77_r11_c39_10
  · exact n77_r11_c39_11
  · exfalso; revert hc; decide
  · exfalso; revert hc; decide
  · exact n77_r11_c39_14
  · exfalso; revert hc; decide
  · exact n77_r11_c39_16
  · exact n77_r11_c39_17
  · exfalso; revert hc; decide
  · exact n77_r11_c39_19
  · exact n77_r11_c39_20
  · exfalso; revert hc; decide
  · exact n77_r11_c39_22
  · exact n77_r11_c39_23
  · exfalso; revert hc; decide
  · exact n77_r11_c39_25
  · exfalso; revert hc; decide
  · exfalso; revert hc; decide
  · exact n77_r11_c39_28
  · exact n77_r11_c39_29
  · exfalso; revert hc; decide
  · exact n77_r11_c39_31
  · exact n77_r11_c39_32
  · exfalso; revert hc; decide
  · exact n77_r11_c39_34
  · exact n77_r11_c39_35
  · exfalso; revert hc; decide
  · exact n77_r11_c39_37
  · exact n77_r11_c39_38

set_option maxRecDepth 100000 in
theorem n77_r11_x35 : n77_r11_xok 35 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_1 : n77_r11_check 35 1 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_2 : n77_r11_check 35 2 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_3 : n77_r11_check 35 3 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_4 : n77_r11_check 35 4 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_6 : n77_r11_check 35 6 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_8 : n77_r11_check 35 8 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_9 : n77_r11_check 35 9 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_11 : n77_r11_check 35 11 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_12 : n77_r11_check 35 12 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_13 : n77_r11_check 35 13 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_16 : n77_r11_check 35 16 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_17 : n77_r11_check 35 17 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_18 : n77_r11_check 35 18 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_19 : n77_r11_check 35 19 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_22 : n77_r11_check 35 22 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_23 : n77_r11_check 35 23 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_24 : n77_r11_check 35 24 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_26 : n77_r11_check 35 26 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_27 : n77_r11_check 35 27 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_29 : n77_r11_check 35 29 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_31 : n77_r11_check 35 31 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_32 : n77_r11_check 35 32 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_33 : n77_r11_check 35 33 18194857016830745379
    18194857016830745382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c35_34 : n77_r11_check 35 34 18194857016830745379
    18194857016830745382 = true := by decide +kernel

/-- The certificate at `k = 35`. -/
theorem n77_r11_ok_35 : n77_r11_xok 35 18194857016830745379 18194857016830745382 = true ∧
    ∀ h : ℕ, h < 35 → Nat.Coprime h 35 →
      n77_r11_check 35 h 18194857016830745379 18194857016830745382 = true := by
  refine ⟨n77_r11_x35, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c35_1
  · exact n77_r11_c35_2
  · exact n77_r11_c35_3
  · exact n77_r11_c35_4
  · exfalso; revert hc; decide
  · exact n77_r11_c35_6
  · exfalso; revert hc; decide
  · exact n77_r11_c35_8
  · exact n77_r11_c35_9
  · exfalso; revert hc; decide
  · exact n77_r11_c35_11
  · exact n77_r11_c35_12
  · exact n77_r11_c35_13
  · exfalso; revert hc; decide
  · exfalso; revert hc; decide
  · exact n77_r11_c35_16
  · exact n77_r11_c35_17
  · exact n77_r11_c35_18
  · exact n77_r11_c35_19
  · exfalso; revert hc; decide
  · exfalso; revert hc; decide
  · exact n77_r11_c35_22
  · exact n77_r11_c35_23
  · exact n77_r11_c35_24
  · exfalso; revert hc; decide
  · exact n77_r11_c35_26
  · exact n77_r11_c35_27
  · exfalso; revert hc; decide
  · exact n77_r11_c35_29
  · exfalso; revert hc; decide
  · exact n77_r11_c35_31
  · exact n77_r11_c35_32
  · exact n77_r11_c35_33
  · exact n77_r11_c35_34

end MockTheta.N77
