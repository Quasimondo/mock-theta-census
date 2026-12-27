module

public import MockTheta.N77R11CDefs

/-!
# `A_ε(h, k) ≠ 0` certificate, `k ∈ {29, 27, 25}`

One `decide +kernel` check `n77_r11_check k h x0 x1` per cusp `0 < h < k`, `gcd(h, k) = 1`, and
the bounds `x0 ≤ 2⁶⁴φ^{−1/k} ≤ x1` (`n77_r11_xok`); collected in `n77_r11_ok_k`.
-/

@[expose] public section

namespace MockTheta.N77

set_option maxRecDepth 100000 in
theorem n77_r11_x29 : n77_r11_xok 29 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_1 : n77_r11_check 29 1 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_2 : n77_r11_check 29 2 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_3 : n77_r11_check 29 3 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_4 : n77_r11_check 29 4 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_5 : n77_r11_check 29 5 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_6 : n77_r11_check 29 6 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_7 : n77_r11_check 29 7 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_8 : n77_r11_check 29 8 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_9 : n77_r11_check 29 9 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_10 : n77_r11_check 29 10 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_11 : n77_r11_check 29 11 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_12 : n77_r11_check 29 12 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_13 : n77_r11_check 29 13 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_14 : n77_r11_check 29 14 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_15 : n77_r11_check 29 15 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_16 : n77_r11_check 29 16 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_17 : n77_r11_check 29 17 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_18 : n77_r11_check 29 18 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_19 : n77_r11_check 29 19 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_20 : n77_r11_check 29 20 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_21 : n77_r11_check 29 21 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_22 : n77_r11_check 29 22 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_23 : n77_r11_check 29 23 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_24 : n77_r11_check 29 24 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_25 : n77_r11_check 29 25 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_26 : n77_r11_check 29 26 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_27 : n77_r11_check 29 27 18143173436056136258
    18143173436056136261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c29_28 : n77_r11_check 29 28 18143173436056136258
    18143173436056136261 = true := by decide +kernel

/-- The certificate at `k = 29`. -/
theorem n77_r11_ok_29 : n77_r11_xok 29 18143173436056136258 18143173436056136261 = true ∧
    ∀ h : ℕ, h < 29 → Nat.Coprime h 29 →
      n77_r11_check 29 h 18143173436056136258 18143173436056136261 = true := by
  refine ⟨n77_r11_x29, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c29_1
  · exact n77_r11_c29_2
  · exact n77_r11_c29_3
  · exact n77_r11_c29_4
  · exact n77_r11_c29_5
  · exact n77_r11_c29_6
  · exact n77_r11_c29_7
  · exact n77_r11_c29_8
  · exact n77_r11_c29_9
  · exact n77_r11_c29_10
  · exact n77_r11_c29_11
  · exact n77_r11_c29_12
  · exact n77_r11_c29_13
  · exact n77_r11_c29_14
  · exact n77_r11_c29_15
  · exact n77_r11_c29_16
  · exact n77_r11_c29_17
  · exact n77_r11_c29_18
  · exact n77_r11_c29_19
  · exact n77_r11_c29_20
  · exact n77_r11_c29_21
  · exact n77_r11_c29_22
  · exact n77_r11_c29_23
  · exact n77_r11_c29_24
  · exact n77_r11_c29_25
  · exact n77_r11_c29_26
  · exact n77_r11_c29_27
  · exact n77_r11_c29_28

set_option maxRecDepth 100000 in
theorem n77_r11_x27 : n77_r11_xok 27 18120886472766554167
    18120886472766554170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c27_1 : n77_r11_check 27 1 18120886472766554167
    18120886472766554170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c27_2 : n77_r11_check 27 2 18120886472766554167
    18120886472766554170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c27_4 : n77_r11_check 27 4 18120886472766554167
    18120886472766554170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c27_5 : n77_r11_check 27 5 18120886472766554167
    18120886472766554170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c27_7 : n77_r11_check 27 7 18120886472766554167
    18120886472766554170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c27_8 : n77_r11_check 27 8 18120886472766554167
    18120886472766554170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c27_10 : n77_r11_check 27 10 18120886472766554167
    18120886472766554170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c27_11 : n77_r11_check 27 11 18120886472766554167
    18120886472766554170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c27_13 : n77_r11_check 27 13 18120886472766554167
    18120886472766554170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c27_14 : n77_r11_check 27 14 18120886472766554167
    18120886472766554170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c27_16 : n77_r11_check 27 16 18120886472766554167
    18120886472766554170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c27_17 : n77_r11_check 27 17 18120886472766554167
    18120886472766554170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c27_19 : n77_r11_check 27 19 18120886472766554167
    18120886472766554170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c27_20 : n77_r11_check 27 20 18120886472766554167
    18120886472766554170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c27_22 : n77_r11_check 27 22 18120886472766554167
    18120886472766554170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c27_23 : n77_r11_check 27 23 18120886472766554167
    18120886472766554170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c27_25 : n77_r11_check 27 25 18120886472766554167
    18120886472766554170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c27_26 : n77_r11_check 27 26 18120886472766554167
    18120886472766554170 = true := by decide +kernel

/-- The certificate at `k = 27`. -/
theorem n77_r11_ok_27 : n77_r11_xok 27 18120886472766554167 18120886472766554170 = true ∧
    ∀ h : ℕ, h < 27 → Nat.Coprime h 27 →
      n77_r11_check 27 h 18120886472766554167 18120886472766554170 = true := by
  refine ⟨n77_r11_x27, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c27_1
  · exact n77_r11_c27_2
  · exfalso; revert hc; decide
  · exact n77_r11_c27_4
  · exact n77_r11_c27_5
  · exfalso; revert hc; decide
  · exact n77_r11_c27_7
  · exact n77_r11_c27_8
  · exfalso; revert hc; decide
  · exact n77_r11_c27_10
  · exact n77_r11_c27_11
  · exfalso; revert hc; decide
  · exact n77_r11_c27_13
  · exact n77_r11_c27_14
  · exfalso; revert hc; decide
  · exact n77_r11_c27_16
  · exact n77_r11_c27_17
  · exfalso; revert hc; decide
  · exact n77_r11_c27_19
  · exact n77_r11_c27_20
  · exfalso; revert hc; decide
  · exact n77_r11_c27_22
  · exact n77_r11_c27_23
  · exfalso; revert hc; decide
  · exact n77_r11_c27_25
  · exact n77_r11_c27_26

set_option maxRecDepth 100000 in
theorem n77_r11_x25 : n77_r11_xok 25 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_1 : n77_r11_check 25 1 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_2 : n77_r11_check 25 2 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_3 : n77_r11_check 25 3 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_4 : n77_r11_check 25 4 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_6 : n77_r11_check 25 6 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_7 : n77_r11_check 25 7 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_8 : n77_r11_check 25 8 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_9 : n77_r11_check 25 9 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_11 : n77_r11_check 25 11 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_12 : n77_r11_check 25 12 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_13 : n77_r11_check 25 13 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_14 : n77_r11_check 25 14 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_16 : n77_r11_check 25 16 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_17 : n77_r11_check 25 17 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_18 : n77_r11_check 25 18 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_19 : n77_r11_check 25 19 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_21 : n77_r11_check 25 21 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_22 : n77_r11_check 25 22 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_23 : n77_r11_check 25 23 18095067891220868836
    18095067891220868839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c25_24 : n77_r11_check 25 24 18095067891220868836
    18095067891220868839 = true := by decide +kernel

/-- The certificate at `k = 25`. -/
theorem n77_r11_ok_25 : n77_r11_xok 25 18095067891220868836 18095067891220868839 = true ∧
    ∀ h : ℕ, h < 25 → Nat.Coprime h 25 →
      n77_r11_check 25 h 18095067891220868836 18095067891220868839 = true := by
  refine ⟨n77_r11_x25, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c25_1
  · exact n77_r11_c25_2
  · exact n77_r11_c25_3
  · exact n77_r11_c25_4
  · exfalso; revert hc; decide
  · exact n77_r11_c25_6
  · exact n77_r11_c25_7
  · exact n77_r11_c25_8
  · exact n77_r11_c25_9
  · exfalso; revert hc; decide
  · exact n77_r11_c25_11
  · exact n77_r11_c25_12
  · exact n77_r11_c25_13
  · exact n77_r11_c25_14
  · exfalso; revert hc; decide
  · exact n77_r11_c25_16
  · exact n77_r11_c25_17
  · exact n77_r11_c25_18
  · exact n77_r11_c25_19
  · exfalso; revert hc; decide
  · exact n77_r11_c25_21
  · exact n77_r11_c25_22
  · exact n77_r11_c25_23
  · exact n77_r11_c25_24

end MockTheta.N77
