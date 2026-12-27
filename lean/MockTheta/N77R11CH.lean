module

public import MockTheta.N77R11CDefs

/-!
# `A_ε(h, k) ≠ 0` certificate, `k ∈ {23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3}`

One `decide +kernel` check `n77_r11_check k h x0 x1` per cusp `0 < h < k`, `gcd(h, k) = 1`, and
the bounds `x0 ≤ 2⁶⁴φ^{−1/k} ≤ x1` (`n77_r11_xok`); collected in `n77_r11_ok_k`.
-/

@[expose] public section

namespace MockTheta.N77

set_option maxRecDepth 100000 in
theorem n77_r11_x23 : n77_r11_xok 23 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_1 : n77_r11_check 23 1 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_2 : n77_r11_check 23 2 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_3 : n77_r11_check 23 3 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_4 : n77_r11_check 23 4 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_5 : n77_r11_check 23 5 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_6 : n77_r11_check 23 6 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_7 : n77_r11_check 23 7 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_8 : n77_r11_check 23 8 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_9 : n77_r11_check 23 9 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_10 : n77_r11_check 23 10 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_11 : n77_r11_check 23 11 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_12 : n77_r11_check 23 12 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_13 : n77_r11_check 23 13 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_14 : n77_r11_check 23 14 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_15 : n77_r11_check 23 15 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_16 : n77_r11_check 23 16 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_17 : n77_r11_check 23 17 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_18 : n77_r11_check 23 18 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_19 : n77_r11_check 23 19 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_20 : n77_r11_check 23 20 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_21 : n77_r11_check 23 21 18064806056657354383
    18064806056657354386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c23_22 : n77_r11_check 23 22 18064806056657354383
    18064806056657354386 = true := by decide +kernel

/-- The certificate at `k = 23`. -/
theorem n77_r11_ok_23 : n77_r11_xok 23 18064806056657354383 18064806056657354386 = true ∧
    ∀ h : ℕ, h < 23 → Nat.Coprime h 23 →
      n77_r11_check 23 h 18064806056657354383 18064806056657354386 = true := by
  refine ⟨n77_r11_x23, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c23_1
  · exact n77_r11_c23_2
  · exact n77_r11_c23_3
  · exact n77_r11_c23_4
  · exact n77_r11_c23_5
  · exact n77_r11_c23_6
  · exact n77_r11_c23_7
  · exact n77_r11_c23_8
  · exact n77_r11_c23_9
  · exact n77_r11_c23_10
  · exact n77_r11_c23_11
  · exact n77_r11_c23_12
  · exact n77_r11_c23_13
  · exact n77_r11_c23_14
  · exact n77_r11_c23_15
  · exact n77_r11_c23_16
  · exact n77_r11_c23_17
  · exact n77_r11_c23_18
  · exact n77_r11_c23_19
  · exact n77_r11_c23_20
  · exact n77_r11_c23_21
  · exact n77_r11_c23_22

set_option maxRecDepth 100000 in
theorem n77_r11_x21 : n77_r11_xok 21 18028846043296458798
    18028846043296458801 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c21_1 : n77_r11_check 21 1 18028846043296458798
    18028846043296458801 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c21_2 : n77_r11_check 21 2 18028846043296458798
    18028846043296458801 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c21_4 : n77_r11_check 21 4 18028846043296458798
    18028846043296458801 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c21_5 : n77_r11_check 21 5 18028846043296458798
    18028846043296458801 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c21_8 : n77_r11_check 21 8 18028846043296458798
    18028846043296458801 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c21_10 : n77_r11_check 21 10 18028846043296458798
    18028846043296458801 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c21_11 : n77_r11_check 21 11 18028846043296458798
    18028846043296458801 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c21_13 : n77_r11_check 21 13 18028846043296458798
    18028846043296458801 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c21_16 : n77_r11_check 21 16 18028846043296458798
    18028846043296458801 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c21_17 : n77_r11_check 21 17 18028846043296458798
    18028846043296458801 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c21_19 : n77_r11_check 21 19 18028846043296458798
    18028846043296458801 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c21_20 : n77_r11_check 21 20 18028846043296458798
    18028846043296458801 = true := by decide +kernel

/-- The certificate at `k = 21`. -/
theorem n77_r11_ok_21 : n77_r11_xok 21 18028846043296458798 18028846043296458801 = true ∧
    ∀ h : ℕ, h < 21 → Nat.Coprime h 21 →
      n77_r11_check 21 h 18028846043296458798 18028846043296458801 = true := by
  refine ⟨n77_r11_x21, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c21_1
  · exact n77_r11_c21_2
  · exfalso; revert hc; decide
  · exact n77_r11_c21_4
  · exact n77_r11_c21_5
  · exfalso; revert hc; decide
  · exfalso; revert hc; decide
  · exact n77_r11_c21_8
  · exfalso; revert hc; decide
  · exact n77_r11_c21_10
  · exact n77_r11_c21_11
  · exfalso; revert hc; decide
  · exact n77_r11_c21_13
  · exfalso; revert hc; decide
  · exfalso; revert hc; decide
  · exact n77_r11_c21_16
  · exact n77_r11_c21_17
  · exfalso; revert hc; decide
  · exact n77_r11_c21_19
  · exact n77_r11_c21_20

set_option maxRecDepth 100000 in
theorem n77_r11_x19 : n77_r11_xok 19 17985411261133587818
    17985411261133587821 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c19_1 : n77_r11_check 19 1 17985411261133587818
    17985411261133587821 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c19_2 : n77_r11_check 19 2 17985411261133587818
    17985411261133587821 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c19_3 : n77_r11_check 19 3 17985411261133587818
    17985411261133587821 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c19_4 : n77_r11_check 19 4 17985411261133587818
    17985411261133587821 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c19_5 : n77_r11_check 19 5 17985411261133587818
    17985411261133587821 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c19_6 : n77_r11_check 19 6 17985411261133587818
    17985411261133587821 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c19_7 : n77_r11_check 19 7 17985411261133587818
    17985411261133587821 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c19_8 : n77_r11_check 19 8 17985411261133587818
    17985411261133587821 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c19_9 : n77_r11_check 19 9 17985411261133587818
    17985411261133587821 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c19_10 : n77_r11_check 19 10 17985411261133587818
    17985411261133587821 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c19_11 : n77_r11_check 19 11 17985411261133587818
    17985411261133587821 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c19_12 : n77_r11_check 19 12 17985411261133587818
    17985411261133587821 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c19_13 : n77_r11_check 19 13 17985411261133587818
    17985411261133587821 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c19_14 : n77_r11_check 19 14 17985411261133587818
    17985411261133587821 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c19_15 : n77_r11_check 19 15 17985411261133587818
    17985411261133587821 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c19_16 : n77_r11_check 19 16 17985411261133587818
    17985411261133587821 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c19_17 : n77_r11_check 19 17 17985411261133587818
    17985411261133587821 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c19_18 : n77_r11_check 19 18 17985411261133587818
    17985411261133587821 = true := by decide +kernel

/-- The certificate at `k = 19`. -/
theorem n77_r11_ok_19 : n77_r11_xok 19 17985411261133587818 17985411261133587821 = true ∧
    ∀ h : ℕ, h < 19 → Nat.Coprime h 19 →
      n77_r11_check 19 h 17985411261133587818 17985411261133587821 = true := by
  refine ⟨n77_r11_x19, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c19_1
  · exact n77_r11_c19_2
  · exact n77_r11_c19_3
  · exact n77_r11_c19_4
  · exact n77_r11_c19_5
  · exact n77_r11_c19_6
  · exact n77_r11_c19_7
  · exact n77_r11_c19_8
  · exact n77_r11_c19_9
  · exact n77_r11_c19_10
  · exact n77_r11_c19_11
  · exact n77_r11_c19_12
  · exact n77_r11_c19_13
  · exact n77_r11_c19_14
  · exact n77_r11_c19_15
  · exact n77_r11_c19_16
  · exact n77_r11_c19_17
  · exact n77_r11_c19_18

set_option maxRecDepth 100000 in
theorem n77_r11_x17 : n77_r11_xok 17 17931900974493863417
    17931900974493863420 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c17_1 : n77_r11_check 17 1 17931900974493863417
    17931900974493863420 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c17_2 : n77_r11_check 17 2 17931900974493863417
    17931900974493863420 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c17_3 : n77_r11_check 17 3 17931900974493863417
    17931900974493863420 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c17_4 : n77_r11_check 17 4 17931900974493863417
    17931900974493863420 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c17_5 : n77_r11_check 17 5 17931900974493863417
    17931900974493863420 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c17_6 : n77_r11_check 17 6 17931900974493863417
    17931900974493863420 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c17_7 : n77_r11_check 17 7 17931900974493863417
    17931900974493863420 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c17_8 : n77_r11_check 17 8 17931900974493863417
    17931900974493863420 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c17_9 : n77_r11_check 17 9 17931900974493863417
    17931900974493863420 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c17_10 : n77_r11_check 17 10 17931900974493863417
    17931900974493863420 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c17_11 : n77_r11_check 17 11 17931900974493863417
    17931900974493863420 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c17_12 : n77_r11_check 17 12 17931900974493863417
    17931900974493863420 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c17_13 : n77_r11_check 17 13 17931900974493863417
    17931900974493863420 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c17_14 : n77_r11_check 17 14 17931900974493863417
    17931900974493863420 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c17_15 : n77_r11_check 17 15 17931900974493863417
    17931900974493863420 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c17_16 : n77_r11_check 17 16 17931900974493863417
    17931900974493863420 = true := by decide +kernel

/-- The certificate at `k = 17`. -/
theorem n77_r11_ok_17 : n77_r11_xok 17 17931900974493863417 17931900974493863420 = true ∧
    ∀ h : ℕ, h < 17 → Nat.Coprime h 17 →
      n77_r11_check 17 h 17931900974493863417 17931900974493863420 = true := by
  refine ⟨n77_r11_x17, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c17_1
  · exact n77_r11_c17_2
  · exact n77_r11_c17_3
  · exact n77_r11_c17_4
  · exact n77_r11_c17_5
  · exact n77_r11_c17_6
  · exact n77_r11_c17_7
  · exact n77_r11_c17_8
  · exact n77_r11_c17_9
  · exact n77_r11_c17_10
  · exact n77_r11_c17_11
  · exact n77_r11_c17_12
  · exact n77_r11_c17_13
  · exact n77_r11_c17_14
  · exact n77_r11_c17_15
  · exact n77_r11_c17_16

set_option maxRecDepth 100000 in
theorem n77_r11_x15 : n77_r11_xok 15 17864349763903945806
    17864349763903945809 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c15_1 : n77_r11_check 15 1 17864349763903945806
    17864349763903945809 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c15_2 : n77_r11_check 15 2 17864349763903945806
    17864349763903945809 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c15_4 : n77_r11_check 15 4 17864349763903945806
    17864349763903945809 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c15_7 : n77_r11_check 15 7 17864349763903945806
    17864349763903945809 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c15_8 : n77_r11_check 15 8 17864349763903945806
    17864349763903945809 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c15_11 : n77_r11_check 15 11 17864349763903945806
    17864349763903945809 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c15_13 : n77_r11_check 15 13 17864349763903945806
    17864349763903945809 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c15_14 : n77_r11_check 15 14 17864349763903945806
    17864349763903945809 = true := by decide +kernel

/-- The certificate at `k = 15`. -/
theorem n77_r11_ok_15 : n77_r11_xok 15 17864349763903945806 17864349763903945809 = true ∧
    ∀ h : ℕ, h < 15 → Nat.Coprime h 15 →
      n77_r11_check 15 h 17864349763903945806 17864349763903945809 = true := by
  refine ⟨n77_r11_x15, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c15_1
  · exact n77_r11_c15_2
  · exfalso; revert hc; decide
  · exact n77_r11_c15_4
  · exfalso; revert hc; decide
  · exfalso; revert hc; decide
  · exact n77_r11_c15_7
  · exact n77_r11_c15_8
  · exfalso; revert hc; decide
  · exfalso; revert hc; decide
  · exact n77_r11_c15_11
  · exfalso; revert hc; decide
  · exact n77_r11_c15_13
  · exact n77_r11_c15_14

set_option maxRecDepth 100000 in
theorem n77_r11_x13 : n77_r11_xok 13 17776397383562911233
    17776397383562911236 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c13_1 : n77_r11_check 13 1 17776397383562911233
    17776397383562911236 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c13_2 : n77_r11_check 13 2 17776397383562911233
    17776397383562911236 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c13_3 : n77_r11_check 13 3 17776397383562911233
    17776397383562911236 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c13_4 : n77_r11_check 13 4 17776397383562911233
    17776397383562911236 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c13_5 : n77_r11_check 13 5 17776397383562911233
    17776397383562911236 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c13_6 : n77_r11_check 13 6 17776397383562911233
    17776397383562911236 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c13_7 : n77_r11_check 13 7 17776397383562911233
    17776397383562911236 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c13_8 : n77_r11_check 13 8 17776397383562911233
    17776397383562911236 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c13_9 : n77_r11_check 13 9 17776397383562911233
    17776397383562911236 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c13_10 : n77_r11_check 13 10 17776397383562911233
    17776397383562911236 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c13_11 : n77_r11_check 13 11 17776397383562911233
    17776397383562911236 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c13_12 : n77_r11_check 13 12 17776397383562911233
    17776397383562911236 = true := by decide +kernel

/-- The certificate at `k = 13`. -/
theorem n77_r11_ok_13 : n77_r11_xok 13 17776397383562911233 17776397383562911236 = true ∧
    ∀ h : ℕ, h < 13 → Nat.Coprime h 13 →
      n77_r11_check 13 h 17776397383562911233 17776397383562911236 = true := by
  refine ⟨n77_r11_x13, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c13_1
  · exact n77_r11_c13_2
  · exact n77_r11_c13_3
  · exact n77_r11_c13_4
  · exact n77_r11_c13_5
  · exact n77_r11_c13_6
  · exact n77_r11_c13_7
  · exact n77_r11_c13_8
  · exact n77_r11_c13_9
  · exact n77_r11_c13_10
  · exact n77_r11_c13_11
  · exact n77_r11_c13_12

set_option maxRecDepth 100000 in
theorem n77_r11_x11 : n77_r11_xok 11 17657159744875444693
    17657159744875444696 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c11_1 : n77_r11_check 11 1 17657159744875444693
    17657159744875444696 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c11_2 : n77_r11_check 11 2 17657159744875444693
    17657159744875444696 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c11_3 : n77_r11_check 11 3 17657159744875444693
    17657159744875444696 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c11_4 : n77_r11_check 11 4 17657159744875444693
    17657159744875444696 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c11_5 : n77_r11_check 11 5 17657159744875444693
    17657159744875444696 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c11_6 : n77_r11_check 11 6 17657159744875444693
    17657159744875444696 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c11_7 : n77_r11_check 11 7 17657159744875444693
    17657159744875444696 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c11_8 : n77_r11_check 11 8 17657159744875444693
    17657159744875444696 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c11_9 : n77_r11_check 11 9 17657159744875444693
    17657159744875444696 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c11_10 : n77_r11_check 11 10 17657159744875444693
    17657159744875444696 = true := by decide +kernel

/-- The certificate at `k = 11`. -/
theorem n77_r11_ok_11 : n77_r11_xok 11 17657159744875444693 17657159744875444696 = true ∧
    ∀ h : ℕ, h < 11 → Nat.Coprime h 11 →
      n77_r11_check 11 h 17657159744875444693 17657159744875444696 = true := by
  refine ⟨n77_r11_x11, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c11_1
  · exact n77_r11_c11_2
  · exact n77_r11_c11_3
  · exact n77_r11_c11_4
  · exact n77_r11_c11_5
  · exact n77_r11_c11_6
  · exact n77_r11_c11_7
  · exact n77_r11_c11_8
  · exact n77_r11_c11_9
  · exact n77_r11_c11_10

set_option maxRecDepth 100000 in
theorem n77_r11_x9 : n77_r11_xok 9 17486338193400707355
    17486338193400707358 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c9_1 : n77_r11_check 9 1 17486338193400707355
    17486338193400707358 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c9_2 : n77_r11_check 9 2 17486338193400707355
    17486338193400707358 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c9_4 : n77_r11_check 9 4 17486338193400707355
    17486338193400707358 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c9_5 : n77_r11_check 9 5 17486338193400707355
    17486338193400707358 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c9_7 : n77_r11_check 9 7 17486338193400707355
    17486338193400707358 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c9_8 : n77_r11_check 9 8 17486338193400707355
    17486338193400707358 = true := by decide +kernel

/-- The certificate at `k = 9`. -/
theorem n77_r11_ok_9 : n77_r11_xok 9 17486338193400707355 17486338193400707358 = true ∧
    ∀ h : ℕ, h < 9 → Nat.Coprime h 9 →
      n77_r11_check 9 h 17486338193400707355 17486338193400707358 = true := by
  refine ⟨n77_r11_x9, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c9_1
  · exact n77_r11_c9_2
  · exfalso; revert hc; decide
  · exact n77_r11_c9_4
  · exact n77_r11_c9_5
  · exfalso; revert hc; decide
  · exact n77_r11_c9_7
  · exact n77_r11_c9_8

set_option maxRecDepth 100000 in
theorem n77_r11_x7 : n77_r11_xok 7 17221237069083481601
    17221237069083481604 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c7_1 : n77_r11_check 7 1 17221237069083481601
    17221237069083481604 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c7_2 : n77_r11_check 7 2 17221237069083481601
    17221237069083481604 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c7_3 : n77_r11_check 7 3 17221237069083481601
    17221237069083481604 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c7_4 : n77_r11_check 7 4 17221237069083481601
    17221237069083481604 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c7_5 : n77_r11_check 7 5 17221237069083481601
    17221237069083481604 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c7_6 : n77_r11_check 7 6 17221237069083481601
    17221237069083481604 = true := by decide +kernel

/-- The certificate at `k = 7`. -/
theorem n77_r11_ok_7 : n77_r11_xok 7 17221237069083481601 17221237069083481604 = true ∧
    ∀ h : ℕ, h < 7 → Nat.Coprime h 7 →
      n77_r11_check 7 h 17221237069083481601 17221237069083481604 = true := by
  refine ⟨n77_r11_x7, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c7_1
  · exact n77_r11_c7_2
  · exact n77_r11_c7_3
  · exact n77_r11_c7_4
  · exact n77_r11_c7_5
  · exact n77_r11_c7_6

set_option maxRecDepth 100000 in
theorem n77_r11_x5 : n77_r11_xok 5 16754142094629695173
    16754142094629695176 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c5_1 : n77_r11_check 5 1 16754142094629695173
    16754142094629695176 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c5_2 : n77_r11_check 5 2 16754142094629695173
    16754142094629695176 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c5_3 : n77_r11_check 5 3 16754142094629695173
    16754142094629695176 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c5_4 : n77_r11_check 5 4 16754142094629695173
    16754142094629695176 = true := by decide +kernel

/-- The certificate at `k = 5`. -/
theorem n77_r11_ok_5 : n77_r11_xok 5 16754142094629695173 16754142094629695176 = true ∧
    ∀ h : ℕ, h < 5 → Nat.Coprime h 5 →
      n77_r11_check 5 h 16754142094629695173 16754142094629695176 = true := by
  refine ⟨n77_r11_x5, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c5_1
  · exact n77_r11_c5_2
  · exact n77_r11_c5_3
  · exact n77_r11_c5_4

set_option maxRecDepth 100000 in
theorem n77_r11_x3 : n77_r11_xok 3 15712929999513191488
    15712929999513191491 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c3_1 : n77_r11_check 3 1 15712929999513191488
    15712929999513191491 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n77_r11_c3_2 : n77_r11_check 3 2 15712929999513191488
    15712929999513191491 = true := by decide +kernel

/-- The certificate at `k = 3`. -/
theorem n77_r11_ok_3 : n77_r11_xok 3 15712929999513191488 15712929999513191491 = true ∧
    ∀ h : ℕ, h < 3 → Nat.Coprime h 3 →
      n77_r11_check 3 h 15712929999513191488 15712929999513191491 = true := by
  refine ⟨n77_r11_x3, fun h hh hc ↦ ?_⟩
  interval_cases h
  · exfalso; revert hc; decide
  · exact n77_r11_c3_1
  · exact n77_r11_c3_2

end MockTheta.N77
