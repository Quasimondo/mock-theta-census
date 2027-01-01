module

public import MockTheta.N77AH1Sig
import Mathlib.Tactic

/-!
# `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 3 ≤ q ≤ 63: kernel checks

The ball checks `n77_ah1_chkqr` (`N77AH1Sig`) on chunks of `1 ≤ k ≤ q/2`, by `decide +kernel`.
-/

@[expose] public section

namespace MockTheta.N77

theorem n77_ah1_c3_0 : n77_ah1_chkqr 3 (1 + 1 * 0) 1 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 3. -/
theorem n77_ah1_sig3 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 3‖ :=
  n77_ah1_sig_of_chunks (W := 1) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c3_0) hζ

theorem n77_ah1_c4_0 : n77_ah1_chkqr 4 (1 + 2 * 0) 2 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 4. -/
theorem n77_ah1_sig4 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 4) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 4‖ :=
  n77_ah1_sig_of_chunks (W := 2) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c4_0) hζ

theorem n77_ah1_c5_0 : n77_ah1_chkqr 5 (1 + 2 * 0) 2 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 5. -/
theorem n77_ah1_sig5 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 5‖ :=
  n77_ah1_sig_of_chunks (W := 2) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c5_0) hζ

theorem n77_ah1_c6_0 : n77_ah1_chkqr 6 (1 + 3 * 0) 3 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 6. -/
theorem n77_ah1_sig6 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 6) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 6‖ :=
  n77_ah1_sig_of_chunks (W := 3) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c6_0) hζ

theorem n77_ah1_c7_0 : n77_ah1_chkqr 7 (1 + 3 * 0) 3 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 7. -/
theorem n77_ah1_sig7 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 7‖ :=
  n77_ah1_sig_of_chunks (W := 3) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c7_0) hζ

theorem n77_ah1_c8_0 : n77_ah1_chkqr 8 (1 + 4 * 0) 4 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 8. -/
theorem n77_ah1_sig8 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 8) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 8‖ :=
  n77_ah1_sig_of_chunks (W := 4) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c8_0) hζ

theorem n77_ah1_c9_0 : n77_ah1_chkqr 9 (1 + 4 * 0) 4 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 9. -/
theorem n77_ah1_sig9 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 9) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 9‖ :=
  n77_ah1_sig_of_chunks (W := 4) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c9_0) hζ

theorem n77_ah1_c10_0 : n77_ah1_chkqr 10 (1 + 5 * 0) 5 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 10. -/
theorem n77_ah1_sig10 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 10) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 10‖ :=
  n77_ah1_sig_of_chunks (W := 5) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c10_0) hζ

theorem n77_ah1_c11_0 : n77_ah1_chkqr 11 (1 + 5 * 0) 5 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 11. -/
theorem n77_ah1_sig11 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 11) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 11‖ :=
  n77_ah1_sig_of_chunks (W := 5) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c11_0) hζ

theorem n77_ah1_c12_0 : n77_ah1_chkqr 12 (1 + 6 * 0) 6 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 12. -/
theorem n77_ah1_sig12 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 12) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 12‖ :=
  n77_ah1_sig_of_chunks (W := 6) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c12_0) hζ

theorem n77_ah1_c13_0 : n77_ah1_chkqr 13 (1 + 6 * 0) 6 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 13. -/
theorem n77_ah1_sig13 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 13) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 13‖ :=
  n77_ah1_sig_of_chunks (W := 6) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c13_0) hζ

theorem n77_ah1_c14_0 : n77_ah1_chkqr 14 (1 + 7 * 0) 7 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 14. -/
theorem n77_ah1_sig14 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 14) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 14‖ :=
  n77_ah1_sig_of_chunks (W := 7) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c14_0) hζ

theorem n77_ah1_c15_0 : n77_ah1_chkqr 15 (1 + 7 * 0) 7 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 15. -/
theorem n77_ah1_sig15 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 15) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 15‖ :=
  n77_ah1_sig_of_chunks (W := 7) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c15_0) hζ

theorem n77_ah1_c16_0 : n77_ah1_chkqr 16 (1 + 8 * 0) 8 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 16. -/
theorem n77_ah1_sig16 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 16) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 16‖ :=
  n77_ah1_sig_of_chunks (W := 8) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c16_0) hζ

theorem n77_ah1_c17_0 : n77_ah1_chkqr 17 (1 + 8 * 0) 8 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 17. -/
theorem n77_ah1_sig17 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 17) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 17‖ :=
  n77_ah1_sig_of_chunks (W := 8) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c17_0) hζ

theorem n77_ah1_c18_0 : n77_ah1_chkqr 18 (1 + 9 * 0) 9 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 18. -/
theorem n77_ah1_sig18 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 18) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 18‖ :=
  n77_ah1_sig_of_chunks (W := 9) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c18_0) hζ

theorem n77_ah1_c19_0 : n77_ah1_chkqr 19 (1 + 9 * 0) 9 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 19. -/
theorem n77_ah1_sig19 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 19) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 19‖ :=
  n77_ah1_sig_of_chunks (W := 9) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c19_0) hζ

theorem n77_ah1_c20_0 : n77_ah1_chkqr 20 (1 + 10 * 0) 10 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 20. -/
theorem n77_ah1_sig20 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 20) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 20‖ :=
  n77_ah1_sig_of_chunks (W := 10) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c20_0) hζ

theorem n77_ah1_c21_0 : n77_ah1_chkqr 21 (1 + 10 * 0) 10 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 21. -/
theorem n77_ah1_sig21 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 21) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 21‖ :=
  n77_ah1_sig_of_chunks (W := 10) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c21_0) hζ

theorem n77_ah1_c22_0 : n77_ah1_chkqr 22 (1 + 11 * 0) 11 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 22. -/
theorem n77_ah1_sig22 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 22) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 22‖ :=
  n77_ah1_sig_of_chunks (W := 11) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c22_0) hζ

theorem n77_ah1_c23_0 : n77_ah1_chkqr 23 (1 + 11 * 0) 11 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 23. -/
theorem n77_ah1_sig23 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 23) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 23‖ :=
  n77_ah1_sig_of_chunks (W := 11) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c23_0) hζ

theorem n77_ah1_c24_0 : n77_ah1_chkqr 24 (1 + 12 * 0) 12 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 24. -/
theorem n77_ah1_sig24 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 24) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 24‖ :=
  n77_ah1_sig_of_chunks (W := 12) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c24_0) hζ

theorem n77_ah1_c25_0 : n77_ah1_chkqr 25 (1 + 12 * 0) 12 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 25. -/
theorem n77_ah1_sig25 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 25) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 25‖ :=
  n77_ah1_sig_of_chunks (W := 12) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c25_0) hζ

theorem n77_ah1_c26_0 : n77_ah1_chkqr 26 (1 + 13 * 0) 13 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 26. -/
theorem n77_ah1_sig26 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 26) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 26‖ :=
  n77_ah1_sig_of_chunks (W := 13) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c26_0) hζ

theorem n77_ah1_c27_0 : n77_ah1_chkqr 27 (1 + 13 * 0) 13 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 27. -/
theorem n77_ah1_sig27 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 27) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 27‖ :=
  n77_ah1_sig_of_chunks (W := 13) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c27_0) hζ

theorem n77_ah1_c28_0 : n77_ah1_chkqr 28 (1 + 14 * 0) 14 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 28. -/
theorem n77_ah1_sig28 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 28) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 28‖ :=
  n77_ah1_sig_of_chunks (W := 14) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c28_0) hζ

theorem n77_ah1_c29_0 : n77_ah1_chkqr 29 (1 + 7 * 0) 7 = true := by
  decide +kernel

theorem n77_ah1_c29_1 : n77_ah1_chkqr 29 (1 + 7 * 1) 7 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 29. -/
theorem n77_ah1_sig29 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 29) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 29‖ :=
  n77_ah1_sig_of_chunks (W := 7) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c29_0, n77_ah1_c29_1]) hζ

theorem n77_ah1_c30_0 : n77_ah1_chkqr 30 (1 + 15 * 0) 15 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 30. -/
theorem n77_ah1_sig30 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 30) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 30‖ :=
  n77_ah1_sig_of_chunks (W := 15) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c30_0) hζ

theorem n77_ah1_c31_0 : n77_ah1_chkqr 31 (1 + 8 * 0) 8 = true := by
  decide +kernel

theorem n77_ah1_c31_1 : n77_ah1_chkqr 31 (1 + 8 * 1) 8 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 31. -/
theorem n77_ah1_sig31 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 31) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 31‖ :=
  n77_ah1_sig_of_chunks (W := 8) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c31_0, n77_ah1_c31_1]) hζ

theorem n77_ah1_c32_0 : n77_ah1_chkqr 32 (1 + 16 * 0) 16 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 32. -/
theorem n77_ah1_sig32 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 32) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 32‖ :=
  n77_ah1_sig_of_chunks (W := 16) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c32_0) hζ

theorem n77_ah1_c33_0 : n77_ah1_chkqr 33 (1 + 16 * 0) 16 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 33. -/
theorem n77_ah1_sig33 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 33) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 33‖ :=
  n77_ah1_sig_of_chunks (W := 16) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c33_0) hζ

theorem n77_ah1_c34_0 : n77_ah1_chkqr 34 (1 + 17 * 0) 17 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 34. -/
theorem n77_ah1_sig34 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 34) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 34‖ :=
  n77_ah1_sig_of_chunks (W := 17) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c34_0) hζ

theorem n77_ah1_c35_0 : n77_ah1_chkqr 35 (1 + 17 * 0) 17 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 35. -/
theorem n77_ah1_sig35 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 35) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 35‖ :=
  n77_ah1_sig_of_chunks (W := 17) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c35_0) hζ

theorem n77_ah1_c36_0 : n77_ah1_chkqr 36 (1 + 18 * 0) 18 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 36. -/
theorem n77_ah1_sig36 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 36) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 36‖ :=
  n77_ah1_sig_of_chunks (W := 18) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c36_0) hζ

theorem n77_ah1_c37_0 : n77_ah1_chkqr 37 (1 + 9 * 0) 9 = true := by
  decide +kernel

theorem n77_ah1_c37_1 : n77_ah1_chkqr 37 (1 + 9 * 1) 9 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 37. -/
theorem n77_ah1_sig37 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 37) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 37‖ :=
  n77_ah1_sig_of_chunks (W := 9) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c37_0, n77_ah1_c37_1]) hζ

theorem n77_ah1_c38_0 : n77_ah1_chkqr 38 (1 + 19 * 0) 19 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 38. -/
theorem n77_ah1_sig38 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 38) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 38‖ :=
  n77_ah1_sig_of_chunks (W := 19) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c38_0) hζ

theorem n77_ah1_c39_0 : n77_ah1_chkqr 39 (1 + 19 * 0) 19 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 39. -/
theorem n77_ah1_sig39 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 39) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 39‖ :=
  n77_ah1_sig_of_chunks (W := 19) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c39_0) hζ

theorem n77_ah1_c40_0 : n77_ah1_chkqr 40 (1 + 20 * 0) 20 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 40. -/
theorem n77_ah1_sig40 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 40) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 40‖ :=
  n77_ah1_sig_of_chunks (W := 20) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c40_0) hζ

theorem n77_ah1_c41_0 : n77_ah1_chkqr 41 (1 + 10 * 0) 10 = true := by
  decide +kernel

theorem n77_ah1_c41_1 : n77_ah1_chkqr 41 (1 + 10 * 1) 10 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 41. -/
theorem n77_ah1_sig41 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 41) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 41‖ :=
  n77_ah1_sig_of_chunks (W := 10) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c41_0, n77_ah1_c41_1]) hζ

theorem n77_ah1_c42_0 : n77_ah1_chkqr 42 (1 + 21 * 0) 21 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 42. -/
theorem n77_ah1_sig42 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 42) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 42‖ :=
  n77_ah1_sig_of_chunks (W := 21) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c42_0) hζ

theorem n77_ah1_c43_0 : n77_ah1_chkqr 43 (1 + 11 * 0) 11 = true := by
  decide +kernel

theorem n77_ah1_c43_1 : n77_ah1_chkqr 43 (1 + 11 * 1) 11 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 43. -/
theorem n77_ah1_sig43 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 43) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 43‖ :=
  n77_ah1_sig_of_chunks (W := 11) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c43_0, n77_ah1_c43_1]) hζ

theorem n77_ah1_c44_0 : n77_ah1_chkqr 44 (1 + 22 * 0) 22 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 44. -/
theorem n77_ah1_sig44 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 44) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 44‖ :=
  n77_ah1_sig_of_chunks (W := 22) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c44_0) hζ

theorem n77_ah1_c45_0 : n77_ah1_chkqr 45 (1 + 22 * 0) 22 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 45. -/
theorem n77_ah1_sig45 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 45) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 45‖ :=
  n77_ah1_sig_of_chunks (W := 22) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c45_0) hζ

theorem n77_ah1_c46_0 : n77_ah1_chkqr 46 (1 + 23 * 0) 23 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 46. -/
theorem n77_ah1_sig46 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 46) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 46‖ :=
  n77_ah1_sig_of_chunks (W := 23) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c46_0) hζ

theorem n77_ah1_c47_0 : n77_ah1_chkqr 47 (1 + 12 * 0) 12 = true := by
  decide +kernel

theorem n77_ah1_c47_1 : n77_ah1_chkqr 47 (1 + 12 * 1) 12 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 47. -/
theorem n77_ah1_sig47 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 47) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 47‖ :=
  n77_ah1_sig_of_chunks (W := 12) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c47_0, n77_ah1_c47_1]) hζ

theorem n77_ah1_c48_0 : n77_ah1_chkqr 48 (1 + 24 * 0) 24 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 48. -/
theorem n77_ah1_sig48 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 48) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 48‖ :=
  n77_ah1_sig_of_chunks (W := 24) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c48_0) hζ

theorem n77_ah1_c49_0 : n77_ah1_chkqr 49 (1 + 12 * 0) 12 = true := by
  decide +kernel

theorem n77_ah1_c49_1 : n77_ah1_chkqr 49 (1 + 12 * 1) 12 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 49. -/
theorem n77_ah1_sig49 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 49) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 49‖ :=
  n77_ah1_sig_of_chunks (W := 12) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c49_0, n77_ah1_c49_1]) hζ

theorem n77_ah1_c50_0 : n77_ah1_chkqr 50 (1 + 25 * 0) 25 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 50. -/
theorem n77_ah1_sig50 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 50) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 50‖ :=
  n77_ah1_sig_of_chunks (W := 25) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c50_0) hζ

theorem n77_ah1_c51_0 : n77_ah1_chkqr 51 (1 + 13 * 0) 13 = true := by
  decide +kernel

theorem n77_ah1_c51_1 : n77_ah1_chkqr 51 (1 + 13 * 1) 13 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 51. -/
theorem n77_ah1_sig51 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 51) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 51‖ :=
  n77_ah1_sig_of_chunks (W := 13) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c51_0, n77_ah1_c51_1]) hζ

theorem n77_ah1_c52_0 : n77_ah1_chkqr 52 (1 + 26 * 0) 26 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 52. -/
theorem n77_ah1_sig52 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 52) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 52‖ :=
  n77_ah1_sig_of_chunks (W := 26) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c52_0) hζ

theorem n77_ah1_c53_0 : n77_ah1_chkqr 53 (1 + 9 * 0) 9 = true := by
  decide +kernel

theorem n77_ah1_c53_1 : n77_ah1_chkqr 53 (1 + 9 * 1) 9 = true := by
  decide +kernel

theorem n77_ah1_c53_2 : n77_ah1_chkqr 53 (1 + 9 * 2) 9 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 53. -/
theorem n77_ah1_sig53 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 53) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 53‖ :=
  n77_ah1_sig_of_chunks (W := 9) (T := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c53_0, n77_ah1_c53_1, n77_ah1_c53_2]) hζ

theorem n77_ah1_c54_0 : n77_ah1_chkqr 54 (1 + 27 * 0) 27 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 54. -/
theorem n77_ah1_sig54 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 54) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 54‖ :=
  n77_ah1_sig_of_chunks (W := 27) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c54_0) hζ

theorem n77_ah1_c55_0 : n77_ah1_chkqr 55 (1 + 14 * 0) 14 = true := by
  decide +kernel

theorem n77_ah1_c55_1 : n77_ah1_chkqr 55 (1 + 14 * 1) 14 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 55. -/
theorem n77_ah1_sig55 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 55) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 55‖ :=
  n77_ah1_sig_of_chunks (W := 14) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c55_0, n77_ah1_c55_1]) hζ

theorem n77_ah1_c56_0 : n77_ah1_chkqr 56 (1 + 28 * 0) 28 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 56. -/
theorem n77_ah1_sig56 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 56) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 56‖ :=
  n77_ah1_sig_of_chunks (W := 28) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c56_0) hζ

theorem n77_ah1_c57_0 : n77_ah1_chkqr 57 (1 + 14 * 0) 14 = true := by
  decide +kernel

theorem n77_ah1_c57_1 : n77_ah1_chkqr 57 (1 + 14 * 1) 14 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 57. -/
theorem n77_ah1_sig57 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 57) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 57‖ :=
  n77_ah1_sig_of_chunks (W := 14) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c57_0, n77_ah1_c57_1]) hζ

theorem n77_ah1_c58_0 : n77_ah1_chkqr 58 (1 + 15 * 0) 15 = true := by
  decide +kernel

theorem n77_ah1_c58_1 : n77_ah1_chkqr 58 (1 + 15 * 1) 15 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 58. -/
theorem n77_ah1_sig58 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 58) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 58‖ :=
  n77_ah1_sig_of_chunks (W := 15) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c58_0, n77_ah1_c58_1]) hζ

theorem n77_ah1_c59_0 : n77_ah1_chkqr 59 (1 + 10 * 0) 10 = true := by
  decide +kernel

theorem n77_ah1_c59_1 : n77_ah1_chkqr 59 (1 + 10 * 1) 10 = true := by
  decide +kernel

theorem n77_ah1_c59_2 : n77_ah1_chkqr 59 (1 + 10 * 2) 10 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 59. -/
theorem n77_ah1_sig59 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 59) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 59‖ :=
  n77_ah1_sig_of_chunks (W := 10) (T := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c59_0, n77_ah1_c59_1, n77_ah1_c59_2]) hζ

theorem n77_ah1_c60_0 : n77_ah1_chkqr 60 (1 + 30 * 0) 30 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 60. -/
theorem n77_ah1_sig60 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 60) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 60‖ :=
  n77_ah1_sig_of_chunks (W := 30) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c60_0) hζ

theorem n77_ah1_c61_0 : n77_ah1_chkqr 61 (1 + 10 * 0) 10 = true := by
  decide +kernel

theorem n77_ah1_c61_1 : n77_ah1_chkqr 61 (1 + 10 * 1) 10 = true := by
  decide +kernel

theorem n77_ah1_c61_2 : n77_ah1_chkqr 61 (1 + 10 * 2) 10 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 61. -/
theorem n77_ah1_sig61 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 61) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 61‖ :=
  n77_ah1_sig_of_chunks (W := 10) (T := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c61_0, n77_ah1_c61_1, n77_ah1_c61_2]) hζ

theorem n77_ah1_c62_0 : n77_ah1_chkqr 62 (1 + 16 * 0) 16 = true := by
  decide +kernel

theorem n77_ah1_c62_1 : n77_ah1_chkqr 62 (1 + 16 * 1) 16 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 62. -/
theorem n77_ah1_sig62 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 62) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 62‖ :=
  n77_ah1_sig_of_chunks (W := 16) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c62_0, n77_ah1_c62_1]) hζ

theorem n77_ah1_c63_0 : n77_ah1_chkqr 63 (1 + 16 * 0) 16 = true := by
  decide +kernel

theorem n77_ah1_c63_1 : n77_ah1_chkqr 63 (1 + 16 * 1) 16 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 63. -/
theorem n77_ah1_sig63 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 63) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 63‖ :=
  n77_ah1_sig_of_chunks (W := 16) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c63_0, n77_ah1_c63_1]) hζ

end MockTheta.N77
