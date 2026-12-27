module

public import MockTheta.N77AH1Sig
import Mathlib.Tactic

/-!
# `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 64 ≤ q ≤ 79: kernel checks

The ball checks `n77_ah1_chkqr` (`N77AH1Sig`) on chunks of `1 ≤ k ≤ q/2`, by `decide +kernel`.
-/

@[expose] public section

namespace MockTheta.N77

theorem n77_ah1_c64_0 : n77_ah1_chkqr 64 (1 + 16 * 0) 16 = true := by
  decide +kernel

theorem n77_ah1_c64_1 : n77_ah1_chkqr 64 (1 + 16 * 1) 16 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 64. -/
theorem n77_ah1_sig64 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 64) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 64‖ :=
  n77_ah1_sig_of_chunks (W := 16) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c64_0, n77_ah1_c64_1]) hζ

theorem n77_ah1_c65_0 : n77_ah1_chkqr 65 (1 + 16 * 0) 16 = true := by
  decide +kernel

theorem n77_ah1_c65_1 : n77_ah1_chkqr 65 (1 + 16 * 1) 16 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 65. -/
theorem n77_ah1_sig65 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 65) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 65‖ :=
  n77_ah1_sig_of_chunks (W := 16) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c65_0, n77_ah1_c65_1]) hζ

theorem n77_ah1_c66_0 : n77_ah1_chkqr 66 (1 + 33 * 0) 33 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 66. -/
theorem n77_ah1_sig66 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 66) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 66‖ :=
  n77_ah1_sig_of_chunks (W := 33) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c66_0) hζ

theorem n77_ah1_c67_0 : n77_ah1_chkqr 67 (1 + 11 * 0) 11 = true := by
  decide +kernel

theorem n77_ah1_c67_1 : n77_ah1_chkqr 67 (1 + 11 * 1) 11 = true := by
  decide +kernel

theorem n77_ah1_c67_2 : n77_ah1_chkqr 67 (1 + 11 * 2) 11 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 67. -/
theorem n77_ah1_sig67 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 67) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 67‖ :=
  n77_ah1_sig_of_chunks (W := 11) (T := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c67_0, n77_ah1_c67_1, n77_ah1_c67_2]) hζ

theorem n77_ah1_c68_0 : n77_ah1_chkqr 68 (1 + 17 * 0) 17 = true := by
  decide +kernel

theorem n77_ah1_c68_1 : n77_ah1_chkqr 68 (1 + 17 * 1) 17 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 68. -/
theorem n77_ah1_sig68 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 68) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 68‖ :=
  n77_ah1_sig_of_chunks (W := 17) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c68_0, n77_ah1_c68_1]) hζ

theorem n77_ah1_c69_0 : n77_ah1_chkqr 69 (1 + 17 * 0) 17 = true := by
  decide +kernel

theorem n77_ah1_c69_1 : n77_ah1_chkqr 69 (1 + 17 * 1) 17 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 69. -/
theorem n77_ah1_sig69 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 69) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 69‖ :=
  n77_ah1_sig_of_chunks (W := 17) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c69_0, n77_ah1_c69_1]) hζ

theorem n77_ah1_c70_0 : n77_ah1_chkqr 70 (1 + 35 * 0) 35 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 70. -/
theorem n77_ah1_sig70 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 70) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 70‖ :=
  n77_ah1_sig_of_chunks (W := 35) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c70_0) hζ

theorem n77_ah1_c71_0 : n77_ah1_chkqr 71 (1 + 12 * 0) 12 = true := by
  decide +kernel

theorem n77_ah1_c71_1 : n77_ah1_chkqr 71 (1 + 12 * 1) 12 = true := by
  decide +kernel

theorem n77_ah1_c71_2 : n77_ah1_chkqr 71 (1 + 12 * 2) 12 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 71. -/
theorem n77_ah1_sig71 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 71) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 71‖ :=
  n77_ah1_sig_of_chunks (W := 12) (T := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c71_0, n77_ah1_c71_1, n77_ah1_c71_2]) hζ

theorem n77_ah1_c72_0 : n77_ah1_chkqr 72 (1 + 36 * 0) 36 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 72. -/
theorem n77_ah1_sig72 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 72) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 72‖ :=
  n77_ah1_sig_of_chunks (W := 36) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c72_0) hζ

theorem n77_ah1_c73_0 : n77_ah1_chkqr 73 (1 + 12 * 0) 12 = true := by
  decide +kernel

theorem n77_ah1_c73_1 : n77_ah1_chkqr 73 (1 + 12 * 1) 12 = true := by
  decide +kernel

theorem n77_ah1_c73_2 : n77_ah1_chkqr 73 (1 + 12 * 2) 12 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 73. -/
theorem n77_ah1_sig73 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 73) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 73‖ :=
  n77_ah1_sig_of_chunks (W := 12) (T := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c73_0, n77_ah1_c73_1, n77_ah1_c73_2]) hζ

theorem n77_ah1_c74_0 : n77_ah1_chkqr 74 (1 + 19 * 0) 19 = true := by
  decide +kernel

theorem n77_ah1_c74_1 : n77_ah1_chkqr 74 (1 + 19 * 1) 19 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 74. -/
theorem n77_ah1_sig74 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 74) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 74‖ :=
  n77_ah1_sig_of_chunks (W := 19) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c74_0, n77_ah1_c74_1]) hζ

theorem n77_ah1_c75_0 : n77_ah1_chkqr 75 (1 + 19 * 0) 19 = true := by
  decide +kernel

theorem n77_ah1_c75_1 : n77_ah1_chkqr 75 (1 + 19 * 1) 19 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 75. -/
theorem n77_ah1_sig75 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 75) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 75‖ :=
  n77_ah1_sig_of_chunks (W := 19) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c75_0, n77_ah1_c75_1]) hζ

theorem n77_ah1_c76_0 : n77_ah1_chkqr 76 (1 + 19 * 0) 19 = true := by
  decide +kernel

theorem n77_ah1_c76_1 : n77_ah1_chkqr 76 (1 + 19 * 1) 19 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 76. -/
theorem n77_ah1_sig76 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 76) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 76‖ :=
  n77_ah1_sig_of_chunks (W := 19) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c76_0, n77_ah1_c76_1]) hζ

theorem n77_ah1_c77_0 : n77_ah1_chkqr 77 (1 + 13 * 0) 13 = true := by
  decide +kernel

theorem n77_ah1_c77_1 : n77_ah1_chkqr 77 (1 + 13 * 1) 13 = true := by
  decide +kernel

theorem n77_ah1_c77_2 : n77_ah1_chkqr 77 (1 + 13 * 2) 13 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 77. -/
theorem n77_ah1_sig77 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 77) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 77‖ :=
  n77_ah1_sig_of_chunks (W := 13) (T := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c77_0, n77_ah1_c77_1, n77_ah1_c77_2]) hζ

theorem n77_ah1_c78_0 : n77_ah1_chkqr 78 (1 + 39 * 0) 39 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 78. -/
theorem n77_ah1_sig78 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 78) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 78‖ :=
  n77_ah1_sig_of_chunks (W := 39) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c78_0) hζ

theorem n77_ah1_c79_0 : n77_ah1_chkqr 79 (1 + 10 * 0) 10 = true := by
  decide +kernel

theorem n77_ah1_c79_1 : n77_ah1_chkqr 79 (1 + 10 * 1) 10 = true := by
  decide +kernel

theorem n77_ah1_c79_2 : n77_ah1_chkqr 79 (1 + 10 * 2) 10 = true := by
  decide +kernel

theorem n77_ah1_c79_3 : n77_ah1_chkqr 79 (1 + 10 * 3) 10 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 79. -/
theorem n77_ah1_sig79 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 79) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 79‖ :=
  n77_ah1_sig_of_chunks (W := 10) (T := 4) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c79_0, n77_ah1_c79_1, n77_ah1_c79_2, n77_ah1_c79_3]) hζ

end MockTheta.N77
