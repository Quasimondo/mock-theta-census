module

public import MockTheta.N77AH1Sig
import Mathlib.Tactic

/-!
# `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 80 ≤ q ≤ 91: kernel checks

The ball checks `n77_ah1_chkqr` (`N77AH1Sig`) on chunks of `1 ≤ k ≤ q/2`, by `decide +kernel`.
-/

@[expose] public section

namespace MockTheta.N77

theorem n77_ah1_c80_0 : n77_ah1_chkqr 80 (1 + 20 * 0) 20 = true := by
  decide +kernel

theorem n77_ah1_c80_1 : n77_ah1_chkqr 80 (1 + 20 * 1) 20 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 80. -/
theorem n77_ah1_sig80 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 80) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 80‖ :=
  n77_ah1_sig_of_chunks (W := 20) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c80_0, n77_ah1_c80_1]) hζ

theorem n77_ah1_c81_0 : n77_ah1_chkqr 81 (1 + 14 * 0) 14 = true := by
  decide +kernel

theorem n77_ah1_c81_1 : n77_ah1_chkqr 81 (1 + 14 * 1) 14 = true := by
  decide +kernel

theorem n77_ah1_c81_2 : n77_ah1_chkqr 81 (1 + 14 * 2) 14 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 81. -/
theorem n77_ah1_sig81 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 81) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 81‖ :=
  n77_ah1_sig_of_chunks (W := 14) (T := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c81_0, n77_ah1_c81_1, n77_ah1_c81_2]) hζ

theorem n77_ah1_c82_0 : n77_ah1_chkqr 82 (1 + 21 * 0) 21 = true := by
  decide +kernel

theorem n77_ah1_c82_1 : n77_ah1_chkqr 82 (1 + 21 * 1) 21 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 82. -/
theorem n77_ah1_sig82 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 82) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 82‖ :=
  n77_ah1_sig_of_chunks (W := 21) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c82_0, n77_ah1_c82_1]) hζ

theorem n77_ah1_c83_0 : n77_ah1_chkqr 83 (1 + 11 * 0) 11 = true := by
  decide +kernel

theorem n77_ah1_c83_1 : n77_ah1_chkqr 83 (1 + 11 * 1) 11 = true := by
  decide +kernel

theorem n77_ah1_c83_2 : n77_ah1_chkqr 83 (1 + 11 * 2) 11 = true := by
  decide +kernel

theorem n77_ah1_c83_3 : n77_ah1_chkqr 83 (1 + 11 * 3) 11 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 83. -/
theorem n77_ah1_sig83 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 83) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 83‖ :=
  n77_ah1_sig_of_chunks (W := 11) (T := 4) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c83_0, n77_ah1_c83_1, n77_ah1_c83_2, n77_ah1_c83_3]) hζ

theorem n77_ah1_c84_0 : n77_ah1_chkqr 84 (1 + 42 * 0) 42 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 84. -/
theorem n77_ah1_sig84 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 84) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 84‖ :=
  n77_ah1_sig_of_chunks (W := 42) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c84_0) hζ

theorem n77_ah1_c85_0 : n77_ah1_chkqr 85 (1 + 14 * 0) 14 = true := by
  decide +kernel

theorem n77_ah1_c85_1 : n77_ah1_chkqr 85 (1 + 14 * 1) 14 = true := by
  decide +kernel

theorem n77_ah1_c85_2 : n77_ah1_chkqr 85 (1 + 14 * 2) 14 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 85. -/
theorem n77_ah1_sig85 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 85) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 85‖ :=
  n77_ah1_sig_of_chunks (W := 14) (T := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c85_0, n77_ah1_c85_1, n77_ah1_c85_2]) hζ

theorem n77_ah1_c86_0 : n77_ah1_chkqr 86 (1 + 22 * 0) 22 = true := by
  decide +kernel

theorem n77_ah1_c86_1 : n77_ah1_chkqr 86 (1 + 22 * 1) 22 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 86. -/
theorem n77_ah1_sig86 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 86) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 86‖ :=
  n77_ah1_sig_of_chunks (W := 22) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c86_0, n77_ah1_c86_1]) hζ

theorem n77_ah1_c87_0 : n77_ah1_chkqr 87 (1 + 15 * 0) 15 = true := by
  decide +kernel

theorem n77_ah1_c87_1 : n77_ah1_chkqr 87 (1 + 15 * 1) 15 = true := by
  decide +kernel

theorem n77_ah1_c87_2 : n77_ah1_chkqr 87 (1 + 15 * 2) 15 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 87. -/
theorem n77_ah1_sig87 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 87) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 87‖ :=
  n77_ah1_sig_of_chunks (W := 15) (T := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c87_0, n77_ah1_c87_1, n77_ah1_c87_2]) hζ

theorem n77_ah1_c88_0 : n77_ah1_chkqr 88 (1 + 22 * 0) 22 = true := by
  decide +kernel

theorem n77_ah1_c88_1 : n77_ah1_chkqr 88 (1 + 22 * 1) 22 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 88. -/
theorem n77_ah1_sig88 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 88) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 88‖ :=
  n77_ah1_sig_of_chunks (W := 22) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c88_0, n77_ah1_c88_1]) hζ

theorem n77_ah1_c89_0 : n77_ah1_chkqr 89 (1 + 11 * 0) 11 = true := by
  decide +kernel

theorem n77_ah1_c89_1 : n77_ah1_chkqr 89 (1 + 11 * 1) 11 = true := by
  decide +kernel

theorem n77_ah1_c89_2 : n77_ah1_chkqr 89 (1 + 11 * 2) 11 = true := by
  decide +kernel

theorem n77_ah1_c89_3 : n77_ah1_chkqr 89 (1 + 11 * 3) 11 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 89. -/
theorem n77_ah1_sig89 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 89) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 89‖ :=
  n77_ah1_sig_of_chunks (W := 11) (T := 4) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c89_0, n77_ah1_c89_1, n77_ah1_c89_2, n77_ah1_c89_3]) hζ

theorem n77_ah1_c90_0 : n77_ah1_chkqr 90 (1 + 45 * 0) 45 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 90. -/
theorem n77_ah1_sig90 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 90) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 90‖ :=
  n77_ah1_sig_of_chunks (W := 45) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exact n77_ah1_c90_0) hζ

theorem n77_ah1_c91_0 : n77_ah1_chkqr 91 (1 + 15 * 0) 15 = true := by
  decide +kernel

theorem n77_ah1_c91_1 : n77_ah1_chkqr 91 (1 + 15 * 1) 15 = true := by
  decide +kernel

theorem n77_ah1_c91_2 : n77_ah1_chkqr 91 (1 + 15 * 2) 15 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 91. -/
theorem n77_ah1_sig91 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 91) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 91‖ :=
  n77_ah1_sig_of_chunks (W := 15) (T := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c91_0, n77_ah1_c91_1, n77_ah1_c91_2]) hζ

end MockTheta.N77
