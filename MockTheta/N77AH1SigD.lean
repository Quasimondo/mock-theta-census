module

public import MockTheta.N77AH1Sig
import Mathlib.Tactic

/-!
# `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 92 ≤ q ≤ 100: kernel checks

The ball checks `n77_ah1_chkqr` (`N77AH1Sig`) on chunks of `1 ≤ k ≤ q/2`, by `decide +kernel`.
-/

@[expose] public section

namespace MockTheta.N77

theorem n77_ah1_c92_0 : n77_ah1_chkqr 92 (1 + 23 * 0) 23 = true := by
  decide +kernel

theorem n77_ah1_c92_1 : n77_ah1_chkqr 92 (1 + 23 * 1) 23 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 92. -/
theorem n77_ah1_sig92 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 92) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 92‖ :=
  n77_ah1_sig_of_chunks (W := 23) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c92_0, n77_ah1_c92_1]) hζ

theorem n77_ah1_c93_0 : n77_ah1_chkqr 93 (1 + 16 * 0) 16 = true := by
  decide +kernel

theorem n77_ah1_c93_1 : n77_ah1_chkqr 93 (1 + 16 * 1) 16 = true := by
  decide +kernel

theorem n77_ah1_c93_2 : n77_ah1_chkqr 93 (1 + 16 * 2) 16 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 93. -/
theorem n77_ah1_sig93 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 93) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 93‖ :=
  n77_ah1_sig_of_chunks (W := 16) (T := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c93_0, n77_ah1_c93_1, n77_ah1_c93_2]) hζ

theorem n77_ah1_c94_0 : n77_ah1_chkqr 94 (1 + 24 * 0) 24 = true := by
  decide +kernel

theorem n77_ah1_c94_1 : n77_ah1_chkqr 94 (1 + 24 * 1) 24 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 94. -/
theorem n77_ah1_sig94 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 94) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 94‖ :=
  n77_ah1_sig_of_chunks (W := 24) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c94_0, n77_ah1_c94_1]) hζ

theorem n77_ah1_c95_0 : n77_ah1_chkqr 95 (1 + 16 * 0) 16 = true := by
  decide +kernel

theorem n77_ah1_c95_1 : n77_ah1_chkqr 95 (1 + 16 * 1) 16 = true := by
  decide +kernel

theorem n77_ah1_c95_2 : n77_ah1_chkqr 95 (1 + 16 * 2) 16 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 95. -/
theorem n77_ah1_sig95 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 95) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 95‖ :=
  n77_ah1_sig_of_chunks (W := 16) (T := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c95_0, n77_ah1_c95_1, n77_ah1_c95_2]) hζ

theorem n77_ah1_c96_0 : n77_ah1_chkqr 96 (1 + 24 * 0) 24 = true := by
  decide +kernel

theorem n77_ah1_c96_1 : n77_ah1_chkqr 96 (1 + 24 * 1) 24 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 96. -/
theorem n77_ah1_sig96 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 96) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 96‖ :=
  n77_ah1_sig_of_chunks (W := 24) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c96_0, n77_ah1_c96_1]) hζ

theorem n77_ah1_c97_0 : n77_ah1_chkqr 97 (1 + 12 * 0) 12 = true := by
  decide +kernel

theorem n77_ah1_c97_1 : n77_ah1_chkqr 97 (1 + 12 * 1) 12 = true := by
  decide +kernel

theorem n77_ah1_c97_2 : n77_ah1_chkqr 97 (1 + 12 * 2) 12 = true := by
  decide +kernel

theorem n77_ah1_c97_3 : n77_ah1_chkqr 97 (1 + 12 * 3) 12 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 97. -/
theorem n77_ah1_sig97 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 97) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 97‖ :=
  n77_ah1_sig_of_chunks (W := 12) (T := 4) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c97_0, n77_ah1_c97_1, n77_ah1_c97_2, n77_ah1_c97_3]) hζ

theorem n77_ah1_c98_0 : n77_ah1_chkqr 98 (1 + 25 * 0) 25 = true := by
  decide +kernel

theorem n77_ah1_c98_1 : n77_ah1_chkqr 98 (1 + 25 * 1) 25 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 98. -/
theorem n77_ah1_sig98 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 98) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 98‖ :=
  n77_ah1_sig_of_chunks (W := 25) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c98_0, n77_ah1_c98_1]) hζ

theorem n77_ah1_c99_0 : n77_ah1_chkqr 99 (1 + 17 * 0) 17 = true := by
  decide +kernel

theorem n77_ah1_c99_1 : n77_ah1_chkqr 99 (1 + 17 * 1) 17 = true := by
  decide +kernel

theorem n77_ah1_c99_2 : n77_ah1_chkqr 99 (1 + 17 * 2) 17 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 99. -/
theorem n77_ah1_sig99 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 99) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 99‖ :=
  n77_ah1_sig_of_chunks (W := 17) (T := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c99_0, n77_ah1_c99_1, n77_ah1_c99_2]) hζ

theorem n77_ah1_c100_0 : n77_ah1_chkqr 100 (1 + 25 * 0) 25 = true := by
  decide +kernel

theorem n77_ah1_c100_1 : n77_ah1_chkqr 100 (1 + 25 * 1) 25 = true := by
  decide +kernel

/-- `|σ(ζ)| ≥ 2` at the primitive roots of unity of order 100. -/
theorem n77_ah1_sig100 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 100) :
    2 ≤ ‖MockTheta.N6.n6_sigM ζ 100‖ :=
  n77_ah1_sig_of_chunks (W := 25) (T := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ by interval_cases t
                   exacts [n77_ah1_c100_0, n77_ah1_c100_1]) hζ

end MockTheta.N77
