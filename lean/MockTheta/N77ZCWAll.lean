module

public import MockTheta.N77ZCWAA
public import MockTheta.N77ZCWAB
public import MockTheta.N77ZCWAC
public import MockTheta.N77ZCWAD
public import MockTheta.N77ZCWAE
public import MockTheta.N77ZCWAF
public import MockTheta.N77ZCWAG
public import MockTheta.N77ZCWAH
public import MockTheta.N77ZCWAI
public import MockTheta.N77ZCWAJ
public import MockTheta.N77ZCWAK
public import MockTheta.N77ZCWAL
public import MockTheta.N77ZCWAM
public import MockTheta.N77ZCWAN
public import MockTheta.N77ZCWAO
public import MockTheta.N77ZCWAP
public import MockTheta.N77ZCWAQ
public import MockTheta.N77ZCWAR
public import MockTheta.N77ZCWAS
public import MockTheta.N77ZCWAT
public import MockTheta.N77ZCWAU
public import MockTheta.N77ZCWAV
public import MockTheta.N77ZCWAW
public import MockTheta.N77ZCWAX
public import MockTheta.N77ZCWAY
public import MockTheta.N77ZCWAZ
public import MockTheta.N77ZCWBA
public import MockTheta.N77ZCWBB
public import MockTheta.N77ZCWBC
public import MockTheta.N77ZCWBD
public import MockTheta.N77ZCWBE
public import MockTheta.N77ZCWBF
public import MockTheta.N77ZCWBG
public import MockTheta.N77ZCWBH
public import MockTheta.N77ZCWBI
public import MockTheta.N77ZCWBJ
public import MockTheta.N77ZCWBK
public import MockTheta.N77ZCWBL
public import MockTheta.N77ZCWBM
public import MockTheta.N77ZCWBN
public import MockTheta.N77ZCWBO
public import MockTheta.N77ZCWBP
public import MockTheta.N77ZCWBQ

/-!
# Certificates for v269 Lemma P364 (b): the boxes of the table
-/

@[expose] public section

namespace MockTheta.N77

theorem n77_zz_cW_0 : n77_zz_tboxW (n77_zz_tabWk 0) n77_zz_LW_0 = true ∧
    ∀ c ∈ n77_zz_LW_0, n77_zz_boxWk (n77_zz_tabWk 0) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_0.length = 10 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_0_0, n77_zz_cW_0_1, n77_zz_cW_0_2, n77_zz_cW_0_3, n77_zz_cW_0_4,
      n77_zz_cW_0_5, n77_zz_cW_0_6, n77_zz_cW_0_7, n77_zz_cW_0_8, n77_zz_cW_0_9]⟩

theorem n77_zz_cW_1 : n77_zz_tboxW (n77_zz_tabWk 1) n77_zz_LW_1 = true ∧
    ∀ c ∈ n77_zz_LW_1, n77_zz_boxWk (n77_zz_tabWk 1) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_1.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_1_0, n77_zz_cW_1_1, n77_zz_cW_1_2, n77_zz_cW_1_3, n77_zz_cW_1_4,
      n77_zz_cW_1_5, n77_zz_cW_1_6, n77_zz_cW_1_7]⟩

theorem n77_zz_cW_2 : n77_zz_tboxW (n77_zz_tabWk 2) n77_zz_LW_2 = true ∧
    ∀ c ∈ n77_zz_LW_2, n77_zz_boxWk (n77_zz_tabWk 2) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_2.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_2_0, n77_zz_cW_2_1, n77_zz_cW_2_2, n77_zz_cW_2_3, n77_zz_cW_2_4,
      n77_zz_cW_2_5, n77_zz_cW_2_6, n77_zz_cW_2_7]⟩

theorem n77_zz_cW_3 : n77_zz_tboxW (n77_zz_tabWk 3) n77_zz_LW_3 = true ∧
    ∀ c ∈ n77_zz_LW_3, n77_zz_boxWk (n77_zz_tabWk 3) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_3.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_3_0, n77_zz_cW_3_1, n77_zz_cW_3_2, n77_zz_cW_3_3, n77_zz_cW_3_4,
      n77_zz_cW_3_5, n77_zz_cW_3_6, n77_zz_cW_3_7]⟩

theorem n77_zz_cW_4 : n77_zz_tboxW (n77_zz_tabWk 4) n77_zz_LW_4 = true ∧
    ∀ c ∈ n77_zz_LW_4, n77_zz_boxWk (n77_zz_tabWk 4) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_4.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_4_0, n77_zz_cW_4_1, n77_zz_cW_4_2, n77_zz_cW_4_3, n77_zz_cW_4_4,
      n77_zz_cW_4_5, n77_zz_cW_4_6, n77_zz_cW_4_7]⟩

theorem n77_zz_cW_5 : n77_zz_tboxW (n77_zz_tabWk 5) n77_zz_LW_5 = true ∧
    ∀ c ∈ n77_zz_LW_5, n77_zz_boxWk (n77_zz_tabWk 5) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_5.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_5_0, n77_zz_cW_5_1, n77_zz_cW_5_2, n77_zz_cW_5_3, n77_zz_cW_5_4,
      n77_zz_cW_5_5, n77_zz_cW_5_6, n77_zz_cW_5_7]⟩

theorem n77_zz_cW_6 : n77_zz_tboxW (n77_zz_tabWk 6) n77_zz_LW_6 = true ∧
    ∀ c ∈ n77_zz_LW_6, n77_zz_boxWk (n77_zz_tabWk 6) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_6.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_6_0, n77_zz_cW_6_1, n77_zz_cW_6_2, n77_zz_cW_6_3, n77_zz_cW_6_4,
      n77_zz_cW_6_5, n77_zz_cW_6_6, n77_zz_cW_6_7]⟩

theorem n77_zz_cW_7 : n77_zz_tboxW (n77_zz_tabWk 7) n77_zz_LW_7 = true ∧
    ∀ c ∈ n77_zz_LW_7, n77_zz_boxWk (n77_zz_tabWk 7) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_7.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_7_0, n77_zz_cW_7_1, n77_zz_cW_7_2, n77_zz_cW_7_3, n77_zz_cW_7_4,
      n77_zz_cW_7_5, n77_zz_cW_7_6, n77_zz_cW_7_7]⟩

theorem n77_zz_cW_8 : n77_zz_tboxW (n77_zz_tabWk 8) n77_zz_LW_8 = true ∧
    ∀ c ∈ n77_zz_LW_8, n77_zz_boxWk (n77_zz_tabWk 8) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_8.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_8_0, n77_zz_cW_8_1, n77_zz_cW_8_2, n77_zz_cW_8_3, n77_zz_cW_8_4,
      n77_zz_cW_8_5, n77_zz_cW_8_6, n77_zz_cW_8_7]⟩

theorem n77_zz_cW_9 : n77_zz_tboxW (n77_zz_tabWk 9) n77_zz_LW_9 = true ∧
    ∀ c ∈ n77_zz_LW_9, n77_zz_boxWk (n77_zz_tabWk 9) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_9.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_9_0, n77_zz_cW_9_1, n77_zz_cW_9_2, n77_zz_cW_9_3, n77_zz_cW_9_4,
      n77_zz_cW_9_5, n77_zz_cW_9_6, n77_zz_cW_9_7]⟩

theorem n77_zz_cW_10 : n77_zz_tboxW (n77_zz_tabWk 10) n77_zz_LW_10 = true ∧
    ∀ c ∈ n77_zz_LW_10, n77_zz_boxWk (n77_zz_tabWk 10) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_10.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_10_0, n77_zz_cW_10_1, n77_zz_cW_10_2, n77_zz_cW_10_3, n77_zz_cW_10_4,
      n77_zz_cW_10_5, n77_zz_cW_10_6, n77_zz_cW_10_7]⟩

theorem n77_zz_cW_11 : n77_zz_tboxW (n77_zz_tabWk 11) n77_zz_LW_11 = true ∧
    ∀ c ∈ n77_zz_LW_11, n77_zz_boxWk (n77_zz_tabWk 11) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_11.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_11_0, n77_zz_cW_11_1, n77_zz_cW_11_2, n77_zz_cW_11_3, n77_zz_cW_11_4,
      n77_zz_cW_11_5, n77_zz_cW_11_6, n77_zz_cW_11_7]⟩

theorem n77_zz_cW_12 : n77_zz_tboxW (n77_zz_tabWk 12) n77_zz_LW_12 = true ∧
    ∀ c ∈ n77_zz_LW_12, n77_zz_boxWk (n77_zz_tabWk 12) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_12.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_12_0, n77_zz_cW_12_1, n77_zz_cW_12_2, n77_zz_cW_12_3, n77_zz_cW_12_4,
      n77_zz_cW_12_5, n77_zz_cW_12_6, n77_zz_cW_12_7]⟩

theorem n77_zz_cW_13 : n77_zz_tboxW (n77_zz_tabWk 13) n77_zz_LW_13 = true ∧
    ∀ c ∈ n77_zz_LW_13, n77_zz_boxWk (n77_zz_tabWk 13) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_13.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_13_0, n77_zz_cW_13_1, n77_zz_cW_13_2, n77_zz_cW_13_3, n77_zz_cW_13_4,
      n77_zz_cW_13_5, n77_zz_cW_13_6, n77_zz_cW_13_7]⟩

theorem n77_zz_cW_14 : n77_zz_tboxW (n77_zz_tabWk 14) n77_zz_LW_14 = true ∧
    ∀ c ∈ n77_zz_LW_14, n77_zz_boxWk (n77_zz_tabWk 14) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_14.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_14_0, n77_zz_cW_14_1, n77_zz_cW_14_2, n77_zz_cW_14_3, n77_zz_cW_14_4,
      n77_zz_cW_14_5, n77_zz_cW_14_6, n77_zz_cW_14_7]⟩

theorem n77_zz_cW_15 : n77_zz_tboxW (n77_zz_tabWk 15) n77_zz_LW_15 = true ∧
    ∀ c ∈ n77_zz_LW_15, n77_zz_boxWk (n77_zz_tabWk 15) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_15.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_15_0, n77_zz_cW_15_1, n77_zz_cW_15_2, n77_zz_cW_15_3, n77_zz_cW_15_4,
      n77_zz_cW_15_5, n77_zz_cW_15_6, n77_zz_cW_15_7]⟩

theorem n77_zz_cW_16 : n77_zz_tboxW (n77_zz_tabWk 16) n77_zz_LW_16 = true ∧
    ∀ c ∈ n77_zz_LW_16, n77_zz_boxWk (n77_zz_tabWk 16) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_16.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_16_0, n77_zz_cW_16_1, n77_zz_cW_16_2, n77_zz_cW_16_3, n77_zz_cW_16_4,
      n77_zz_cW_16_5, n77_zz_cW_16_6, n77_zz_cW_16_7]⟩

theorem n77_zz_cW_17 : n77_zz_tboxW (n77_zz_tabWk 17) n77_zz_LW_17 = true ∧
    ∀ c ∈ n77_zz_LW_17, n77_zz_boxWk (n77_zz_tabWk 17) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_17.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_17_0, n77_zz_cW_17_1, n77_zz_cW_17_2, n77_zz_cW_17_3, n77_zz_cW_17_4,
      n77_zz_cW_17_5, n77_zz_cW_17_6, n77_zz_cW_17_7]⟩

theorem n77_zz_cW_18 : n77_zz_tboxW (n77_zz_tabWk 18) n77_zz_LW_18 = true ∧
    ∀ c ∈ n77_zz_LW_18, n77_zz_boxWk (n77_zz_tabWk 18) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_18.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_18_0, n77_zz_cW_18_1, n77_zz_cW_18_2, n77_zz_cW_18_3, n77_zz_cW_18_4,
      n77_zz_cW_18_5, n77_zz_cW_18_6, n77_zz_cW_18_7]⟩

theorem n77_zz_cW_19 : n77_zz_tboxW (n77_zz_tabWk 19) n77_zz_LW_19 = true ∧
    ∀ c ∈ n77_zz_LW_19, n77_zz_boxWk (n77_zz_tabWk 19) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_19.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_19_0, n77_zz_cW_19_1, n77_zz_cW_19_2, n77_zz_cW_19_3, n77_zz_cW_19_4,
      n77_zz_cW_19_5, n77_zz_cW_19_6, n77_zz_cW_19_7]⟩

theorem n77_zz_cW_20 : n77_zz_tboxW (n77_zz_tabWk 20) n77_zz_LW_20 = true ∧
    ∀ c ∈ n77_zz_LW_20, n77_zz_boxWk (n77_zz_tabWk 20) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_20.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_20_0, n77_zz_cW_20_1, n77_zz_cW_20_2, n77_zz_cW_20_3, n77_zz_cW_20_4,
      n77_zz_cW_20_5, n77_zz_cW_20_6, n77_zz_cW_20_7]⟩

theorem n77_zz_cW_21 : n77_zz_tboxW (n77_zz_tabWk 21) n77_zz_LW_21 = true ∧
    ∀ c ∈ n77_zz_LW_21, n77_zz_boxWk (n77_zz_tabWk 21) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_21.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_21_0, n77_zz_cW_21_1, n77_zz_cW_21_2, n77_zz_cW_21_3, n77_zz_cW_21_4,
      n77_zz_cW_21_5, n77_zz_cW_21_6, n77_zz_cW_21_7]⟩

theorem n77_zz_cW_22 : n77_zz_tboxW (n77_zz_tabWk 22) n77_zz_LW_22 = true ∧
    ∀ c ∈ n77_zz_LW_22, n77_zz_boxWk (n77_zz_tabWk 22) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_22.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_22_0, n77_zz_cW_22_1, n77_zz_cW_22_2, n77_zz_cW_22_3, n77_zz_cW_22_4,
      n77_zz_cW_22_5, n77_zz_cW_22_6, n77_zz_cW_22_7]⟩

theorem n77_zz_cW_23 : n77_zz_tboxW (n77_zz_tabWk 23) n77_zz_LW_23 = true ∧
    ∀ c ∈ n77_zz_LW_23, n77_zz_boxWk (n77_zz_tabWk 23) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_23.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_23_0, n77_zz_cW_23_1, n77_zz_cW_23_2, n77_zz_cW_23_3, n77_zz_cW_23_4,
      n77_zz_cW_23_5, n77_zz_cW_23_6, n77_zz_cW_23_7]⟩

theorem n77_zz_cW_24 : n77_zz_tboxW (n77_zz_tabWk 24) n77_zz_LW_24 = true ∧
    ∀ c ∈ n77_zz_LW_24, n77_zz_boxWk (n77_zz_tabWk 24) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_24.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_24_0, n77_zz_cW_24_1, n77_zz_cW_24_2, n77_zz_cW_24_3, n77_zz_cW_24_4,
      n77_zz_cW_24_5, n77_zz_cW_24_6, n77_zz_cW_24_7]⟩

theorem n77_zz_cW_25 : n77_zz_tboxW (n77_zz_tabWk 25) n77_zz_LW_25 = true ∧
    ∀ c ∈ n77_zz_LW_25, n77_zz_boxWk (n77_zz_tabWk 25) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_25.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_25_0, n77_zz_cW_25_1, n77_zz_cW_25_2, n77_zz_cW_25_3, n77_zz_cW_25_4,
      n77_zz_cW_25_5, n77_zz_cW_25_6, n77_zz_cW_25_7]⟩

theorem n77_zz_cW_26 : n77_zz_tboxW (n77_zz_tabWk 26) n77_zz_LW_26 = true ∧
    ∀ c ∈ n77_zz_LW_26, n77_zz_boxWk (n77_zz_tabWk 26) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_26.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_26_0, n77_zz_cW_26_1, n77_zz_cW_26_2, n77_zz_cW_26_3, n77_zz_cW_26_4,
      n77_zz_cW_26_5, n77_zz_cW_26_6, n77_zz_cW_26_7]⟩

theorem n77_zz_cW_27 : n77_zz_tboxW (n77_zz_tabWk 27) n77_zz_LW_27 = true ∧
    ∀ c ∈ n77_zz_LW_27, n77_zz_boxWk (n77_zz_tabWk 27) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_27.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_27_0, n77_zz_cW_27_1, n77_zz_cW_27_2, n77_zz_cW_27_3, n77_zz_cW_27_4,
      n77_zz_cW_27_5, n77_zz_cW_27_6, n77_zz_cW_27_7]⟩

theorem n77_zz_cW_28 : n77_zz_tboxW (n77_zz_tabWk 28) n77_zz_LW_28 = true ∧
    ∀ c ∈ n77_zz_LW_28, n77_zz_boxWk (n77_zz_tabWk 28) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_28.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_28_0, n77_zz_cW_28_1, n77_zz_cW_28_2, n77_zz_cW_28_3, n77_zz_cW_28_4,
      n77_zz_cW_28_5, n77_zz_cW_28_6, n77_zz_cW_28_7]⟩

theorem n77_zz_cW_29 : n77_zz_tboxW (n77_zz_tabWk 29) n77_zz_LW_29 = true ∧
    ∀ c ∈ n77_zz_LW_29, n77_zz_boxWk (n77_zz_tabWk 29) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_29.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_29_0, n77_zz_cW_29_1, n77_zz_cW_29_2, n77_zz_cW_29_3, n77_zz_cW_29_4,
      n77_zz_cW_29_5, n77_zz_cW_29_6, n77_zz_cW_29_7]⟩

theorem n77_zz_cW_30 : n77_zz_tboxW (n77_zz_tabWk 30) n77_zz_LW_30 = true ∧
    ∀ c ∈ n77_zz_LW_30, n77_zz_boxWk (n77_zz_tabWk 30) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_30.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_30_0, n77_zz_cW_30_1, n77_zz_cW_30_2, n77_zz_cW_30_3, n77_zz_cW_30_4,
      n77_zz_cW_30_5, n77_zz_cW_30_6, n77_zz_cW_30_7]⟩

theorem n77_zz_cW_31 : n77_zz_tboxW (n77_zz_tabWk 31) n77_zz_LW_31 = true ∧
    ∀ c ∈ n77_zz_LW_31, n77_zz_boxWk (n77_zz_tabWk 31) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_31.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_31_0, n77_zz_cW_31_1, n77_zz_cW_31_2, n77_zz_cW_31_3, n77_zz_cW_31_4,
      n77_zz_cW_31_5, n77_zz_cW_31_6, n77_zz_cW_31_7]⟩

theorem n77_zz_cW_32 : n77_zz_tboxW (n77_zz_tabWk 32) n77_zz_LW_32 = true ∧
    ∀ c ∈ n77_zz_LW_32, n77_zz_boxWk (n77_zz_tabWk 32) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_32.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_32_0, n77_zz_cW_32_1, n77_zz_cW_32_2, n77_zz_cW_32_3, n77_zz_cW_32_4,
      n77_zz_cW_32_5, n77_zz_cW_32_6, n77_zz_cW_32_7]⟩

theorem n77_zz_cW_33 : n77_zz_tboxW (n77_zz_tabWk 33) n77_zz_LW_33 = true ∧
    ∀ c ∈ n77_zz_LW_33, n77_zz_boxWk (n77_zz_tabWk 33) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_33.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_33_0, n77_zz_cW_33_1, n77_zz_cW_33_2, n77_zz_cW_33_3, n77_zz_cW_33_4,
      n77_zz_cW_33_5, n77_zz_cW_33_6, n77_zz_cW_33_7]⟩

theorem n77_zz_cW_34 : n77_zz_tboxW (n77_zz_tabWk 34) n77_zz_LW_34 = true ∧
    ∀ c ∈ n77_zz_LW_34, n77_zz_boxWk (n77_zz_tabWk 34) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_34.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_34_0, n77_zz_cW_34_1, n77_zz_cW_34_2, n77_zz_cW_34_3, n77_zz_cW_34_4,
      n77_zz_cW_34_5, n77_zz_cW_34_6, n77_zz_cW_34_7]⟩

theorem n77_zz_cW_35 : n77_zz_tboxW (n77_zz_tabWk 35) n77_zz_LW_35 = true ∧
    ∀ c ∈ n77_zz_LW_35, n77_zz_boxWk (n77_zz_tabWk 35) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_35.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_35_0, n77_zz_cW_35_1, n77_zz_cW_35_2, n77_zz_cW_35_3, n77_zz_cW_35_4,
      n77_zz_cW_35_5, n77_zz_cW_35_6, n77_zz_cW_35_7]⟩

theorem n77_zz_cW_36 : n77_zz_tboxW (n77_zz_tabWk 36) n77_zz_LW_36 = true ∧
    ∀ c ∈ n77_zz_LW_36, n77_zz_boxWk (n77_zz_tabWk 36) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_36.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_36_0, n77_zz_cW_36_1, n77_zz_cW_36_2, n77_zz_cW_36_3, n77_zz_cW_36_4,
      n77_zz_cW_36_5, n77_zz_cW_36_6, n77_zz_cW_36_7]⟩

theorem n77_zz_cW_37 : n77_zz_tboxW (n77_zz_tabWk 37) n77_zz_LW_37 = true ∧
    ∀ c ∈ n77_zz_LW_37, n77_zz_boxWk (n77_zz_tabWk 37) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_37.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_37_0, n77_zz_cW_37_1, n77_zz_cW_37_2, n77_zz_cW_37_3, n77_zz_cW_37_4,
      n77_zz_cW_37_5, n77_zz_cW_37_6, n77_zz_cW_37_7]⟩

theorem n77_zz_cW_38 : n77_zz_tboxW (n77_zz_tabWk 38) n77_zz_LW_38 = true ∧
    ∀ c ∈ n77_zz_LW_38, n77_zz_boxWk (n77_zz_tabWk 38) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_38.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_38_0, n77_zz_cW_38_1, n77_zz_cW_38_2, n77_zz_cW_38_3, n77_zz_cW_38_4,
      n77_zz_cW_38_5, n77_zz_cW_38_6, n77_zz_cW_38_7]⟩

theorem n77_zz_cW_39 : n77_zz_tboxW (n77_zz_tabWk 39) n77_zz_LW_39 = true ∧
    ∀ c ∈ n77_zz_LW_39, n77_zz_boxWk (n77_zz_tabWk 39) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_39.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_39_0, n77_zz_cW_39_1, n77_zz_cW_39_2, n77_zz_cW_39_3, n77_zz_cW_39_4,
      n77_zz_cW_39_5, n77_zz_cW_39_6, n77_zz_cW_39_7]⟩

theorem n77_zz_cW_40 : n77_zz_tboxW (n77_zz_tabWk 40) n77_zz_LW_40 = true ∧
    ∀ c ∈ n77_zz_LW_40, n77_zz_boxWk (n77_zz_tabWk 40) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_40.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_40_0, n77_zz_cW_40_1, n77_zz_cW_40_2, n77_zz_cW_40_3, n77_zz_cW_40_4,
      n77_zz_cW_40_5, n77_zz_cW_40_6, n77_zz_cW_40_7]⟩

theorem n77_zz_cW_41 : n77_zz_tboxW (n77_zz_tabWk 41) n77_zz_LW_41 = true ∧
    ∀ c ∈ n77_zz_LW_41, n77_zz_boxWk (n77_zz_tabWk 41) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_41.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_41_0, n77_zz_cW_41_1, n77_zz_cW_41_2, n77_zz_cW_41_3, n77_zz_cW_41_4,
      n77_zz_cW_41_5, n77_zz_cW_41_6, n77_zz_cW_41_7]⟩

theorem n77_zz_cW_42 : n77_zz_tboxW (n77_zz_tabWk 42) n77_zz_LW_42 = true ∧
    ∀ c ∈ n77_zz_LW_42, n77_zz_boxWk (n77_zz_tabWk 42) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_42.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_42_0, n77_zz_cW_42_1, n77_zz_cW_42_2, n77_zz_cW_42_3, n77_zz_cW_42_4,
      n77_zz_cW_42_5, n77_zz_cW_42_6, n77_zz_cW_42_7]⟩

theorem n77_zz_cW_43 : n77_zz_tboxW (n77_zz_tabWk 43) n77_zz_LW_43 = true ∧
    ∀ c ∈ n77_zz_LW_43, n77_zz_boxWk (n77_zz_tabWk 43) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_43.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_43_0, n77_zz_cW_43_1, n77_zz_cW_43_2, n77_zz_cW_43_3, n77_zz_cW_43_4,
      n77_zz_cW_43_5, n77_zz_cW_43_6, n77_zz_cW_43_7]⟩

theorem n77_zz_cW_44 : n77_zz_tboxW (n77_zz_tabWk 44) n77_zz_LW_44 = true ∧
    ∀ c ∈ n77_zz_LW_44, n77_zz_boxWk (n77_zz_tabWk 44) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_44.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_44_0, n77_zz_cW_44_1, n77_zz_cW_44_2, n77_zz_cW_44_3, n77_zz_cW_44_4,
      n77_zz_cW_44_5, n77_zz_cW_44_6, n77_zz_cW_44_7]⟩

theorem n77_zz_cW_45 : n77_zz_tboxW (n77_zz_tabWk 45) n77_zz_LW_45 = true ∧
    ∀ c ∈ n77_zz_LW_45, n77_zz_boxWk (n77_zz_tabWk 45) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_45.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_45_0, n77_zz_cW_45_1, n77_zz_cW_45_2, n77_zz_cW_45_3, n77_zz_cW_45_4,
      n77_zz_cW_45_5, n77_zz_cW_45_6, n77_zz_cW_45_7]⟩

theorem n77_zz_cW_46 : n77_zz_tboxW (n77_zz_tabWk 46) n77_zz_LW_46 = true ∧
    ∀ c ∈ n77_zz_LW_46, n77_zz_boxWk (n77_zz_tabWk 46) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_46.length = 12 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_46_0, n77_zz_cW_46_1, n77_zz_cW_46_2, n77_zz_cW_46_3, n77_zz_cW_46_4,
      n77_zz_cW_46_5, n77_zz_cW_46_6, n77_zz_cW_46_7, n77_zz_cW_46_8, n77_zz_cW_46_9,
      n77_zz_cW_46_10, n77_zz_cW_46_11]⟩

theorem n77_zz_cW_47 : n77_zz_tboxW (n77_zz_tabWk 47) n77_zz_LW_47 = true ∧
    ∀ c ∈ n77_zz_LW_47, n77_zz_boxWk (n77_zz_tabWk 47) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_47.length = 16 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_47_0, n77_zz_cW_47_1, n77_zz_cW_47_2, n77_zz_cW_47_3, n77_zz_cW_47_4,
      n77_zz_cW_47_5, n77_zz_cW_47_6, n77_zz_cW_47_7, n77_zz_cW_47_8, n77_zz_cW_47_9,
      n77_zz_cW_47_10, n77_zz_cW_47_11, n77_zz_cW_47_12, n77_zz_cW_47_13, n77_zz_cW_47_14,
      n77_zz_cW_47_15]⟩

theorem n77_zz_cW_48 : n77_zz_tboxW (n77_zz_tabWk 48) n77_zz_LW_48 = true ∧
    ∀ c ∈ n77_zz_LW_48, n77_zz_boxWk (n77_zz_tabWk 48) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_48.length = 16 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_48_0, n77_zz_cW_48_1, n77_zz_cW_48_2, n77_zz_cW_48_3, n77_zz_cW_48_4,
      n77_zz_cW_48_5, n77_zz_cW_48_6, n77_zz_cW_48_7, n77_zz_cW_48_8, n77_zz_cW_48_9,
      n77_zz_cW_48_10, n77_zz_cW_48_11, n77_zz_cW_48_12, n77_zz_cW_48_13, n77_zz_cW_48_14,
      n77_zz_cW_48_15]⟩

theorem n77_zz_cW_49 : n77_zz_tboxW (n77_zz_tabWk 49) n77_zz_LW_49 = true ∧
    ∀ c ∈ n77_zz_LW_49, n77_zz_boxWk (n77_zz_tabWk 49) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx3 fun i hi ↦ by
    have hl : n77_zz_LW_49.length = 16 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_zz_cW_49_0, n77_zz_cW_49_1, n77_zz_cW_49_2, n77_zz_cW_49_3, n77_zz_cW_49_4,
      n77_zz_cW_49_5, n77_zz_cW_49_6, n77_zz_cW_49_7, n77_zz_cW_49_8, n77_zz_cW_49_9,
      n77_zz_cW_49_10, n77_zz_cW_49_11, n77_zz_cW_49_12, n77_zz_cW_49_13, n77_zz_cW_49_14,
      n77_zz_cW_49_15]⟩

end MockTheta.N77
