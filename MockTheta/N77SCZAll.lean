module

public import MockTheta.N77SCZAA
public import MockTheta.N77SCZAB

/-!
# Certificates for v270 Lemma P365: the boxes of the table
-/

@[expose] public section

namespace MockTheta.N77

theorem n77_ss_cZ_0 : n77_ss_tboxL 400 (n77_ss_tabZk 0) n77_ss_LZ_0 = true ∧
    ∀ c ∈ n77_ss_LZ_0, n77_ss_boxZ (n77_ss_tabZk 0) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_0.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_0_0, n77_ss_cZ_0_1]⟩

theorem n77_ss_cZ_1 : n77_ss_tboxL 400 (n77_ss_tabZk 1) n77_ss_LZ_1 = true ∧
    ∀ c ∈ n77_ss_LZ_1, n77_ss_boxZ (n77_ss_tabZk 1) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_1.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_1_0, n77_ss_cZ_1_1]⟩

theorem n77_ss_cZ_2 : n77_ss_tboxL 400 (n77_ss_tabZk 2) n77_ss_LZ_2 = true ∧
    ∀ c ∈ n77_ss_LZ_2, n77_ss_boxZ (n77_ss_tabZk 2) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_2.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_2_0, n77_ss_cZ_2_1]⟩

theorem n77_ss_cZ_3 : n77_ss_tboxL 400 (n77_ss_tabZk 3) n77_ss_LZ_3 = true ∧
    ∀ c ∈ n77_ss_LZ_3, n77_ss_boxZ (n77_ss_tabZk 3) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_3.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_3_0, n77_ss_cZ_3_1]⟩

theorem n77_ss_cZ_4 : n77_ss_tboxL 400 (n77_ss_tabZk 4) n77_ss_LZ_4 = true ∧
    ∀ c ∈ n77_ss_LZ_4, n77_ss_boxZ (n77_ss_tabZk 4) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_4.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_4_0, n77_ss_cZ_4_1]⟩

theorem n77_ss_cZ_5 : n77_ss_tboxL 400 (n77_ss_tabZk 5) n77_ss_LZ_5 = true ∧
    ∀ c ∈ n77_ss_LZ_5, n77_ss_boxZ (n77_ss_tabZk 5) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_5.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_5_0, n77_ss_cZ_5_1]⟩

theorem n77_ss_cZ_6 : n77_ss_tboxL 400 (n77_ss_tabZk 6) n77_ss_LZ_6 = true ∧
    ∀ c ∈ n77_ss_LZ_6, n77_ss_boxZ (n77_ss_tabZk 6) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_6.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_6_0, n77_ss_cZ_6_1]⟩

theorem n77_ss_cZ_7 : n77_ss_tboxL 400 (n77_ss_tabZk 7) n77_ss_LZ_7 = true ∧
    ∀ c ∈ n77_ss_LZ_7, n77_ss_boxZ (n77_ss_tabZk 7) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_7.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_7_0, n77_ss_cZ_7_1]⟩

theorem n77_ss_cZ_8 : n77_ss_tboxL 400 (n77_ss_tabZk 8) n77_ss_LZ_8 = true ∧
    ∀ c ∈ n77_ss_LZ_8, n77_ss_boxZ (n77_ss_tabZk 8) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_8.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_8_0, n77_ss_cZ_8_1]⟩

theorem n77_ss_cZ_9 : n77_ss_tboxL 400 (n77_ss_tabZk 9) n77_ss_LZ_9 = true ∧
    ∀ c ∈ n77_ss_LZ_9, n77_ss_boxZ (n77_ss_tabZk 9) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_9.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_9_0, n77_ss_cZ_9_1]⟩

theorem n77_ss_cZ_10 : n77_ss_tboxL 400 (n77_ss_tabZk 10) n77_ss_LZ_10 = true ∧
    ∀ c ∈ n77_ss_LZ_10, n77_ss_boxZ (n77_ss_tabZk 10) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_10.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_10_0, n77_ss_cZ_10_1]⟩

theorem n77_ss_cZ_11 : n77_ss_tboxL 400 (n77_ss_tabZk 11) n77_ss_LZ_11 = true ∧
    ∀ c ∈ n77_ss_LZ_11, n77_ss_boxZ (n77_ss_tabZk 11) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_11.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_11_0, n77_ss_cZ_11_1]⟩

theorem n77_ss_cZ_12 : n77_ss_tboxL 400 (n77_ss_tabZk 12) n77_ss_LZ_12 = true ∧
    ∀ c ∈ n77_ss_LZ_12, n77_ss_boxZ (n77_ss_tabZk 12) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_12.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_12_0, n77_ss_cZ_12_1]⟩

theorem n77_ss_cZ_13 : n77_ss_tboxL 400 (n77_ss_tabZk 13) n77_ss_LZ_13 = true ∧
    ∀ c ∈ n77_ss_LZ_13, n77_ss_boxZ (n77_ss_tabZk 13) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_13.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_13_0, n77_ss_cZ_13_1]⟩

theorem n77_ss_cZ_14 : n77_ss_tboxL 400 (n77_ss_tabZk 14) n77_ss_LZ_14 = true ∧
    ∀ c ∈ n77_ss_LZ_14, n77_ss_boxZ (n77_ss_tabZk 14) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_14.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_14_0, n77_ss_cZ_14_1]⟩

theorem n77_ss_cZ_15 : n77_ss_tboxL 400 (n77_ss_tabZk 15) n77_ss_LZ_15 = true ∧
    ∀ c ∈ n77_ss_LZ_15, n77_ss_boxZ (n77_ss_tabZk 15) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_15.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_15_0, n77_ss_cZ_15_1]⟩

theorem n77_ss_cZ_16 : n77_ss_tboxL 400 (n77_ss_tabZk 16) n77_ss_LZ_16 = true ∧
    ∀ c ∈ n77_ss_LZ_16, n77_ss_boxZ (n77_ss_tabZk 16) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_16.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_16_0, n77_ss_cZ_16_1]⟩

theorem n77_ss_cZ_17 : n77_ss_tboxL 400 (n77_ss_tabZk 17) n77_ss_LZ_17 = true ∧
    ∀ c ∈ n77_ss_LZ_17, n77_ss_boxZ (n77_ss_tabZk 17) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_17.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_17_0, n77_ss_cZ_17_1]⟩

theorem n77_ss_cZ_18 : n77_ss_tboxL 400 (n77_ss_tabZk 18) n77_ss_LZ_18 = true ∧
    ∀ c ∈ n77_ss_LZ_18, n77_ss_boxZ (n77_ss_tabZk 18) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_18.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_18_0, n77_ss_cZ_18_1]⟩

theorem n77_ss_cZ_19 : n77_ss_tboxL 400 (n77_ss_tabZk 19) n77_ss_LZ_19 = true ∧
    ∀ c ∈ n77_ss_LZ_19, n77_ss_boxZ (n77_ss_tabZk 19) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LZ_19.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cZ_19_0, n77_ss_cZ_19_1]⟩

end MockTheta.N77
