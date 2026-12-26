module

public import MockTheta.N77SCHAA
public import MockTheta.N77SCHAB
public import MockTheta.N77SCHAC

/-!
# Certificates for v269 Lemma P364 (c): the boxes of the table
-/

@[expose] public section

namespace MockTheta.N77

theorem n77_ss_cH_0 : n77_ss_tboxL 400 (n77_ss_tabHk 0) n77_ss_LH_0 = true ∧
    ∀ c ∈ n77_ss_LH_0, n77_ss_boxG (9 / 100) (n77_ss_tabHk 0) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LH_0.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cH_0_0, n77_ss_cH_0_1]⟩

theorem n77_ss_cH_1 : n77_ss_tboxL 400 (n77_ss_tabHk 1) n77_ss_LH_1 = true ∧
    ∀ c ∈ n77_ss_LH_1, n77_ss_boxG (9 / 100) (n77_ss_tabHk 1) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LH_1.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cH_1_0, n77_ss_cH_1_1]⟩

theorem n77_ss_cH_2 : n77_ss_tboxL 400 (n77_ss_tabHk 2) n77_ss_LH_2 = true ∧
    ∀ c ∈ n77_ss_LH_2, n77_ss_boxG (9 / 100) (n77_ss_tabHk 2) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LH_2.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cH_2_0, n77_ss_cH_2_1]⟩

theorem n77_ss_cH_3 : n77_ss_tboxL 400 (n77_ss_tabHk 3) n77_ss_LH_3 = true ∧
    ∀ c ∈ n77_ss_LH_3, n77_ss_boxG (9 / 100) (n77_ss_tabHk 3) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LH_3.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cH_3_0, n77_ss_cH_3_1]⟩

theorem n77_ss_cH_4 : n77_ss_tboxL 400 (n77_ss_tabHk 4) n77_ss_LH_4 = true ∧
    ∀ c ∈ n77_ss_LH_4, n77_ss_boxG (9 / 100) (n77_ss_tabHk 4) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LH_4.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cH_4_0, n77_ss_cH_4_1]⟩

theorem n77_ss_cH_5 : n77_ss_tboxL 400 (n77_ss_tabHk 5) n77_ss_LH_5 = true ∧
    ∀ c ∈ n77_ss_LH_5, n77_ss_boxG (9 / 100) (n77_ss_tabHk 5) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LH_5.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cH_5_0, n77_ss_cH_5_1]⟩

theorem n77_ss_cH_6 : n77_ss_tboxL 400 (n77_ss_tabHk 6) n77_ss_LH_6 = true ∧
    ∀ c ∈ n77_ss_LH_6, n77_ss_boxG (9 / 100) (n77_ss_tabHk 6) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LH_6.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cH_6_0, n77_ss_cH_6_1]⟩

theorem n77_ss_cH_7 : n77_ss_tboxL 400 (n77_ss_tabHk 7) n77_ss_LH_7 = true ∧
    ∀ c ∈ n77_ss_LH_7, n77_ss_boxG (9 / 100) (n77_ss_tabHk 7) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LH_7.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cH_7_0, n77_ss_cH_7_1]⟩

theorem n77_ss_cH_8 : n77_ss_tboxL 400 (n77_ss_tabHk 8) n77_ss_LH_8 = true ∧
    ∀ c ∈ n77_ss_LH_8, n77_ss_boxG (9 / 100) (n77_ss_tabHk 8) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LH_8.length = 2 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cH_8_0, n77_ss_cH_8_1]⟩

theorem n77_ss_cH_9 : n77_ss_tboxL 400 (n77_ss_tabHk 9) n77_ss_LH_9 = true ∧
    ∀ c ∈ n77_ss_LH_9, n77_ss_boxG (9 / 100) (n77_ss_tabHk 9) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LH_9.length = 4 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cH_9_0, n77_ss_cH_9_1, n77_ss_cH_9_2, n77_ss_cH_9_3]⟩

theorem n77_ss_cH_10 : n77_ss_tboxL 400 (n77_ss_tabHk 10) n77_ss_LH_10 = true ∧
    ∀ c ∈ n77_ss_LH_10, n77_ss_boxG (9 / 100) (n77_ss_tabHk 10) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LH_10.length = 4 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cH_10_0, n77_ss_cH_10_1, n77_ss_cH_10_2, n77_ss_cH_10_3]⟩

theorem n77_ss_cH_11 : n77_ss_tboxL 400 (n77_ss_tabHk 11) n77_ss_LH_11 = true ∧
    ∀ c ∈ n77_ss_LH_11, n77_ss_boxG (9 / 100) (n77_ss_tabHk 11) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LH_11.length = 4 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cH_11_0, n77_ss_cH_11_1, n77_ss_cH_11_2, n77_ss_cH_11_3]⟩

theorem n77_ss_cH_12 : n77_ss_tboxL 400 (n77_ss_tabHk 12) n77_ss_LH_12 = true ∧
    ∀ c ∈ n77_ss_LH_12, n77_ss_boxG (9 / 100) (n77_ss_tabHk 12) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LH_12.length = 4 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cH_12_0, n77_ss_cH_12_1, n77_ss_cH_12_2, n77_ss_cH_12_3]⟩

theorem n77_ss_cH_13 : n77_ss_tboxL 400 (n77_ss_tabHk 13) n77_ss_LH_13 = true ∧
    ∀ c ∈ n77_ss_LH_13, n77_ss_boxG (9 / 100) (n77_ss_tabHk 13) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LH_13.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cH_13_0, n77_ss_cH_13_1, n77_ss_cH_13_2, n77_ss_cH_13_3, n77_ss_cH_13_4,
      n77_ss_cH_13_5, n77_ss_cH_13_6, n77_ss_cH_13_7]⟩

theorem n77_ss_cH_14 : n77_ss_tboxL 400 (n77_ss_tabHk 14) n77_ss_LH_14 = true ∧
    ∀ c ∈ n77_ss_LH_14, n77_ss_boxG (9 / 100) (n77_ss_tabHk 14) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LH_14.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cH_14_0, n77_ss_cH_14_1, n77_ss_cH_14_2, n77_ss_cH_14_3, n77_ss_cH_14_4,
      n77_ss_cH_14_5, n77_ss_cH_14_6, n77_ss_cH_14_7]⟩

theorem n77_ss_cH_15 : n77_ss_tboxL 400 (n77_ss_tabHk 15) n77_ss_LH_15 = true ∧
    ∀ c ∈ n77_ss_LH_15, n77_ss_boxG (9 / 100) (n77_ss_tabHk 15) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_LH_15.length = 8 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_cH_15_0, n77_ss_cH_15_1, n77_ss_cH_15_2, n77_ss_cH_15_3, n77_ss_cH_15_4,
      n77_ss_cH_15_5, n77_ss_cH_15_6, n77_ss_cH_15_7]⟩

end MockTheta.N77
