module

public import MockTheta.N77UM107A1
public import MockTheta.N77UM107A2
public import MockTheta.N77UM107B1
public import MockTheta.N77UM107B2
public import MockTheta.N77FM107W
import Mathlib.Tactic

/-!
# v261 Observation M107 (b), (c)

From the certified discs (`N77UM107D`, data in `N77UM107A1`–`N77UM107B2`): for `Q = e^{2πi/h}`
and every odd `5 ≤ h ≤ 111` all zeros of `P_{h,Q}` lie in disjoint discs of radius below
`10⁻³⁰`, one zero each, and the statements of (b) and (c) are checked on the discs.
-/

@[expose] public section

open Polynomial Complex

noncomputable section

namespace MockTheta.N77

open MockTheta.N76

lemma n77_uu_Aall {h : ℕ} (hodd : Odd h) (h5 : 5 ≤ h) (hh : h ≤ 111) :
    ∃ cs, n77_uu_chk h 1 cs (n77_uu_propA h) = true := by
  obtain ⟨k, rfl⟩ := hodd
  have hk2 : 2 ≤ k := by omega
  have hk55 : k ≤ 55 := by omega
  interval_cases k
  · exact ⟨_, n77_uu_dA5⟩
  · exact ⟨_, n77_uu_dA7⟩
  · exact ⟨_, n77_uu_dA9⟩
  · exact ⟨_, n77_uu_dA11⟩
  · exact ⟨_, n77_uu_dA13⟩
  · exact ⟨_, n77_uu_dA15⟩
  · exact ⟨_, n77_uu_dA17⟩
  · exact ⟨_, n77_uu_dA19⟩
  · exact ⟨_, n77_uu_dA21⟩
  · exact ⟨_, n77_uu_dA23⟩
  · exact ⟨_, n77_uu_dA25⟩
  · exact ⟨_, n77_uu_dA27⟩
  · exact ⟨_, n77_uu_dA29⟩
  · exact ⟨_, n77_uu_dA31⟩
  · exact ⟨_, n77_uu_dA33⟩
  · exact ⟨_, n77_uu_dA35⟩
  · exact ⟨_, n77_uu_dA37⟩
  · exact ⟨_, n77_uu_dA39⟩
  · exact ⟨_, n77_uu_dA41⟩
  · exact ⟨_, n77_uu_dA43⟩
  · exact ⟨_, n77_uu_dA45⟩
  · exact ⟨_, n77_uu_dA47⟩
  · exact ⟨_, n77_uu_dA49⟩
  · exact ⟨_, n77_uu_dA51⟩
  · exact ⟨_, n77_uu_dA53⟩
  · exact ⟨_, n77_uu_dA55⟩
  · exact ⟨_, n77_uu_dA57⟩
  · exact ⟨_, n77_uu_dA59⟩
  · exact ⟨_, n77_uu_dA61⟩
  · exact ⟨_, n77_uu_dA63⟩
  · exact ⟨_, n77_uu_dA65⟩
  · exact ⟨_, n77_uu_dA67⟩
  · exact ⟨_, n77_uu_dA69⟩
  · exact ⟨_, n77_uu_dA71⟩
  · exact ⟨_, n77_uu_dA73⟩
  · exact ⟨_, n77_uu_dA75⟩
  · exact ⟨_, n77_uu_dA77⟩
  · exact ⟨_, n77_uu_dA79⟩
  · exact ⟨_, n77_uu_dA81⟩
  · exact ⟨_, n77_uu_dA83⟩
  · exact ⟨_, n77_uu_dA85⟩
  · exact ⟨_, n77_uu_dA87⟩
  · exact ⟨_, n77_uu_dA89⟩
  · exact ⟨_, n77_uu_dA91⟩
  · exact ⟨_, n77_uu_dA93⟩
  · exact ⟨_, n77_uu_dA95⟩
  · exact ⟨_, n77_uu_dA97⟩
  · exact ⟨_, n77_uu_dA99⟩
  · exact ⟨_, n77_uu_dA101⟩
  · exact ⟨_, n77_uu_dA103⟩
  · exact ⟨_, n77_uu_dA105⟩
  · exact ⟨_, n77_uu_dA107⟩
  · exact ⟨_, n77_uu_dA109⟩
  · exact ⟨_, n77_uu_dA111⟩

lemma n77_uu_B1s {h j : ℕ} {cs : List (ℤ × ℤ)} (hodd : Odd h) (hj : j.Coprime h)
    (hc : n77_uu_chk h j cs n77_uu_propB1 = true) :
    ∃ x ∈ (n77_uu_P h j).roots, ∃ y ∈ (n77_uu_P h j).roots,
      ‖x * (starRingEnd ℂ) y - 1‖ ≤ (54 : ℝ) / 100 := by
  obtain ⟨Qb, D, -, hprop, hnn, -, hroot, -⟩ := n77_uu_of_chk hodd hj hc
  obtain ⟨x, hx, y, hy, hxy⟩ := n77_uu_anyUp_sound (h := 1) (u := 54) (v := 100) (by norm_num)
    (by norm_num) hnn hroot hprop
  refine ⟨x, hx, y, hy, ?_⟩
  push_cast at hxy
  linarith

lemma n77_uu_B2s {h j : ℕ} {cs : List (ℤ × ℤ)} (hodd : Odd h) (hj : j.Coprime h)
    (hc : n77_uu_chk h j cs n77_uu_propB2 = true) :
    ∀ x ∈ (n77_uu_P h j).roots, ∀ y ∈ (n77_uu_P h j).roots,
      (7 : ℝ) / 100 ≤ ‖x * (starRingEnd ℂ) y - 1‖ := by
  obtain ⟨Qb, D, -, hprop, hnn, -, -, hcov⟩ := n77_uu_of_chk hodd hj hc
  intro x hx y hy
  have := n77_uu_allLo_sound (h := 1) (p := 7) (q := 100) (by norm_num) (by norm_num) hnn hcov
    hprop x hx y hy
  push_cast at this
  linarith

lemma n77_uu_Bh5 : (∃ j : ℕ, j.Coprime 5 ∧ ∀ x ∈ (n77_uu_P 5 j).roots,
    ∀ y ∈ (n77_uu_P 5 j).roots, (7 : ℝ) / 100 ≤ ‖x * (starRingEnd ℂ) y - 1‖) ∧
    ∀ j : ℕ, 0 < j → j < 5 → j.Coprime 5 → ∃ x ∈ (n77_uu_P 5 j).roots,
      ∃ y ∈ (n77_uu_P 5 j).roots, ‖x * (starRingEnd ℂ) y - 1‖ ≤ (54 : ℝ) / 100 := by
  refine ⟨⟨4, by decide, n77_uu_B2s (by decide) (by decide) n77_uu_dB2_5_4⟩,
    fun j hj0 hjh hc ↦ ?_⟩
  interval_cases j
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_5_1
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_5_2
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_5_3
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_5_4

lemma n77_uu_Bh7 : (∃ j : ℕ, j.Coprime 7 ∧ ∀ x ∈ (n77_uu_P 7 j).roots,
    ∀ y ∈ (n77_uu_P 7 j).roots, (7 : ℝ) / 100 ≤ ‖x * (starRingEnd ℂ) y - 1‖) ∧
    ∀ j : ℕ, 0 < j → j < 7 → j.Coprime 7 → ∃ x ∈ (n77_uu_P 7 j).roots,
      ∃ y ∈ (n77_uu_P 7 j).roots, ‖x * (starRingEnd ℂ) y - 1‖ ≤ (54 : ℝ) / 100 := by
  refine ⟨⟨6, by decide, n77_uu_B2s (by decide) (by decide) n77_uu_dB2_7_6⟩,
    fun j hj0 hjh hc ↦ ?_⟩
  interval_cases j
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_7_1
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_7_2
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_7_3
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_7_4
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_7_5
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_7_6

lemma n77_uu_Bh9 : (∃ j : ℕ, j.Coprime 9 ∧ ∀ x ∈ (n77_uu_P 9 j).roots,
    ∀ y ∈ (n77_uu_P 9 j).roots, (7 : ℝ) / 100 ≤ ‖x * (starRingEnd ℂ) y - 1‖) ∧
    ∀ j : ℕ, 0 < j → j < 9 → j.Coprime 9 → ∃ x ∈ (n77_uu_P 9 j).roots,
      ∃ y ∈ (n77_uu_P 9 j).roots, ‖x * (starRingEnd ℂ) y - 1‖ ≤ (54 : ℝ) / 100 := by
  refine ⟨⟨5, by decide, n77_uu_B2s (by decide) (by decide) n77_uu_dB2_9_5⟩,
    fun j hj0 hjh hc ↦ ?_⟩
  interval_cases j
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_9_1
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_9_2
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_9_4
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_9_5
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_9_7
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_9_8

lemma n77_uu_Bh11 : (∃ j : ℕ, j.Coprime 11 ∧ ∀ x ∈ (n77_uu_P 11 j).roots,
    ∀ y ∈ (n77_uu_P 11 j).roots, (7 : ℝ) / 100 ≤ ‖x * (starRingEnd ℂ) y - 1‖) ∧
    ∀ j : ℕ, 0 < j → j < 11 → j.Coprime 11 → ∃ x ∈ (n77_uu_P 11 j).roots,
      ∃ y ∈ (n77_uu_P 11 j).roots, ‖x * (starRingEnd ℂ) y - 1‖ ≤ (54 : ℝ) / 100 := by
  refine ⟨⟨9, by decide, n77_uu_B2s (by decide) (by decide) n77_uu_dB2_11_9⟩,
    fun j hj0 hjh hc ↦ ?_⟩
  interval_cases j
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_11_1
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_11_2
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_11_3
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_11_4
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_11_5
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_11_6
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_11_7
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_11_8
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_11_9
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_11_10

lemma n77_uu_Bh13 : (∃ j : ℕ, j.Coprime 13 ∧ ∀ x ∈ (n77_uu_P 13 j).roots,
    ∀ y ∈ (n77_uu_P 13 j).roots, (7 : ℝ) / 100 ≤ ‖x * (starRingEnd ℂ) y - 1‖) ∧
    ∀ j : ℕ, 0 < j → j < 13 → j.Coprime 13 → ∃ x ∈ (n77_uu_P 13 j).roots,
      ∃ y ∈ (n77_uu_P 13 j).roots, ‖x * (starRingEnd ℂ) y - 1‖ ≤ (54 : ℝ) / 100 := by
  refine ⟨⟨12, by decide, n77_uu_B2s (by decide) (by decide) n77_uu_dB2_13_12⟩,
    fun j hj0 hjh hc ↦ ?_⟩
  interval_cases j
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_13_1
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_13_2
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_13_3
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_13_4
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_13_5
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_13_6
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_13_7
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_13_8
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_13_9
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_13_10
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_13_11
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_13_12

lemma n77_uu_Bh15 : (∃ j : ℕ, j.Coprime 15 ∧ ∀ x ∈ (n77_uu_P 15 j).roots,
    ∀ y ∈ (n77_uu_P 15 j).roots, (7 : ℝ) / 100 ≤ ‖x * (starRingEnd ℂ) y - 1‖) ∧
    ∀ j : ℕ, 0 < j → j < 15 → j.Coprime 15 → ∃ x ∈ (n77_uu_P 15 j).roots,
      ∃ y ∈ (n77_uu_P 15 j).roots, ‖x * (starRingEnd ℂ) y - 1‖ ≤ (54 : ℝ) / 100 := by
  refine ⟨⟨2, by decide, n77_uu_B2s (by decide) (by decide) n77_uu_dB2_15_2⟩,
    fun j hj0 hjh hc ↦ ?_⟩
  interval_cases j
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_15_1
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_15_2
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_15_4
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_15_7
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_15_8
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_15_11
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_15_13
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_15_14

lemma n77_uu_Bh17 : (∃ j : ℕ, j.Coprime 17 ∧ ∀ x ∈ (n77_uu_P 17 j).roots,
    ∀ y ∈ (n77_uu_P 17 j).roots, (7 : ℝ) / 100 ≤ ‖x * (starRingEnd ℂ) y - 1‖) ∧
    ∀ j : ℕ, 0 < j → j < 17 → j.Coprime 17 → ∃ x ∈ (n77_uu_P 17 j).roots,
      ∃ y ∈ (n77_uu_P 17 j).roots, ‖x * (starRingEnd ℂ) y - 1‖ ≤ (54 : ℝ) / 100 := by
  refine ⟨⟨16, by decide, n77_uu_B2s (by decide) (by decide) n77_uu_dB2_17_16⟩,
    fun j hj0 hjh hc ↦ ?_⟩
  interval_cases j
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_17_1
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_17_2
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_17_3
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_17_4
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_17_5
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_17_6
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_17_7
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_17_8
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_17_9
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_17_10
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_17_11
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_17_12
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_17_13
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_17_14
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_17_15
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_17_16

lemma n77_uu_Bh19 : (∃ j : ℕ, j.Coprime 19 ∧ ∀ x ∈ (n77_uu_P 19 j).roots,
    ∀ y ∈ (n77_uu_P 19 j).roots, (7 : ℝ) / 100 ≤ ‖x * (starRingEnd ℂ) y - 1‖) ∧
    ∀ j : ℕ, 0 < j → j < 19 → j.Coprime 19 → ∃ x ∈ (n77_uu_P 19 j).roots,
      ∃ y ∈ (n77_uu_P 19 j).roots, ‖x * (starRingEnd ℂ) y - 1‖ ≤ (54 : ℝ) / 100 := by
  refine ⟨⟨9, by decide, n77_uu_B2s (by decide) (by decide) n77_uu_dB2_19_9⟩,
    fun j hj0 hjh hc ↦ ?_⟩
  interval_cases j
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_19_1
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_19_2
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_19_3
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_19_4
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_19_5
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_19_6
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_19_7
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_19_8
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_19_9
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_19_10
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_19_11
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_19_12
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_19_13
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_19_14
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_19_15
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_19_16
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_19_17
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_19_18

lemma n77_uu_Bh21 : (∃ j : ℕ, j.Coprime 21 ∧ ∀ x ∈ (n77_uu_P 21 j).roots,
    ∀ y ∈ (n77_uu_P 21 j).roots, (7 : ℝ) / 100 ≤ ‖x * (starRingEnd ℂ) y - 1‖) ∧
    ∀ j : ℕ, 0 < j → j < 21 → j.Coprime 21 → ∃ x ∈ (n77_uu_P 21 j).roots,
      ∃ y ∈ (n77_uu_P 21 j).roots, ‖x * (starRingEnd ℂ) y - 1‖ ≤ (54 : ℝ) / 100 := by
  refine ⟨⟨2, by decide, n77_uu_B2s (by decide) (by decide) n77_uu_dB2_21_2⟩,
    fun j hj0 hjh hc ↦ ?_⟩
  interval_cases j
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_21_1
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_21_2
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_21_4
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_21_5
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_21_8
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_21_10
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_21_11
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_21_13
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_21_16
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_21_17
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_21_19
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_21_20

lemma n77_uu_Bh23 : (∃ j : ℕ, j.Coprime 23 ∧ ∀ x ∈ (n77_uu_P 23 j).roots,
    ∀ y ∈ (n77_uu_P 23 j).roots, (7 : ℝ) / 100 ≤ ‖x * (starRingEnd ℂ) y - 1‖) ∧
    ∀ j : ℕ, 0 < j → j < 23 → j.Coprime 23 → ∃ x ∈ (n77_uu_P 23 j).roots,
      ∃ y ∈ (n77_uu_P 23 j).roots, ‖x * (starRingEnd ℂ) y - 1‖ ≤ (54 : ℝ) / 100 := by
  refine ⟨⟨21, by decide, n77_uu_B2s (by decide) (by decide) n77_uu_dB2_23_21⟩,
    fun j hj0 hjh hc ↦ ?_⟩
  interval_cases j
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_1
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_2
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_3
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_4
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_5
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_6
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_7
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_8
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_9
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_10
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_11
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_12
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_13
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_14
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_15
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_16
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_17
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_18
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_19
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_20
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_21
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_23_22

lemma n77_uu_Bh25 : (∃ j : ℕ, j.Coprime 25 ∧ ∀ x ∈ (n77_uu_P 25 j).roots,
    ∀ y ∈ (n77_uu_P 25 j).roots, (7 : ℝ) / 100 ≤ ‖x * (starRingEnd ℂ) y - 1‖) ∧
    ∀ j : ℕ, 0 < j → j < 25 → j.Coprime 25 → ∃ x ∈ (n77_uu_P 25 j).roots,
      ∃ y ∈ (n77_uu_P 25 j).roots, ‖x * (starRingEnd ℂ) y - 1‖ ≤ (54 : ℝ) / 100 := by
  refine ⟨⟨23, by decide, n77_uu_B2s (by decide) (by decide) n77_uu_dB2_25_23⟩,
    fun j hj0 hjh hc ↦ ?_⟩
  interval_cases j
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_1
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_2
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_3
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_4
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_6
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_7
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_8
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_9
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_11
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_12
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_13
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_14
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_16
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_17
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_18
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_19
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_21
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_22
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_23
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_25_24

lemma n77_uu_Bh27 : (∃ j : ℕ, j.Coprime 27 ∧ ∀ x ∈ (n77_uu_P 27 j).roots,
    ∀ y ∈ (n77_uu_P 27 j).roots, (7 : ℝ) / 100 ≤ ‖x * (starRingEnd ℂ) y - 1‖) ∧
    ∀ j : ℕ, 0 < j → j < 27 → j.Coprime 27 → ∃ x ∈ (n77_uu_P 27 j).roots,
      ∃ y ∈ (n77_uu_P 27 j).roots, ‖x * (starRingEnd ℂ) y - 1‖ ≤ (54 : ℝ) / 100 := by
  refine ⟨⟨26, by decide, n77_uu_B2s (by decide) (by decide) n77_uu_dB2_27_26⟩,
    fun j hj0 hjh hc ↦ ?_⟩
  interval_cases j
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_27_1
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_27_2
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_27_4
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_27_5
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_27_7
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_27_8
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_27_10
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_27_11
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_27_13
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_27_14
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_27_16
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_27_17
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_27_19
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_27_20
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_27_22
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_27_23
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_27_25
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_27_26

lemma n77_uu_Bh29 : (∃ j : ℕ, j.Coprime 29 ∧ ∀ x ∈ (n77_uu_P 29 j).roots,
    ∀ y ∈ (n77_uu_P 29 j).roots, (7 : ℝ) / 100 ≤ ‖x * (starRingEnd ℂ) y - 1‖) ∧
    ∀ j : ℕ, 0 < j → j < 29 → j.Coprime 29 → ∃ x ∈ (n77_uu_P 29 j).roots,
      ∃ y ∈ (n77_uu_P 29 j).roots, ‖x * (starRingEnd ℂ) y - 1‖ ≤ (54 : ℝ) / 100 := by
  refine ⟨⟨15, by decide, n77_uu_B2s (by decide) (by decide) n77_uu_dB2_29_15⟩,
    fun j hj0 hjh hc ↦ ?_⟩
  interval_cases j
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_1
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_2
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_3
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_4
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_5
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_6
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_7
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_8
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_9
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_10
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_11
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_12
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_13
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_14
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_15
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_16
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_17
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_18
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_19
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_20
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_21
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_22
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_23
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_24
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_25
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_26
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_27
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_29_28

lemma n77_uu_Bh31 : (∃ j : ℕ, j.Coprime 31 ∧ ∀ x ∈ (n77_uu_P 31 j).roots,
    ∀ y ∈ (n77_uu_P 31 j).roots, (7 : ℝ) / 100 ≤ ‖x * (starRingEnd ℂ) y - 1‖) ∧
    ∀ j : ℕ, 0 < j → j < 31 → j.Coprime 31 → ∃ x ∈ (n77_uu_P 31 j).roots,
      ∃ y ∈ (n77_uu_P 31 j).roots, ‖x * (starRingEnd ℂ) y - 1‖ ≤ (54 : ℝ) / 100 := by
  refine ⟨⟨29, by decide, n77_uu_B2s (by decide) (by decide) n77_uu_dB2_31_29⟩,
    fun j hj0 hjh hc ↦ ?_⟩
  interval_cases j
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_1
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_2
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_3
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_4
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_5
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_6
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_7
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_8
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_9
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_10
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_11
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_12
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_13
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_14
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_15
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_16
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_17
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_18
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_19
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_20
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_21
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_22
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_23
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_24
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_25
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_26
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_27
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_28
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_29
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_31_30

lemma n77_uu_Bh33 : (∃ j : ℕ, j.Coprime 33 ∧ ∀ x ∈ (n77_uu_P 33 j).roots,
    ∀ y ∈ (n77_uu_P 33 j).roots, (7 : ℝ) / 100 ≤ ‖x * (starRingEnd ℂ) y - 1‖) ∧
    ∀ j : ℕ, 0 < j → j < 33 → j.Coprime 33 → ∃ x ∈ (n77_uu_P 33 j).roots,
      ∃ y ∈ (n77_uu_P 33 j).roots, ‖x * (starRingEnd ℂ) y - 1‖ ≤ (54 : ℝ) / 100 := by
  refine ⟨⟨31, by decide, n77_uu_B2s (by decide) (by decide) n77_uu_dB2_33_31⟩,
    fun j hj0 hjh hc ↦ ?_⟩
  interval_cases j
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_1
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_2
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_4
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_5
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_7
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_8
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_10
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_13
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_14
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_16
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_17
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_19
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_20
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_23
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_25
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_26
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_28
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_29
  · exact absurd hc (by decide)
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_31
  · exact n77_uu_B1s (by decide) (by decide) n77_uu_dB1_33_32

lemma n77_uu_Ball {h : ℕ} (hodd : Odd h) (h5 : 5 ≤ h) (hh : h ≤ 33) :
    (∃ j : ℕ, j.Coprime h ∧ ∀ x ∈ (n77_uu_P h j).roots,
      ∀ y ∈ (n77_uu_P h j).roots, (7 : ℝ) / 100 ≤ ‖x * (starRingEnd ℂ) y - 1‖) ∧
    ∀ j : ℕ, 0 < j → j < h → j.Coprime h → ∃ x ∈ (n77_uu_P h j).roots,
      ∃ y ∈ (n77_uu_P h j).roots, ‖x * (starRingEnd ℂ) y - 1‖ ≤ (54 : ℝ) / 100 := by
  obtain ⟨k, rfl⟩ := hodd
  have hk2 : 2 ≤ k := by omega
  have hk16 : k ≤ 16 := by omega
  interval_cases k
  · exact n77_uu_Bh5
  · exact n77_uu_Bh7
  · exact n77_uu_Bh9
  · exact n77_uu_Bh11
  · exact n77_uu_Bh13
  · exact n77_uu_Bh15
  · exact n77_uu_Bh17
  · exact n77_uu_Bh19
  · exact n77_uu_Bh21
  · exact n77_uu_Bh23
  · exact n77_uu_Bh25
  · exact n77_uu_Bh27
  · exact n77_uu_Bh29
  · exact n77_uu_Bh31
  · exact n77_uu_Bh33

/-- **v261 Observation M107 (b).** For `Q = e^{2πi/h}` and `h = 39, 49, 59, 69, 53, 63` the
polynomial `P_{h,Q}` has one zero `x` close to the unit circle near `e^{πi/h} = −Q^{(h+1)/2}`
(`T = −1` in the variable of `𝒲`): `h·|x − e^{πi/h}| ≤ 2.2`, `|x| − 1` lies in the rounding
interval of `−0.002, −0.004, −0.004, −0.005, +0.009, +0.006` (`|x|` in `n77_uu_nearI h`, in
units of `10⁻⁴`; the values are `−0.00158, −0.00351, −0.00438, −0.00469, +0.00904, +0.00617`),
and every other zero has `||w| − 1| ≥ 0.04`. At `h = 39, 49, 59, 69` this zero is the one by
which the count of (a) exceeds `⌊h/5⌋`.

Scope: `P_{h,Q}` is `N76.n76_m107_P` (`n77_uu_P h 1`); the zeros are located by certified
Newton discs. Not formalised: "as `h` grows, zeros move through the circle there" (a description
of the trend, beyond the six values).
[formalises: v261 Observation M107 (b)] -/
theorem n77_uu_m107b {h : ℕ} (hh : h = 39 ∨ h = 49 ∨ h = 59 ∨ h = 69 ∨ h = 53 ∨ h = 63) :
    ∃ z ∈ (n77_uu_P h 1).roots,
      ((n77_uu_nearI h).1 : ℝ) / 10000 ≤ ‖z‖ ∧ ‖z‖ ≤ ((n77_uu_nearI h).2 : ℝ) / 10000 ∧
      h * ‖z - cexp (Real.pi * I / h)‖ ≤ (22 : ℝ) / 10 ∧
      ∀ w ∈ (n77_uu_P h 1).roots, w ≠ z → (104 : ℝ) / 100 ≤ ‖w‖ ∨ ‖w‖ ≤ (96 : ℝ) / 100 := by
  have hodd : Odd h := by rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h5 : 5 ≤ h := by omega
  have h111 : h ≤ 111 := by omega
  obtain ⟨cs, hc⟩ := n77_uu_Aall hodd h5 h111
  exact (n77_uu_A_sound hodd hc).2.2.2
    (by rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

/-- The values of `n77_uu_nearI`. -/
lemma n77_uu_nearI_vals : n77_uu_nearI 39 = (9975, 9985) ∧ n77_uu_nearI 49 = (9955, 9965) ∧
    n77_uu_nearI 59 = (9955, 9965) ∧ n77_uu_nearI 69 = (9945, 9955) ∧
    n77_uu_nearI 53 = (10085, 10095) ∧ n77_uu_nearI 63 = (10055, 10065) := by
  decide

/-- **v261 Observation M107 (c).** Mirror distances `|x·x̄′ − 1|` over pairs of zeros `x, x′`
of `P_{h,Q}` (`x′ = x` allowed). (1) For `Q = e^{2πi/h}` and odd `35 ≤ h ≤ 111` the smallest one
is `c/h` with `0.12 ≤ c ≤ 3.34`; (2) for odd `5 ≤ h ≤ 33` with `0.15 ≤ c ≤ 4.01`; (3) for the
best `Q` (largest smallest distance) and odd `5 ≤ h ≤ 33` it lies between `0.07` and `0.54`;
(4) for `Q = e^{2πi/h}` it is attained by one zero (`x = x′`), strictly below every pair of
different zeros, for all odd `5 ≤ h ≤ 111` except `h = 47, 81, 91`; (5) at `h = 47, 81, 91` it is
attained by two different zeros with `|x| ∈ [0.41, 0.48]`, `|x′| ∈ [2.1, 2.3]`, strictly below
`||z|² − 1|` for every zero `z`.

Scope: `P_{h,Q}` is `N76.n76_m107_P`; the zeros are located by certified Newton discs. The
text's ranges are rounded: the computed extremes of `c` are `0.1230` (`h = 39`) and `3.3378`
(`h = 71`) for `35 ≤ h ≤ 111`, `0.1542` (`h = 29`) and `4.0026` (`h = 17`) for `h ≤ 33`, so the
upper bounds are `3.34` and `4.01` in place of `3.3` and `4.0`. Not formalised: the gaps
`0.050, 0.038, 0.012` against `0.054, 0.040, 0.034` at `h = 47, 81, 91` as numbers (only the
strict order), and "for the best `Q`" beyond `h ≤ 33`.
[formalises: v261 Observation M107 (c)] -/
theorem n77_uu_m107c :
    (∀ h : ℕ, Odd h → 35 ≤ h → h ≤ 111 →
      (∀ x ∈ (n77_uu_P h 1).roots, ∀ y ∈ (n77_uu_P h 1).roots,
        (12 : ℝ) / 100 ≤ h * ‖x * (starRingEnd ℂ) y - 1‖) ∧
      ∃ x ∈ (n77_uu_P h 1).roots, ∃ y ∈ (n77_uu_P h 1).roots,
        h * ‖x * (starRingEnd ℂ) y - 1‖ ≤ (334 : ℝ) / 100) ∧
    (∀ h : ℕ, Odd h → 5 ≤ h → h ≤ 33 →
      (∀ x ∈ (n77_uu_P h 1).roots, ∀ y ∈ (n77_uu_P h 1).roots,
        (15 : ℝ) / 100 ≤ h * ‖x * (starRingEnd ℂ) y - 1‖) ∧
      ∃ x ∈ (n77_uu_P h 1).roots, ∃ y ∈ (n77_uu_P h 1).roots,
        h * ‖x * (starRingEnd ℂ) y - 1‖ ≤ (401 : ℝ) / 100) ∧
    (∀ h : ℕ, Odd h → 5 ≤ h → h ≤ 33 →
      (∃ j : ℕ, j.Coprime h ∧ ∀ x ∈ (n77_uu_P h j).roots,
        ∀ y ∈ (n77_uu_P h j).roots, (7 : ℝ) / 100 ≤ ‖x * (starRingEnd ℂ) y - 1‖) ∧
      ∀ j : ℕ, 0 < j → j < h → j.Coprime h → ∃ x ∈ (n77_uu_P h j).roots,
        ∃ y ∈ (n77_uu_P h j).roots, ‖x * (starRingEnd ℂ) y - 1‖ ≤ (54 : ℝ) / 100) ∧
    (∀ h : ℕ, Odd h → 5 ≤ h → h ≤ 111 → h ≠ 47 → h ≠ 81 → h ≠ 91 →
      ∃ z ∈ (n77_uu_P h 1).roots, ∀ x ∈ (n77_uu_P h 1).roots, ∀ y ∈ (n77_uu_P h 1).roots,
        x ≠ y → ‖z * (starRingEnd ℂ) z - 1‖ < ‖x * (starRingEnd ℂ) y - 1‖) ∧
    (∀ h : ℕ, h = 47 ∨ h = 81 ∨ h = 91 →
      ∃ x ∈ (n77_uu_P h 1).roots, ∃ y ∈ (n77_uu_P h 1).roots,
        (41 : ℝ) / 100 ≤ ‖x‖ ∧ ‖x‖ ≤ 48 / 100 ∧ (21 : ℝ) / 10 ≤ ‖y‖ ∧ ‖y‖ ≤ 23 / 10 ∧
        ∀ z ∈ (n77_uu_P h 1).roots,
          ‖x * (starRingEnd ℂ) y - 1‖ < ‖z * (starRingEnd ℂ) z - 1‖) := by
  refine ⟨fun h hodd h35 hh ↦ ?_, fun h hodd h5 hh ↦ ?_, fun h hodd h5 hh ↦ n77_uu_Ball hodd h5 hh,
    fun h hodd h5 hh h47 h81 h91 ↦ ?_, fun h hh ↦ ?_⟩
  · obtain ⟨cs, hc⟩ := n77_uu_Aall hodd (by omega) hh
    have := (n77_uu_A_sound hodd hc).1
    simpa [n77_uu_cLo, n77_uu_cHi, h35] using this
  · obtain ⟨cs, hc⟩ := n77_uu_Aall hodd h5 (by omega)
    have := (n77_uu_A_sound hodd hc).1
    have h35 : ¬ 35 ≤ h := by omega
    simpa [n77_uu_cLo, n77_uu_cHi, h35] using this
  · obtain ⟨cs, hc⟩ := n77_uu_Aall hodd h5 hh
    exact (n77_uu_A_sound hodd hc).2.1 (by simp [n77_uu_exc, h47, h81, h91])
  · have hodd : Odd h := by rcases hh with rfl | rfl | rfl <;> decide
    obtain ⟨cs, hc⟩ := n77_uu_Aall hodd (by omega) (by omega)
    exact (n77_uu_A_sound hodd hc).2.2.1 (by rcases hh with rfl | rfl | rfl <;> decide)

/-- **v261 Observation M107**, all three parts: (a) `N77.n77_f_m107_a`, (b) `n77_uu_m107b`,
(c) `n77_uu_m107c`.

Scope: as in the three theorems.
[formalises: v261 Observation M107] -/
theorem n77_uu_m107 :
    type_of% n77_f_m107_a ∧ type_of% @n77_uu_m107b ∧ type_of% n77_uu_m107c :=
  ⟨n77_f_m107_a, @n77_uu_m107b, n77_uu_m107c⟩

end MockTheta.N77
