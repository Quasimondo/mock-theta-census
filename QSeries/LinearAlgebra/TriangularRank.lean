module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Rank of `M·G` for invertible `M` and `G` triangular on a set of rows

Rows `G_ρ`, `ρ ∈ P`, with distinct first non-zero positions `idx ρ` (in a linearly ordered index
type) are linearly independent (`linearIndependent_of_first_ne_zero`). If moreover the rows off
`P` vanish and `det M ≠ 0`, then `rank (M·G) = |P|` (`rank_mul_of_first_ne_zero`).
-/

@[expose] public section

namespace QSeries.LinearAlgebra

open Finset Module

variable {L : Type*} [Field L] {ι : Type*} [LinearOrder ι]

/-- Rows with distinct first non-zero positions are linearly independent. -/
theorem linearIndependent_of_first_ne_zero {k : ℕ} (g : Fin k → ι → L) (P : Finset (Fin k))
    (idx : Fin k → ι) (hinj : Set.InjOn idx P) (hne : ∀ ρ ∈ P, g ρ (idx ρ) ≠ 0)
    (hz : ∀ ρ ∈ P, ∀ m < idx ρ, g ρ m = 0) :
    LinearIndependent L (fun ρ : P ↦ g ρ) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha
  by_contra hne'
  push Not at hne'
  set S := (Finset.univ : Finset P).filter (fun ρ ↦ a ρ ≠ 0)
  have hS : S.Nonempty := by obtain ⟨ρ, hρ⟩ := hne'; exact ⟨ρ, by simp [S, hρ]⟩
  obtain ⟨ρ0, hρ0, hmin⟩ := S.exists_min_image (fun ρ ↦ idx ρ) hS
  have h0 := congrFun ha (idx ρ0)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single ρ0 (fun ρ _ hρ ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)] at h0
  · exact mul_ne_zero (by simpa [S] using hρ0) (hne _ ρ0.2) h0
  · by_cases haρ : a ρ = 0
    · simp [haρ]
    · have h1 := hmin ρ (by simp [S, haρ])
      have h2 : idx ρ0 ≠ idx ρ := fun h ↦ hρ (Subtype.ext (hinj ρ.2 ρ0.2 h.symm))
      rw [hz ρ ρ.2 _ (lt_of_le_of_ne h1 h2), mul_zero]

/-- `rank (M·G) = |P|` for `det M ≠ 0` and `G` with rows `0` off `P` and rows in `P` with
distinct first non-zero positions. -/
theorem rank_mul_of_first_ne_zero [Fintype ι] {k : ℕ} (M : Matrix (Fin k) (Fin k) L)
    (hM : M.det ≠ 0) (G : Matrix (Fin k) ι L) (P : Finset (Fin k)) (hzero : ∀ ρ ∉ P, G ρ = 0)
    (idx : Fin k → ι) (hinj : Set.InjOn idx P) (hne : ∀ ρ ∈ P, G ρ (idx ρ) ≠ 0)
    (hz : ∀ ρ ∈ P, ∀ m < idx ρ, G ρ m = 0) : (M * G).rank = P.card := by
  rw [Matrix.rank_mul_eq_right_of_det_ne_zero M G hM, Matrix.rank_eq_finrank_span_row]
  have hspan : Submodule.span L (Set.range G.row) =
      Submodule.span L (Set.range fun ρ : P ↦ G ρ) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨ρ, rfl⟩
      by_cases hρ : ρ ∈ P
      · exact Submodule.subset_span ⟨⟨ρ, hρ⟩, rfl⟩
      · change G ρ ∈ _
        rw [hzero ρ hρ]; exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨ρ, rfl⟩
      exact Submodule.subset_span ⟨ρ, rfl⟩
  rw [hspan, finrank_span_eq_card (linearIndependent_of_first_ne_zero G P idx hinj hne hz),
    Fintype.card_coe]

end QSeries.LinearAlgebra
