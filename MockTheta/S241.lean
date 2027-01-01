module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# v241 Lemma P325 (a): ordered sums of monomials vanish in `𝔽₅`

For `k ≥ 1` and `a₁, …, a_k ≥ 0` with `k + a₁ + ⋯ + a_k ≤ 4`,
`Σ_{4 ≥ j₁ > j₂ > ⋯ > j_k ≥ 0} j₁^{a₁}⋯j_k^{a_k} ≡ 0 (mod 5)` (with `0⁰ = 1`). Written out for
`k = 1, 2, 3, 4` as nested sums over `j₁ < 5`, `j₂ < j₁`, …; every case is a finite computation.
-/

@[expose] public section

open Finset

namespace MockTheta.V241

/-- **Lemma P325** (v241), part (a): the ordered sums `Σ_{4 ≥ j₁ > ⋯ > j_k ≥ 0} Π jᵢ^{aᵢ}` vanish in
`𝔽₅` whenever `k + Σ aᵢ ≤ 4`.

[formalises: v241 Lemma P325 (a)]

Scope: the four values `k = 1, 2, 3, 4` (`k ≥ 5` is excluded by `k + Σaᵢ ≤ 4`), each as nested
sums over `range` in `ZMod 5`; `0⁰ = 1` as in Lean. -/
theorem lemmaP325_a :
    (∀ a₁ : ℕ, 1 + a₁ ≤ 4 → ∑ j₁ ∈ range 5, ((j₁ : ZMod 5) ^ a₁) = 0) ∧
    (∀ a₁ a₂ : ℕ, 2 + a₁ + a₂ ≤ 4 →
      ∑ j₁ ∈ range 5, ∑ j₂ ∈ range j₁, ((j₁ : ZMod 5) ^ a₁ * (j₂ : ZMod 5) ^ a₂) = 0) ∧
    (∀ a₁ a₂ a₃ : ℕ, 3 + a₁ + a₂ + a₃ ≤ 4 →
      ∑ j₁ ∈ range 5, ∑ j₂ ∈ range j₁, ∑ j₃ ∈ range j₂,
        ((j₁ : ZMod 5) ^ a₁ * (j₂ : ZMod 5) ^ a₂ * (j₃ : ZMod 5) ^ a₃) = 0) ∧
    (∀ a₁ a₂ a₃ a₄ : ℕ, 4 + a₁ + a₂ + a₃ + a₄ ≤ 4 →
      ∑ j₁ ∈ range 5, ∑ j₂ ∈ range j₁, ∑ j₃ ∈ range j₂, ∑ j₄ ∈ range j₃,
        ((j₁ : ZMod 5) ^ a₁ * (j₂ : ZMod 5) ^ a₂ * (j₃ : ZMod 5) ^ a₃ *
          (j₄ : ZMod 5) ^ a₄) = 0) := by
  refine ⟨fun a₁ h ↦ ?_, fun a₁ a₂ h ↦ ?_, fun a₁ a₂ a₃ h ↦ ?_, fun a₁ a₂ a₃ a₄ h ↦ ?_⟩
  · have : a₁ ≤ 3 := by omega
    interval_cases a₁ <;> decide
  · have : a₁ ≤ 2 := by omega
    have : a₂ ≤ 2 := by omega
    interval_cases a₁ <;> interval_cases a₂ <;> first | omega | decide
  · have : a₁ ≤ 1 := by omega
    have : a₂ ≤ 1 := by omega
    have : a₃ ≤ 1 := by omega
    interval_cases a₁ <;> interval_cases a₂ <;> interval_cases a₃ <;> first | omega | decide
  · obtain ⟨rfl, rfl, rfl, rfl⟩ : a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0 := by omega
    decide

end MockTheta.V241
