module

public import MockTheta.N77M9T307P
import Mathlib.Tactic

/-!
# v276 Theorem 307, all three parts

Parts (1), (2) are `MockTheta.N77M9T307` (`n77_m9_thm307_one`, `n77_m9_thm307_two`), part (3)
is `MockTheta.N77M9T307P.n77_m9_thm307_threeP`.
-/

@[expose] public section

open Complex Set
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N45 MockTheta.N62

/-- **v276 Theorem 307**: (1) for every `0 < a₁` there are `A, B, X₀ > 0` with
`|iPe^{−πia}J(a/b) − Σ_{k<K} c_k(z)tᵏ| ≤ A·K!·(B|t|)ᴷ` for `a ∈ [a₁, 1]`, real `X ≥ X₀`, `K ≥ 0`;
(2) for every `a₁ < γ₀` the same for `iPe^{−πia}(J(a/b) − I(a/b))` and `a ∈ [0, a₁]`;
(3) the same uniform Gevrey-1 bound for the block integrals on the patches of Lemma P377 (3).

Scope: as in `n77_m9_thm307_one`, `n77_m9_thm307_two` and `n77_m9_thm307_threeP`.
[formalises: v276 Theorem 307 (1, 2 and 3 for the block integrals)] -/
theorem n77_m9_thm307 :
    (∀ a₁ : ℝ, 0 < a₁ →
      ∃ A B X₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ a : ℝ, a₁ ≤ a → a ≤ 1 →
        ∀ K : ℕ, ‖I * n33_P ((X⁻¹ : ℝ) : ℂ) * cexp (-(π * I * a)) *
            n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) *
            n62_s_t ((X⁻¹ : ℝ) : ℂ) ^ k‖ ≤ A * K ! * (B * ‖n62_s_t ((X⁻¹ : ℝ) : ℂ)‖) ^ K) ∧
    (∀ a₁ : ℝ, a₁ < n45_gamma →
      ∃ A B X₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ a : ℝ, 0 ≤ a → a ≤ a₁ →
        ∀ K : ℕ, ‖I * n33_P ((X⁻¹ : ℝ) : ℂ) * cexp (-(π * I * a)) *
            (n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) -
              n29_FI (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ))) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) *
            n62_s_t ((X⁻¹ : ℝ) : ℂ) ^ k‖ ≤ A * K ! * (B * ‖n62_s_t ((X⁻¹ : ℝ) : ℂ)‖) ^ K) ∧
    (n77_m9_T307 (fun a x s ↦ n77_m9_Ht x a s) n77_m9_blocksA {a | 0 < a ∧ a ≤ 11 / 100} ∧
      n77_m9_T307 (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksB {a | 10 / 100 ≤ a ∧ a ≤ 16 / 100} ∧
      n77_m9_T307 (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksC {a | 15 / 100 ≤ a ∧ a ≤ 88 / 100} ∧
      n77_m9_T307 (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksD {a | 85 / 100 ≤ a ∧ a ≤ 1} ∧
      n77_m9_T307 (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksE {a | 1 / 2 ≤ a ∧ a ≤ 1 / 2}) :=
  ⟨fun _ h ↦ n77_m9_thm307_one h, fun _ h ↦ n77_m9_thm307_two h, n77_m9_thm307_threeP⟩

end MockTheta.N77
