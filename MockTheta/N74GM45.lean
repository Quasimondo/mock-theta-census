module

public import MockTheta.N74GT162
import Mathlib.Tactic

/-!
# v168 Observation M45 (a): the zeros and the moduli of `Λ₀`, `Λ₂`

From v169 Theorem 162 (i) and v170 Theorem 164: for every primitive root `ζ` of even order `N`,
`Λ₀Λ₂ = 0` exactly when `5 ∣ N`, then exactly one of them is `0`; otherwise
`|Λ₂/Λ₀| ∈ {φ, 1/φ}`; and `Λ₂/Λ₀ = −φ` at `ζ = −1`, `i/φ` at `ζ = i`.
-/

@[expose] public section

open Finset Complex

noncomputable section

namespace MockTheta.N74

open MockTheta.RK MockTheta.N6

attribute [local instance] n6_v170_fact5

/-- **v168 Observation M45 (a).** For the primitive roots `ζ` of even order `N = 2M`:
`Λ₀Λ₂ = 0` exactly when `5 ∣ N`, and then exactly one of the two is `0`; otherwise `|Λ₂/Λ₀|` is
`φ` or `1/φ`. `Λ₂/Λ₀ = −φ` at `ζ = −1` and `i/φ` at `ζ = i`.

Scope: `Λ_{2k} = n74_a_Lam M ζ k` (`Λ_e` of v168, Corollary 35); proved for every even `N`,
not only for the 63 roots with `N ≤ 24` that the text checked. Parts (b) and (c) are numerical
(the constants of Corollary 35 for `N ≤ 20`, and numerical agreement) and are not formalised.
[formalises: v168 Observation M45 (a)] -/
theorem n74_g_observationM45_a :
    (∀ (M : ℕ) (ζ : ℂ), 0 < M → IsPrimitiveRoot ζ (2 * M) →
      (n74_a_Lam M ζ 0 * n74_a_Lam M ζ 1 = 0 ↔ 5 ∣ 2 * M) ∧
      (5 ∣ 2 * M → (n74_a_Lam M ζ 0 = 0 ∧ n74_a_Lam M ζ 1 ≠ 0) ∨
        (n74_a_Lam M ζ 1 = 0 ∧ n74_a_Lam M ζ 0 ≠ 0)) ∧
      (¬ 5 ∣ 2 * M → ‖n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0‖ = Real.goldenRatio ∨
        ‖n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0‖ = Real.goldenRatio⁻¹)) ∧
    n74_a_Lam 1 (-1) 1 / n74_a_Lam 1 (-1) 0 = -(Real.goldenRatio : ℂ) ∧
    n74_a_Lam 2 I 1 / n74_a_Lam 2 I 0 = I / (Real.goldenRatio : ℂ) := by
  have gen : ∀ (M : ℕ) (ζ : ℂ), 0 < M → IsPrimitiveRoot ζ (2 * M) →
      (5 ∣ 2 * M → (n74_a_Lam M ζ 0 = 0 ∧ n74_a_Lam M ζ 1 ≠ 0) ∨
        (n74_a_Lam M ζ 1 = 0 ∧ n74_a_Lam M ζ 0 ≠ 0)) := by
    intro M ζ hM hζ h5
    obtain ⟨i, -, hi, rfl⟩ := (Complex.isPrimitiveRoot_iff ζ (2 * M) (by omega)).1 hζ
    have hne := n6_v170_not_five M i h5 hi
    obtain ⟨-, -, hA, hB⟩ := n6_v170_theorem164_ii M i hM h5 hi
    rw [n74_b_Lam_eq_rk hM, n74_b_Lam_eq_rk hM]
    have hr : i % 5 = 1 ∨ i % 5 = 4 ∨ i % 5 = 2 ∨ i % 5 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · exact Or.inr (hA (Or.inl hr)).2
    · exact Or.inr (hA (Or.inr hr)).2
    · exact Or.inl (hB (Or.inl hr)).2
    · exact Or.inl (hB (Or.inr hr)).2
  refine ⟨fun M ζ hM hζ ↦ ⟨⟨fun h ↦ ?_, fun h5 ↦ ?_⟩, gen M ζ hM hζ, fun h5 ↦ ?_⟩, ?_, ?_⟩
  · by_contra h5
    obtain ⟨h0, h1, -⟩ := n74_b_theorem162_i hζ hM h5
    exact mul_ne_zero h0 h1 h
  · rcases gen M ζ hM hζ h5 with h | h
    · rw [h.1, zero_mul]
    · rw [h.1, mul_zero]
  · obtain ⟨-, -, -, -, -, -, -, hn, -⟩ := n6_v170_theorem164_i M hM ζ hζ h5
    rw [n74_b_Lam_eq_rk hM, n74_b_Lam_eq_rk hM, hn]
    have hleg := n6_v170_leg ((2 * M : ℕ) : ℤ)
    have hr : ((2 * M : ℕ) : ℤ) % 5 = 1 ∨ ((2 * M : ℕ) : ℤ) % 5 = 4 ∨
        ((2 * M : ℕ) : ℤ) % 5 = 2 ∨ ((2 * M : ℕ) : ℤ) % 5 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · right; rw [hleg.1 (Or.inl hr), zpow_neg_one]
    · right; rw [hleg.1 (Or.inr hr), zpow_neg_one]
    · left; rw [hleg.2 (Or.inl hr), neg_neg, zpow_one]
    · left; rw [hleg.2 (Or.inr hr), neg_neg, zpow_one]
  · have hζ : IsPrimitiveRoot (-1 : ℂ) (2 * 1) := IsPrimitiveRoot.neg_one 0 (by norm_num)
    obtain ⟨-, -, -, h2, -, -, -, -, -⟩ := n6_v170_theorem164_i 1 one_pos (-1) hζ (by norm_num)
    rw [n74_b_Lam_eq_rk one_pos, n74_b_Lam_eq_rk one_pos, h2 0 (by norm_num)]
    simp
  · have hζ : IsPrimitiveRoot I (2 * 2) := Complex.isPrimitiveRoot_I
    obtain ⟨-, -, -, -, h4, -, -, -, -⟩ := n6_v170_theorem164_i 2 two_pos I hζ (by norm_num)
    rw [n74_b_Lam_eq_rk two_pos, n74_b_Lam_eq_rk two_pos, h4 0 (by norm_num)]
    simp only [mul_zero, zero_add, pow_one, Complex.inv_I]
    ring

end MockTheta.N74
