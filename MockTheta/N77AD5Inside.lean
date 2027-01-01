module

public import MockTheta.N77AD5Chat
import Mathlib.Tactic

/-!
# v288 Corollary 157 (1), (2): the inside expansions

With `n77_ad5_c6 j = L(−2j, χ₆)/j!` and `n77_ad5_c3 j = L(−2j, χ₃)/j!` (`L` by its Bernoulli
formula, `QSeries.Analytic.periodicL`), to all orders in `t` (`n77_ad4_Exp`):

* `𝒞₂(e^{−t}) ∼ 3/2 − (3/2)Σ L(−2j, χ₆)tʲ/j!` (`n77_ad5_in_C2_zero`);
* `𝒞₁(−e^{−t}) ∼ 1/2 + (3/2)Σ L(−2j, χ₃)tʲ/j!` (`n77_ad5_in_C1_half`);
* `𝒞₂(−e^{−t}) ∼ 3/2 − (3/2)Σ L(−2j, χ₃)tʲ/j!` (`n77_ad5_in_C2_half`).

Proof: `𝒞₂(q) = 1 + 𝓡_D/2 + 𝒞̂₂`, `𝒞₁(q) = 1 − 𝓡_D/2 + 𝒞̂₁`; the expansions of `𝓡_D` are
`n77_ad5_RD_exp_zero`, `n77_ad5_RD_exp_half`, and the completions are flat
(`n77_ad5_C2hat_zero`, `n77_ad5_Chat_half`).
-/

@[expose] public section

open Finset Filter Topology Complex Real

noncomputable section

namespace MockTheta.N77

/-- Affine images of expansions. -/
lemma n77_ad5_Exp_aff {G : ℝ → ℂ} {a b : ℂ} {c : ℕ → ℂ} (hG : n77_ad4_Exp G a b c) (α β : ℂ) :
    n77_ad4_Exp (fun t ↦ α + β * G t) (α + β * a) (β * b) c := by
  intro K
  obtain ⟨C, h⟩ := hG K
  refine ⟨‖β‖ * C, fun t ht ht2 ↦ ?_⟩
  have e : α + β * G t - (α + β * a + β * b * ∑ j ∈ range K, c j * (t : ℂ) ^ j) =
      β * (G t - (a + b * ∑ j ∈ range K, c j * (t : ℂ) ^ j)) := by ring
  rw [e, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t ht ht2) (norm_nonneg _)

/-- A bound `C·t^{−1/2}e^{−κ/t}` is flat. -/
lemma n77_ad5_flat_of_sqrt {g : ℝ → ℂ} {κ C : ℝ} (hκ : 0 < κ)
    (h : ∀ t, 0 < t → t ≤ 1 / 2 → ‖g t‖ ≤ C * (√(π / t) * rexp (-(κ / t)))) :
    n77_ad4_Flat g := by
  refine n77_ad4_flat_of_bound (M := 2 * |C|) hκ fun t ht ht2 ↦ (h t ht ht2).trans ?_
  have hs := n77_ad5_sqrt_le ht ht2
  have he : 0 ≤ rexp (-(κ / t)) := (Real.exp_pos _).le
  have h1 : √(π / t) * rexp (-(κ / t)) ≤ 2 * t⁻¹ * rexp (-(κ / t)) :=
    mul_le_mul_of_nonneg_right hs he
  calc C * (√(π / t) * rexp (-(κ / t))) ≤ |C| * (√(π / t) * rexp (-(κ / t))) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (2 * t⁻¹ * rexp (-(κ / t))) := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
    _ = _ := by ring

/-- `𝒞₂(e^{−t}) ∼ 3/2 − (3/2)Σ_j L(−2j, χ₆)tʲ/j!` to all orders. -/
theorem n77_ad5_in_C2_zero :
    n77_ad4_Exp (fun t ↦ n77_ad1_C2 (rexp (-t) : ℂ)) (3 / 2) (-3 / 2) n77_ad5_c6 := by
  have h0 := n77_ad5_Exp_aff n77_ad5_RD_exp_zero 1 (1 / 2)
  rw [show (1 : ℂ) + 1 / 2 * 1 = 3 / 2 by norm_num,
    show (1 / 2 : ℂ) * -3 = -3 / 2 by norm_num] at h0
  obtain ⟨C, hC⟩ := n77_ad5_C2hat_zero
  refine n77_ad4_Exp_flat h0 (n77_ad5_flat_of_sqrt (κ := π ^ 2 / 36) (C := C) (by positivity)
    fun t ht ht2 ↦ ?_)
  have e : n77_ad1_C2 (rexp (-t) : ℂ) - (1 + 1 / 2 * n77_ad2_RD (n77_ad5_tau0 t)) =
      n77_ad3_C2hat (n77_ad5_tau0 t) := by
    rw [n77_ad3_C2hat, n77_ad5_q0]; ring
  rw [e, show π ^ 2 / 36 / t = π ^ 2 / (36 * t) by field_simp]
  exact hC t ht ht2

/-- `𝒞₁(−e^{−t}) ∼ 1/2 + (3/2)Σ_j L(−2j, χ₃)tʲ/j!` to all orders. -/
theorem n77_ad5_in_C1_half :
    n77_ad4_Exp (fun t ↦ n77_ad1_C1 (-(rexp (-t) : ℂ))) (1 / 2) (3 / 2) n77_ad5_c3 := by
  have h0 := n77_ad5_Exp_aff n77_ad5_RD_exp_half 1 (-(1 / 2))
  rw [show (1 : ℂ) + -(1 / 2) * 1 = 1 / 2 by norm_num,
    show -(1 / 2 : ℂ) * -3 = 3 / 2 by norm_num] at h0
  obtain ⟨C, hC⟩ := n77_ad5_Chat_half
  refine n77_ad4_Exp_flat h0 (n77_ad5_flat_of_sqrt (κ := π ^ 2 / 9) (C := C) (by positivity)
    fun t ht ht2 ↦ ?_)
  have e : n77_ad1_C1 (-(rexp (-t) : ℂ)) - (1 + -(1 / 2) * n77_ad2_RD (n77_ad5_tau1 t)) =
      n77_ad3_C1hat (n77_ad5_tau1 t) := by
    rw [n77_ad3_C1hat, n77_ad5_q1]; ring
  rw [e, show π ^ 2 / 9 / t = π ^ 2 / (9 * t) by field_simp]
  exact (hC t ht ht2).1

/-- `𝒞₂(−e^{−t}) ∼ 3/2 − (3/2)Σ_j L(−2j, χ₃)tʲ/j!` to all orders. -/
theorem n77_ad5_in_C2_half :
    n77_ad4_Exp (fun t ↦ n77_ad1_C2 (-(rexp (-t) : ℂ))) (3 / 2) (-3 / 2) n77_ad5_c3 := by
  have h0 := n77_ad5_Exp_aff n77_ad5_RD_exp_half 1 (1 / 2)
  rw [show (1 : ℂ) + 1 / 2 * 1 = 3 / 2 by norm_num,
    show (1 / 2 : ℂ) * -3 = -3 / 2 by norm_num] at h0
  obtain ⟨C, hC⟩ := n77_ad5_Chat_half
  refine n77_ad4_Exp_flat h0 (n77_ad5_flat_of_sqrt (κ := π ^ 2 / 9) (C := C) (by positivity)
    fun t ht ht2 ↦ ?_)
  have e : n77_ad1_C2 (-(rexp (-t) : ℂ)) - (1 + 1 / 2 * n77_ad2_RD (n77_ad5_tau1 t)) =
      n77_ad3_C2hat (n77_ad5_tau1 t) := by
    rw [n77_ad3_C2hat, n77_ad5_q1]; ring
  rw [e, show π ^ 2 / 9 / t = π ^ 2 / (9 * t) by field_simp]
  exact (hC t ht ht2).2

end MockTheta.N77
