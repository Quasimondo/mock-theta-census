module

public import QSeries.Analytic.MaassLValues
import Mathlib.Tactic

/-!
# `D⁺(−k)` from the functional equation (Lewis–Zagier normalisation)

For a vector of Maass forms with `s = ½` and functional equation `MaassFE D (1/2) W`:
`D⁺(−k) = (−1)^{k+1}·(2·k!²/(2π)^{2k+2})·Σ_j W_{kj} L_{k+1, j}(k + 1)` for every `k ≥ 0`, the
functional equation `L*_ε(1 − ρ) = (−1)^ε W L*_ε(ρ)` at `ρ = k + 1`, `ε ≡ k + 1`, together with
`Γ_ℝ(k + 1 + ε)²(2π)^{2k+2} = 4k!²Γ_ℝ(ε − k)²` (`maassDPlus_neg_nat`). Here `L_ε` is the
continuation `maassLD`; for `k + 1 > M` (the growth exponent) it is the Dirichlet series
(`hasSum_maassLD_zero`, `hasSum_maassLD_one`).
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex
open scoped Real

/-- `Γ_ℝ(2m + 2) π^{m+1} = m!`. -/
lemma Gammaℝ_two_mul_add_two (m : ℕ) :
    Gammaℝ ((2 * m + 2 : ℕ) : ℂ) * (π : ℂ) ^ (m + 1) = m.factorial := by
  rw [Gammaℝ_def, show -((2 * m + 2 : ℕ) : ℂ) / 2 = -((m + 1 : ℕ) : ℂ) by push_cast; ring,
    show ((2 * m + 2 : ℕ) : ℂ) / 2 = ((m : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, cpow_neg, cpow_natCast]
  field_simp [pow_ne_zero (m + 1) pi_ne_zero_cx]

/-- `Γ_ℝ(1 − 2m) (2m)! = (−1)^m π^m m! 4^m`. -/
lemma Gammaℝ_one_sub_even_val (m : ℕ) :
    Gammaℝ (-((2 * m : ℕ) : ℂ) + 1) * (2 * m).factorial =
      (-1) ^ m * (π : ℂ) ^ m * m.factorial * 2 ^ (2 * m) := by
  have dup := Gamma_dup_even m
  have hrefl := Gamma_half_refl m
  have hΓ : Gamma (1 / 2 - m) * (2 * m).factorial * ((√π : ℝ) : ℂ) =
      (-1) ^ m * π * m.factorial * 2 ^ (2 * m) := by
    linear_combination (-Gamma (1 / 2 - m)) * dup + ((m.factorial : ℂ) * 2 ^ (2 * m)) * hrefl
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hΓ2 : Gamma (1 / 2 - m) * (2 * m).factorial =
      (-1) ^ m * m.factorial * 2 ^ (2 * m) * ((√π : ℝ) : ℂ) :=
    mul_right_cancel₀ hs (by
      linear_combination hΓ - ((-1) ^ m * (m.factorial : ℂ) * 2 ^ (2 * m)) * sqrt_pi_mul_self)
  rw [Gammaℝ_one_sub_even, div_mul_eq_mul_div, mul_assoc, hΓ2]
  field_simp

/-- `Γ_ℝ(−2m − 1) (2m + 1)! = −(−1)^m π^{m+1} m! 2^{2m+1}`. -/
lemma Gammaℝ_neg_odd_val (m : ℕ) :
    Gammaℝ (-((2 * m + 1 : ℕ) : ℂ)) * (2 * m + 1).factorial =
      -((-1) ^ m * (π : ℂ) ^ (m + 1) * m.factorial * 2 ^ (2 * m + 1)) := by
  have dup := Gamma_dup_odd m
  have hrefl := Gamma_half_refl_odd m
  have hΓ : Gamma (-1 / 2 - m) * (2 * m + 1).factorial * ((√π : ℝ) : ℂ) =
      -((-1) ^ m * π) * m.factorial * 2 ^ (2 * m + 1) := by
    linear_combination (-Gamma (-1 / 2 - m)) * dup + ((m.factorial : ℂ) * 2 ^ (2 * m + 1)) * hrefl
  rw [Gammaℝ_neg_odd]
  linear_combination ((π : ℂ) ^ m) * hΓ

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Countable J] {D : ι → MaassCoeffs J}
  {W : Matrix ι ι ℂ}

/-- **`D⁺(−k) = (−1)^{k+1}·(2·k!²/(2π)^{2k+2})·W·L_{k+1}(k + 1)`** for every `k ≥ 0`, with the
continued `L_ε = maassLD`. -/
theorem maassDPlus_neg_nat (h : MaassFE D (1 / 2) W) (k : ι) (n : ℕ) :
    maassDPlus D k (-(n : ℂ)) = (-1) ^ (n + 1) * (2 * (n.factorial : ℂ) ^ 2 /
      (2 * π) ^ (2 * n + 2)) * ∑ j, W k j * maassLD D j (n + 1) ((n + 1 : ℕ) : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := pi_ne_zero_cx
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · -- `n = 2m`: only `L₁` survives
    have h0 : Gammaℝ (-((2 * m : ℕ) : ℂ)) = 0 := Gammaℝ_eq_zero_iff.2 ⟨m, by push_cast; ring⟩
    have hfe := (maassL1_props h).2.1 k ((2 * m + 1 : ℕ) : ℂ)
    rw [show (1 : ℂ) - ((2 * m + 1 : ℕ) : ℂ) = -((2 * m : ℕ) : ℂ) by push_cast; ring] at hfe
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    simp only [maassDPlus, maassLD, Nat.zero_mod, ite_true, Nat.one_mod, one_ne_zero, ite_false,
      h1, h0, inv_zero]
    rw [show -((2 * m : ℕ) : ℂ) + 1 = -(((2 * m : ℕ) : ℕ) : ℂ) + 1 from rfl,
      show (((2 * m + 1 : ℕ) : ℂ) + 1) = ((2 * m + 2 : ℕ) : ℂ) by push_cast; ring]
    have hfe' : maassL1 D (1 / 2) k (-((2 * m : ℕ) : ℂ)) =
        -∑ j, W k j * maassL1 D (1 / 2) j ((2 * m + 1 : ℕ) : ℂ) := by rw [hfe]; ring
    rw [show -(((2 * m : ℕ) : ℕ) : ℂ) = -((2 * m : ℕ) : ℂ) from rfl, hfe']
    have hG2 := Gammaℝ_two_mul_add_two m
    have hG1 := Gammaℝ_one_sub_even_val m
    have hG1sq := congrArg (· ^ 2) hG1
    simp only [mul_pow, neg_one_pow_sq, one_mul] at hG1sq
    set G1 := Gammaℝ (-((2 * m : ℕ) : ℂ) + 1)
    set G2 := Gammaℝ ((2 * m + 2 : ℕ) : ℂ)
    have hG1ne : G1 ≠ 0 := by
      intro h0'; rw [h0', zero_mul] at hG1
      have : (-1 : ℂ) ^ m * (π : ℂ) ^ m * m.factorial * 2 ^ (2 * m) ≠ 0 := by
        have := Nat.factorial_ne_zero m
        simp [hπ, this]
      exact this hG1.symm
    have hG2ne : G2 ≠ 0 := by
      intro h0'; rw [h0', zero_mul] at hG2
      exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m) hG2.symm
    have key : (2 * (π : ℂ)) ^ (2 * (2 * m) + 2) * G2 ^ 2 =
        4 * ((2 * m).factorial : ℂ) ^ 2 * G1 ^ 2 := by
      refine mul_right_cancel₀ (pow_ne_zero (2 * m + 2) hπ) ?_
      calc (2 * (π : ℂ)) ^ (2 * (2 * m) + 2) * G2 ^ 2 * (π : ℂ) ^ (2 * m + 2)
          = (2 * (π : ℂ)) ^ (2 * (2 * m) + 2) * (G2 * (π : ℂ) ^ (m + 1)) ^ 2 := by ring
        _ = 4 * (π : ℂ) ^ (2 * m + 2) * ((π : ℂ) ^ m * m.factorial * 2 ^ (2 * m)) ^ 2 := by
          rw [hG2]; ring
        _ = 4 * (π : ℂ) ^ (2 * m + 2) * (G1 * (2 * m).factorial) ^ 2 := by
          rw [mul_pow G1, hG1sq]; ring
        _ = _ := by ring
    have hinv : G1⁻¹ ^ 2 = 4 * ((2 * m).factorial : ℂ) ^ 2 /
        ((2 * (π : ℂ)) ^ (2 * (2 * m) + 2) * G2 ^ 2) := by
      field_simp; linear_combination key
    rw [show ∑ x, W k x * (4 * maassL1 D (1 / 2) x ((2 * m + 1 : ℕ) : ℂ) * G2⁻¹ ^ 2) =
        4 * G2⁻¹ ^ 2 * ∑ x, W k x * maassL1 D (1 / 2) x ((2 * m + 1 : ℕ) : ℂ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
    rw [show (-1 : ℂ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num, hinv]
    ring
  · -- `n = 2m + 1`: only `L₀` survives
    have h0 : Gammaℝ (-((2 * m + 1 : ℕ) : ℂ) + 1) = 0 :=
      Gammaℝ_eq_zero_iff.2 ⟨m, by push_cast; ring⟩
    have hfe := (maassL0_props h).2.1 k ((2 * m + 2 : ℕ) : ℂ)
    rw [show (1 : ℂ) - ((2 * m + 2 : ℕ) : ℂ) = -((2 * m + 1 : ℕ) : ℂ) by push_cast; ring,
      one_mul] at hfe
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1 + 1) % 2 = 0 := by omega
    simp only [maassDPlus, maassLD, Nat.zero_mod, ite_true, Nat.one_mod, one_ne_zero, ite_false,
      h2, h0, inv_zero]
    rw [hfe]
    have hG2 := Gammaℝ_two_mul_add_two m
    have hG1 := Gammaℝ_neg_odd_val m
    have hG1sq := congrArg (· ^ 2) hG1
    simp only [neg_sq, mul_pow, neg_one_pow_sq, one_mul] at hG1sq
    set G1 := Gammaℝ (-((2 * m + 1 : ℕ) : ℂ))
    set G2 := Gammaℝ ((2 * m + 2 : ℕ) : ℂ)
    have hG1ne : G1 ≠ 0 := by
      intro h0'; rw [h0', zero_mul] at hG1
      have : -((-1 : ℂ) ^ m * (π : ℂ) ^ (m + 1) * m.factorial * 2 ^ (2 * m + 1)) ≠ 0 := by
        have := Nat.factorial_ne_zero m
        simp [hπ, this]
      exact this hG1.symm
    have hG2ne : G2 ≠ 0 := by
      intro h0'; rw [h0', zero_mul] at hG2
      exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m) hG2.symm
    have key : (2 * (π : ℂ)) ^ (2 * (2 * m + 1) + 2) * G2 ^ 2 =
        4 * ((2 * m + 1).factorial : ℂ) ^ 2 * G1 ^ 2 := by
      refine mul_right_cancel₀ (pow_ne_zero (2 * m + 2) hπ) ?_
      calc (2 * (π : ℂ)) ^ (2 * (2 * m + 1) + 2) * G2 ^ 2 * (π : ℂ) ^ (2 * m + 2)
          = (2 * (π : ℂ)) ^ (2 * (2 * m + 1) + 2) * (G2 * (π : ℂ) ^ (m + 1)) ^ 2 := by ring
        _ = 4 * (π : ℂ) ^ (2 * m + 2) *
            ((π : ℂ) ^ (m + 1) * m.factorial * 2 ^ (2 * m + 1)) ^ 2 := by
          rw [hG2]; ring
        _ = 4 * (π : ℂ) ^ (2 * m + 2) * (G1 * (2 * m + 1).factorial) ^ 2 := by
          rw [mul_pow G1, hG1sq]; ring
        _ = _ := by ring
    have hinv : G1⁻¹ ^ 2 = 4 * ((2 * m + 1).factorial : ℂ) ^ 2 /
        ((2 * (π : ℂ)) ^ (2 * (2 * m + 1) + 2) * G2 ^ 2) := by
      field_simp; linear_combination key
    rw [show ((2 * m + 1 + 1 : ℕ) : ℂ) = ((2 * m + 2 : ℕ) : ℂ) by push_cast; ring,
      show ∑ x, W k x * (4 * maassL0 D (1 / 2) x ((2 * m + 2 : ℕ) : ℂ) * G2⁻¹ ^ 2) =
        4 * G2⁻¹ ^ 2 * ∑ x, W k x * maassL0 D (1 / 2) x ((2 * m + 2 : ℕ) : ℂ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
    rw [show (-1 : ℂ) ^ (2 * m + 1 + 1) = 1 by rw [pow_succ, pow_succ, pow_mul]; norm_num, hinv]
    ring

end QSeries.Analytic
