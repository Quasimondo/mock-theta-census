module

public import QSeries.Analytic.EntireApproxExpansion
import Mathlib.Tactic

/-!
# The coefficients of an expansion from entire approximants

* `expansion_coeff_eq_taylor`: if `f(t) = Σ_{k<J} a_k t^k + O(t^J)` and `f(t) = P(t) + O(t^J)` on
  `(0, 1]` with `P` entire, then `a_k = P⁽ᵏ⁾(0)/k!` for `k < J`.
* `taylor_coeff_eq_zero_of_bound`: an entire `P` with `‖P(t)‖ ≤ C·t^J` on `(0, 1]` has
  `P⁽ᵏ⁾(0) = 0` for `k < J`.
* `iteratedDeriv_finset_sum`: the `k`-th derivative of a finite sum of entire functions.
-/

@[expose] public section

open Metric

noncomputable section

namespace QSeries.Analytic

/-- **The coefficients of an expansion are Taylor coefficients of an approximant.** If
`‖f(t) − Σ_{k<J} a_k t^k‖ ≤ C·t^J` and `‖f(t) − P(t)‖ ≤ C′·t^J` on `(0, 1]` with `P` entire, then
`a_k = P⁽ᵏ⁾(0)/k!` for every `k < J`. -/
theorem expansion_coeff_eq_taylor {f : ℝ → ℂ} {a : ℕ → ℂ} {P : ℂ → ℂ} (hP : Differentiable ℂ P)
    {J : ℕ} (hfa : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖f t - ∑ k ∈ Finset.range J, a k * (t : ℂ) ^ k‖ ≤ C * t ^ J)
    (hfP : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ‖f t - P t‖ ≤ C * t ^ J) :
    ∀ k < J, a k = iteratedDeriv k P 0 / k.factorial := by
  obtain ⟨C, hC⟩ := hfa
  obtain ⟨C', hC'⟩ := hfP
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) 2).exists_bound_of_continuousOn
    hP.continuous.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 2 (by simp))
  have h1 : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖f t - ∑ k ∈ Finset.range J, a k * (1 * (t : ℂ)) ^ k‖ ≤ C * t ^ J := by
    intro t ht ht1; simpa using hC t ht ht1
  have h2 : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖f t - ∑ k ∈ Finset.range J, iteratedDeriv k P 0 / k.factorial * (1 * (t : ℂ)) ^ k‖ ≤
        (C' + 2 * B) * t ^ J := by
    intro t ht ht1
    have hz : ‖(t : ℂ)‖ ≤ 2 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]; linarith
    have hT := norm_sub_taylor_le_of_sphere (f := P) (R := 2) (B := B) (by norm_num)
      hP.differentiableOn hB J hz
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at hT
    have hpow : (t / 2) ^ J ≤ t ^ J := pow_le_pow_left₀ (by positivity) (by linarith) J
    simp only [one_mul]
    calc ‖f t - ∑ n ∈ Finset.range J, iteratedDeriv n P 0 / n.factorial * (t : ℂ) ^ n‖
        ≤ ‖f t - P t‖ +
          ‖P t - ∑ n ∈ Finset.range J, iteratedDeriv n P 0 / n.factorial * (t : ℂ) ^ n‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C' * t ^ J + 2 * B * (t / 2) ^ J := add_le_add (hC' t ht ht1) hT
      _ ≤ C' * t ^ J + 2 * B * t ^ J := by gcongr
      _ = (C' + 2 * B) * t ^ J := by ring
  exact apu_coeff_eq (F := f) (L := J) (L' := J) (n := J) le_rfl le_rfl one_ne_zero one_pos
    one_pos h1 h2

/-- **Vanishing Taylor coefficients from a bound on `(0, 1]`.** An entire `P` with
`‖P(t)‖ ≤ C·t^J` for `0 < t ≤ 1` has `P⁽ᵏ⁾(0) = 0` for every `k < J`. -/
theorem taylor_coeff_eq_zero_of_bound {P : ℂ → ℂ} (hP : Differentiable ℂ P) {J : ℕ} {C : ℝ}
    (hC : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖P t‖ ≤ C * t ^ J) :
    ∀ k < J, iteratedDeriv k P 0 = 0 := by
  intro k hk
  have h := expansion_coeff_eq_taylor (f := fun _ ↦ 0) (a := fun _ ↦ 0) hP
    ⟨0, fun t _ _ ↦ by simp⟩ ⟨C, fun t ht ht1 ↦ by simpa using hC t ht ht1⟩ k hk
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  exact (div_eq_zero_iff.1 h.symm).resolve_right hf

/-- The `k`-th derivative of a finite sum of entire functions is the sum of the derivatives. -/
theorem iteratedDeriv_finset_sum {ι : Type*} (u : Finset ι) {g : ι → ℂ → ℂ}
    (hg : ∀ i ∈ u, Differentiable ℂ (g i)) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w ↦ ∑ i ∈ u, g i w) z = ∑ i ∈ u, iteratedDeriv k (g i) z := by
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [iteratedFDeriv_fun_sum_apply (fun i hi ↦ ((hg i hi).contDiff).contDiffAt)]
  simp

end QSeries.Analytic
