module

public import QSeries.Analytic.TaylorBall
public import QSeries.Analytic.AsymptoticPolyUnique
import Mathlib.Tactic

/-!
# An asymptotic expansion from entire approximants

* `expansion_of_entire_approx`: if `f : ℝ → ℂ` and for every `J` there is an entire function
  `P_J` with `‖f(t) − P_J(t)‖ ≤ C_J·t^J` for `0 < t ≤ 1`, then `f` has an asymptotic expansion
  `f(t) = Σ_{k<J} a_k t^k + O(t^J)` for every `J`, with coefficients independent of `J`
  (`a_k` is the `k`-th Taylor coefficient of `P_{k+1}` at `0`).

The proof: the Taylor remainder of `P_J` on the disc of radius `2` (`norm_sub_taylor_le_of_sphere`)
and the uniqueness of finite expansions (`apu_coeff_eq`).
-/

@[expose] public section

open Metric

noncomputable section

namespace QSeries.Analytic

/-- **Asymptotic expansion from entire approximants.** If for every `J` there are an entire
function `P_J` and `C` with `‖f(t) − P_J(t)‖ ≤ C·t^J` for `0 < t ≤ 1`, then there are
coefficients `a_k` with `‖f(t) − Σ_{k<J} a_k t^k‖ ≤ C′·t^J` for `0 < t ≤ 1` and every `J`. -/
theorem expansion_of_entire_approx {f : ℝ → ℂ} {P : ℕ → ℂ → ℂ}
    (hP : ∀ J, Differentiable ℂ (P J))
    (hf : ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ‖f t - P J t‖ ≤ C * t ^ J) :
    ∃ a : ℕ → ℂ, ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖f t - ∑ k ∈ Finset.range J, a k * (t : ℂ) ^ k‖ ≤ C * t ^ J := by
  -- the Taylor coefficients of `P J`
  set d : ℕ → ℕ → ℂ := fun J k ↦ iteratedDeriv k (P J) 0 / k.factorial with hd
  -- `f` minus the Taylor polynomial of `P J` of degree `< J`
  have htay : ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖f t - ∑ k ∈ Finset.range J, d J k * (1 * (t : ℂ)) ^ k‖ ≤ C * t ^ J := by
    intro J
    obtain ⟨C, hC⟩ := hf J
    obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) 2).exists_bound_of_continuousOn
      ((hP J).continuous.continuousOn)
    refine ⟨C + 2 * B, fun t ht ht1 ↦ ?_⟩
    have hz : ‖(t : ℂ)‖ ≤ 2 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]; linarith
    have hT := norm_sub_taylor_le_of_sphere (f := P J) (R := 2) (B := B) (by norm_num)
      (hP J).differentiableOn hB J hz
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at hT
    have hB0 : 0 ≤ B := by
      have := hB 2 (by simp)
      exact (norm_nonneg _).trans this
    have hpow : (t / 2) ^ J ≤ t ^ J :=
      pow_le_pow_left₀ (by positivity) (by linarith) J
    have e1 : ∑ k ∈ Finset.range J, d J k * (1 * (t : ℂ)) ^ k =
        ∑ n ∈ Finset.range J, iteratedDeriv n (P J) 0 / n.factorial * (t : ℂ) ^ n := by
      simp [hd]
    rw [e1]
    calc ‖f t - ∑ n ∈ Finset.range J, iteratedDeriv n (P J) 0 / n.factorial * (t : ℂ) ^ n‖
        ≤ ‖f t - P J t‖ +
          ‖P J t - ∑ n ∈ Finset.range J, iteratedDeriv n (P J) 0 / n.factorial * (t : ℂ) ^ n‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C * t ^ J + 2 * B * (t / 2) ^ J := add_le_add (hC t ht ht1) hT
      _ ≤ C * t ^ J + 2 * B * t ^ J := by gcongr
      _ = (C + 2 * B) * t ^ J := by ring
  choose C hC using htay
  refine ⟨fun k ↦ d (k + 1) k, fun J ↦ ⟨C J, fun t ht ht1 ↦ ?_⟩⟩
  have heq : ∀ k < J, d (k + 1) k = d J k := by
    intro k hk
    have hJ' : ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖f t - ∑ k ∈ Finset.range J, d J k * (1 * (t : ℂ)) ^ k‖ ≤ |C J| * t ^ (k + 1) := by
      intro t ht ht1
      refine (hC J t ht ht1).trans ?_
      calc C J * t ^ J ≤ |C J| * t ^ J := by gcongr; exact le_abs_self _
        _ ≤ |C J| * t ^ (k + 1) := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 hk) (abs_nonneg _)
    exact (apu_coeff_eq (F := f) (L := k + 1) (L' := J) (n := k + 1) le_rfl hk one_ne_zero
      one_pos one_pos (hC (k + 1)) hJ') k (Nat.lt_succ_self k)
  have := hC J t ht ht1
  simp only [one_mul] at this
  convert this using 3
  exact Finset.sum_congr rfl fun k hk ↦ by simp only; rw [heq k (Finset.mem_range.1 hk)]

end QSeries.Analytic
