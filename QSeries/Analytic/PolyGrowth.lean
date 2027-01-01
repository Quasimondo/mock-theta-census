module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# Entire functions of polynomial growth

If `E` is entire and `‖E z‖ ≤ C‖z‖^β` for `‖z‖ ≥ M`, then `E⁽ⁿ⁾(0) = 0` for `n > β` (Cauchy's
estimates, `iteratedDeriv_eq_zero_of_growth`), and `E` is a polynomial whose coefficients of
index `> β` vanish (`exists_polynomial_of_growth`).
-/

@[expose] public section

open Complex Set Metric Filter Topology

noncomputable section

namespace QSeries.Analytic

/-- **Cauchy's estimates at infinity.** -/
theorem iteratedDeriv_eq_zero_of_growth {E : ℂ → ℂ} (hE : Differentiable ℂ E) {C M β : ℝ}
    (hb : ∀ z : ℂ, M ≤ ‖z‖ → ‖E z‖ ≤ C * ‖z‖ ^ β) {n : ℕ} (hn : β < n) :
    iteratedDeriv n E 0 = 0 := by
  have hle : ∀ R : ℝ, max M 1 ≤ R → ‖iteratedDeriv n E 0‖ ≤ n.factorial * |C| * R ^ (β - n) := by
    intro R hR
    have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hR)
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (C := |C| * R ^ β)
      n hR0 hE.diffContOnCl (fun z hz ↦ by
        rw [mem_sphere_zero_iff_norm] at hz
        calc ‖E z‖ ≤ C * ‖z‖ ^ β := hb z (by rw [hz]; exact le_trans (le_max_left _ _) hR)
          _ ≤ |C| * ‖z‖ ^ β := by gcongr; exact le_abs_self C
          _ = |C| * R ^ β := by rw [hz])
    refine h.trans_eq ?_
    rw [Real.rpow_sub hR0, Real.rpow_natCast]; ring
  have ht : Tendsto (fun R : ℝ ↦ n.factorial * |C| * R ^ (β - n)) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (y := n - β) (by linarith)
    rw [show -((n : ℝ) - β) = β - n by ring] at this
    simpa using this.const_mul ((n.factorial : ℝ) * |C|)
  have h0 : ‖iteratedDeriv n E 0‖ ≤ 0 :=
    ge_of_tendsto ht (eventually_atTop.2 ⟨max M 1, hle⟩)
  exact norm_le_zero_iff.1 h0

/-- An entire function of growth `O(|z|^β)` is a polynomial whose coefficients of index `> β`
vanish. -/
theorem exists_polynomial_of_growth {E : ℂ → ℂ} (hE : Differentiable ℂ E) {C M β : ℝ}
    (hb : ∀ z : ℂ, M ≤ ‖z‖ → ‖E z‖ ≤ C * ‖z‖ ^ β) :
    ∃ p : Polynomial ℂ, (∀ n : ℕ, β < n → p.coeff n = 0) ∧ ∀ z, E z = p.eval z := by
  set N := ⌊β⌋₊ + 1
  have hN : ∀ n, N ≤ n → β < n := fun n hn ↦ by
    have := Nat.lt_floor_add_one β
    exact lt_of_lt_of_le this (by exact_mod_cast hn)
  set a : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n E 0
  have ha : ∀ n : ℕ, β < n → a n = 0 := fun n hn ↦ by
    simp [a, iteratedDeriv_eq_zero_of_growth hE hb hn]
  refine ⟨∑ n ∈ Finset.range N, Polynomial.C (a n) * Polynomial.X ^ n, fun n hn ↦ ?_, fun z ↦ ?_⟩
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; exact ha n hn
    · rfl
  · rw [← taylorSeries_eq_of_entire' (c := 0) (z := z) hE, Polynomial.eval_finsetSum,
      tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp [a]
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have := ha n (hN n hn)
      simp only [a] at this
      rw [this, zero_mul]

end QSeries.Analytic
