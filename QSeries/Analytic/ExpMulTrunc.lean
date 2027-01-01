module

public import Mathlib

/-!
# Truncated products with `e^{λt}`

* `emt_cauchy`: the truncated Cauchy product as a double sum;
* `emt_exp_mul`: `e^{λt}·Σ_{k<N} c_k t^k = Σ_{k<N} (Σ_{i≤k} λ^i/i!·c_{k−i})t^k + O(|t|^N)` for
  `|t| ≤ 1`, `|λ| ≤ 1` (the coefficients of the product of the formal series, truncated).
-/

@[expose] public section

open Complex
open scoped Nat

noncomputable section

namespace QSeries.Analytic

/-- The Cauchy product, truncated. -/
lemma emt_cauchy (N : ℕ) (g : ℕ → ℕ → ℂ) :
    ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1), g i (n - i) =
      ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, if i + k < N then g i k else 0 := by
  have h1 : ∀ i k, (if i + k < N then g i k else 0) =
      ∑ n ∈ Finset.range N, if i + k = n then g i k else 0 := fun i k ↦ by
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_range]
  simp only [h1]
  rw [Finset.sum_comm]
  conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  have h2 : ∀ i ∈ Finset.range N, (∑ k ∈ Finset.range N, if i + k = n then g i k else 0) =
      if i ≤ n then g i (n - i) else 0 := by
    intro i _
    by_cases hin : i ≤ n
    · rw [if_pos hin, Finset.sum_eq_single (n - i)]
      · rw [if_pos (by omega)]
      · intro k _ hk; rw [if_neg (by omega)]
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · rw [if_neg hin]; exact Finset.sum_eq_zero fun k _ ↦ if_neg (by omega)
  rw [Finset.sum_comm, Finset.sum_congr rfl h2, ← Finset.sum_filter]
  congr 1
  ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- `|e^{λt}Σ_{k<N} c_k t^k − Σ_{k<N} (Σ_{i≤k} λ^i/i!·c_{k−i})t^k| ≤ C|t|^N` for `|t| ≤ 1`,
`|λ| ≤ 1`. -/
theorem emt_exp_mul (N : ℕ) (c : ℕ → ℂ) {l : ℂ} (hl : ‖l‖ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, ‖t‖ ≤ 1 →
      ‖cexp (l * t) * ∑ k ∈ Finset.range N, c k * t ^ k - ∑ k ∈ Finset.range N,
        (∑ i ∈ Finset.range (k + 1), l ^ i / (i ! : ℂ) * c (k - i)) * t ^ k‖ ≤
        C * ‖t‖ ^ N := by
  set Sc : ℝ := ∑ k ∈ Finset.range N, ‖c k‖ with hSc
  have hSc0 : 0 ≤ Sc := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨Real.exp 1 * Sc + N * Sc, by positivity, fun t ht ↦ ?_⟩
  set E := ∑ i ∈ Finset.range N, (l * t) ^ i / (i ! : ℂ) with hE
  have hT : ∀ k ∈ Finset.range N, ‖c k * t ^ k‖ ≤ ‖c k‖ := fun k _ ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)
  have hsum : ‖∑ k ∈ Finset.range N, c k * t ^ k‖ ≤ Sc :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum hT)
  have h6 : ‖l * t‖ ≤ ‖t‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hl
  have hexp : ‖cexp (l * t) - E‖ ≤ ‖t‖ ^ N * Real.exp 1 := by
    refine (Complex.norm_exp_sub_sum_le_norm_mul_exp (l * t) N).trans ?_
    gcongr; exact h6.trans ht
  -- the product of the truncations
  have hprod : E * ∑ k ∈ Finset.range N, c k * t ^ k = ∑ i ∈ Finset.range N,
      ∑ k ∈ Finset.range N, l ^ i / (i ! : ℂ) * c k * t ^ (i + k) := by
    rw [hE, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, pow_add]; ring
  have hs : ∑ k ∈ Finset.range N, (∑ i ∈ Finset.range (k + 1),
      l ^ i / (i ! : ℂ) * c (k - i)) * t ^ k = ∑ i ∈ Finset.range N,
      ∑ k ∈ Finset.range N, if i + k < N then
        l ^ i / (i ! : ℂ) * c k * t ^ (i + k) else 0 := by
    rw [← emt_cauchy N (fun i k ↦ l ^ i / (i ! : ℂ) * c k * t ^ (i + k))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [show i + (n - i) = n by omega]
  have hdiff : E * ∑ k ∈ Finset.range N, c k * t ^ k - ∑ k ∈ Finset.range N,
      (∑ i ∈ Finset.range (k + 1), l ^ i / (i ! : ℂ) * c (k - i)) * t ^ k =
      ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, if i + k < N then 0 else
        l ^ i / (i ! : ℂ) * c k * t ^ (i + k) := by
    rw [hprod, hs, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  have hbd : ‖E * ∑ k ∈ Finset.range N, c k * t ^ k - ∑ k ∈ Finset.range N,
      (∑ i ∈ Finset.range (k + 1), l ^ i / (i ! : ℂ) * c (k - i)) * t ^ k‖ ≤
      N * Sc * ‖t‖ ^ N := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    have hi : ∀ i ∈ Finset.range N, ‖∑ k ∈ Finset.range N, if i + k < N then (0 : ℂ) else
        l ^ i / (i ! : ℂ) * c k * t ^ (i + k)‖ ≤ Sc * ‖t‖ ^ N := by
      intro i _
      refine (norm_sum_le _ _).trans ?_
      rw [hSc, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      split_ifs with hik
      · rw [norm_zero]; positivity
      · rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast]
        have h1 : ‖l‖ ^ i / (i ! : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast Nat.factorial_pos i)]
          have : ‖l‖ ≤ 1 := hl
          calc ‖l‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) this
            _ ≤ _ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero i)
        have h2 : ‖t‖ ^ (i + k) ≤ ‖t‖ ^ N :=
          pow_le_pow_of_le_one (norm_nonneg _) ht (by omega)
        calc ‖l‖ ^ i / (i ! : ℝ) * ‖c k‖ * ‖t‖ ^ (i + k) ≤ 1 * ‖c k‖ * ‖t‖ ^ N := by
              gcongr
          _ = _ := by ring
    refine (Finset.sum_le_sum hi).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring_nf; exact le_rfl
  have e : cexp (l * t) * ∑ k ∈ Finset.range N, c k * t ^ k - ∑ k ∈ Finset.range N,
      (∑ i ∈ Finset.range (k + 1), l ^ i / (i ! : ℂ) * c (k - i)) * t ^ k =
      (cexp (l * t) - E) * ∑ k ∈ Finset.range N, c k * t ^ k +
      (E * ∑ k ∈ Finset.range N, c k * t ^ k - ∑ k ∈ Finset.range N,
        (∑ i ∈ Finset.range (k + 1), l ^ i / (i ! : ℂ) * c (k - i)) * t ^ k) := by
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  calc _ ≤ ‖t‖ ^ N * Real.exp 1 * Sc + N * Sc * ‖t‖ ^ N := by
        gcongr
    _ = _ := by ring

end QSeries.Analytic
