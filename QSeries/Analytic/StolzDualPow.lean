module

public import QSeries.Analytic.StolzDual
import Mathlib.Tactic

/-!
# The series `Σ c_k(p)·p^{k²+k}(p; p²)_k` with coefficients of size `|p|^{−k}`

A variant of `tendsto_stolz_sum` (`QSeries.Analytic.StolzDual`): the coefficients may grow like
`‖p‖^{−k}`, that is `‖c_k(p)‖·‖p‖^k ≤ 1`. This covers the dual series `𝒲(T) = Σ (−T)^k p^{k²+k}
(p; p²)_k` of v18 with `|T| = |p|^{1−2a}`, `0 ≤ a ≤ 1` (addendum v22 §4 of the mock theta census):

* `tendsto_stolz_sum_pow`: if `‖c_k(p)‖·‖p‖^k ≤ 1` for `‖p‖ < 1`, `c_0 = 1`, and each `c_k` is
  continuous at `1`, then `Σ_k c_k(p)p^{k²+k}(p; p²)_k → 1` as `p → 1` in `stolzSet`.

The proof is that of `tendsto_stolz_sum`: near `1`, `‖p‖^{−k} ≤ (100/99)^k`, and
`(100/99)·e^{−1/5} < 1`.
-/

@[expose] public section

open Finset Filter Topology

noncomputable section

namespace QSeries.Analytic

lemma stolzPow_ratio_lt_one : 100 / 99 * Real.exp (-1 / 5) < 1 := by
  have h := Real.add_one_le_exp (1 / 5 : ℝ)
  rw [show (-1 / 5 : ℝ) = -(1 / 5) by ring, Real.exp_neg]
  rw [mul_inv_lt_iff₀ (Real.exp_pos _)]
  linarith

/-- **The limit at `p = 1` with coefficients of size `‖p‖^{−k}`.** -/
theorem tendsto_stolz_sum_pow (c : ℕ → ℂ → ℂ) (hc : ∀ k p, ‖p‖ < 1 → ‖c k p‖ * ‖p‖ ^ k ≤ 1)
    (hc0 : ∀ p, c 0 p = 1) (hcc : ∀ k, ContinuousAt (c k) 1) :
    Tendsto (fun p ↦ ∑' k, c k p * p ^ (k ^ 2 + k) * ∏ i ∈ range k, (1 - p ^ (2 * i + 1)))
      (𝓝[stolzSet] 1) (𝓝 1) := by
  have hlim : ∑' k : ℕ, c k 1 * (1 : ℂ) ^ (k ^ 2 + k) * ∏ i ∈ range k, (1 - (1 : ℂ) ^ (2 * i + 1))
      = 1 := by
    rw [tsum_eq_single 0 fun k hk ↦ ?_]
    · simp [hc0]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [prod_range_succ']; simp
  have hr0 : 0 ≤ 100 / 99 * Real.exp (-1 / 5) := by positivity
  have key : Tendsto (fun p ↦ ∑' k, c k p * p ^ (k ^ 2 + k) *
      ∏ i ∈ range k, (1 - p ^ (2 * i + 1))) (𝓝[stolzSet] 1)
      (𝓝 (∑' k : ℕ, c k 1 * (1 : ℂ) ^ (k ^ 2 + k) *
        ∏ i ∈ range k, (1 - (1 : ℂ) ^ (2 * i + 1)))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun k ↦ 10 * Real.exp 2 * (100 / 99 * Real.exp (-1 / 5)) ^ k)
      ((summable_geometric_of_lt_one hr0 stolzPow_ratio_lt_one).mul_left _) (fun k ↦ ?_) ?_
    · have : ContinuousAt (fun p : ℂ ↦ c k p * p ^ (k ^ 2 + k) *
          ∏ i ∈ range k, (1 - p ^ (2 * i + 1))) 1 :=
        ((hcc k).mul (by fun_prop)).mul
          (continuous_finsetProd _ fun i _ ↦ by fun_prop).continuousAt
      exact tendsto_nhdsWithin_of_tendsto_nhds this.tendsto
    · have hball : ∀ᶠ p in 𝓝[stolzSet] (1 : ℂ), ‖1 - p‖ < 1 / 100 := by
        refine nhdsWithin_le_nhds ?_
        have : Metric.ball (1 : ℂ) (1 / 100) ∈ 𝓝 (1 : ℂ) := Metric.ball_mem_nhds _ (by norm_num)
        filter_upwards [this] with p hp
        rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hp
      filter_upwards [hball, self_mem_nhdsWithin] with p hp ⟨hp1, hpS⟩ k
      have hδ : 1 - ‖p‖ ≤ 1 / 100 := by
        have := norm_sub_norm_le (1 : ℂ) p; rw [norm_one] at this; linarith
      have hp99 : 99 / 100 ≤ ‖p‖ := by linarith
      have hpk : 0 < ‖p‖ ^ k := pow_pos (by linarith) k
      have hck : ‖c k p‖ ≤ (100 / 99) ^ k := by
        have h1 := hc k p hp1
        have h2 : (99 / 100 : ℝ) ^ k ≤ ‖p‖ ^ k := pow_le_pow_left₀ (by norm_num) hp99 k
        have h3 : ‖c k p‖ * (99 / 100) ^ k ≤ 1 :=
          (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans h1
        have e : ((100 : ℝ) / 99) ^ k * (99 / 100) ^ k = 1 := by
          rw [← mul_pow]; norm_num
        have h4 : (0 : ℝ) < (99 / 100) ^ k := by positivity
        nlinarith
      rw [mul_assoc, norm_mul]
      have hpow : Real.exp (-(k / 5 : ℝ)) = Real.exp (-1 / 5) ^ k := by
        rw [← Real.exp_nat_mul]; ring_nf
      calc ‖c k p‖ * ‖p ^ (k ^ 2 + k) * ∏ i ∈ range k, (1 - p ^ (2 * i + 1))‖ ≤
            (100 / 99) ^ k * (10 * Real.exp 2 * Real.exp (-(k / 5 : ℝ))) := by
            gcongr
            exact norm_stolz_term_le hp1 hδ hpS k
        _ = _ := by rw [hpow, mul_pow]; ring
  rwa [hlim] at key

end QSeries.Analytic
