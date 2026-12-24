module

public import QSeries.Analytic.QPochhammerLower
import Mathlib.Tactic

/-!
# A uniform lower bound for `|(a; q)_∞|` with `|a| < 1`

* `norm_qPochhammerInf_ge_exp_of_le`: for `‖a‖ ≤ α < 1` and `‖q‖ ≤ ρ < 1`,
  `‖(a; q)_∞‖ ≥ exp(−α/((1 − α)(1 − ρ)))`. Each factor satisfies
  `‖1 − aqᵏ‖ ≥ 1 − αρᵏ ≥ exp(−αρᵏ/(1 − α))`.
* `norm_qPochhammerInf_le_exp_of_le`: `‖(a; q)_∞‖ ≤ exp(α/(1 − ρ))` under the same hypotheses.

Both bounds depend only on `α` and `ρ`, so they are uniform in families.
-/

@[expose] public section

namespace QSeries.Analytic

open Finset Filter Topology

/-- `exp(−t/(1 − α)) ≤ 1 − t` for `0 ≤ t ≤ α < 1`. -/
lemma exp_neg_div_le_one_sub {t α : ℝ} (ht : 0 ≤ t) (htα : t ≤ α) (hα : α < 1) :
    Real.exp (-(t / (1 - α))) ≤ 1 - t := by
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 < 1 - α := by linarith
  have h3 : t / (1 - t) ≤ t / (1 - α) := div_le_div_of_nonneg_left ht h2 (by linarith)
  have h4 := Real.add_one_le_exp (t / (1 - t))
  have h5 : 1 + t / (1 - t) = (1 - t)⁻¹ := by field_simp; ring
  have h6 : (1 - t)⁻¹ ≤ Real.exp (t / (1 - α)) :=
    (by linarith : (1 - t)⁻¹ ≤ Real.exp (t / (1 - t))).trans (Real.exp_le_exp.2 h3)
  rw [Real.exp_neg]
  calc (Real.exp (t / (1 - α)))⁻¹ ≤ ((1 - t)⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 h1) h6
    _ = 1 - t := inv_inv _

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- **A uniform lower bound**: `‖(a; q)_∞‖ ≥ exp(−α/((1 − α)(1 − ρ)))` for `‖a‖ ≤ α < 1`,
`‖q‖ ≤ ρ < 1`. -/
theorem norm_qPochhammerInf_ge_exp_of_le {a q : 𝕜} {α ρ : ℝ} (ha : ‖a‖ ≤ α) (hα : α < 1)
    (hq : ‖q‖ ≤ ρ) (hρ : ρ < 1) :
    Real.exp (-(α / ((1 - α) * (1 - ρ)))) ≤ ‖qPochhammerInf a q‖ := by
  have hq1 : ‖q‖ < 1 := lt_of_le_of_lt hq hρ
  have hα0 : 0 ≤ α := (norm_nonneg a).trans ha
  have hρ0 : 0 ≤ ρ := (norm_nonneg q).trans hq
  have h1α : 0 < 1 - α := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  refine ge_of_tendsto' (tendsto_qPochhammer_qPochhammerInf a hq1).norm fun N ↦ ?_
  rw [qPochhammer, norm_prod]
  have hfac : ∀ k ∈ range N, Real.exp (-(α * ρ ^ k / (1 - α))) ≤ ‖1 - a * q ^ k‖ := by
    intro k _
    have hk : ‖a * q ^ k‖ ≤ α * ρ ^ k := by
      rw [norm_mul, norm_pow]; exact mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) hq k)
        (by positivity) hα0
    have hk1 : α * ρ ^ k ≤ α := mul_le_of_le_one_right hα0 (pow_le_one₀ hρ0 hρ.le)
    have := norm_sub_norm_le (1 : 𝕜) (a * q ^ k)
    rw [norm_one] at this
    calc Real.exp (-(α * ρ ^ k / (1 - α))) ≤ 1 - α * ρ ^ k :=
          exp_neg_div_le_one_sub (by positivity) hk1 hα
      _ ≤ 1 - ‖a * q ^ k‖ := by linarith
      _ ≤ ‖1 - a * q ^ k‖ := this
  have hg : ∑ k ∈ range N, ρ ^ k ≤ (1 - ρ)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hρ0 hρ]
    exact (summable_geometric_of_lt_one hρ0 hρ).sum_le_tsum _ fun k _ ↦ pow_nonneg hρ0 k
  have hsum : ∑ k ∈ range N, α * ρ ^ k / (1 - α) ≤ α / ((1 - α) * (1 - ρ)) := by
    rw [← Finset.sum_div, ← Finset.mul_sum, div_le_div_iff₀ h1α (mul_pos h1α h1ρ)]
    have : α * ∑ k ∈ range N, ρ ^ k ≤ α * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left hg hα0
    calc α * (∑ k ∈ range N, ρ ^ k) * ((1 - α) * (1 - ρ)) ≤ α * (1 - ρ)⁻¹ *
          ((1 - α) * (1 - ρ)) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = α * (1 - α) := by field_simp
  calc Real.exp (-(α / ((1 - α) * (1 - ρ))))
      ≤ Real.exp (-(∑ k ∈ range N, α * ρ ^ k / (1 - α))) :=
        Real.exp_le_exp.2 (neg_le_neg hsum)
    _ = ∏ k ∈ range N, Real.exp (-(α * ρ ^ k / (1 - α))) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ ≤ ∏ k ∈ range N, ‖1 - a * q ^ k‖ :=
        prod_le_prod₀ (fun k _ ↦ (Real.exp_pos _).le) hfac

/-- `‖(a; q)_∞‖ ≤ exp(α/(1 − ρ))` for `‖a‖ ≤ α`, `‖q‖ ≤ ρ < 1`. -/
theorem norm_qPochhammerInf_le_exp_of_le {a q : 𝕜} {α ρ : ℝ} (ha : ‖a‖ ≤ α) (hq : ‖q‖ ≤ ρ)
    (hρ : ρ < 1) : ‖qPochhammerInf a q‖ ≤ Real.exp (α / (1 - ρ)) := by
  have hq1 : ‖q‖ < 1 := lt_of_le_of_lt hq hρ
  refine (norm_qPochhammerInf_le a hq1).trans (Real.exp_le_exp.2 ?_)
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 < 1 - ‖q‖ := by linarith
  rw [div_le_div_iff₀ h2 h1]
  have := norm_nonneg a
  nlinarith

end QSeries.Analytic
