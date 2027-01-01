module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Truncating the product of two polynomials

`polyMulCoeff N p q k = Σ_{i, j < N, i + j = k} p_i q_j`, and for `0 ≤ x ≤ 1`
`‖(Σ_{i<N} p_i xⁱ)(Σ_{j<N} q_j xʲ) − Σ_{k<N} polyMulCoeff N p q k·xᵏ‖ ≤ (Σ‖p_i‖)(Σ‖q_j‖)·xᴺ`
(`poly_mul_trunc_norm_le`).
-/

@[expose] public section

namespace QSeries.Analytic

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The coefficient `Σ_{i, j < N, i + j = k} p_i q_j` of the product. -/
def polyMulCoeff (N : ℕ) (p q : ℕ → 𝕜) (k : ℕ) : 𝕜 :=
  ∑ ij ∈ Finset.range N ×ˢ Finset.range N with ij.1 + ij.2 = k, p ij.1 * q ij.2

lemma polyMulCoeff_zero {N : ℕ} (hN : 1 ≤ N) (p q : ℕ → 𝕜) :
    polyMulCoeff N p q 0 = p 0 * q 0 := by
  have : (Finset.range N ×ˢ Finset.range N).filter (fun ij ↦ ij.1 + ij.2 = 0) = {(0, 0)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      Prod.mk.injEq]
    omega
  rw [polyMulCoeff, this, Finset.sum_singleton]

/-- **Truncation of a product**: the error is `≤ (Σ‖p_i‖)(Σ‖q_j‖)xᴺ` for `0 ≤ x ≤ 1`. -/
theorem poly_mul_trunc_norm_le (N : ℕ) (p q : ℕ → 𝕜) {x : 𝕜} (hx : ‖x‖ ≤ 1) :
    ‖(∑ i ∈ Finset.range N, p i * x ^ i) * (∑ j ∈ Finset.range N, q j * x ^ j) -
        ∑ k ∈ Finset.range N, polyMulCoeff N p q k * x ^ k‖ ≤
      (∑ i ∈ Finset.range N, ‖p i‖) * (∑ j ∈ Finset.range N, ‖q j‖) * ‖x‖ ^ N := by
  set s := Finset.range N ×ˢ Finset.range N
  set F : ℕ × ℕ → 𝕜 := fun ij ↦ p ij.1 * q ij.2 * x ^ (ij.1 + ij.2)
  have h1 : (∑ i ∈ Finset.range N, p i * x ^ i) * (∑ j ∈ Finset.range N, q j * x ^ j) =
      ∑ ij ∈ s, F ij := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [F]; ring
  have h2 : ∑ k ∈ Finset.range N, polyMulCoeff N p q k * x ^ k =
      ∑ ij ∈ s with ij.1 + ij.2 ∈ Finset.range N, F ij := by
    rw [← Finset.sum_fiberwise_eq_sum_filter s (Finset.range N) (fun ij ↦ ij.1 + ij.2) F]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [polyMulCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    simp only [F]
    rw [(Finset.mem_filter.1 hij).2]
  rw [h1, h2, ← Finset.sum_filter_add_sum_filter_not s (fun ij ↦ ij.1 + ij.2 ∈ Finset.range N),
    add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ ij ∈ s with ¬(ij.1 + ij.2 ∈ Finset.range N), ‖F ij‖
      ≤ ∑ ij ∈ s with ¬(ij.1 + ij.2 ∈ Finset.range N), ‖p ij.1‖ * ‖q ij.2‖ * ‖x‖ ^ N := by
        refine Finset.sum_le_sum fun ij hij ↦ ?_
        have h := (Finset.mem_filter.1 hij).2
        rw [Finset.mem_range, not_lt] at h
        simp only [F, norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg x) hx h)
          (by positivity)
    _ ≤ ∑ ij ∈ s, ‖p ij.1‖ * ‖q ij.2‖ * ‖x‖ ^ N :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ by positivity
    _ = _ := by
        rw [← Finset.sum_mul, Finset.sum_product, Finset.sum_mul_sum]

end QSeries.Analytic
