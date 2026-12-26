module

public import QSeries.Analytic.RootPochTwoSided
import Mathlib.Tactic

/-!
# Layered main factor at a root of unity

The layered form of `pow_tri_mul_prod_le`: Gaussian factors `x^{2μ²} = Π_{l<μ} x^{2(2l+1)}`
are distributed over the first `μ` factors of `(x²; x²)_ν`, and each factor
`(1 − x^{2l+2})x^{(2l+1)c}` is bounded by `(2l+2)/(2l+1)·max_{[0,1]}(1 − w)w^c`
(`prod_layers_le`), with the maxima `1/4, 27/256, 3125/46656` for `c = 1, 3, 5`.
-/

@[expose] public section

open Finset

noncomputable section

namespace QSeries.Analytic

/-- **Layered main factor**: for `0 ≤ x ≤ 1`, exponents `c_l` and bounds
`(1 − w)w^{c_l} ≤ G_l` on `[0, 1]`:
`Π_{l<ν}(1 − x^{2l+2})x^{(2l+1)c_l} ≤ (2ν + 1)·Π_{l<ν} G_l`. -/
theorem prod_layers_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (ν : ℕ) (c : ℕ → ℕ) (G : ℕ → ℝ)
    (hG : ∀ l, ∀ w : ℝ, 0 ≤ w → w ≤ 1 → (1 - w) * w ^ c l ≤ G l) :
    ∏ l ∈ range ν, ((1 - x ^ (2 * l + 2)) * x ^ ((2 * l + 1) * c l)) ≤
      (2 * ν + 1) * ∏ l ∈ range ν, G l := by
  have hG0 : ∀ l, 0 ≤ G l := fun l ↦ by simpa using hG l 1 zero_le_one le_rfl
  have hfac : ∀ l : ℕ, (1 - x ^ (2 * l + 2)) * x ^ ((2 * l + 1) * c l) ≤
      ((2 * l + 2) / (2 * l + 1)) * G l := by
    intro l
    have h := mul_one_sub_pow_succ_le h0 h1 (2 * l + 1)
    have hy0 : 0 ≤ x ^ (2 * l + 1) := pow_nonneg h0 _
    have hy1 : x ^ (2 * l + 1) ≤ 1 := pow_le_one₀ h0 h1
    have hpos : (0 : ℝ) < 2 * l + 1 := by positivity
    have h5 : (1 - x ^ (2 * l + 2)) ≤ ((2 * l + 2) / (2 * l + 1)) * (1 - x ^ (2 * l + 1)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; push_cast at h; nlinarith
    rw [pow_mul]
    calc (1 - x ^ (2 * l + 2)) * (x ^ (2 * l + 1)) ^ c l
        ≤ ((2 * l + 2) / (2 * l + 1)) * (1 - x ^ (2 * l + 1)) * (x ^ (2 * l + 1)) ^ c l :=
          mul_le_mul_of_nonneg_right h5 (pow_nonneg hy0 _)
      _ = ((2 * l + 2) / (2 * l + 1)) * ((1 - x ^ (2 * l + 1)) * (x ^ (2 * l + 1)) ^ c l) := by
          ring
      _ ≤ ((2 * l + 2) / (2 * l + 1)) * G l := by gcongr; exact hG l _ hy0 hy1
  calc ∏ l ∈ range ν, ((1 - x ^ (2 * l + 2)) * x ^ ((2 * l + 1) * c l))
      ≤ ∏ l ∈ range ν, (((2 * (l : ℝ) + 2) / (2 * l + 1)) * G l) :=
        prod_le_prod₀ (fun l _ ↦ mul_nonneg (by
          rw [sub_nonneg]; exact pow_le_one₀ h0 h1) (pow_nonneg h0 _)) fun l _ ↦ hfac l
    _ = (∏ l ∈ range ν, ((2 * (l : ℝ) + 2) / (2 * l + 1))) * ∏ l ∈ range ν, G l :=
        prod_mul_distrib
    _ ≤ (2 * ν + 1) * ∏ l ∈ range ν, G l :=
        mul_le_mul_of_nonneg_right (prod_wallis_le ν) (prod_nonneg fun l _ ↦ hG0 l)

lemma one_sub_mul_pow_one_le {w : ℝ} : (1 - w) * w ^ 1 ≤ 1 / 4 := by
  nlinarith [sq_nonneg (2 * w - 1)]

lemma one_sub_mul_pow_three_le {w : ℝ} (h0 : 0 ≤ w) : (1 - w) * w ^ 3 ≤ 27 / 256 := by
  have : 27 / 256 - (1 - w) * w ^ 3 = (4 * w - 3) ^ 2 * (16 * w ^ 2 + 8 * w + 3) / 256 := by ring
  have : 0 ≤ (4 * w - 3) ^ 2 * (16 * w ^ 2 + 8 * w + 3) / 256 := by positivity
  linarith

lemma one_sub_mul_pow_five_le {w : ℝ} (h0 : 0 ≤ w) : (1 - w) * w ^ 5 ≤ 3125 / 46656 := by
  have : 3125 / 46656 - (1 - w) * w ^ 5 = (6 * w - 5) ^ 2 *
      (1296 * w ^ 4 + 864 * w ^ 3 + 540 * w ^ 2 + 300 * w + 125) / 46656 := by ring
  have : 0 ≤ (6 * w - 5) ^ 2 *
      (1296 * w ^ 4 + 864 * w ^ 3 + 540 * w ^ 2 + 300 * w + 125) / 46656 := by positivity
  linarith

end QSeries.Analytic
