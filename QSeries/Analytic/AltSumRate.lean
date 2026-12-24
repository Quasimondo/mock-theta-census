module

public import QSeries.Analytic.AltSumLimit
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Rates for alternating sums through second differences

Quantitative companions of `QSeries.Analytic.tendsto_alt_tsum`:

* `norm_alt_tsum_sub_le`: `‖Σ_j (−1)^j g_j − L/2‖ ≤ ‖g₀ − L‖/2 + ‖g₀ − g₁‖/4 + (Σ_j M_j)/4`
  if `‖Δ²g_j‖ ≤ M_j` (from the two Euler transformations `alt_tsum_eq`);
* `norm_alt_tsum_sample_sub_le`: for a sampled function `g_j = W(x₀ + hj)` with `‖W′‖ ≤ D` on
  `[x₀, x₀ + h]` and `‖W″‖ ≤ M_j` on `[x₀ + hj, ∞)`:
  `‖Σ_j (−1)^j W(x₀ + hj) − W(x₀)/2‖ ≤ hD/4 + h²(Σ_j M_j)/4`;
* `tsum_exp_neg_mul_sq_le`: `Σ_{j≥0} e^{−aj²} ≤ e·(1 + 1/(2√a))` for `a > 0`, the Gaussian sum
  that makes such bounds `O(a^{1/2})` when `M_j ≍ a·e^{−aj²}`.
-/

@[expose] public section

open Filter Topology

namespace QSeries.Analytic

/-- `‖Σ_j (−1)^j g_j − L/2‖ ≤ ‖g₀ − L‖/2 + ‖g₀ − g₁‖/4 + (Σ_j M_j)/4` if `‖Δ²g_j‖ ≤ M_j`. -/
theorem norm_alt_tsum_sub_le (g : ℕ → ℂ) (hg : Summable fun j ↦ ‖g j‖) (L : ℂ) {M : ℕ → ℝ}
    (hM : Summable M) (hb : ∀ j, ‖g (j + 2) - 2 * g (j + 1) + g j‖ ≤ M j) :
    ‖∑' j : ℕ, (-1) ^ j * g j - L / 2‖ ≤ ‖g 0 - L‖ / 2 + ‖g 0 - g 1‖ / 4 + (∑' j, M j) / 4 := by
  rw [alt_tsum_eq g hg]
  set T := ∑' j : ℕ, (-1 : ℂ) ^ j * (g (j + 2) - 2 * g (j + 1) + g j)
  have hT : ‖T‖ ≤ ∑' j, M j := tsum_of_norm_bounded hM.hasSum fun j ↦ by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact hb j
  have e : g 0 / 2 + (g 0 - g 1) / 4 + T / 4 - L / 2 = (g 0 - L) / 2 + (g 0 - g 1) / 4 + T / 4 := by
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_add_le _ _).trans (le_of_eq ?_)) ?_
  · rw [norm_div, norm_div]; norm_num
  · rw [norm_div]; norm_num; linarith

/-- For `g_j = W(x₀ + hj)`: `‖Σ_j (−1)^j W(x₀ + hj) − W(x₀)/2‖ ≤ hD/4 + h²(Σ_j M_j)/4` if
`‖W′‖ ≤ D` on `[x₀, x₀ + h]` and `‖W″‖ ≤ M_j` on `[x₀ + hj, ∞)`. -/
theorem norm_alt_tsum_sample_sub_le {W W1 W2 : ℝ → ℂ} {x₀ h D : ℝ} {M : ℕ → ℝ} (hh : 0 ≤ h)
    (hW : ∀ y, x₀ ≤ y → HasDerivAt W (W1 y) y) (hW1 : ∀ y, x₀ ≤ y → HasDerivAt W1 (W2 y) y)
    (hsum : Summable fun j : ℕ ↦ ‖W (x₀ + h * j)‖) (hD : ∀ y ∈ Set.Icc x₀ (x₀ + h), ‖W1 y‖ ≤ D)
    (hM : Summable M) (hb : ∀ j : ℕ, ∀ y, x₀ + h * j ≤ y → ‖W2 y‖ ≤ M j) :
    ‖∑' j : ℕ, (-1) ^ j * W (x₀ + h * j) - W x₀ / 2‖ ≤ h * D / 4 + h ^ 2 * (∑' j, M j) / 4 := by
  have hj : ∀ j : ℕ, x₀ ≤ x₀ + h * j := fun j ↦ by
    have := mul_nonneg hh (Nat.cast_nonneg (α := ℝ) j); linarith
  have key := norm_alt_tsum_sub_le (fun j : ℕ ↦ W (x₀ + h * j)) hsum (W x₀) (hM.mul_left (h ^ 2))
    (fun j ↦ by
      have e1 : x₀ + h * ((j + 2 : ℕ) : ℝ) = x₀ + h * j + 2 * h := by push_cast; ring
      have e2 : x₀ + h * ((j + 1 : ℕ) : ℝ) = x₀ + h * j + h := by push_cast; ring
      simp only [e1, e2]
      exact norm_second_diff_le hh (fun y hy ↦ hW y ((hj j).trans hy.1))
        (fun y hy ↦ hW1 y ((hj j).trans hy.1)) (fun y hy ↦ hb j y hy.1))
  have h1 : ‖W x₀ - W (x₀ + h)‖ ≤ D * h := by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := W) (f' := W1) (C := D)
      (a := x₀) (b := x₀ + h) (fun z hz ↦ (hW z hz.1).hasDerivWithinAt) (fun z hz ↦
        hD z ⟨hz.1, hz.2.le⟩) (x₀ + h) ⟨by linarith, le_rfl⟩
    rw [norm_sub_rev]; simpa using this
  simp only [Nat.cast_zero, mul_zero, add_zero, sub_self, norm_zero, zero_div, zero_add,
    Nat.cast_one, mul_one, tsum_mul_left] at key
  refine key.trans ?_
  linarith

/-- `1/(1 − e^{−c}) ≤ 1 + 1/c` for `c > 0`. -/
lemma inv_one_sub_exp_neg_le {c : ℝ} (hc : 0 < c) : (1 - Real.exp (-c))⁻¹ ≤ 1 + 1 / c := by
  have h1 : c + 1 ≤ Real.exp c := Real.add_one_le_exp c
  have hpos : 0 < 1 - Real.exp (-c) := by
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hc); linarith
  rw [inv_le_iff_one_le_mul₀ hpos, Real.exp_neg]
  have he : 0 < Real.exp c := Real.exp_pos c
  rw [show (1 + 1 / c) * (1 - (Real.exp c)⁻¹) = (c + 1) * (Real.exp c - 1) / (c * Real.exp c) by
    field_simp]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- `e^{−aj²} ≤ e·(e^{−2√a})^j`. -/
lemma exp_neg_mul_sq_le {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    Real.exp (-(a * j ^ 2)) ≤ Real.exp 1 * Real.exp (-(2 * Real.sqrt a)) ^ j := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  gcongr
  have hs := Real.sq_sqrt ha
  nlinarith [sq_nonneg (Real.sqrt a * j - 1)]

lemma summable_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Summable fun j : ℕ ↦ Real.exp (-(a * j ^ 2)) :=
  Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (exp_neg_mul_sq_le ha.le)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2
      (neg_lt_zero.2 (by have := Real.sqrt_pos.2 ha; linarith)))).mul_left _)

/-- `Σ_{j≥0} e^{−aj²} ≤ e·(1 + 1/(2√a))` for `a > 0`. -/
theorem tsum_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) :
    ∑' j : ℕ, Real.exp (-(a * j ^ 2)) ≤ Real.exp 1 * (1 + 1 / (2 * Real.sqrt a)) := by
  have hs := Real.sqrt_pos.2 ha
  have hr : Real.exp (-(2 * Real.sqrt a)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hg := summable_geometric_of_lt_one (Real.exp_pos (-(2 * Real.sqrt a))).le hr
  refine ((summable_exp_neg_mul_sq ha).tsum_le_tsum (exp_neg_mul_sq_le ha.le)
    (hg.mul_left _)).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr]
  exact mul_le_mul_of_nonneg_left (inv_one_sub_exp_neg_le (by linarith)) (Real.exp_pos 1).le

end QSeries.Analytic
