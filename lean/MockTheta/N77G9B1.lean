module

public import MockTheta.N77G9Bd1
import Mathlib.Tactic

/-!
# `G₁(q, y)` is bounded near a root of unity

For a primitive `m`-th root of unity `ξ` and `R < 1` there is `M` with
`|G₁(e^{−t}ξ, y)| ≤ M` for `0 < t ≤ 1`, `|y| ≤ R` (`n77_g9_bd1`). The Hecke terms are
`T_r W(y; r) = π(r)h(r) + O((r+1) t e^{−tr²/4})` with `π(r) = d(r)(1 − ξ^{2r+1})S(r)W(ξ, y; r)`
periodic of mean zero (`n77_g9_pi1_per`, `n77_g9_pi1_sum`) and
`h(r) = e^{−t(r²+ℓr)}W(q, y; r)/W(ξ, y; r)` slowly varying (`n77_g9_h1_diff`).
-/

@[expose] public section

open Finset Complex
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- `π(r) = (−1)^r ξ^{A(r)}(1 − ξ^{2r+1}) S(r) W(ξ, y; r)`. -/
def n77_g9_pi1 (k ℓ : ℕ) (ξ y : ℂ) (r : ℕ) : ℂ :=
  (-1) ^ r * ξ ^ n77_v7_A k r * (1 - ξ ^ (2 * r + 1)) * n77_g9_S (n77_g9_cz k ℓ ξ) r *
    n77_g9_W ξ y r

/-- `h(r) = e^{−t(r²+ℓr)} W(q, y; r)/W(ξ, y; r)`, `q = e^{−t}ξ`. -/
def n77_g9_h1 (ℓ : ℕ) (t : ℝ) (ξ y : ℂ) (r : ℕ) : ℂ :=
  ((Real.exp (-(t * ((r ^ 2 + ℓ * r : ℕ) : ℝ))) : ℝ) : ℂ) *
    (n77_g9_W (((Real.exp (-t) : ℝ) : ℂ) * ξ) y r / n77_g9_W ξ y r)

section pi

variable {k ℓ m : ℕ} (hm : 0 < m) {ξ : ℂ} (hp : IsPrimitiveRoot ξ m) {y : ℂ} (hy : ‖y‖ < 1)
include hm hp hy

lemma n77_g9_pi1_per (r : ℕ) : n77_g9_pi1 k ℓ ξ y (r + m) = n77_g9_pi1 k ℓ ξ y r := by
  have hξ := hp.pow_eq_one
  have hξ1 : ‖ξ‖ = 1 := hp.norm'_eq_one hm.ne'
  have hc := n77_g9_cz_anti k ℓ hm hp
  simp only [n77_g9_pi1]
  rw [n77_g9_wper hm hξ hξ1 hy, n77_g9_S_shift hc,
    show 2 * (r + m) + 1 = (2 * r + 1) + m * 2 by ring, n77_g9_pow_add_mul hξ]
  have := n77_g9_d_shift k hm hp r
  linear_combination (1 - ξ ^ (2 * r + 1)) * (-n77_g9_S (n77_g9_cz k ℓ ξ) r) *
    n77_g9_W ξ y r * this

lemma n77_g9_pi1_sum : ∑ j ∈ range m, n77_g9_pi1 k ℓ ξ y j = 0 := by
  have hξ := hp.pow_eq_one
  have hξ1 : ‖ξ‖ = 1 := hp.norm'_eq_one hm.ne'
  have hc := n77_g9_cz_anti k ℓ hm hp
  have hrefl : ∀ r ∈ range m, n77_g9_pi1 k ℓ ξ y (m - 1 - r) = -n77_g9_pi1 k ℓ ξ y r :=
    fun r hr ↦ by
      have hr' := mem_range.mp hr
      simp only [n77_g9_pi1]
      have hab : r + (m - 1 - r) + 1 = m := by omega
      rw [n77_g9_wrefl hξ hξ1 hy hab, n77_g9_S_refl hc hab]
      have := n77_g9_d_refl k hp hab
      linear_combination (n77_g9_S (n77_g9_cz k ℓ ξ) (m - 1 - r) *
        n77_g9_W ξ y (m - 1 - r)) * this
  have h2s : ∑ j ∈ range m, n77_g9_pi1 k ℓ ξ y j = -∑ j ∈ range m, n77_g9_pi1 k ℓ ξ y j := by
    calc ∑ j ∈ range m, n77_g9_pi1 k ℓ ξ y j
        = ∑ j ∈ range m, n77_g9_pi1 k ℓ ξ y (m - 1 - j) := (sum_range_reflect _ m).symm
      _ = ∑ j ∈ range m, -n77_g9_pi1 k ℓ ξ y j := sum_congr rfl hrefl
      _ = -∑ j ∈ range m, n77_g9_pi1 k ℓ ξ y j := sum_neg_distrib _
  linear_combination h2s / 2

end pi

lemma n77_g9_pi1_le {k ℓ m : ℕ} (hm : 0 < m) {ξ : ℂ} (hp : IsPrimitiveRoot ξ m) {y : ℂ}
    {R : ℝ} (hy : ‖y‖ ≤ R) (hR : R < 1) {j : ℕ} (hj : j < m) :
    ‖n77_g9_pi1 k ℓ ξ y j‖ ≤
      2 * (∑ i ∈ range m, ‖n77_g9_S (n77_g9_cz k ℓ ξ) i‖) * ((1 + R) / (1 - R)) ^ m := by
  have hξ1 : ‖ξ‖ = 1 := hp.norm'_eq_one hm.ne'
  have hc := n77_g9_cz_anti k ℓ hm hp
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hy
  simp only [n77_g9_pi1]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_pow, hξ1, one_pow, one_mul]
  have hX : ‖(1 : ℂ) - ξ ^ (2 * j + 1)‖ ≤ 2 := by
    refine n77_g9_norm_one_sub_le.trans ?_
    rw [norm_pow, hξ1, one_pow]; norm_num
  have hS := n77_g9_per_le hm (f := fun r ↦ ‖n77_g9_S (n77_g9_cz k ℓ ξ) r‖)
    (fun i ↦ by rw [n77_g9_S_shift hc, norm_neg]) (fun _ ↦ norm_nonneg _) j
  have hW := n77_g9_wup hξ1 hy hR hj
  have h1R : 0 < 1 - R := by linarith
  exact mul_le_mul (mul_le_mul hX hS (norm_nonneg _) (by norm_num)) hW (norm_nonneg _)
    (by positivity)

/-- `C_V = C_W ((1 + R)/(1 − R))ᵐ`. -/
def n77_g9_CV (R : ℝ) (m : ℕ) : ℝ := n77_g9_CW R m / ((1 - R) / (1 + R)) ^ m

lemma n77_g9_CV_nonneg {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) (m : ℕ) : 0 ≤ n77_g9_CV R m := by
  have h1R : 0 < 1 - R := by linarith
  simp only [n77_g9_CV, n77_g9_CW]; positivity

/-- `|W(q, y; r)/W(ξ, y; r)| ≤ C_V e^{t(r(r+1)/2 + Kr)}`. -/
lemma n77_g9_V_le {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : ξ ^ m = 1) (hξ1 : ‖ξ‖ = 1) {y : ℂ}
    {R : ℝ} (hy : ‖y‖ ≤ R) (hR : R < 1) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (r : ℕ) :
    ‖n77_g9_W (((Real.exp (-t) : ℝ) : ℂ) * ξ) y r / n77_g9_W ξ y r‖ ≤
      n77_g9_CV R m * Real.exp (t * ((r : ℝ) * (r + 1) / 2 + R * m / (1 - R) * r)) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hy
  have h1R : 0 < 1 - R := by linarith
  have hcw0 : 0 < ((1 - R) / (1 + R)) ^ m := by positivity
  rw [norm_div]
  have hWq := n77_g9_Wq_le hm hξ hξ1 hy hR ht ht1 r
  have hWl := n77_g9_wlow hm hξ hξ1 hy hR r
  rw [div_le_iff₀ (hcw0.trans_le hWl)]
  calc ‖n77_g9_W (((Real.exp (-t) : ℝ) : ℂ) * ξ) y r‖
      ≤ n77_g9_CW R m * Real.exp (t * ((r : ℝ) * (r + 1) / 2 + R * m / (1 - R) * r)) := hWq
    _ = n77_g9_CV R m * Real.exp (t * ((r : ℝ) * (r + 1) / 2 + R * m / (1 - R) * r)) *
        ((1 - R) / (1 + R)) ^ m := by
        simp only [n77_g9_CV]; field_simp
    _ ≤ _ := by
        have := n77_g9_CV_nonneg hR0 hR m
        gcongr

/-- **`h` varies slowly.** -/
lemma n77_g9_h1_diff (ℓ : ℕ) {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : ξ ^ m = 1) (hξ1 : ‖ξ‖ = 1)
    {y : ℂ} {R : ℝ} (hy : ‖y‖ ≤ R) (hR : R < 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (r : ℕ) :
    ‖n77_g9_h1 ℓ t ξ y (r + 1) - n77_g9_h1 ℓ t ξ y r‖ ≤
      n77_g9_CV R m * (2 * R / (1 - R) ^ 2 + (ℓ + 2)) *
        Real.exp ((R * m / (1 - R) + 2) ^ 2 + 1) *
        (((r : ℝ) + 1) * t * Real.exp (-(t * r ^ 2 / 4))) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hy
  have h1R : 0 < 1 - R := by linarith
  set q : ℂ := ((Real.exp (-t) : ℝ) : ℂ) * ξ with hq
  exact n77_g9_hdiff ht ht1 (V := fun r ↦ n77_g9_W q y r / n77_g9_W ξ y r)
    (ϱ := fun r ↦ ((1 - y / q ^ (r + 1)) / (1 - y * q ^ (r + 1))) /
      ((1 - y / ξ ^ (r + 1)) / (1 - y * ξ ^ (r + 1))))
    (g := fun r ↦ r ^ 2 + ℓ * r) (by positivity) (n77_g9_CV_nonneg hR0 hR m) (by positivity)
    (by positivity)
    (fun r ↦ by rw [n77_g9_W_succ, n77_g9_W_succ, mul_div_mul_comm])
    (fun r ↦ by
      refine (n77_g9_ratio hξ1 hy hR ht.le (le_refl (r + 1))).trans (le_of_eq ?_)
      push_cast; ring)
    (fun r ↦ n77_g9_V_le hm hξ hξ1 hy hR ht.le ht1 r)
    (fun r ↦ by push_cast; nlinarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])
    (fun a b hab ↦ by simp only; gcongr)
    (fun r ↦ by push_cast; nlinarith [(r.cast_nonneg : (0 : ℝ) ≤ r)]) r

end MockTheta.N77
