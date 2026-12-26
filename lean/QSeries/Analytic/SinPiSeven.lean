module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# `sin(π/7)·sin(2π/7)·sin(3π/7) = √7/8`

With `cₖ = cos(2kπ/7)`: `c₁ + c₂ + c₃ = −1/2` (telescoping `2 sin(π/7)cₖ`),
`c₁c₂ + c₂c₃ + c₃c₁ = c₁ + c₂ + c₃` and `c₁c₂c₃ = (1 + c₁ + c₂ + c₃)/4` (product to sum), so
`∏ sin²(kπ/7) = ∏(1 − cₖ)/8 = 7/64` (`sin_pi_div_seven_mul`).
-/

@[expose] public section

open Real

namespace QSeries.Analytic

private lemma cos_two_pi_sub_aux (y : ℝ) : cos (2 * π - y) = cos y := by
  rw [cos_sub, cos_two_pi, sin_two_pi]; ring

private lemma two_cos_mul_cos (a b : ℝ) : 2 * cos a * cos b = cos (a - b) + cos (a + b) := by
  rw [cos_sub, cos_add]; ring

private lemma two_sin_mul_cos (a b : ℝ) : 2 * sin a * cos b = sin (a + b) - sin (b - a) := by
  rw [sin_add, sin_sub]; ring

/-- `(sin(π/7) sin(2π/7) sin(3π/7))² = 7/64`. -/
theorem sin_pi_div_seven_mul_sq :
    (sin (π / 7) * sin (2 * π / 7) * sin (3 * π / 7)) ^ 2 = 7 / 64 := by
  set x := π / 7 with hx
  have h2 : 2 * π / 7 = 2 * x := by rw [hx]; ring
  have h3 : 3 * π / 7 = 3 * x := by rw [hx]; ring
  rw [h2, h3]
  set c1 := cos (2 * x)
  set c2 := cos (4 * x)
  set c3 := cos (6 * x)
  have hsx : sin x ≠ 0 := (sin_pos_of_pos_of_lt_pi (by positivity) (by
    rw [hx]; linarith [pi_pos])).ne'
  have h7 : sin (7 * x) = 0 := by rw [hx, show 7 * (π / 7) = π by ring, sin_pi]
  -- `c₁ + c₂ + c₃ = −1/2`
  have hS : c1 + c2 + c3 = -1 / 2 := by
    have e1 := two_sin_mul_cos x (2 * x)
    have e2 := two_sin_mul_cos x (4 * x)
    have e3 := two_sin_mul_cos x (6 * x)
    rw [show x + 2 * x = 3 * x by ring, show 2 * x - x = x by ring] at e1
    rw [show x + 4 * x = 5 * x by ring, show 4 * x - x = 3 * x by ring] at e2
    rw [show x + 6 * x = 7 * x by ring, show 6 * x - x = 5 * x by ring, h7] at e3
    have : 2 * sin x * (c1 + c2 + c3) = -sin x := by linear_combination e1 + e2 + e3
    apply mul_left_cancel₀ hsx
    linear_combination this / 2
  have r12 : 2 * c1 * c2 = c1 + c3 := by
    have := two_cos_mul_cos (2 * x) (4 * x)
    rw [show 2 * x - 4 * x = -(2 * x) by ring, cos_neg, show 2 * x + 4 * x = 6 * x by ring] at this
    exact this
  have r23 : 2 * c2 * c3 = c1 + c2 := by
    have := two_cos_mul_cos (4 * x) (6 * x)
    rw [show 4 * x - 6 * x = -(2 * x) by ring, cos_neg, show 4 * x + 6 * x = 2 * π - 4 * x by
      rw [hx]; ring, cos_two_pi_sub_aux] at this
    exact this
  have r13 : 2 * c1 * c3 = c2 + c3 := by
    have := two_cos_mul_cos (2 * x) (6 * x)
    rw [show 2 * x - 6 * x = -(4 * x) by ring, cos_neg, show 2 * x + 6 * x = 2 * π - 6 * x by
      rw [hx]; ring, cos_two_pi_sub_aux] at this
    exact this
  have r33 : 2 * c3 ^ 2 = 1 + c1 := by
    have := cos_sq (6 * x)
    rw [show 2 * (6 * x) = 2 * π - 2 * x by rw [hx]; ring, cos_two_pi_sub_aux] at this
    linear_combination 2 * this
  have s1 : sin x ^ 2 = (1 - c1) / 2 := by rw [sin_sq_eq_half_sub]; ring
  have s2 : sin (2 * x) ^ 2 = (1 - c2) / 2 := by
    rw [sin_sq_eq_half_sub, show 2 * (2 * x) = 4 * x by ring]; ring
  have s3 : sin (3 * x) ^ 2 = (1 - c3) / 2 := by
    rw [sin_sq_eq_half_sub, show 2 * (3 * x) = 6 * x by ring]; ring
  have hp : c1 * c2 * c3 = (1 + c1 + c2 + c3) / 4 := by
    linear_combination c3 / 2 * r12 + r13 / 4 + r33 / 4
  rw [mul_pow, mul_pow, s1, s2, s3]
  linear_combination (-(1 / 8)) * hp + (1 / 16) * r12 + (1 / 16) * r23 + (1 / 16) * r13 +
    (-(1 / 32)) * hS

/-- **`sin(π/7)·sin(2π/7)·sin(3π/7) = √7/8`**. -/
theorem sin_pi_div_seven_mul :
    sin (π / 7) * sin (2 * π / 7) * sin (3 * π / 7) = √7 / 8 := by
  have hpos : 0 < sin (π / 7) * sin (2 * π / 7) * sin (3 * π / 7) := by
    have := pi_pos
    refine mul_pos (mul_pos ?_ ?_) ?_ <;>
      exact sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  rw [← Real.sqrt_sq hpos.le, sin_pi_div_seven_mul_sq, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 64),
    show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end QSeries.Analytic
