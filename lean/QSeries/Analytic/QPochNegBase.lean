module

public import QSeries.Analytic.EulerSwap
import Mathlib.Tactic

/-!
# `(b; −b)_∞` and `(−b; −b)_∞` through `(bᵏ; bᵏ)_∞`

For `‖b‖ < 1` in a complete normed field:

* `qPochhammerInf_neg_base`: `(b; −b)_∞·(b²; b²)_∞² = (b; b)_∞·(b⁴; b⁴)_∞`;
* `qPochhammerInf_neg_neg_base`: `(−b; −b)_∞·(b; b)_∞·(b⁴; b⁴)_∞ = (b²; b²)_∞³`

(by `(a; q)_∞ = (a; q²)_∞(aq; q²)_∞` and `(a; q)_∞(−a; q)_∞ = (a²; q²)_∞`).
-/

@[expose] public section

open scoped QTheory

namespace QSeries.Analytic

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {b : 𝕜}

/-- `(b; −b)_∞·(b²; b²)_∞² = (b; b)_∞·(b⁴; b⁴)_∞`. -/
theorem qPochhammerInf_neg_base (hb : ‖b‖ < 1) :
    (b; -b)_∞ * (b ^ 2; b ^ 2)_∞ ^ 2 = (b; b)_∞ * (b ^ 4; b ^ 4)_∞ := by
  have hnb : ‖-b‖ < 1 := by rwa [norm_neg]
  have hb2 : ‖b ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hb (by norm_num)
  have s1 := qPochhammerInf_split_sq b hnb
  have s2 := qPochhammerInf_split_sq b hb
  have m1 := qPochhammerInf_mul_neg_sq (b ^ 2) hb2
  rw [neg_sq, show b * -b = -b ^ 2 by ring] at s1
  rw [show b * b = b ^ 2 by ring] at s2
  rw [show (b ^ 2) ^ 2 = b ^ 4 by ring] at m1
  rw [s1, s2, ← m1]
  ring

/-- `(−b; −b)_∞·(b; b)_∞·(b⁴; b⁴)_∞ = (b²; b²)_∞³`. -/
theorem qPochhammerInf_neg_neg_base (hb : ‖b‖ < 1) :
    (-b; -b)_∞ * (b; b)_∞ * (b ^ 4; b ^ 4)_∞ = (b ^ 2; b ^ 2)_∞ ^ 3 := by
  have hnb : ‖-b‖ < 1 := by rwa [norm_neg]
  have hb2 : ‖b ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hb (by norm_num)
  have s1 := qPochhammerInf_split_sq (-b) hnb
  have s2 := qPochhammerInf_split_sq b hb
  have s3 := qPochhammerInf_split_sq (b ^ 2) hb2
  have m1 := qPochhammerInf_mul_neg_sq b hb2
  rw [neg_sq, show -b * -b = b ^ 2 by ring] at s1
  rw [show b * b = b ^ 2 by ring] at s2
  rw [show (b ^ 2) ^ 2 = b ^ 4 by ring, show b ^ 2 * b ^ 2 = b ^ 4 by ring] at s3
  rw [show (b ^ 2) ^ 2 = b ^ 4 by ring] at m1
  rw [s1, s2]
  calc (-b; b ^ 2)_∞ * (b ^ 2; b ^ 2)_∞ * ((b; b ^ 2)_∞ * (b ^ 2; b ^ 2)_∞) * (b ^ 4; b ^ 4)_∞
      = ((b; b ^ 2)_∞ * (-b; b ^ 2)_∞) * (b ^ 4; b ^ 4)_∞ * (b ^ 2; b ^ 2)_∞ ^ 2 := by ring
    _ = (b ^ 2; b ^ 2)_∞ ^ 3 := by rw [m1, ← s3]; ring

end QSeries.Analytic
