module

public import QSeries.AppellLerch.JThetaDissect
import Mathlib.Tactic

/-!
# Even and odd parts of `j(z; q)` in `z`

For `0 < |q| < 1`, `z ≠ 0` (the case `m = 2` of `jTheta_dissect`):

* `jTheta_add_neg`: `j(z; q) + j(−z; q) = 2j(−qz²; q⁴)`;
* `jTheta_sub_neg`: `j(z; q) − j(−z; q) = −2z·j(−q³z²; q⁴)`.
-/

@[expose] public section

namespace QSeries.AppellLerch

open Finset QSeries.Identities

noncomputable section

variable {q z : ℂ}

lemma jTheta_parity_split (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    jTheta q z = jTheta (q ^ 4) (-q * z ^ 2) - z * jTheta (q ^ 4) (-q ^ 3 * z ^ 2) := by
  rw [jTheta_dissect hq0 hq hz (m := 2) (by norm_num)]
  simp only [jDissectTerm, show (2 : ℤ).toNat = 2 by rfl, sum_range_succ, sum_range_zero]
  have c0 : zChoose2 0 = 0 := by decide
  have c1 : zChoose2 1 = 0 := by decide
  have c2 : zChoose2 2 = 1 := by decide
  push_cast
  rw [c0, c1, c2]
  norm_num
  ring_nf

/-- `j(z; q) + j(−z; q) = 2j(−qz²; q⁴)`. -/
theorem jTheta_add_neg (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    jTheta q z + jTheta q (-z) = 2 * jTheta (q ^ 4) (-q * z ^ 2) := by
  rw [jTheta_parity_split hq0 hq hz, jTheta_parity_split hq0 hq (neg_ne_zero.mpr hz), neg_sq]
  ring

/-- `j(z; q) − j(−z; q) = −2z·j(−q³z²; q⁴)`. -/
theorem jTheta_sub_neg (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    jTheta q z - jTheta q (-z) = -2 * z * jTheta (q ^ 4) (-q ^ 3 * z ^ 2) := by
  rw [jTheta_parity_split hq0 hq hz, jTheta_parity_split hq0 hq (neg_ne_zero.mpr hz), neg_sq]
  ring

end

end QSeries.AppellLerch
