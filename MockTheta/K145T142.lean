module

public import MockTheta.LemmaP116
import Mathlib.Tactic

/-!
# Theorem 142 (a) of v145: the finitized characters of `M(3, 4)` as `q`-Pochhammer symbols

From Lemma P116 (b), (c), (d) of v143 (`XX_succ`, `XX_zero_L`, `XX_one_succ`, `XX_top`), at
`Q = t²`, `r = Q^{1/2} = t`.
-/

open Finset MockTheta.RS
open scoped QTheory

@[expose] public section

namespace MockTheta.Paths

variable {F : Type*} [Field F]

lemma kf_X3_23 (t : F) (ht : t ≠ 0) (L : ℕ) :
    XX (t ^ 2) 3 (L + 1) 2 3 = XX (t ^ 2) 3 L 1 1 + t ^ (L + 2) * XX (t ^ 2) 3 L 1 3 := by
  rw [XX_succ t ht, show ((L : ℤ) + 1 - 2 + 3) = ((L + 2 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast]
  norm_num

lemma kf_X3_21 (t : F) (ht : t ≠ 0) (L : ℕ) :
    XX (t ^ 2) 3 (L + 1) 2 1 = XX (t ^ 2) 3 L 1 3 + t ^ L * XX (t ^ 2) 3 L 1 1 := by
  rw [XX_succ t ht, show ((L : ℤ) + 1 - 2 + 1) = ((L : ℕ) : ℤ) by ring,
    zpow_natCast]
  norm_num

lemma kf_X3_22 (t : F) (ht : t ≠ 0) (L : ℕ) :
    XX (t ^ 2) 3 (L + 1) 2 2 = XX (t ^ 2) 3 L 1 2 + t ^ (L + 1) * XX (t ^ 2) 3 L 1 2 := by
  rw [XX_succ t ht, show ((L : ℤ) + 1 - 2 + 2) = ((L + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast]
  norm_num

lemma kf_X3_1 (t : F) (ht : t ≠ 0) (L : ℕ) (s : ℤ) :
    XX (t ^ 2) 3 (L + 1) 1 s = XX (t ^ 2) 3 L 2 (3 + 1 - s) := by
  rw [XX_one_succ t ht]
  norm_num

lemma kf_X3_top (t : F) (ht : t ≠ 0) (L : ℕ) (s : ℤ) (hs : 1 ≤ s ∧ s ≤ 3) :
    XX (t ^ 2) 3 L 3 s = t ^ ((L : ℤ) - 3 + s) * XX (t ^ 2) 3 L 1 (3 + 1 - s) := by
  exact_mod_cast XX_top t ht 3 L s (by exact_mod_cast hs)

/-- The pair `(X_{2i}(1, 1), X_{2i}(1, 3))`: `X_{2i}(1, 1) + t·X_{2i}(1, 3) = (−t; Q)_i`. -/
lemma kf_X3_A (t : F) (ht : t ≠ 0) (i : ℕ) :
    XX (t ^ 2) 3 (2 * i) 1 1 + t * XX (t ^ 2) 3 (2 * i) 1 3 = (-t; t ^ 2)_i := by
  induction i with
  | zero =>
    rw [XX_zero_L _ 3 _ _ (by norm_num) (by norm_num), XX_zero_L _ 3 _ _ (by norm_num)
      (by norm_num)]
    simp
  | succ i ih =>
    have e1 : XX (t ^ 2) 3 (2 * (i + 1)) 1 1 =
        XX (t ^ 2) 3 (2 * i) 1 1 + t ^ (2 * i + 2) * XX (t ^ 2) 3 (2 * i) 1 3 := by
      rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, kf_X3_1 t ht, show (3 : ℤ) + 1 - 1 = 3 by
        norm_num, kf_X3_23 t ht]
    have e3 : XX (t ^ 2) 3 (2 * (i + 1)) 1 3 =
        XX (t ^ 2) 3 (2 * i) 1 3 + t ^ (2 * i) * XX (t ^ 2) 3 (2 * i) 1 1 := by
      rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, kf_X3_1 t ht, show (3 : ℤ) + 1 - 3 = 1 by
        norm_num, kf_X3_21 t ht]
    rw [e1, e3, qPochhammer_succ', ← ih, ← pow_mul]
    ring

/-- `X_{2i}(2, 2) = (−Q; Q)_i` for `k = 3`. -/
lemma kf_X3_B (t : F) (ht : t ≠ 0) (i : ℕ) : XX (t ^ 2) 3 (2 * i) 2 2 = (-t ^ 2; t ^ 2)_i := by
  induction i with
  | zero => rw [XX_zero_L _ 3 _ _ (by norm_num) (by norm_num)]; simp
  | succ i ih =>
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, kf_X3_22 t ht, kf_X3_1 t ht,
      show (3 : ℤ) + 1 - 2 = 2 by norm_num, qPochhammer_succ', ← ih, ← pow_mul]
    ring

/-- **Theorem 142 (a)** (v145): for `k = 3` and all `i ≥ 0`,
`X_{2i}(1, 1) + r·X_{2i}(1, 3) = (−r; Q)_i`, `X_{2i+1}(1, 2) = X_{2i}(2, 2) = (−Q; Q)_i`,
`X_{2i+1}(2, 3) + r·X_{2i+1}(2, 1) = (−r; Q)_{i+1}`,
`Q^{−i}X_{2i}(3, 3) + r·Q^{1−i}X_{2i}(3, 1) = (−r; Q)_i`, `X_{2i+1}(3, 2) = Qⁱ(−Q; Q)_i`.

Scope: over any field `F`, `Q = t²` with `t ≠ 0`, `r = Q^{1/2} = t` (the identities split into
integer and half-integer powers of `Q`, as in the proof of the text); `X_L(r, s)` is `XX`.
Proved from Lemma P116 of v143 as in the text.

[formalises: v145 Theorem 142 (a)] -/
theorem theorem142_a (t : F) (ht : t ≠ 0) (i : ℕ) :
    XX (t ^ 2) 3 (2 * i) 1 1 + t * XX (t ^ 2) 3 (2 * i) 1 3 = (-t; t ^ 2)_i ∧
    XX (t ^ 2) 3 (2 * i + 1) 1 2 = (-t ^ 2; t ^ 2)_i ∧
    XX (t ^ 2) 3 (2 * i) 2 2 = (-t ^ 2; t ^ 2)_i ∧
    XX (t ^ 2) 3 (2 * i + 1) 2 3 + t * XX (t ^ 2) 3 (2 * i + 1) 2 1 = (-t; t ^ 2)_(i + 1) ∧
    (t ^ 2) ^ (-(i : ℤ)) * XX (t ^ 2) 3 (2 * i) 3 3 +
      t * (t ^ 2) ^ (1 - (i : ℤ)) * XX (t ^ 2) 3 (2 * i) 3 1 = (-t; t ^ 2)_i ∧
    XX (t ^ 2) 3 (2 * i + 1) 3 2 = (t ^ 2) ^ i * (-t ^ 2; t ^ 2)_i := by
  have h12 : XX (t ^ 2) 3 (2 * i + 1) 1 2 = (-t ^ 2; t ^ 2)_i := by
    rw [kf_X3_1 t ht, show (3 : ℤ) + 1 - 2 = 2 by norm_num, kf_X3_B t ht i]
  have hA := kf_X3_A t ht i
  refine ⟨hA, h12, kf_X3_B t ht i, ?_, ?_, ?_⟩
  · rw [kf_X3_23 t ht, kf_X3_21 t ht, qPochhammer_succ', ← hA, ← pow_mul]
    ring
  · rw [kf_X3_top t ht _ 3 (by norm_num), kf_X3_top t ht _ 1 (by norm_num),
      show (3 : ℤ) + 1 - 3 = 1 by norm_num, show (3 : ℤ) + 1 - 1 = 3 by norm_num, ← hA]
    have h2 : (t ^ 2) ^ (-(i : ℤ)) * t ^ (((2 * i : ℕ) : ℤ) - 3 + 3) = 1 := by
      rw [sq_zpow, ← zpow_add₀ ht,
        show 2 * -(i : ℤ) + (((2 * i : ℕ) : ℤ) - 3 + 3) = 0 by push_cast; ring, zpow_zero]
    have h3 : t * (t ^ 2) ^ (1 - (i : ℤ)) * t ^ (((2 * i : ℕ) : ℤ) - 3 + 1) = t := by
      rw [sq_zpow, mul_assoc, ← zpow_add₀ ht,
        show 2 * (1 - (i : ℤ)) + (((2 * i : ℕ) : ℤ) - 3 + 1) = 0 by push_cast; ring, zpow_zero,
        mul_one]
    linear_combination XX (t ^ 2) 3 (2 * i) 1 1 * h2 + XX (t ^ 2) 3 (2 * i) 1 3 * h3
  · rw [kf_X3_top t ht _ 2 (by norm_num), show (3 : ℤ) + 1 - 2 = 2 by norm_num, h12,
      show ((2 * i + 1 : ℕ) : ℤ) - 3 + 2 = ((2 * i : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, pow_mul]

end MockTheta.Paths
