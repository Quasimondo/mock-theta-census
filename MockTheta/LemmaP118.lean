module

public import MockTheta.LemmaP120
import Mathlib.Tactic

/-!
# Lemma P118 of v144: the row `k + 1` of the finitized characters

`X_{L}(k + 1, s) = −Q^{s−k−1}(1 − Q^L)·X_{L−1}(1, k + 1 − s)` (`lemmaP118_X`), from Lemma P116 (b)
of v143 with `r = k + 1`, the reflection `X_L(−1, t) = −Q^{−t}X_L(1, t)` (`XX_neg_one`, a case of
Lemma P116 (a)) and Lemma P116 (d) `X_L(k, s) = Q^{(L−k+s)/2}X_L(1, k + 1 − s)` (`XX_top`).
-/

@[expose] public section

open Finset

namespace MockTheta.Paths

open MockTheta.RS

variable {F : Type*} [Field F]

/-- `X_L(−1, t) = −Q^{−t}·X_L(1, t)`: Lemma P116 (a) of v143 at `r = 1`, `s = t`
(`X_L(−1, t) = X_L(1, −t) = −Q^{−t}X_L(1, t)`). -/
lemma XX_neg_one (q : F) (hq : q ≠ 0) (k L : ℕ) (t : ℤ) :
    XX q k L (-1) t = -q ^ (-t) * XX q k L 1 t := by
  rw [XX, XX, mul_sum, show ((-1 : ℤ)).natAbs = (1 : ℤ).natAbs from rfl, ← sum_win_neg]
  refine sum_congr rfl fun j _ ↦ ?_
  have hA : xxA q k L (-1) t (-j) = q ^ (-t) * xxB q k L 1 t j := by
    rw [xxA, xxB, ← mul_assoc, ← zpow_add₀ hq, ← gbq_neg]
    congr 2 <;> ring
  have hB : xxB q k L (-1) t (-j) = q ^ (-t) * xxA q k L 1 t j := by
    rw [xxA, xxB, ← mul_assoc, ← zpow_add₀ hq, ← gbq_neg]
    congr 2 <;> ring
  rw [hA, hB]; ring

/-- The last identity of Lemma P116 (d) of v143: `X_L(k, s) = Q^{(L−k+s)/2}·X_L(1, k + 1 − s)` for
`1 ≤ s ≤ k`.

Scope: at `Q = t²` over any field (`t ≠ 0`), every `k`, `L`; `Q^{(L−k+s)/2} = t^{L−k+s}`. For
`L ≥ 1` from (b) with `r = k` and `r = 1` (`XX_succ`, `XX_zero_r`); for `L = 0` both sides are
`δ_{s,k}` (`XX_zero_L`). The whole of Lemma P116 is `lemmaP116` (`LemmaP116.lean`). -/
lemma XX_top (t : F) (ht : t ≠ 0) (k M : ℕ) (s : ℤ) (hs : 1 ≤ s ∧ s ≤ k) :
    XX (t ^ 2) k M k s = t ^ ((M : ℤ) - k + s) * XX (t ^ 2) k M 1 (k + 1 - s) := by
  cases M with
  | zero =>
    rw [XX_zero_L _ k _ _ (by omega) hs, XX_zero_L _ k _ _ (by omega) (by omega)]
    by_cases h : (k : ℤ) = s
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
        ite_eq_left_of_eq_true _ _ (eq_true (by omega : (1 : ℤ) = k + 1 - s))]
      rw [show ((0 : ℕ) : ℤ) - k + s = 0 by omega, zpow_zero, mul_one]
    · rw [ite_eq_right h, ite_eq_right (by omega : ¬(1 : ℤ) = k + 1 - s), mul_zero]
  | succ M =>
    rw [XX_succ t ht k M k s, XX_succ t ht k M 1 (k + 1 - s), show (k : ℤ) - k = 0 by ring,
      show (1 : ℤ) - 1 = 0 by ring, XX_zero_r,
      show (k : ℤ) + 1 - (k + 1 - s) = s by ring, show (k : ℤ) - 1 = k - 1 from rfl]
    push_cast
    ring_nf

/-- **Lemma P118** (v144), the identity of the finitized characters: for `L ≥ 1` and `1 ≤ s ≤ k`,
`X_L(k + 1, s) = −Q^{s−k−1}(1 − Q^L)·X_{L−1}(1, k + 1 − s)`.

Scope: at `Q = t²` over any field (`t ≠ 0`), every `k`, `L = M + 1`; no parity condition is needed
(for `L ≢ k + 1 − s` mod 2 both sides are `0`). The text's proof: Lemma P116 (b) with `r = k + 1`,
the case `X_{L−1}(−1, t) = −Q^{−t}X_{L−1}(1, t)` of P116 (a) (`XX_neg_one`) and P116 (d)
(`XX_top`). The consequences for the row sums are `frakN_top`, `frakN_k` (`Corollary23.lean`).

[formalises: v144 Lemma P118 (the identity for X_L of k+1 and s)] -/
theorem lemmaP118_X (t : F) (ht : t ≠ 0) (k M : ℕ) (s : ℤ) (hs : 1 ≤ s ∧ s ≤ k) :
    XX (t ^ 2) k (M + 1) (k + 1) s =
      -(t ^ 2) ^ (s - k - 1) * (1 - (t ^ 2) ^ (M + 1)) * XX (t ^ 2) k M 1 (k + 1 - s) := by
  rw [XX_succ t ht k M (k + 1) s, show (k : ℤ) - (k + 1) = -1 by ring,
    XX_neg_one _ (pow_ne_zero 2 ht), show (k : ℤ) + 1 - 1 = k by ring, XX_top t ht k M s hs,
    sq_zpow, sq_zpow, ← pow_mul, ← zpow_natCast t (2 * (M + 1))]
  have e1 : t ^ ((M : ℤ) + 1 - (k + 1) + s) * t ^ ((M : ℤ) - k + s) =
      t ^ (2 * (s - k - 1)) * t ^ (((2 * (M + 1) : ℕ) : ℤ)) := by
    rw [← zpow_add₀ ht, ← zpow_add₀ ht]; congr 1; push_cast; ring
  have e2 : t ^ (2 * -((k : ℤ) + 1 - s)) = t ^ (2 * (s - k - 1)) := by congr 1; ring
  rw [e2]
  linear_combination XX (t ^ 2) k M 1 (k + 1 - s) * e1

/-- `X_0(k + 1, s) = 0` for `1 ≤ s ≤ k`. -/
lemma XX_zero_top (q : F) (k : ℕ) (s : ℤ) (hs : 1 ≤ s ∧ s ≤ k) : XX q k 0 (k + 1) s = 0 := by
  refine sum_eq_zero fun j _ ↦ ?_
  simp only [xxA, xxB, gbq_zero]
  rw [ite_eq_right, ite_eq_right]
  · ring
  · intro h; rcases le_or_gt 0 j with hj | hj <;> nlinarith
  · intro h; rcases le_or_gt 0 j with hj | hj <;> nlinarith

/-- `X^{(1)}_L(1, 1) = δ_{L,0}` (Lemma P118 of v144, `k = 1`). -/
lemma XX_one_one (t : F) (ht : t ≠ 0) (L : ℕ) :
    XX (t ^ 2) 1 L 1 1 = if L = 0 then 1 else 0 := by
  cases L with
  | zero => rw [XX_zero_L _ 1 _ _ (by omega) (by omega)]; simp
  | succ L =>
    rw [XX_succ t ht, show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num, XX_zero_r, sub_self, XX_zero_r]
    simp

end MockTheta.Paths
