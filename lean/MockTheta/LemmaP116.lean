module

public import MockTheta.LemmaP118
import Mathlib.Tactic

/-!
# Lemma P116 of v143: the finitized characters `X_L(r, s)`

Parts (b) and (c) are `XX_succ`, `XX_zero_L` of `LemmaP120.lean`. Here: (a) the symmetries
(`XX_neg_r`, `XX_neg_s`, `XX_neg_neg`) and the zeros (`XX_zero_r`, `XX_zero_s`, `XX_k_succ_s`),
(d) (`XX_one_succ`, `XX_k_succ`, `XX_top`), (e) for `k = 2` (`XX_two_one`, `XX_two_two`), and
the whole lemma (`lemmaP116`).
-/

@[expose] public section

open Finset

namespace MockTheta.Paths

open MockTheta.RS

variable {F : Type*} [Field F]

/-- `X_L(−r, s) = −Q^{−rs}·X_L(r, s)` (with `X_L(−r, −s) = X_L(r, s)` and
`X_L(r, −s) = −Q^{−rs}X_L(r, s)` of Lemma P116 (a)). -/
lemma XX_neg_r (q : F) (hq : q ≠ 0) (k L : ℕ) (r s : ℤ) :
    XX q k L (-r) s = -q ^ (-(r * s)) * XX q k L r s := by
  rw [XX, XX, mul_sum, Int.natAbs_neg, ← sum_win_neg]
  refine sum_congr rfl fun j _ ↦ ?_
  have hA : xxA q k L (-r) s (-j) = q ^ (-(r * s)) * xxB q k L r s j := by
    rw [xxA, xxB, ← mul_assoc, ← zpow_add₀ hq, ← gbq_neg]
    congr 2 <;> ring
  have hB : xxB q k L (-r) s (-j) = q ^ (-(r * s)) * xxA q k L r s j := by
    rw [xxA, xxB, ← mul_assoc, ← zpow_add₀ hq, ← gbq_neg]
    congr 2 <;> ring
  rw [hA, hB]; ring

/-- `X_L(r, −s) = −Q^{−rs}·X_L(r, s)`, Lemma P116 (a). -/
lemma XX_neg_s (q : F) (hq : q ≠ 0) (k L : ℕ) (r s : ℤ) :
    XX q k L r (-s) = -q ^ (-(r * s)) * XX q k L r s := by
  rw [XX, XX, mul_sum, Int.natAbs_neg]
  refine sum_congr rfl fun j _ ↦ ?_
  have hA : xxA q k L r (-s) j = q ^ (-(r * s)) * xxB q k L r s j := by
    rw [xxA, xxB, ← mul_assoc, ← zpow_add₀ hq]
    congr 2; ring
  have hB : xxB q k L r (-s) j = q ^ (-(r * s)) * xxA q k L r s j := by
    rw [xxA, xxB, ← mul_assoc, ← zpow_add₀ hq]
    congr 2 <;> ring
  rw [hA, hB]; ring

/-- `X_L(−r, −s) = X_L(r, s)`, Lemma P116 (a). -/
lemma XX_neg_neg (q : F) (hq : q ≠ 0) (k L : ℕ) (r s : ℤ) :
    XX q k L (-r) (-s) = XX q k L r s := by
  rw [XX_neg_r q hq, XX_neg_s q hq, ← mul_assoc, neg_mul_neg, ← zpow_add₀ hq,
    show -(r * -s) + -(r * s) = 0 by ring, zpow_zero, one_mul]

/-- `X_L(r, 0) = 0`, Lemma P116 (a). -/
lemma XX_zero_s (q : F) (k L : ℕ) (r : ℤ) : XX q k L r 0 = 0 := by
  refine sum_eq_zero fun j _ ↦ ?_
  rw [sub_eq_zero, xxA, xxB]
  congr 2; ring

/-- `X_L(r, k + 1) = 0`, Lemma P116 (a). -/
lemma XX_k_succ_s (q : F) (k L : ℕ) (r : ℤ) : XX q k L r ((k : ℤ) + 1) = 0 := by
  set W := L + r.natAbs + ((k : ℤ) + 1).natAbs + 1
  rw [XX_win _ _ _ _ _ W (by omega), sum_sub_distrib, sub_eq_zero]
  set f := fun j ↦ xxB q k L r ((k : ℤ) + 1) j
  have hfar : ∀ j : ℤ, (W : ℤ) ≤ |j| → f j = 0 := fun j hj ↦
    (xx_far q k L r _ j (by simp only [W] at hj; push_cast at hj ⊢; omega)).2
  have e1 : ∑ j ∈ win W, xxA q k L r ((k : ℤ) + 1) j = ∑ j ∈ win W, f (-(-j) - 1) :=
    sum_congr rfl fun j _ ↦ by
      simp only [f, xxA, xxB]
      congr 2 <;> ring
  rw [e1, sum_win_neg (fun j ↦ f (-j - 1)) W,
    sum_win_negsub f W (hfar _ (by simp)) (hfar _ (by rw [abs_of_neg (by omega)]; omega))]

/-- `X_L(1, s) = X_{L−1}(k − 1, k + 1 − s)` for `L ≥ 1`, Lemma P116 (d). -/
lemma XX_one_succ (t : F) (ht : t ≠ 0) (k L : ℕ) (s : ℤ) :
    XX (t ^ 2) k (L + 1) 1 s = XX (t ^ 2) k L ((k : ℤ) - 1) ((k : ℤ) + 1 - s) := by
  rw [XX_succ t ht, sub_self, XX_zero_r, mul_zero, add_zero]

/-- `X_L(k, s) = Q^{(L−k+s)/2}·X_{L−1}(k − 1, s)` for `L ≥ 1`, Lemma P116 (d). -/
lemma XX_k_succ (t : F) (ht : t ≠ 0) (k L : ℕ) (s : ℤ) :
    XX (t ^ 2) k (L + 1) k s =
      t ^ (((L + 1 : ℕ) : ℤ) - k + s) * XX (t ^ 2) k L ((k : ℤ) - 1) s := by
  rw [XX_succ t ht, sub_self, XX_zero_r, zero_add]
  push_cast; ring_nf

/-- **Lemma P116 (e)** of v143, first half: for `k = 2`, `X_L(1, s) = 1` for `s = 1, 2` and
`L ≡ 1 − s` mod 2. -/
lemma XX_two_one (t : F) (ht : t ≠ 0) (L : ℕ) (s : ℤ) (hs : s = 1 ∨ s = 2)
    (hL : (2 : ℤ) ∣ (L : ℤ) + s - 1) : XX (t ^ 2) 2 L 1 s = 1 := by
  induction L generalizing s with
  | zero =>
    rw [XX_zero_L _ 2 _ _ (by omega) (by omega), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  | succ L ih =>
    rw [XX_one_succ t ht]
    norm_num
    exact ih (3 - s) (by omega)
      (by obtain ⟨d, hd⟩ := hL; exact ⟨d - s + 1, by push_cast at hd; omega⟩)

/-- **Lemma P116 (e)** of v143, second half: for `k = 2`, `X_L(2, s) = Q^{(L−2+s)/2}` for
`s = 1, 2` and `L ≡ 2 − s` mod 2 (at `Q = t²`). -/
lemma XX_two_two (t : F) (ht : t ≠ 0) (L : ℕ) (s : ℤ) (hs : s = 1 ∨ s = 2)
    (hL : (2 : ℤ) ∣ (L : ℤ) + s - 2) : XX (t ^ 2) 2 L 2 s = t ^ ((L : ℤ) - 2 + s) := by
  have h := XX_top t ht 2 L s (by omega)
  push_cast at h
  rw [h, XX_two_one t ht L (3 - s) (by omega)
    (by obtain ⟨d, hd⟩ := hL; exact ⟨d - s + 2, by omega⟩)]
  · ring_nf

/-- **Lemma P116** (v143), at `Q = t²`: for all integers `r, s` and every `L`,
(a) `X_L(−r, −s) = X_L(r, s)`, `X_L(r, −s) = −Q^{−rs}X_L(r, s)`, `X_L(0, s) = 0`, `X_L(r, 0) = 0`,
`X_L(r, k + 1) = 0`; (b) `X_L(r, s) = X_{L−1}(k − r, k + 1 − s) + Q^{(L−r+s)/2}X_{L−1}(r − 1, s)`
for `L ≥ 1`; (c) `X₀(r, s) = δ_{rs}` for `1 ≤ r, s ≤ k`; (d) for `L ≥ 1`,
`X_L(1, s) = X_{L−1}(k − 1, k + 1 − s)` and `X_L(k, s) = Q^{(L−k+s)/2}X_{L−1}(k − 1, s)
= Q^{(L−k+s)/2}X_L(1, k + 1 − s)` (the last for `1 ≤ s ≤ k`); (e) for `k = 2`, `X_L(1, s) = 1`
and `X_L(2, s) = Q^{(L−2+s)/2}` for `s = 1, 2` and `L` of the right parity.

Scope: over any field `F`, `Q = t²` with `t ≠ 0` (`Q^{n/2} = tⁿ`); every `k` (the text has
`k ≥ 1`). `X_L(r, s)` is `XX`, the sum of v143 over `|j| ≤ L + |r| + |s|`. (a), (b), (c) and the
first two identities of (d) need no parity condition; in the last one of (d), `L` and `s` are
arbitrary with `1 ≤ s ≤ k`; (e) under the parity condition of the text (`L ≡ r − s` mod 2).

[formalises: v143 Lemma P116] -/
theorem lemmaP116 (t : F) (ht : t ≠ 0) (k : ℕ) :
    (∀ (L : ℕ) (r s : ℤ), XX (t ^ 2) k L (-r) (-s) = XX (t ^ 2) k L r s ∧
      XX (t ^ 2) k L r (-s) = -(t ^ 2) ^ (-(r * s)) * XX (t ^ 2) k L r s ∧
      XX (t ^ 2) k L 0 s = 0 ∧ XX (t ^ 2) k L r 0 = 0 ∧ XX (t ^ 2) k L r ((k : ℤ) + 1) = 0) ∧
    (∀ (L : ℕ) (r s : ℤ), XX (t ^ 2) k (L + 1) r s = XX (t ^ 2) k L (k - r) (k + 1 - s) +
      t ^ ((L : ℤ) + 1 - r + s) * XX (t ^ 2) k L (r - 1) s) ∧
    (∀ r s : ℤ, 1 ≤ r ∧ r ≤ k → 1 ≤ s ∧ s ≤ k → XX (t ^ 2) k 0 r s = if r = s then 1 else 0) ∧
    (∀ (L : ℕ) (s : ℤ),
      XX (t ^ 2) k (L + 1) 1 s = XX (t ^ 2) k L ((k : ℤ) - 1) ((k : ℤ) + 1 - s) ∧
      XX (t ^ 2) k (L + 1) k s = t ^ (((L + 1 : ℕ) : ℤ) - k + s) * XX (t ^ 2) k L ((k : ℤ) - 1) s ∧
      (1 ≤ s ∧ s ≤ k →
        XX (t ^ 2) k (L + 1) k s = t ^ (((L + 1 : ℕ) : ℤ) - k + s) *
          XX (t ^ 2) k (L + 1) 1 ((k : ℤ) + 1 - s))) ∧
    (k = 2 → ∀ (L : ℕ) (s : ℤ), s = 1 ∨ s = 2 →
      ((2 : ℤ) ∣ (L : ℤ) + s - 1 → XX (t ^ 2) k L 1 s = 1) ∧
      ((2 : ℤ) ∣ (L : ℤ) + s - 2 → XX (t ^ 2) k L 2 s = t ^ ((L : ℤ) - 2 + s))) := by
  have hq : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  refine ⟨fun L r s ↦ ⟨XX_neg_neg _ hq k L r s, XX_neg_s _ hq k L r s, XX_zero_r _ k L s,
      XX_zero_s _ k L r, XX_k_succ_s _ k L r⟩, fun L r s ↦ XX_succ t ht k L r s,
    fun r s hr hs ↦ XX_zero_L _ k r s hr hs,
    fun L s ↦ ⟨XX_one_succ t ht k L s, XX_k_succ t ht k L s, fun hs ↦ XX_top t ht k (L + 1) s hs⟩,
    ?_⟩
  rintro rfl L s hs
  exact ⟨XX_two_one t ht L s hs, XX_two_two t ht L s hs⟩

end MockTheta.Paths
