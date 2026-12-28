module

public import QSeries.Identities.PentagonalQBinomial
import Mathlib.Tactic

/-!
# Slater's Bailey pair `A(2)` relative to `a = q`

Over a field with `(q; q)_k ≠ 0` for all `k`: `βₙ = 1/(q²; q)_{2n}` and

`α_{3k} = q^{6k²+k}`, `α_{3k+1} = −q^{6k²+5k+1} − q^{6k²+7k+2}`, `α_{3k+2} = q^{6k²+11k+5}`

form a Bailey pair relative to `a = q` (`baileyPairA2`; L. J. Slater, Proc. LMS 54 (1952), A(2);
F. G. Garvan, arXiv:1907.04803, §3). Multiplied by `(q; q)_{2n+1}/(1 − q)` the defining relation
is the finite pentagonal identity `aSum_eq_one` with `N = 2n + 1`, regrouped over the blocks
`j = −2k`, `±(2k + 1)`, `2k + 2` (`r = 3k, 3k + 1, 3k + 2`).
-/

@[expose] public section

open Finset
open scoped QTheory

namespace QSeries.Identities.PentagonalQBinomial

/-- Regrouping a sum over `|j| ≤ 2K` in blocks `{−2k, 2k + 1, −2k − 1, 2k + 2}`. -/
lemma sum_Icc_blocksA2 {M : Type*} [AddCommMonoid M] (t : ℤ → M) (K : ℕ) :
    ∑ j ∈ Icc (-(2 * K : ℤ)) (2 * K), t j = t (-(2 * K)) +
      ∑ k ∈ range K, (t (-(2 * k)) + (t (2 * k + 1) + t (-(2 * k + 1))) + t (2 * k + 2)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hI : Icc (-(2 * ((K + 1 : ℕ) : ℤ))) (2 * ((K + 1 : ℕ) : ℤ)) =
        insert (-(2 * (K : ℤ) + 2)) (insert (-(2 * (K : ℤ) + 1)) (insert (2 * (K : ℤ) + 2)
          (insert (2 * (K : ℤ) + 1) (Icc (-(2 * (K : ℤ))) (2 * K))))) := by
      ext j; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [hI, sum_insert (by simp; omega), sum_insert (by simp; omega), sum_insert (by simp),
      sum_insert (by simp), ih, sum_range_succ]
    have e : -(2 * ((K + 1 : ℕ) : ℤ)) = -(2 * (K : ℤ) + 2) := by push_cast; ring
    rw [e]
    abel

section field

variable {F : Type*} [Field F] (q : F)

/-- The `α` of Slater's `A(2)` relative to `a = q`: `α_{3k} = q^{6k²+k}`,
`α_{3k+1} = −q^{6k²+5k+1} − q^{6k²+7k+2}`, `α_{3k+2} = q^{6k²+11k+5}`. -/
noncomputable def alphaA2 (r : ℕ) : F :=
  if r % 3 = 0 then q ^ (6 * (r / 3) ^ 2 + r / 3)
  else if r % 3 = 1 then
    -(q ^ (6 * (r / 3) ^ 2 + 5 * (r / 3) + 1) + q ^ (6 * (r / 3) ^ 2 + 7 * (r / 3) + 2))
  else q ^ (6 * (r / 3) ^ 2 + 11 * (r / 3) + 5)

/-- The terms `A(N)`/`(q; q)_N`. -/
lemma aTerm_div (N : ℕ) (j : ℤ) (m : ℕ) (hm : ((N : ℤ) + 1 - 3 * j) / 2 = m) (hmN : m ≤ N)
    (hq : ∀ k, (q; q)_k ≠ 0) :
    aTerm q N j / (q; q)_N = sg j * q ^ (pe j).toNat / ((q; q)_m * (q; q)_(N - m)) := by
  rw [aTerm, hm, gz_natCast q hmN hq]
  field_simp [hq N, hq m, hq (N - m)]

lemma aTerm_zero_lo (N : ℕ) (j : ℤ) (hm : ((N : ℤ) + 1 - 3 * j) / 2 < 0) : aTerm q N j = 0 := by
  rw [aTerm, gz_neg q hm]; simp

lemma aTerm_zero_hi (N : ℕ) (j : ℤ) (hm : (N : ℤ) < ((N : ℤ) + 1 - 3 * j) / 2) :
    aTerm q N j = 0 := by
  rw [aTerm, gz_gt q hm]; simp

/-- Pair `A(2)`, the block `j = −2k` (`r = 3k`). -/
lemma blockC0 (hq : ∀ k, (q; q)_k ≠ 0) (n k : ℕ) :
    aTerm q (2 * n + 1) (-(2 * (k : ℤ))) * (1 - q) / (q; q)_(2 * n + 1) =
    if 3 * k ≤ n then alphaA2 q (3 * k) * bInv (q; q)_(n - 3 * k) * bInv (q * q; q)_(n + 3 * k)
    else 0 := by
  split_ifs with h
  · have hm : ((((2 * n + 1 : ℕ) : ℤ) + 1 - 3 * (-(2 * (k : ℤ)))) / 2) =
        ((n + 3 * k + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [mul_div_right_comm, aTerm_div q _ _ _ hm (by omega) hq,
      pe_toNat_eq (e := 6 * k ^ 2 + k) (by push_cast; ring), sg_neg, sg_two_mul,
      show 2 * n + 1 - (n + 3 * k + 1) = n - 3 * k by omega]
    simp only [alphaA2, Nat.mul_mod_right, ite_true,
      Nat.mul_div_cancel_left k (by norm_num : 0 < 3)]
    rw [qpoch_succ_eq, binv_eq (hq _), binv_eq (qq_ne q hq _)]
    have := one_sub_ne q hq
    field_simp [hq (n - 3 * k), qq_ne q hq (n + 3 * k)]
  · rw [aTerm_zero_hi q _ _ (by push_cast; omega)]
    simp

/-- Pair `A(2)`, the block `j = ±(2k + 1)` (`r = 3k + 1`). -/
lemma blockC1 (hq : ∀ k, (q; q)_k ≠ 0) (n k : ℕ) :
    aTerm q (2 * n + 1) (2 * (k : ℤ) + 1) * (1 - q) / (q; q)_(2 * n + 1) +
      aTerm q (2 * n + 1) (-(2 * (k : ℤ) + 1)) * (1 - q) / (q; q)_(2 * n + 1) =
    if 3 * k + 1 ≤ n then
      alphaA2 q (3 * k + 1) * bInv (q; q)_(n - (3 * k + 1)) * bInv (q * q; q)_(n + (3 * k + 1))
    else 0 := by
  split_ifs with h
  · have hm1 : ((((2 * n + 1 : ℕ) : ℤ) + 1 - 3 * (2 * (k : ℤ) + 1)) / 2) =
        ((n - (3 * k + 1) : ℕ) : ℤ) := by push_cast [Nat.cast_sub h]; omega
    have hm2 : ((((2 * n + 1 : ℕ) : ℤ) + 1 - 3 * (-(2 * (k : ℤ) + 1))) / 2) =
        ((n + 3 * k + 2 : ℕ) : ℤ) := by push_cast; omega
    rw [mul_div_right_comm, mul_div_right_comm (aTerm q _ (-(2 * (k : ℤ) + 1))),
      aTerm_div q _ _ _ hm1 (by omega) hq, aTerm_div q _ _ _ hm2 (by omega) hq,
      pe_toNat_eq (e := 6 * k ^ 2 + 5 * k + 1) (by push_cast; ring),
      pe_toNat_eq (e := 6 * k ^ 2 + 7 * k + 2) (by push_cast; ring), sg_neg,
      sg_two_mul_add_one,
      show 2 * n + 1 - (n - (3 * k + 1)) = n + (3 * k + 1) + 1 by omega,
      show 2 * n + 1 - (n + 3 * k + 2) = n - (3 * k + 1) by omega,
      show n + 3 * k + 2 = n + (3 * k + 1) + 1 by omega]
    simp only [alphaA2, show (3 * k + 1) % 3 = 1 by omega, show (3 * k + 1) / 3 = k by omega,
      show (1 : ℕ) ≠ 0 by norm_num, ite_false, ite_true]
    rw [qpoch_succ_eq, binv_eq (hq _), binv_eq (qq_ne q hq _)]
    have := one_sub_ne q hq
    field_simp [hq (n - (3 * k + 1)), qq_ne q hq (n + (3 * k + 1))]
    ring
  · rw [aTerm_zero_lo q _ _ (by push_cast; omega), aTerm_zero_hi q _ _ (by push_cast; omega)]
    simp

/-- Pair `A(2)`, the block `j = 2k + 2` (`r = 3k + 2`). -/
lemma blockC2 (hq : ∀ k, (q; q)_k ≠ 0) (n k : ℕ) :
    aTerm q (2 * n + 1) (2 * (k : ℤ) + 2) * (1 - q) / (q; q)_(2 * n + 1) =
    if 3 * k + 2 ≤ n then
      alphaA2 q (3 * k + 2) * bInv (q; q)_(n - (3 * k + 2)) * bInv (q * q; q)_(n + (3 * k + 2))
    else 0 := by
  split_ifs with h
  · have hm : ((((2 * n + 1 : ℕ) : ℤ) + 1 - 3 * (2 * (k : ℤ) + 2)) / 2) =
        ((n - (3 * k + 2) : ℕ) : ℤ) := by push_cast [Nat.cast_sub h]; omega
    rw [mul_div_right_comm, aTerm_div q _ _ _ hm (by omega) hq,
      pe_toNat_eq (e := 6 * k ^ 2 + 11 * k + 5) (by push_cast; ring),
      show 2 * (k : ℤ) + 2 = 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring, sg_two_mul,
      show 2 * n + 1 - (n - (3 * k + 2)) = n + (3 * k + 2) + 1 by omega]
    simp only [alphaA2, show (3 * k + 2) % 3 = 2 by omega, show (3 * k + 2) / 3 = k by omega,
      show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ite_false]
    rw [qpoch_succ_eq, binv_eq (hq _), binv_eq (qq_ne q hq _)]
    have := one_sub_ne q hq
    field_simp [hq (n - (3 * k + 2)), qq_ne q hq (n + (3 * k + 2))]
  · rw [aTerm_zero_lo q _ _ (by push_cast; omega)]
    simp

/-- **Slater's Bailey pair `A(2)` relative to `a = q`**: `βₙ = 1/(q²; q)_{2n}` with `alphaA2`. -/
theorem baileyPairA2 (hq : ∀ k, (q; q)_k ≠ 0) :
    Bailey.IsBaileyPair q q (alphaA2 q) (fun n ↦ 1 / (q * q; q)_(2 * n)) := by
  intro n
  have hS := aSum_eq_one q (2 * n + 1) (2 * (n + 1)) (by omega)
  have hL : (1 : F) / (q * q; q)_(2 * n) =
      ∑ j ∈ Icc (-((2 * (n + 1) : ℕ) : ℤ)) ((2 * (n + 1) : ℕ) : ℤ),
        aTerm q (2 * n + 1) j * (1 - q) / (q; q)_(2 * n + 1) := by
    rw [← sum_div, ← sum_mul, hS, one_mul, qpoch_succ_eq]
    have := one_sub_ne q hq
    field_simp [qq_ne q hq (2 * n)]
  dsimp only
  rw [hL, show ((2 * (n + 1) : ℕ) : ℤ) = 2 * ((n + 1 : ℕ) : ℤ) by push_cast; ring,
    sum_Icc_blocksA2, aTerm_zero_hi q _ _ (by push_cast; omega), zero_mul, zero_div, zero_add]
  rw [← sum_range_ite_le (fun r ↦ alphaA2 q r * bInv (q; q)_(n - r) * bInv (q * q; q)_(n + r))
    (show n + 1 ≤ 3 * (n + 1) by omega), sum_range_three_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [blockC0 q hq, blockC1 q hq, blockC2 q hq]

end field

end QSeries.Identities.PentagonalQBinomial
