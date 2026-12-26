module

public import RogersRamanujan.NumberTheory.QTheory.Bailey
public import RogersRamanujan.NumberTheory.QTheory.Basic
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Tactic

/-!
# Finite pentagonal q-binomial identities and two Slater Bailey pairs

Over any commutative ring, with the Gaussian binomial `[N; m]_q` extended by `0` to integers
`m < 0` (`gz`) and the pentagonal exponents `j(3j − 1)/2` (`pe`):

* `aSum_eq_one`: `Σ_{j∈ℤ} (−1)ʲ q^{j(3j−1)/2} [N; ⌊(N + 1 − 3j)/2⌋]_q = 1` for all `N ≥ 0`;
* `sSum_eq`: `Σ_{j∈ℤ} (−1)ʲ q^{j(3j−1)/2} [N; m(N, j)]_q = 1 − q^N` for all `N ≥ 1`, with
  `m(N, j) = (N − 3j − 1)/2` for `N − 3j` odd and `(N − 3j)/2 + 1` for `N − 3j` even;

both by the two q-Pascal rules and a telescoping of the remainders (the sums over `j ∈ ℤ` are
written over `|j| ≤ L` for any `L ≥ N + 1`; all other terms vanish). Over a field with
`(q; q)_k ≠ 0` for all `k`, dividing by `(q; q)_N` and pairing the terms gives Slater's Bailey
pairs relative to `a = q` with `βₙ = 1/(q; q)_{2n}` (`baileyPairA`) and relative to `a = q²` with
`βₙ = (1 − q)/(q; q)_{2n+1}` (`baileyPairB`).
-/

@[expose] public section

open Finset
open scoped QTheory

namespace QSeries.Identities.PentagonalQBinomial

section ring

variable {R : Type*} [CommRing R] (q : R)

/-- The Gaussian binomial `[N; m]_q` for an integer `m`, `0` for `m < 0` (and for `m > N`). -/
noncomputable def gz (N : ℕ) (m : ℤ) : R := if m < 0 then 0 else qChoose q N m.toNat

lemma gz_neg {N : ℕ} {m : ℤ} (hm : m < 0) : gz q N m = 0 := by simp [gz, hm]

lemma gz_of_nonneg {N : ℕ} {m : ℤ} (hm : 0 ≤ m) : gz q N m = qChoose q N m.toNat := by
  simp [gz, not_lt.2 hm]

lemma gz_gt {N : ℕ} {m : ℤ} (hm : (N : ℤ) < m) : gz q N m = 0 := by
  rw [gz_of_nonneg q (by omega)]
  exact qChoose_eq_zero_of_lt (by omega)

lemma gz_zero_right (N : ℕ) : gz q N 0 = 1 := by simp [gz]

/-- q-Pascal: `[n + 1; m] = [n; m − 1] + q^m [n; m]`. -/
lemma gz_pascal1 (n : ℕ) (m : ℤ) :
    gz q (n + 1) m = gz q n (m - 1) + q ^ m.toNat * gz q n m := by
  rcases lt_trichotomy m 0 with h | rfl | h
  · simp [gz_neg q h, gz_neg q (show m - 1 < 0 by omega)]
  · simp [gz_zero_right, gz_neg q (show (-1 : ℤ) < 0 by norm_num)]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨(m - 1).toNat, by omega⟩
    rw [gz_of_nonneg q (by omega), gz_of_nonneg q (by omega), gz_of_nonneg q (by omega)]
    simp only [show ((k : ℤ) + 1).toNat = k + 1 by omega, show ((k : ℤ) + 1 - 1).toNat = k by omega]
    exact qChoose_succ_succ

/-- q-Pascal: `[n + 1; m] = [n; m] + q^{n+1−m} [n; m − 1]`. -/
lemma gz_pascal2 (n : ℕ) (m : ℤ) :
    gz q (n + 1) m = gz q n m + q ^ ((n : ℤ) + 1 - m).toNat * gz q n (m - 1) := by
  rcases lt_trichotomy m 0 with h | rfl | h
  · simp [gz_neg q h, gz_neg q (show m - 1 < 0 by omega)]
  · simp [gz_zero_right, gz_neg q (show (-1 : ℤ) < 0 by norm_num)]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨(m - 1).toNat, by omega⟩
    rw [gz_of_nonneg q (by omega), gz_of_nonneg q (by omega), gz_of_nonneg q (by omega)]
    simp only [show ((k : ℤ) + 1).toNat = k + 1 by omega, show ((k : ℤ) + 1 - 1).toNat = k by omega,
      show ((n : ℤ) + 1 - (k + 1)).toNat = n - k by omega]
    rw [qChoose_succ_succ']
    ring

/-- `(1 − q^{n+1})[n; k] = (1 − q^{n+1−k})[n + 1; k]`. -/
lemma gz_mul_one_sub (n : ℕ) (k : ℤ) :
    (1 - q ^ (n + 1)) * gz q n k = (1 - q ^ ((n : ℤ) + 1 - k).toNat) * gz q (n + 1) k := by
  rcases lt_or_ge k 0 with h | h
  · simp [gz_neg q h]
  rcases lt_or_ge ((n : ℤ) + 1) k with h' | h'
  · rw [gz_gt q (show (n : ℤ) < k by omega),
      gz_gt q (show ((n + 1 : ℕ) : ℤ) < k by push_cast; omega)]
    simp
  have h1 := gz_pascal1 q n k
  have h2 := gz_pascal2 q n k
  have he : q ^ ((n : ℤ) + 1 - k).toNat * q ^ k.toNat = q ^ (n + 1) := by
    rw [← pow_add]; congr 1; omega
  linear_combination q ^ ((n : ℤ) + 1 - k).toNat * h1 - h2 + gz q n k * he

/-- `(1 − q^{n+1})[n; k] = (1 − q^{k+1})[n + 1; k + 1]`. -/
lemma gz_mul_one_sub' (n : ℕ) (k : ℤ) :
    (1 - q ^ (n + 1)) * gz q n k = (1 - q ^ (k + 1).toNat) * gz q (n + 1) (k + 1) := by
  rcases lt_or_ge k 0 with h | h
  · rw [gz_neg q h]
    rcases lt_or_ge (k + 1) 0 with h1 | h1
    · simp [gz_neg q h1]
    · simp [show (k + 1).toNat = 0 by omega]
  rcases lt_or_ge (n : ℤ) k with h' | h'
  · rw [gz_gt q h', gz_gt q (show ((n + 1 : ℕ) : ℤ) < k + 1 by push_cast; omega)]
    simp
  have h1 := gz_pascal1 q n (k + 1)
  have h2 := gz_pascal2 q n (k + 1)
  simp only [add_sub_cancel_right] at h1 h2
  have he : q ^ (k + 1).toNat * q ^ ((n : ℤ) + 1 - (k + 1)).toNat = q ^ (n + 1) := by
    rw [← pow_add]; congr 1; omega
  linear_combination q ^ (k + 1).toNat * h2 - h1 + gz q n k * he

/-- The pentagonal exponent `j(3j − 1)/2`. -/
def pe (j : ℤ) : ℤ := j * (3 * j - 1) / 2

lemma pe_nonneg (j : ℤ) : 0 ≤ pe j :=
  Int.ediv_nonneg (by rcases le_or_gt j 0 with h | h <;> nlinarith) (by norm_num)

lemma pe_succ (j : ℤ) : pe (j + 1) = pe j + 3 * j + 1 := by
  unfold pe
  rw [show (j + 1) * (3 * (j + 1) - 1) = j * (3 * j - 1) + (3 * j + 1) * 2 by ring,
    Int.add_mul_ediv_right _ _ (by norm_num)]
  ring

lemma pow_toNat_mul {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q ^ a.toNat * q ^ b.toNat = q ^ (a + b).toNat := by
  rw [← pow_add]; congr 1; omega

/-- The sign `(−1)ʲ`. -/
noncomputable def sg (j : ℤ) : R := ((j.negOnePow : ℤˣ) : ℤ)

lemma sg_succ (j : ℤ) : sg (R := R) (j + 1) = -sg j := by
  simp [sg, Int.negOnePow_succ]

lemma sg_zero : sg (R := R) 0 = 1 := by simp [sg]

/-- The terms of `A(N)`: `(−1)ʲ q^{j(3j−1)/2} [N; ⌊(N + 1 − 3j)/2⌋]`. -/
noncomputable def aTerm (N : ℕ) (j : ℤ) : R :=
  sg j * q ^ (pe j).toNat * gz q N (((N : ℤ) + 1 - 3 * j) / 2)

/-- The index `m(N, j)`. -/
def sIdx (N : ℕ) (j : ℤ) : ℤ :=
  if ((N : ℤ) - 3 * j) % 2 = 1 then ((N : ℤ) - 3 * j - 1) / 2 else ((N : ℤ) - 3 * j) / 2 + 1

/-- The terms of `S(N)`: `(−1)ʲ q^{j(3j−1)/2} [N; m(N, j)]`. -/
noncomputable def sTerm (N : ℕ) (j : ℤ) : R := sg j * q ^ (pe j).toNat * gz q N (sIdx N j)

/-- Sums over `ℤ`-intervals as sums over `range`. -/
lemma sum_Icc_eq_sum_range {M : Type*} [AddCommMonoid M] (t : ℤ → M) (a : ℤ) (n : ℕ) :
    ∑ j ∈ Icc a (a + n - 1), t j = ∑ i ∈ range n, t (a + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hI : Icc a (a + ((n + 1 : ℕ) : ℤ) - 1) = insert (a + n - 1 + 1) (Icc a (a + n - 1)) := by
      rw [insert_Icc_right_eq_Icc_add_one (by omega)]; congr 1; push_cast; ring
    rw [sum_range_succ, ← ih, hI, sum_insert (by simp), add_comm]
    congr 2; ring

lemma sum_Icc_sym {M : Type*} [AddCommMonoid M] (t : ℤ → M) (L : ℕ) :
    ∑ j ∈ Icc (-(L : ℤ)) L, t j = ∑ i ∈ range (2 * L + 1), t (-(L : ℤ) + i) := by
  rw [← sum_Icc_eq_sum_range]; congr 2; push_cast; ring

/-- Telescoping over `|j| ≤ L`. -/
lemma sum_Icc_sub {M : Type*} [AddCommGroup M] (f : ℤ → M) (L : ℕ) :
    ∑ j ∈ Icc (-(L : ℤ)) L, (f j - f (j - 1)) = f L - f (-(L : ℤ) - 1) := by
  rw [sum_Icc_sym]
  have := sum_range_sub (fun i : ℕ ↦ f (-(L : ℤ) + i - 1)) (2 * L + 1)
  convert this using 2
  · congr 1; push_cast; ring_nf
  · push_cast; congr 1; ring
  · simp

/-- **`A(N) = 1`** for every `N ≥ 0` (the sum over `|j| ≤ L` for any `L ≥ N + 1`). -/
theorem aSum_eq_one (N L : ℕ) (hL : N + 1 ≤ L) :
    ∑ j ∈ Icc (-(L : ℤ)) L, aTerm q N j = 1 := by
  induction N generalizing L with
  | zero =>
    rw [sum_eq_single 0]
    · simp [aTerm, sg_zero, pe, gz_zero_right]
    · intro j _ hj
      unfold aTerm
      rcases lt_or_gt_of_ne hj with h | h
      · rw [gz_gt q (by omega)]; simp
      · rw [gz_neg q (by omega)]; simp
    · intro h; simp at h
  | succ n ih =>
    -- the remainders
    set F : ℤ → R := fun j ↦ if ((n : ℤ) + 1 - 3 * j) % 2 = 0 then
      sg j * q ^ (pe j + ((n : ℤ) + 1) - ((n : ℤ) + 1 - 3 * j) / 2).toNat *
        gz q n (((n : ℤ) + 1 - 3 * j) / 2 - 1) else 0 with hF
    have key : ∀ j, aTerm q (n + 1) j = aTerm q n j + (F j - F (j - 1)) := by
      intro j
      have hpe := pe_succ (j - 1)
      have hp0 := pe_nonneg j
      have hp1 := pe_nonneg (j - 1)
      simp only [sub_add_cancel] at hpe
      rcases Int.emod_two_eq_zero_or_one ((n : ℤ) + 1 - 3 * j) with he | ho
      · -- `n + 1 − 3j = 2u`
        have hF1 : F (j - 1) = 0 := by
          simp only [hF]; rw [ite_eq_right (by omega)]
        rw [hF1, sub_zero]
        simp only [hF, ite_eq_left he, aTerm]
        set u := ((n : ℤ) + 1 - 3 * j) / 2 with hu
        rw [show ((((n + 1 : ℕ) : ℤ) + 1 - 3 * j) / 2) = u by push_cast; omega, gz_pascal2]
        rcases lt_or_ge (n : ℤ) (u - 1) with hb | hb
        · rw [gz_gt q hb]; ring
        rw [show pe j + ((n : ℤ) + 1) - u = pe j + ((n : ℤ) + 1 - u) by ring,
          ← pow_toNat_mul q hp0 (show 0 ≤ (n : ℤ) + 1 - u by omega)]
        ring
      · -- `n + 1 − 3j = 2u + 1`
        have hF0 : F j = 0 := by
          simp only [hF]; rw [ite_eq_right (by omega)]
        rw [hF0, zero_sub]
        simp only [hF, ite_eq_left (show ((n : ℤ) + 1 - 3 * (j - 1)) % 2 = 0 by omega), aTerm]
        set u := ((n : ℤ) + 1 - 3 * j) / 2 with hu
        rw [show ((((n + 1 : ℕ) : ℤ) + 1 - 3 * j) / 2) = u + 1 by push_cast; omega, gz_pascal1,
          add_sub_cancel_right, show ((n : ℤ) + 1 - 3 * (j - 1)) / 2 - 1 = u + 1 by omega]
        have hs : sg (R := R) j = -sg (j - 1) := by
          rw [← sg_succ, sub_add_cancel]
        rcases lt_or_ge (u + 1) 0 with hb | hb
        · rw [gz_neg q hb]; ring
        rw [show pe (j - 1) + ((n : ℤ) + 1) - ((n : ℤ) + 1 - 3 * (j - 1)) / 2 = pe j + (u + 1) by
            omega, ← pow_toNat_mul q hp0 hb, hs]
        ring
    rw [sum_congr rfl fun j _ ↦ key j, sum_add_distrib, ih L (by omega), sum_Icc_sub]
    have h1 : F L = 0 := by
      simp only [hF]; split_ifs
      · rw [gz_neg q (by omega)]; simp
      · rfl
    have h2 : F (-(L : ℤ) - 1) = 0 := by
      simp only [hF]; split_ifs
      · rw [gz_gt q (by omega)]; simp
      · rfl
    rw [h1, h2]; simp

/-- **`S(N) = 1 − q^N`** for every `N ≥ 1` (the sum over `|j| ≤ L` for any `L ≥ N + 1`). -/
theorem sSum_eq (N L : ℕ) (hN : 1 ≤ N) (hL : N + 1 ≤ L) :
    ∑ j ∈ Icc (-(L : ℤ)) L, sTerm q N j = 1 - q ^ N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set f : ℤ → R := fun j ↦ if ((n : ℤ) + 1 - 3 * j) % 2 = 0 then
      sg j * q ^ (pe j + ((n : ℤ) + 1 - 3 * j) / 2 + 1).toNat *
        gz q (n + 1) (((n : ℤ) + 1 - 3 * j) / 2 + 1) else 0 with hf
  have key : ∀ j, sTerm q (n + 1) j = (1 - q ^ (n + 1)) * aTerm q n j + (f j - f (j + 1)) := by
    intro j
    have hpe := pe_succ j
    have hp0 := pe_nonneg j
    rcases Int.emod_two_eq_zero_or_one ((n : ℤ) + 1 - 3 * j) with he | ho
    · have hf1 : f (j + 1) = 0 := by
        simp only [hf]; rw [ite_eq_right (by omega)]
      rw [hf1, sub_zero]
      simp only [hf, ite_eq_left he, sTerm, aTerm, sIdx]
      push_cast
      rw [ite_eq_right (by omega)]
      set u := ((n : ℤ) + 1 - 3 * j) / 2 with hu
      have hD := gz_mul_one_sub' q n u
      rcases lt_or_ge (u + 1) 0 with hb | hb
      · rw [gz_neg q hb] at hD ⊢; rw [gz_neg q (by omega)]; ring
      rw [show pe j + u + 1 = pe j + (u + 1) by ring, ← pow_toNat_mul q hp0 hb]
      linear_combination (-(sg j * q ^ (pe j).toNat)) * hD
    · have hf0 : f j = 0 := by
        simp only [hf]; rw [ite_eq_right (by omega)]
      rw [hf0, zero_sub]
      simp only [hf, ite_eq_left (show ((n : ℤ) + 1 - 3 * (j + 1)) % 2 = 0 by omega), sTerm, aTerm,
        sIdx]
      push_cast
      rw [ite_eq_left (by omega)]
      set u := ((n : ℤ) + 1 - 3 * j) / 2 with hu
      rw [show ((n : ℤ) + 1 - 3 * j - 1) / 2 = u by omega,
        show ((n : ℤ) + 1 - 3 * (j + 1)) / 2 + 1 = u by omega, sg_succ]
      have hD := gz_mul_one_sub q n u
      rcases lt_or_ge ((n : ℤ) + 1) u with hb | hb
      · rw [gz_gt q (show (n : ℤ) < u by omega)] at hD ⊢
        rw [gz_gt q (show ((n + 1 : ℕ) : ℤ) < u by push_cast; omega)]; ring
      rw [show pe (j + 1) + ((n : ℤ) + 1 - 3 * (j + 1)) / 2 + 1 = pe j + ((n : ℤ) + 1 - u) by
        omega, ← pow_toNat_mul q hp0 (by omega)]
      linear_combination (-(sg j * q ^ (pe j).toNat)) * hD
  rw [sum_congr rfl fun j _ ↦ key j, sum_add_distrib, ← mul_sum, aSum_eq_one q n L (by omega)]
  have ht := sum_Icc_sub (fun j ↦ -f (j + 1)) L
  simp only [sub_add_cancel, sub_neg_eq_add, neg_add_eq_sub] at ht
  rw [ht]
  have h1 : f (L + 1) = 0 := by
    simp only [hf]; split_ifs
    · rw [gz_neg q (by omega)]; simp
    · rfl
  have h2 : f (-(L : ℤ)) = 0 := by
    simp only [hf]; split_ifs
    · rw [gz_gt q (by push_cast; omega)]; simp
    · rfl
  rw [h1, h2]; simp

/-- Regrouping a sum over `|j| ≤ 2K` in blocks `{2k, 2k + 1, −2k − 1, −2k − 2}`. -/
lemma sum_Icc_blocks {M : Type*} [AddCommMonoid M] (t : ℤ → M) (K : ℕ) :
    ∑ j ∈ Icc (-(2 * K : ℤ)) (2 * K), t j = t (2 * K) +
      ∑ k ∈ range K, (t (2 * k) + t (2 * k + 1) + t (-(2 * k + 1)) + t (-(2 * k + 2))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hI : Icc (-(2 * ((K + 1 : ℕ) : ℤ))) (2 * ((K + 1 : ℕ) : ℤ)) =
        insert (-(2 * (K : ℤ) + 2)) (insert (-(2 * (K : ℤ) + 1)) (insert (2 * (K : ℤ) + 2)
          (insert (2 * (K : ℤ) + 1) (Icc (-(2 * (K : ℤ))) (2 * K))))) := by
      ext j; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [hI, sum_insert (by simp; omega), sum_insert (by simp; omega), sum_insert (by simp),
      sum_insert (by simp), ih, sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    abel

/-- Reflection `j ↦ −j` of a symmetric sum. -/
lemma sum_Icc_neg {M : Type*} [AddCommMonoid M] (t : ℤ → M) (L : ℤ) :
    ∑ j ∈ Icc (-L) L, t (-j) = ∑ j ∈ Icc (-L) L, t j := by
  refine sum_nbij' (fun j ↦ -j) (fun j ↦ -j) ?_ ?_ ?_ ?_ ?_ <;> intro j <;>
    simp (config := { contextual := true }) [and_comm, neg_le]

/-- Sums over `range (3K)` in blocks of three. -/
lemma sum_range_three_mul {M : Type*} [AddCommMonoid M] (P : ℕ → M) (K : ℕ) :
    ∑ r ∈ range (3 * K), P r = ∑ k ∈ range K, (P (3 * k) + P (3 * k + 1) + P (3 * k + 2)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 3 * (K + 1) = 3 * K + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    abel

end ring

section field

variable {F : Type*} [Field F] (q : F)

lemma binv_eq {x : F} (hx : x ≠ 0) : bInv x = x⁻¹ :=
  bInv_eq_of_mul_eq_one (mul_inv_cancel₀ hx)

/-- `[N; m]_q = (q; q)_N/((q; q)_m (q; q)_{N−m})` for `m ≤ N` (as `ℕ`). -/
lemma gz_natCast {N m : ℕ} (hm : m ≤ N) (hq : ∀ k, (q; q)_k ≠ 0) :
    gz q N (m : ℤ) = (q; q)_N / ((q; q)_m * (q; q)_(N - m)) := by
  rw [gz_of_nonneg q (by omega), Int.toNat_natCast, eq_div_iff (mul_ne_zero (hq _) (hq _)),
    ← mul_assoc]
  exact qChoose_mul_qPochhammer_mul_qPochhammer hm

/-- The `α` of Slater's pair relative to `a = q`: `α_{3k} = q^{6k²−k}(1 − q^{6k+1})/(1 − q)`,
`α_{3k+1} = 0`, `α_{3k+2} = −q^{6k²+7k+2}(1 − q^{6k+5})/(1 − q)`. -/
noncomputable def alphaA (r : ℕ) : F :=
  if r % 3 = 0 then q ^ (6 * (r / 3) ^ 2 - r / 3) * (1 - q ^ (6 * (r / 3) + 1)) / (1 - q)
  else if r % 3 = 1 then 0
  else -(q ^ (6 * (r / 3) ^ 2 + 7 * (r / 3) + 2) * (1 - q ^ (6 * (r / 3) + 5)) / (1 - q))

/-- The `α` of Slater's pair relative to `a = q²`: `α_{3k} = q^{6k²+k}(1 − q^{6k+2})/(1 − q²)`,
`α_{3k+1} = −q^{6k²+5k+1}(1 − q^{6k+4})/(1 − q²)`, `α_{3k+2} = 0`. -/
noncomputable def alphaB (r : ℕ) : F :=
  if r % 3 = 0 then q ^ (6 * (r / 3) ^ 2 + r / 3) * (1 - q ^ (6 * (r / 3) + 2)) / (1 - q ^ 2)
  else if r % 3 = 1 then
    -(q ^ (6 * (r / 3) ^ 2 + 5 * (r / 3) + 1) * (1 - q ^ (6 * (r / 3) + 4)) / (1 - q ^ 2))
  else 0

lemma pe_toNat_eq {j : ℤ} {e : ℕ} (h : 2 * (e : ℤ) = j * (3 * j - 1)) : (pe j).toNat = e := by
  unfold pe; rw [← h, Int.mul_ediv_cancel_left _ (by norm_num), Int.toNat_natCast]

lemma sg_two_mul (k : ℕ) : sg (R := F) (2 * k) = 1 := by
  simp [sg, Int.negOnePow_two_mul]

lemma sg_two_mul_add_one (k : ℕ) : sg (R := F) (2 * k + 1) = -1 := by
  rw [sg_succ, sg_two_mul]

lemma sg_neg (j : ℤ) : sg (R := F) (-j) = sg j := by simp [sg, Int.negOnePow_neg]

lemma qpoch_succ_eq (m : ℕ) :
    (q; q)_(m + 1) = (1 - q) * (q * q; q)_m := qPochhammer_succ

lemma qpoch_two_eq (m : ℕ) :
    (q; q)_(m + 2) = (1 - q) * (1 - q ^ 2) * (q ^ 2 * q; q)_m := by
  rw [qPochhammer_succ, qPochhammer_succ]; ring_nf

/-- The terms `S(N)`/`(q; q)_N`. -/
lemma sTerm_div (N : ℕ) (j : ℤ) (m : ℕ) (hm : sIdx N j = m) (hmN : m ≤ N)
    (hq : ∀ k, (q; q)_k ≠ 0) :
    sTerm q N j / (q; q)_N = sg j * q ^ (pe j).toNat / ((q; q)_m * (q; q)_(N - m)) := by
  rw [sTerm, hm, gz_natCast q hmN hq]
  field_simp [hq N, hq m, hq (N - m)]

lemma sTerm_zero_lo (N : ℕ) (j : ℤ) (hm : sIdx N j < 0) : sTerm q N j = 0 := by
  rw [sTerm, gz_neg q hm]; simp

lemma sTerm_zero_hi (N : ℕ) (j : ℤ) (hm : (N : ℤ) < sIdx N j) : sTerm q N j = 0 := by
  rw [sTerm, gz_gt q hm]; simp

lemma k_le (k : ℕ) : k ≤ 6 * k ^ 2 := by nlinarith

lemma qq_ne (hq : ∀ k, (q; q)_k ≠ 0) (m : ℕ) : (q * q; q)_m ≠ 0 := by
  have := hq (m + 1); rw [qpoch_succ_eq] at this; exact right_ne_zero_of_mul this

lemma qqq_ne (hq : ∀ k, (q; q)_k ≠ 0) (m : ℕ) : (q ^ 2 * q; q)_m ≠ 0 := by
  have := hq (m + 2); rw [qpoch_two_eq] at this; exact right_ne_zero_of_mul this

lemma one_sub_ne (hq : ∀ k, (q; q)_k ≠ 0) : 1 - q ≠ 0 := by
  simpa [qPochhammer_one] using hq 1

lemma one_sub_sq_ne (hq : ∀ k, (q; q)_k ≠ 0) : 1 - q ^ 2 ≠ 0 := by
  have := hq 2; rw [qPochhammer_two] at this
  intro h; apply this; linear_combination (1 - q) * h

/-- Pair A, the block `j = 2k, 2k + 1` (`r = 3k`). -/
lemma blockA1 (hq : ∀ k, (q; q)_k ≠ 0) (n k : ℕ) :
    sTerm q (2 * n + 1) (2 * (k : ℤ)) / (q; q)_(2 * n + 1) +
      sTerm q (2 * n + 1) (2 * (k : ℤ) + 1) / (q; q)_(2 * n + 1) =
    if 3 * k ≤ n then alphaA q (3 * k) * bInv (q; q)_(n - 3 * k) * bInv (q * q; q)_(n + 3 * k)
    else 0 := by
  split_ifs with h
  · have hm1 : sIdx (2 * n + 1) (2 * (k : ℤ)) = ((n - 3 * k : ℕ) : ℤ) := by
      unfold sIdx; push_cast; split_ifs <;> omega
    have hm2 : sIdx (2 * n + 1) (2 * (k : ℤ) + 1) = ((n - 3 * k : ℕ) : ℤ) := by
      unfold sIdx; push_cast; split_ifs <;> omega
    rw [sTerm_div q _ _ _ hm1 (by omega) hq, sTerm_div q _ _ _ hm2 (by omega) hq,
      pe_toNat_eq (e := 6 * k ^ 2 - k) (by push_cast [Nat.cast_sub (k_le k)]; ring),
      pe_toNat_eq (e := 6 * k ^ 2 + 5 * k + 1) (by push_cast; ring),
      sg_two_mul, sg_two_mul_add_one]
    simp only [alphaA, Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left k (by norm_num : 0 < 3)]
    rw [show 2 * n + 1 - (n - 3 * k) = n + 3 * k + 1 by omega, qpoch_succ_eq,
      binv_eq (hq _), binv_eq (qq_ne q hq _),
      show 6 * k ^ 2 + 5 * k + 1 = (6 * k ^ 2 - k) + (6 * k + 1) by have := k_le k; omega, pow_add]
    have := one_sub_ne q hq
    field_simp [hq (n - 3 * k), qq_ne q hq (n + 3 * k)]
    ring
  · rw [sTerm_zero_lo q _ _ (by unfold sIdx; push_cast; split_ifs <;> omega),
      sTerm_zero_lo q _ _ (by unfold sIdx; push_cast; split_ifs <;> omega)]
    simp

/-- Pair A, the block `j = −2k − 1, −2k − 2` (`r = 3k + 2`). -/
lemma blockA2 (hq : ∀ k, (q; q)_k ≠ 0) (n k : ℕ) :
    sTerm q (2 * n + 1) (-(2 * (k : ℤ) + 1)) / (q; q)_(2 * n + 1) +
      sTerm q (2 * n + 1) (-(2 * (k : ℤ) + 2)) / (q; q)_(2 * n + 1) =
    if 3 * k + 2 ≤ n then
      alphaA q (3 * k + 2) * bInv (q; q)_(n - (3 * k + 2)) * bInv (q * q; q)_(n + (3 * k + 2))
    else 0 := by
  split_ifs with h
  · have hm1 : sIdx (2 * n + 1) (-(2 * (k : ℤ) + 1)) = ((n + 3 * k + 3 : ℕ) : ℤ) := by
      unfold sIdx; push_cast; split_ifs <;> omega
    have hm2 : sIdx (2 * n + 1) (-(2 * (k : ℤ) + 2)) = ((n + 3 * k + 3 : ℕ) : ℤ) := by
      unfold sIdx; push_cast; split_ifs <;> omega
    rw [sTerm_div q _ _ _ hm1 (by omega) hq, sTerm_div q _ _ _ hm2 (by omega) hq,
      pe_toNat_eq (e := 6 * k ^ 2 + 7 * k + 2) (by push_cast; ring),
      pe_toNat_eq (e := 6 * k ^ 2 + 13 * k + 7) (by push_cast; ring),
      sg_neg, sg_neg, sg_two_mul_add_one,
      show 2 * (k : ℤ) + 2 = 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring, sg_two_mul]
    simp only [alphaA, show (3 * k + 2) % 3 = 2 by omega, show (3 * k + 2) / 3 = k by omega]
    simp only [show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ite_false]
    rw [show 2 * n + 1 - (n + 3 * k + 3) = n - (3 * k + 2) by omega,
      show n + 3 * k + 3 = n + (3 * k + 2) + 1 by omega, qpoch_succ_eq,
      binv_eq (hq _), binv_eq (qq_ne q hq _),
      show 6 * k ^ 2 + 13 * k + 7 = (6 * k ^ 2 + 7 * k + 2) + (6 * k + 5) by ring, pow_add]
    have := one_sub_ne q hq
    field_simp [hq (n - (3 * k + 2)), qq_ne q hq (n + (3 * k + 2))]
    ring
  · rw [sTerm_zero_hi q _ _ (by unfold sIdx; push_cast; split_ifs <;> omega),
      sTerm_zero_hi q _ _ (by unfold sIdx; push_cast; split_ifs <;> omega)]
    simp

/-- Pair B, the block `j = −2k, −2k − 1` (`r = 3k`), times `1 − q`. -/
lemma blockB1 (hq : ∀ k, (q; q)_k ≠ 0) (n k : ℕ) :
    (1 - q) * (sTerm q (2 * n + 2) (-(2 * (k : ℤ))) / (q; q)_(2 * n + 2) +
      sTerm q (2 * n + 2) (-(2 * (k : ℤ) + 1)) / (q; q)_(2 * n + 2)) =
    if 3 * k ≤ n then
      alphaB q (3 * k) * bInv (q; q)_(n - 3 * k) * bInv (q ^ 2 * q; q)_(n + 3 * k)
    else 0 := by
  split_ifs with h
  · have hm1 : sIdx (2 * n + 2) (-(2 * (k : ℤ))) = ((n + 3 * k + 2 : ℕ) : ℤ) := by
      unfold sIdx; push_cast; split_ifs <;> omega
    have hm2 : sIdx (2 * n + 2) (-(2 * (k : ℤ) + 1)) = ((n + 3 * k + 2 : ℕ) : ℤ) := by
      unfold sIdx; push_cast; split_ifs <;> omega
    rw [sTerm_div q _ _ _ hm1 (by omega) hq, sTerm_div q _ _ _ hm2 (by omega) hq,
      pe_toNat_eq (e := 6 * k ^ 2 + k) (by push_cast; ring),
      pe_toNat_eq (e := 6 * k ^ 2 + 7 * k + 2) (by push_cast; ring),
      sg_neg, sg_neg, sg_two_mul_add_one, sg_two_mul]
    simp only [alphaB, Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left k (by norm_num : 0 < 3)]
    rw [show 2 * n + 2 - (n + 3 * k + 2) = n - 3 * k by omega,
      show n + 3 * k + 2 = n + 3 * k + 2 from rfl, qpoch_two_eq,
      binv_eq (hq _), binv_eq (qqq_ne q hq _),
      show 6 * k ^ 2 + 7 * k + 2 = (6 * k ^ 2 + k) + (6 * k + 2) by ring, pow_add]
    have := one_sub_ne q hq
    have := one_sub_sq_ne q hq
    field_simp [hq (n - 3 * k), qqq_ne q hq (n + 3 * k)]
    ring
  · rw [sTerm_zero_hi q _ _ (by unfold sIdx; push_cast; split_ifs <;> omega),
      sTerm_zero_hi q _ _ (by unfold sIdx; push_cast; split_ifs <;> omega)]
    simp

/-- Pair B, the block `j = 2k + 1, 2k + 2` (`r = 3k + 1`), times `1 − q`. -/
lemma blockB2 (hq : ∀ k, (q; q)_k ≠ 0) (n k : ℕ) :
    (1 - q) * (sTerm q (2 * n + 2) (2 * (k : ℤ) + 1) / (q; q)_(2 * n + 2) +
      sTerm q (2 * n + 2) (2 * (k : ℤ) + 2) / (q; q)_(2 * n + 2)) =
    if 3 * k + 1 ≤ n then
      alphaB q (3 * k + 1) * bInv (q; q)_(n - (3 * k + 1)) * bInv (q ^ 2 * q; q)_(n + (3 * k + 1))
    else 0 := by
  split_ifs with h
  · have hm1 : sIdx (2 * n + 2) (2 * (k : ℤ) + 1) = ((n - (3 * k + 1) : ℕ) : ℤ) := by
      unfold sIdx; push_cast; split_ifs <;> omega
    have hm2 : sIdx (2 * n + 2) (2 * (k : ℤ) + 2) = ((n - (3 * k + 1) : ℕ) : ℤ) := by
      unfold sIdx; push_cast; split_ifs <;> omega
    rw [sTerm_div q _ _ _ hm1 (by omega) hq, sTerm_div q _ _ _ hm2 (by omega) hq,
      pe_toNat_eq (e := 6 * k ^ 2 + 5 * k + 1) (by push_cast; ring),
      pe_toNat_eq (e := 6 * k ^ 2 + 11 * k + 5) (by push_cast; ring),
      sg_two_mul_add_one, show 2 * (k : ℤ) + 2 = 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      sg_two_mul]
    simp only [alphaB, show (3 * k + 1) % 3 = 1 by omega, show (3 * k + 1) / 3 = k by omega]
    simp only [show (1 : ℕ) ≠ 0 by norm_num, ite_false, ite_true]
    rw [show 2 * n + 2 - (n - (3 * k + 1)) = n + (3 * k + 1) + 2 by omega, qpoch_two_eq,
      binv_eq (hq _), binv_eq (qqq_ne q hq _),
      show 6 * k ^ 2 + 11 * k + 5 = (6 * k ^ 2 + 5 * k + 1) + (6 * k + 4) by ring, pow_add]
    have := one_sub_ne q hq
    have := one_sub_sq_ne q hq
    field_simp [hq (n - (3 * k + 1)), qqq_ne q hq (n + (3 * k + 1))]
    ring
  · rw [sTerm_zero_lo q _ _ (by unfold sIdx; push_cast; split_ifs <;> omega),
      sTerm_zero_lo q _ _ (by unfold sIdx; push_cast; split_ifs <;> omega)]
    simp

lemma sum_range_ite_le {M : Type*} [AddCommMonoid M] (f : ℕ → M) {n K : ℕ} (h : n + 1 ≤ K) :
    ∑ r ∈ range K, (if r ≤ n then f r else 0) = ∑ r ∈ range (n + 1), f r := by
  rw [← sum_filter]; congr 1; ext r; simp; omega

/-- **Slater's Bailey pair relative to `a = q`**: `βₙ = 1/(q; q)_{2n}` with `alphaA`. -/
theorem baileyPairA (hq : ∀ k, (q; q)_k ≠ 0) :
    Bailey.IsBaileyPair q q (alphaA q) (fun n ↦ 1 / (q; q)_(2 * n)) := by
  intro n
  have hS := sSum_eq q (2 * n + 1) (2 * (n + 1)) (by omega) (by omega)
  have hN : (q; q)_(2 * n + 1) = (q; q)_(2 * n) * (1 - q ^ (2 * n + 1)) := by
    rw [qPochhammer_succ', ← pow_succ']
  have hL : (1 : F) / (q; q)_(2 * n) =
      ∑ j ∈ Icc (-((2 * (n + 1) : ℕ) : ℤ)) ((2 * (n + 1) : ℕ) : ℤ),
        sTerm q (2 * n + 1) j / (q; q)_(2 * n + 1) := by
    have h1 : 1 - q ^ (2 * n + 1) ≠ 0 := by
      intro h0; apply hq (2 * n + 1); rw [hN, h0, mul_zero]
    rw [← sum_div, hS, hN, ← div_div, div_right_comm, div_self h1]
  dsimp only
  rw [hL, show ((2 * (n + 1) : ℕ) : ℤ) = 2 * ((n + 1 : ℕ) : ℤ) by push_cast; ring, sum_Icc_blocks,
    sTerm_zero_lo q _ _ (by unfold sIdx; push_cast; split_ifs <;> omega), zero_div, zero_add]
  rw [← sum_range_ite_le (fun r ↦ alphaA q r * bInv (q; q)_(n - r) * bInv (q * q; q)_(n + r))
    (show n + 1 ≤ 3 * (n + 1) by omega), sum_range_three_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show ∀ a b c d : F, a + b + c + d = (a + b) + (c + d) from fun _ _ _ _ ↦ by ring,
    blockA1 q hq, blockA2 q hq]
  simp only [alphaA, show (3 * k + 1) % 3 = 1 by omega, show (1 : ℕ) ≠ 0 by norm_num, ite_false,
    ite_true, zero_mul, ite_self, add_zero]

/-- **Slater's Bailey pair relative to `a = q²`**: `βₙ = (1 − q)/(q; q)_{2n+1}` with `alphaB`. -/
theorem baileyPairB (hq : ∀ k, (q; q)_k ≠ 0) :
    Bailey.IsBaileyPair (q ^ 2) q (alphaB q) (fun n ↦ (1 - q) / (q; q)_(2 * n + 1)) := by
  intro n
  have hS := sSum_eq q (2 * n + 2) (2 * (n + 2)) (by omega) (by omega)
  have hN : (q; q)_(2 * n + 2) = (q; q)_(2 * n + 1) * (1 - q ^ (2 * n + 1 + 1)) := by
    rw [qPochhammer_succ', ← pow_succ']
  have hL : (1 - q) / (q; q)_(2 * n + 1) = (1 - q) *
      ∑ j ∈ Icc (-((2 * (n + 2) : ℕ) : ℤ)) ((2 * (n + 2) : ℕ) : ℤ),
        sTerm q (2 * n + 2) j / (q; q)_(2 * n + 2) := by
    have h1 : 1 - q ^ (2 * n + 1 + 1) ≠ 0 := by
      intro h0; apply hq (2 * n + 2); rw [hN, h0, mul_zero]
    rw [← sum_div, hS, hN, show 2 * n + 2 = 2 * n + 1 + 1 from rfl, ← div_div, div_right_comm,
      div_self h1, one_div, div_eq_mul_inv]
  dsimp only
  rw [hL, ← sum_Icc_neg, show ((2 * (n + 2) : ℕ) : ℤ) = 2 * ((n + 2 : ℕ) : ℤ) by push_cast; ring,
    sum_Icc_blocks (fun j ↦ sTerm q (2 * n + 2) (-j) / (q; q)_(2 * n + 2)),
    sTerm_zero_hi q _ _ (by unfold sIdx; push_cast; split_ifs <;> omega), zero_div, zero_add]
  rw [← sum_range_ite_le (fun r ↦ alphaB q r * bInv (q; q)_(n - r) * bInv (q ^ 2 * q; q)_(n + r))
    (show n + 1 ≤ 3 * (n + 2) by omega), sum_range_three_mul, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [neg_neg]
  rw [show ∀ a b c d : F, (1 - q) * (a + b + c + d) = (1 - q) * (a + b) + (1 - q) * (c + d) from
    fun _ _ _ _ ↦ by ring, blockB1 q hq, blockB2 q hq]
  simp only [alphaB, show (3 * k + 2) % 3 = 2 by omega, show (2 : ℕ) ≠ 0 by norm_num,
    show (2 : ℕ) ≠ 1 by norm_num, ite_false, zero_mul, ite_self, add_zero]

end field

end QSeries.Identities.PentagonalQBinomial
