module

public import RogersRamanujan.NumberTheory.QTheory.Bailey
public import RogersRamanujan.NumberTheory.QTheory.Basic
import RogersRamanujan.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Bailey inversion

Over a field `F` with `(q; q)_k ≠ 0` for all `k`:

* `BaileyInversion.unitTerm_sum`: the unit Bailey pair relative to any `b` with
  `(bq; q)_k ≠ 0`, `Σ_{k≤m} (1 − bq^{2k})(b)_k(−1)^k q^{C(k,2)}/((1 − b)(q)_k(q)_{m−k}(bq)_{m+k})
  = δ_{m0}`, written with `(bq)_{k−1}` in place of `(b)_k/(1 − b)`, by a telescoping sum;
* `BaileyInversion.isBaileyPair_alpha`: **Bailey inversion** (Andrews, *Pacific J. Math.* 114
  (1984), (2.2)): if `α₀ = β₀` and
  `α_r = (1 − aq^{2r}) Σ_{j≤r} (aq)_{r+j−1}/(q)_{r−j} (−1)^{r−j} q^{C(r−j,2)} β_j` (`r ≥ 1`), then
  `(α, β)` is a Bailey pair relative to `a`.
-/

@[expose] public section

open Finset
open scoped QTheory

namespace QSeries.Identities.BaileyInversion

variable {F : Type*} [Field F]

/-! ## The unit Bailey pair relative to `b`, by telescoping -/

/-- The terms of the unit Bailey relation relative to `b`: `1/((q)_m(bq)_m)` at `k = 0`, and
`(1 − bq^{2k})(bq)_{k−1}(−1)^k q^{C(k,2)}/((q)_k(q)_{m−k}(bq)_{m+k})` for `k ≥ 1`. -/
noncomputable def unitTerm (q b : F) (m k : ℕ) : F :=
  if k = 0 then 1 / ((q; q)_m * (b * q; q)_m) else
    (1 - b * q ^ (2 * k)) * (b * q; q)_(k - 1) * (-1) ^ k * q ^ k.choose 2 /
      ((q; q)_k * (q; q)_(m - k) * (b * q; q)_(m + k))

section unit

variable {q b : F} (hq : ∀ k, (q; q)_k ≠ 0) (hb : ∀ k, (b * q; q)_k ≠ 0)
include hq hb

omit hb in
lemma one_sub_ne (n : ℕ) : 1 - q * q ^ n ≠ 0 := by
  have := hq (n + 1); rw [qPochhammer_succ'] at this; exact right_ne_zero_of_mul this

omit hq in
lemma one_sub_b_ne (n : ℕ) : 1 - b * q * q ^ n ≠ 0 := by
  have := hb (n + 1); rw [qPochhammer_succ'] at this; exact right_ne_zero_of_mul this

/-- The partial sums: for `m = K + 1 + p`,
`Σ_{k≤K} u_k = (−1)^K q^{C(K+1,2)}(bq)_K/((q)_K(q)_p(bq)_{m+K}(1 − q^m))`. -/
lemma unitTerm_partial (K p : ℕ) :
    ∑ k ∈ range (K + 1), unitTerm q b (K + 1 + p) k =
      (-1) ^ K * q ^ (K + 1).choose 2 * (b * q; q)_K /
        ((q; q)_K * (q; q)_p * (b * q; q)_(K + 1 + p + K) * (1 - q * q ^ (K + p))) := by
  induction K generalizing p with
  | zero =>
    have h1 := one_sub_ne hq p
    have e : (q; q)_(0 + 1 + p) = (q; q)_p * (1 - q * q ^ (0 + p)) := by
      rw [show 0 + 1 + p = p + 1 by ring, qPochhammer_succ', zero_add]
    simp only [unitTerm, e]
    rw [show 0 + 1 + p + 0 = 0 + 1 + p by ring]
    field_simp
    simp
  | succ K ih =>
    rw [sum_range_succ, show K + 1 + 1 + p = K + 1 + (p + 1) by ring, ih (p + 1)]
    have hK := hq K
    have hp := hq p
    have hbK := hb K
    have hb2 := hb (K + 1 + (p + 1) + K)
    have n1 := one_sub_ne hq (K + (p + 1))
    have n2 := one_sub_ne hq K
    have n3 := one_sub_ne hq p
    have n4 := one_sub_b_ne hb (K + 1 + (p + 1) + K)
    have e1 : (q; q)_(K + 1) = (q; q)_K * (1 - q * q ^ K) := qPochhammer_succ'
    have e2 : (q; q)_(p + 1) = (q; q)_p * (1 - q * q ^ p) := qPochhammer_succ'
    have e3 : (b * q; q)_(K + 1 + (p + 1) + (K + 1)) =
        (b * q; q)_(K + 1 + (p + 1) + K) * (1 - b * q * q ^ (K + 1 + (p + 1) + K)) := by
      rw [show K + 1 + (p + 1) + (K + 1) = K + 1 + (p + 1) + K + 1 by ring, qPochhammer_succ']
    have e4 : (b * q; q)_(K + 1) = (b * q; q)_K * (1 - b * q * q ^ K) := qPochhammer_succ'
    have e5 : (K + 1 + 1).choose 2 = (K + 1).choose 2 + (K + 1) := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
    have e6 : K + 1 + (p + 1) - (K + 1) = p + 1 := by omega
    simp only [unitTerm, show K + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel, e6, e1, e2, e3,
      e4, e5]
    rw [show K + 1 + p = K + (p + 1) by ring]
    field_simp
    ring

/-- **The unit Bailey pair relative to `b`**: `Σ_{k≤m} u_k = δ_{m0}`. -/
theorem unitTerm_sum (m : ℕ) : ∑ k ∈ range (m + 1), unitTerm q b m k = if m = 0 then 1 else 0 := by
  rcases m with _ | K
  · simp [unitTerm]
  rw [sum_range_succ, show K + 1 = K + 1 + 0 by ring, unitTerm_partial hq hb K 0]
  have hK := hq K
  have hb2 := hb (K + 1 + 0 + K)
  have n1 := one_sub_ne hq (K + 0)
  have n4 := one_sub_b_ne hb (K + 1 + 0 + K)
  have e1 : (q; q)_(K + 1) = (q; q)_K * (1 - q * q ^ K) := qPochhammer_succ'
  have e3 : (b * q; q)_(K + 1 + 0 + (K + 1 + 0)) =
      (b * q; q)_(K + 1 + 0 + K) * (1 - b * q * q ^ (K + 1 + 0 + K)) := by
    rw [show K + 1 + 0 + (K + 1 + 0) = K + 1 + 0 + K + 1 by ring, qPochhammer_succ']
  simp only [unitTerm, show K + 1 + 0 ≠ 0 by omega, ite_false, Nat.add_sub_cancel, Nat.sub_self,
    qPochhammer_zero, e3, add_zero] at *
  rw [e1]
  field_simp
  ring

end unit

/-! ## Bailey inversion -/

/-- The coefficients of Bailey inversion: `G(0, 0) = 1`, and for `r ≥ 1`
`G(r, j) = (1 − aq^{2r})(aq)_{r+j−1}/(q)_{r−j} · (−1)^{r−j} q^{C(r−j,2)}`. -/
noncomputable def coeff (a q : F) (r j : ℕ) : F :=
  if r = 0 then (if j = 0 then 1 else 0) else
    (1 - a * q ^ (2 * r)) * (a * q; q)_(r + j - 1) / (q; q)_(r - j) * (-1) ^ (r - j) *
      q ^ (r - j).choose 2

/-- The `α` of Bailey inversion: `α_r = Σ_{j≤r} G(r, j) β_j`. -/
noncomputable def alpha (a q : F) (β : ℕ → F) (r : ℕ) : F :=
  ∑ j ∈ range (r + 1), coeff a q r j * β j

lemma poch_split (a q : F) (j k : ℕ) :
    (a * q; q)_(2 * j + k) = (a * q; q)_(2 * j) * (a * q ^ (2 * j) * q; q)_k := by
  rw [add_comm, qPochhammer_add]; congr 2; ring

lemma coeff_mul (a q : F) (hq : ∀ k, (q; q)_k ≠ 0) (ha : ∀ k, (a * q; q)_k ≠ 0) (j m k : ℕ)
    (hk : k ≤ m) :
    coeff a q (j + k) j / ((q; q)_(j + m - (j + k)) * (a * q; q)_(j + m + (j + k))) =
      unitTerm q (a * q ^ (2 * j)) m k := by
  have hA := ha (2 * j)
  have hS : ∀ i, (a * q; q)_(2 * j + i) = (a * q; q)_(2 * j) * (a * q ^ (2 * j) * q; q)_i :=
    poch_split a q j
  have hbi : ∀ i, (a * q ^ (2 * j) * q; q)_i ≠ 0 := fun i h ↦
    ha (2 * j + i) (by rw [hS, h, mul_zero])
  rw [show j + m - (j + k) = m - k by omega, show j + m + (j + k) = 2 * j + (m + k) by ring, hS]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [coeff, unitTerm]
    · have e : (a * q; q)_(2 * j) = (a * q; q)_(2 * j - 1) * (1 - a * q ^ (2 * j)) := by
        rw [show 2 * j = 2 * j - 1 + 1 by omega, qPochhammer_succ', mul_assoc, ← pow_succ']
        rw [show 2 * j - 1 + 1 = 2 * j by omega]
      simp only [coeff, unitTerm, add_zero, Nat.sub_self, qPochhammer_zero, pow_zero,
        Nat.choose_zero_succ,
        show j ≠ 0 by omega, ite_false, ite_true, Nat.sub_zero, Nat.choose, one_mul, mul_one,
        div_one, show j + j - 1 = 2 * j - 1 by omega]
      rw [e] at hA ⊢
      have := hbi m
      have := hq m
      have := left_ne_zero_of_mul hA
      have := right_ne_zero_of_mul hA
      field_simp
  · have e : (a * q; q)_(j + k + j - 1) =
        (a * q; q)_(2 * j) * (a * q ^ (2 * j) * q; q)_(k - 1) := by
      rw [← hS]; congr 1; omega
    simp only [coeff, unitTerm, show j + k ≠ 0 by omega, show k ≠ 0 by omega, ite_false,
      show j + k - j = k by omega, e]
    have := hbi (m + k)
    have := hq (m - k)
    have := hq k
    rw [show a * q ^ (2 * j) * q ^ (2 * k) = a * q ^ (2 * (j + k)) by ring]
    field_simp

lemma bInv_of_ne {x : F} (hx : x ≠ 0) : bInv x = x⁻¹ := by
  rw [(isUnit_iff_ne_zero.mpr hx).bInv_eq_inv_unit]
  simp

/-- **Bailey inversion** (Andrews 1984, (2.2), the direction used in v244): with `α₀ = β₀` and
`α_r = (1 − aq^{2r}) Σ_{j≤r} (aq)_{r+j−1}/(q)_{r−j} (−1)^{r−j} q^{C(r−j,2)} β_j` for `r ≥ 1`,
`(α, β)` is a Bailey pair relative to `a`. -/
theorem isBaileyPair_alpha {a q : F} (hq : ∀ k, (q; q)_k ≠ 0) (ha : ∀ k, (a * q; q)_k ≠ 0)
    (β : ℕ → F) : Bailey.IsBaileyPair a q (alpha a q β) β := by
  intro n
  have hq' := hq
  rw [sum_congr rfl fun r _ ↦ by rw [bInv_of_ne (hq _), bInv_of_ne (ha _)]]
  simp only [← div_eq_mul_inv, div_div]
  simp only [alpha, sum_div]
  simp only [range_eq_Ico]
  rw [← sum_Ico_Ico_comm]
  have hin : ∀ j ∈ Ico 0 (n + 1), ∑ r ∈ Ico j (n + 1),
      coeff a q r j * β j / ((q; q)_(n - r) * (a * q; q)_(n + r)) =
        β j * (if n - j = 0 then 1 else 0) := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, n = j + m := ⟨n - j, by have := (mem_Ico.1 hj).2; omega⟩
    have hb : ∀ k, (a * q ^ (2 * j) * q; q)_k ≠ 0 := fun k h ↦
      ha (2 * j + k) (by rw [poch_split, h, mul_zero])
    rw [sum_Ico_eq_sum_range, show j + m + 1 - j = m + 1 by omega, Nat.add_sub_cancel_left,
      ← unitTerm_sum hq' hb m, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [← coeff_mul a q hq' ha j m k (by have := mem_range.1 hk; omega)]
    ring
  rw [sum_congr rfl hin, sum_eq_single n]
  · simp
  · intro j hj hjn
    have := (mem_Ico.1 hj).2
    simp only [show n - j ≠ 0 by omega, ite_false, mul_zero]
  · intro h; exact absurd (mem_Ico.2 ⟨Nat.zero_le _, Nat.lt_succ_self n⟩) h


end QSeries.Identities.BaileyInversion
