module

public import MockTheta.Theorem113
import Mathlib.Tactic
import RogersRamanujan.Algebra.BigOperators.Intervals
public import RogersRamanujan.NumberTheory.QTheory.RogersRamanujan

/-!
# The Bailey pairs of Lovejoy (2014), Theorem 1.1

J. Lovejoy, *Bailey pairs and indefinite quadratic forms*, J. Math. Anal. Appl. 410 (2014),
§3: from the unit pair relative to `1`, alternate the chain (`ρ₁, ρ₂ → ∞`) and the change of base
of Bressoud–Ismail–Stanton (Lemma 2.3) `ℓ` times, apply the chain `k − ℓ` times, take the dual
pair (Lemma 2.5), apply Lovejoy's lattice step with `b → 0` (Lemma 2.4), then the chain relative to
`q`. Every step is a finite identity, proved here over any field `F` in which `q` is not a root of
unity (`Gen q`), so that the dual pair (`q ↦ q⁻¹`) is available.

The `α_n` used here are symmetric: `αsym (gP q P) n = (−1)ⁿ(q^{P(n)} + q^{P(−n)})` for `n ≥ 1`,
`α₀ = 1`; the Bailey relation relative to `1` is then a sum over `−n ≤ k ≤ n` (`sum_αsym`). The unit
pair (Step 1) and the chain (`qBaileyLemma_limit`) are in the dependency.
-/

open Finset
open scoped QTheory

@[expose] public section

namespace MockTheta.Lovejoy

variable {F : Type*} [Field F]

/-- `q ≠ 0` is not a root of unity. -/
def Gen (q : F) : Prop := q ≠ 0 ∧ ∀ j : ℕ, 1 ≤ j → q ^ j ≠ 1

lemma Gen.ne_zero {q : F} (hq : Gen q) : q ≠ 0 := hq.1

lemma Gen.inv {q : F} (hq : Gen q) : Gen q⁻¹ := ⟨inv_ne_zero hq.1, fun j hj h ↦
  hq.2 j hj (by rw [inv_pow] at h; exact inv_eq_one.mp h)⟩

lemma Gen.poch_ne {q : F} (hq : Gen q) (c k : ℕ) : (q ^ (c + 1); q)_k ≠ 0 := by
  rw [qPochhammer, prod_ne_zero_iff]
  intro i _
  rw [sub_ne_zero, ← pow_add]
  exact (hq.2 _ (by omega)).symm

lemma Gen.poch_q {q : F} (hq : Gen q) (k : ℕ) : (q; q)_k ≠ 0 := by
  simpa using hq.poch_ne 0 k

lemma Gen.poch_qq {q : F} (hq : Gen q) (k : ℕ) : (q * q; q)_k ≠ 0 := by
  simpa [pow_two] using hq.poch_ne 1 k

lemma bInv_of_ne {x : F} (hx : x ≠ 0) : bInv x = x⁻¹ := by
  rw [(isUnit_iff_ne_zero.mpr hx).bInv_eq_inv_unit]
  simp

/-- The Bailey relation relative to `a`, with field division. -/
lemma isBaileyPair_iff {a q : F} (hq : Gen q) (ha : ∀ k, (a * q; q)_k ≠ 0) (α β : ℕ → F) :
    Bailey.IsBaileyPair a q α β ↔
      ∀ n, β n = ∑ r ∈ range (n + 1), α r / ((q; q)_(n - r) * (a * q; q)_(n + r)) := by
  refine forall_congr' fun n ↦ ?_
  rw [sum_congr rfl fun r _ ↦ by rw [bInv_of_ne (hq.poch_q _), bInv_of_ne (ha _)]]
  simp only [div_eq_mul_inv, mul_inv, mul_assoc]

/-- The symmetric `α`: `α₀ = g 0`, `αₙ = g n + g (−n)`. -/
def αsym (g : ℤ → F) (n : ℕ) : F := if n = 0 then g 0 else g n + g (-n)

/-- The Bailey relation relative to `1` for a symmetric `α` as a sum over `−n ≤ k ≤ n`
(`j = n + k`). -/
lemma sum_αsym (q : F) (g : ℤ → F) (n : ℕ) :
    ∑ k ∈ range (n + 1), αsym g k / ((q; q)_(n - k) * (q; q)_(n + k)) =
      ∑ j ∈ range (2 * n + 1), g ((j : ℤ) - n) / ((q; q)_(2 * n - j) * (q; q)_j) := by
  set G : ℕ → F := fun j ↦ g ((j : ℤ) - n) / ((q; q)_(2 * n - j) * (q; q)_j) with hG
  have h1 : ∑ j ∈ range (2 * n + 1), G j = ∑ j ∈ range n, G j + ∑ k ∈ range (n + 1), G (n + k) := by
    rw [show 2 * n + 1 = n + (n + 1) by ring, sum_range_add]
  have h2 : ∑ k ∈ range (n + 1), G (n + k) = ∑ k ∈ range n, G (n + (k + 1)) + G (n + 0) :=
    sum_range_succ' _ _
  have h3 : ∑ j ∈ range n, G j = ∑ k ∈ range n, G (n - 1 - k) :=
    (sum_range_reflect G n).symm
  have h4 : ∑ k ∈ range (n + 1), αsym g k / ((q; q)_(n - k) * (q; q)_(n + k)) =
      ∑ k ∈ range n, αsym g (k + 1) / ((q; q)_(n - (k + 1)) * (q; q)_(n + (k + 1))) +
        αsym g 0 / ((q; q)_(n - 0) * (q; q)_(n + 0)) := sum_range_succ' _ _
  rw [h4, h1, h2, h3]
  have e0 : αsym g 0 / ((q; q)_(n - 0) * (q; q)_(n + 0)) = G (n + 0) := by
    simp [αsym, hG, two_mul]
  have e1 : ∀ k ∈ range n, αsym g (k + 1) / ((q; q)_(n - (k + 1)) * (q; q)_(n + (k + 1))) =
      G (n - 1 - k) + G (n + (k + 1)) := fun k hk ↦ by
    have hk' : k < n := mem_range.mp hk
    simp only [αsym, ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero _)), add_div, hG]
    rw [add_comm]
    congr 2
    · congr 1; omega
    · rw [mul_comm, show 2 * n - (n - 1 - k) = n + (k + 1) by omega,
        show n - 1 - k = n - (k + 1) by omega]
    · congr 1; omega
    · rw [show 2 * n - (n + (k + 1)) = n - (k + 1) by omega]
  rw [sum_congr rfl e1, e0, sum_add_distrib]
  ring

/-- `(−1)ᵏq^{P(k)}`. -/
def gP (q : F) (P : ℤ → ℤ) (k : ℤ) : F := (-1) ^ k * q ^ P k

lemma neg_one_zpow_reflect (k : ℤ) : (-1 : F) ^ (-k - 1) = -(-1) ^ k := by
  rcases Int.even_or_odd k with h | h
  · have h' : Odd (-k - 1) := by obtain ⟨m, hm⟩ := h; exact ⟨-m - 1, by omega⟩
    rw [h.neg_one_zpow, h'.neg_one_zpow]
  · have h' : Even (-k - 1) := by obtain ⟨m, hm⟩ := h; exact ⟨-m - 1, by omega⟩
    rw [h.neg_one_zpow, h'.neg_one_zpow, neg_neg]

lemma one_mul_poch_ne {q : F} (hq : Gen q) (k : ℕ) : ((1 : F) * q; q)_k ≠ 0 := by
  rw [one_mul]; exact hq.poch_q k

/-- The relation relative to `1` for `αsym g`, after `sum_αsym`. -/
lemma isBaileyPair_one_iff {q : F} (hq : Gen q) (g : ℤ → F) (β : ℕ → F) :
    Bailey.IsBaileyPair 1 q (αsym g) β ↔ ∀ n, β n =
      ∑ j ∈ range (2 * n + 1), g ((j : ℤ) - n) / ((q; q)_(2 * n - j) * (q; q)_j) := by
  rw [isBaileyPair_iff hq (one_mul_poch_ne hq)]
  simp only [one_mul, sum_αsym]

/-- **Lemma 2.3** (Bressoud–Ismail–Stanton, Prop. 4.1): if `(α, β)` is a Bailey pair relative to
`1` with `αₙ = (−1)ⁿ(q^{P(n)} + q^{P(−n)})`, where `P(k) + k` is symmetric under `k ↦ −k − 1`,
then so is `(α′, qⁿβₙ)` with `P(k) + k` in place of `P(k)`. -/
theorem bis {q : F} (hq : Gen q) (P : ℤ → ℤ) (hP : ∀ k, P k + k = P (-k - 1) + (-k - 1))
    (β : ℕ → F) (h : Bailey.IsBaileyPair 1 q (αsym (gP q P)) β) :
    Bailey.IsBaileyPair 1 q (αsym (gP q fun k ↦ P k + k)) fun n ↦ q ^ n * β n := by
  rw [isBaileyPair_one_iff hq] at h ⊢
  intro n
  rw [h n, mul_sum, ← sub_eq_zero, ← sum_sub_distrib]
  have hq0 := hq.ne_zero
  -- the term `j = 2n` vanishes; the others are `h j` below
  set H : ℕ → F := fun j ↦ -((-1) ^ ((j : ℤ) - n) * q ^ (P ((j : ℤ) - n) + ((j : ℤ) - n)) /
    ((q; q)_(2 * n - 1 - j) * (q; q)_j)) with hH
  have hterm : ∀ j ∈ range (2 * n), q ^ n * (gP q P ((j : ℤ) - n) /
      ((q; q)_(2 * n - j) * (q; q)_j)) - gP q (fun k ↦ P k + k) ((j : ℤ) - n) /
      ((q; q)_(2 * n - j) * (q; q)_j) = H j := fun j hj ↦ by
    have hj' : j < 2 * n := mem_range.mp hj
    have hs : (q; q)_(2 * n - j) = (q; q)_(2 * n - 1 - j) * (1 - q ^ (2 * n - j)) := by
      rw [show 2 * n - j = (2 * n - 1 - j) + 1 by omega, qPochhammer_succ', ← pow_succ']
    have hne1 := hq.poch_q (2 * n - 1 - j)
    have hne2 := hq.poch_q j
    have hne3 : (1 : F) - q ^ (2 * n - j) ≠ 0 :=
      sub_ne_zero.mpr (hq.2 _ (by omega)).symm
    have hz : (q : F) ^ (n : ℕ) = q ^ ((j : ℤ) - n) * q ^ (2 * n - j) := by
      rw [← zpow_natCast, ← zpow_natCast q (2 * n - j), ← zpow_add₀ hq0]
      congr 1; push_cast [hj'.le]; ring
    simp only [gP, hH, hs, zpow_add₀ hq0, hz]
    field_simp
    ring
  rw [sum_range_succ, sum_congr rfl hterm]
  have hlast : q ^ n * (gP q P (((2 * n : ℕ) : ℤ) - n) / ((q; q)_(2 * n - 2 * n) *
      (q; q)_(2 * n))) - gP q (fun k ↦ P k + k) (((2 * n : ℕ) : ℤ) - n) /
      ((q; q)_(2 * n - 2 * n) * (q; q)_(2 * n)) = 0 := by
    simp only [gP, zpow_add₀ hq0, show ((2 * n : ℕ) : ℤ) - n = n by push_cast; ring, zpow_natCast]
    ring
  rw [hlast, add_zero, show 2 * n = n + n by ring, sum_range_add, ← sum_range_reflect,
    ← sum_add_distrib]
  refine sum_eq_zero fun j hj ↦ ?_
  have hj' : j < n := mem_range.mp hj
  rw [show ((n - 1 - j : ℕ) : ℤ) - n = -(j : ℤ) - 1 by omega,
    show ((n + j : ℕ) : ℤ) - n = j by push_cast; ring,
    show 2 * n - 1 - (n - 1 - j) = n + j by omega,
    show 2 * n - 1 - (n + j) = n - 1 - j by omega, neg_one_zpow_reflect, ← hP j]
  ring

/-- The chain (Lemma 2.1 with `ρ₁, ρ₂ → ∞`): `α′ₙ = aⁿq^{n²}αₙ`, `β′ₙ = Σⱼ aʲq^{j²}βⱼ/(q)_{n−j}`. -/
theorem chain {a q : F} (hq : Gen q) (ha : ∀ k, (a * q; q)_k ≠ 0) (α β : ℕ → F)
    (h : Bailey.IsBaileyPair a q α β) :
    Bailey.IsBaileyPair a q (fun n ↦ a ^ n * q ^ (n ^ 2) * α n)
      (fun n ↦ ∑ j ∈ range (n + 1), a ^ j * q ^ (j ^ 2) * bInv (q; q)_(n - j) * β j) :=
  Bailey.qBaileyLemma_limit a q α β _ _ h (fun k ↦ isUnit_iff_ne_zero.mpr (hq.poch_q k))
    (fun k ↦ isUnit_iff_ne_zero.mpr (ha k)) (fun _ ↦ rfl) (fun _ ↦ rfl)

lemma poch_succ_q (q : F) (m : ℕ) : (q; q)_(m + 1) = (q; q)_m * (1 - q ^ (m + 1)) := by
  rw [qPochhammer_succ', ← pow_succ']

/-- The telescoping sum behind Lemma 2.4 with `b → 0` (`n = j + d`, `k = j + i`). -/
lemma tele {q : F} (hq : Gen q) (d j : ℕ) :
    ∑ i ∈ range (d + 1), q ^ ((j + i) ^ 2) * (1 - q ^ (2 * (j + i) + 1)) /
      ((q; q)_(d - i) * (q; q)_(2 * j + d + i + 1)) =
    q ^ (j ^ 2) / ((q; q)_d * (q; q)_(2 * j + d)) := by
  induction d generalizing j with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, add_zero, Nat.sub_zero, poch_succ_q]
    have := hq.poch_q (2 * j)
    have := hq.poch_q 0
    have h1 : (1 : F) - q ^ (2 * j + 1) ≠ 0 := sub_ne_zero.mpr (hq.2 _ (by omega)).symm
    field_simp
  | succ d ih =>
    rw [sum_range_succ']
    have e : ∀ i ∈ range (d + 1), q ^ ((j + (i + 1)) ^ 2) * (1 - q ^ (2 * (j + (i + 1)) + 1)) /
        ((q; q)_(d + 1 - (i + 1)) * (q; q)_(2 * j + (d + 1) + (i + 1) + 1)) =
        q ^ ((j + 1 + i) ^ 2) * (1 - q ^ (2 * (j + 1 + i) + 1)) /
        ((q; q)_(d - i) * (q; q)_(2 * (j + 1) + d + i + 1)) := fun i _ ↦ by
      rw [show j + (i + 1) = j + 1 + i by ring, show d + 1 - (i + 1) = d - i by omega,
        show 2 * j + (d + 1) + (i + 1) + 1 = 2 * (j + 1) + d + i + 1 by ring]
    rw [sum_congr rfl e, ih (j + 1)]
    simp only [add_zero, Nat.sub_zero, show 2 * (j + 1) + d = 2 * j + d + 1 + 1 by ring,
      show 2 * j + (d + 1) = 2 * j + d + 1 by ring, poch_succ_q]
    have := hq.poch_q d
    have := hq.poch_q (2 * j + d)
    have h1 : (1 : F) - q ^ (d + 1) ≠ 0 := sub_ne_zero.mpr (hq.2 _ (by omega)).symm
    have h2 : (1 : F) - q ^ (2 * j + d + 1) ≠ 0 := sub_ne_zero.mpr (hq.2 _ (by omega)).symm
    have h3 : (1 : F) - q ^ (2 * j + d + 1 + 1) ≠ 0 := sub_ne_zero.mpr (hq.2 _ (by omega)).symm
    field_simp
    ring

/-- **Lemma 2.4** (Lovejoy, *A Bailey lattice*) with `a = 1`, `b → 0`: a Bailey pair relative to
`1` gives one relative to `q` with `α′ₙ = q^{n²}(1 − q^{2n+1})/(1 − q)·Σ_{j≤n} q^{−j²}αⱼ`,
`β′ = β`. -/
theorem lattice {q : F} (hq : Gen q) (α β : ℕ → F) (h : Bailey.IsBaileyPair 1 q α β) :
    Bailey.IsBaileyPair q q (fun n ↦ q ^ (n ^ 2) * (1 - q ^ (2 * n + 1)) / (1 - q) *
      ∑ j ∈ range (n + 1), α j / q ^ (j ^ 2)) β := by
  rw [isBaileyPair_iff hq (one_mul_poch_ne hq)] at h
  rw [isBaileyPair_iff hq hq.poch_qq]
  intro n
  rw [h n]
  simp_rw [mul_sum, sum_div]
  rw [sum_triangle_reindex n (fun j k ↦ q ^ (k ^ 2) * (1 - q ^ (2 * k + 1)) / (1 - q) *
    (α j / q ^ (j ^ 2)) / ((q; q)_(n - k) * (q * q; q)_(n + k)))]
  refine sum_congr rfl fun j hj ↦ ?_
  obtain ⟨d, rfl⟩ : ∃ d, n = j + d := ⟨n - j, by have := mem_range.mp hj; omega⟩
  have hq1 : (1 : F) - q ≠ 0 := sub_ne_zero.mpr (by simpa using (hq.2 1 le_rfl).symm)
  have hqj : q ^ (j ^ 2) ≠ 0 := pow_ne_zero _ hq.ne_zero
  have key : ∀ i ∈ range (j + d - j + 1), q ^ ((j + i) ^ 2) * (1 - q ^ (2 * (j + i) + 1)) /
      (1 - q) * (α j / q ^ (j ^ 2)) / ((q; q)_(j + d - (j + i)) * (q * q; q)_(j + d + (j + i))) =
      α j / q ^ (j ^ 2) * (q ^ ((j + i) ^ 2) * (1 - q ^ (2 * (j + i) + 1)) /
        ((q; q)_(d - i) * (q; q)_(2 * j + d + i + 1))) := fun i _ ↦ by
    rw [show j + d - (j + i) = d - i by omega, show 2 * j + d + i + 1 = (j + d + (j + i)) + 1 by
      ring, qPochhammer_succ]
    have := hq.poch_q (d - i)
    have := hq.poch_qq (j + d + (j + i))
    field_simp
  rw [sum_congr rfl key, ← mul_sum, Nat.add_sub_cancel_left, tele hq d j, one_mul,
    show j + d + j = 2 * j + d by ring]
  have := hq.poch_q d
  have := hq.poch_q (2 * j + d)
  field_simp

/-- `(q⁻¹; q⁻¹)_m = (−1)^m q^{−m(m+1)/2}(q; q)_m`. -/
lemma poch_inv {q : F} (hq : Gen q) (m : ℕ) :
    (q⁻¹; q⁻¹)_m = (-1) ^ m * q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) * (q; q)_m := by
  induction m with
  | zero => simp [qPochhammer]
  | succ m ih =>
    have hq0 := hq.ne_zero
    rw [qPochhammer_succ', ih, poch_succ_q, Nat.choose_succ_succ (m + 1), Nat.choose_one_right]
    push_cast
    rw [neg_add, zpow_add₀ hq0, zpow_neg q ((m : ℤ) + 1),
      show q ^ ((m : ℤ) + 1) = q ^ (m + 1) by norm_cast]
    have e : q⁻¹ * q⁻¹ ^ m = (q ^ (m + 1))⁻¹ := by rw [inv_pow, ← mul_inv, ← pow_succ']
    rw [e]
    have := pow_ne_zero (m + 1) hq0
    field_simp
    ring

/-- **Lemma 2.5** (dual pair), for `a = 1`: if `(α, β)` is a Bailey pair relative to `1` at the
base `q⁻¹`, then `(q^{n²}αₙ, q^{−n²−n}βₙ)` is one at the base `q`. -/
theorem dual {q : F} (hq : Gen q) (α β : ℕ → F) (h : Bailey.IsBaileyPair 1 q⁻¹ α β) :
    Bailey.IsBaileyPair 1 q (fun n ↦ q ^ (n ^ 2) * α n)
      (fun n ↦ q ^ (-((n : ℤ) ^ 2 + n)) * β n) := by
  rw [isBaileyPair_iff hq.inv (one_mul_poch_ne hq.inv)] at h
  rw [isBaileyPair_iff hq (one_mul_poch_ne hq)]
  intro n
  rw [h n, mul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' : r ≤ n := by have := mem_range.mp hr; omega
  have hq0 := hq.ne_zero
  simp only [one_mul, poch_inv hq]
  have h1 := V73.choose_two_cast (n - r + 1)
  have h2 := V73.choose_two_cast (n + r + 1)
  have e : -(((n - r + 1).choose 2 : ℕ) : ℤ) + -(((n + r + 1).choose 2 : ℕ) : ℤ) =
      -((n : ℤ) ^ 2 + n) - (r : ℤ) ^ 2 := by
    push_cast [hr'] at h1 h2 ⊢; nlinarith
  have hs : ((-1 : F) ^ (n - r) * (-1) ^ (n + r)) = 1 := by
    rw [← pow_add, show n - r + (n + r) = 2 * n by omega, pow_mul]; simp
  have := hq.poch_q (n - r)
  have := hq.poch_q (n + r)
  rw [show (-1 : F) ^ (n - r) * q ^ (-(((n - r + 1).choose 2 : ℕ) : ℤ)) * (q; q)_(n - r) *
      ((-1) ^ (n + r) * q ^ (-(((n + r + 1).choose 2 : ℕ) : ℤ)) * (q; q)_(n + r)) =
      ((-1) ^ (n - r) * (-1) ^ (n + r)) * (q ^ (-(((n - r + 1).choose 2 : ℕ) : ℤ)) *
        q ^ (-(((n + r + 1).choose 2 : ℕ) : ℤ))) * ((q; q)_(n - r) * (q; q)_(n + r)) by ring,
    hs, ← zpow_add₀ hq0, e, sub_eq_add_neg, zpow_add₀ hq0, zpow_neg, ← zpow_natCast,
    show (((r ^ 2 : ℕ) : ℤ)) = (r : ℤ) ^ 2 by push_cast; ring]
  field_simp
  rw [mul_assoc, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, mul_one]

lemma poch_q_eq {q : F} (hq : Gen q) (m : ℕ) :
    (q; q)_m = (1 - q) * (q * q; q)_m / (1 - q ^ (m + 1)) := by
  have h1 := poch_succ_q q m
  have h2 : (q; q)_(m + 1) = (1 - q) * (q * q; q)_m := qPochhammer_succ
  rw [eq_div_iff (sub_ne_zero.mpr (hq.2 _ (by omega)).symm), ← h2, h1]

/-- The `α′` of Step 7: `α′₀ = α₀`, `α′ₙ = (1 − q)αₙ/(1 − q^{2n+1}) −
q^{2n−1}(1 − q)αₙ₋₁/(1 − q^{2n−1})`. -/
def aabα (q : F) (α : ℕ → F) : ℕ → F
  | 0 => α 0
  | m + 1 => (1 - q) / (1 - q ^ (2 * m + 3)) * α (m + 1) -
      q ^ (2 * m + 1) * (1 - q) / (1 - q ^ (2 * m + 1)) * α m

/-- **Step 7** (Lemma 2.2, Agarwal–Andrews–Bressoud, with `a = q`, `ρ = σ = √q`): a Bailey pair
relative to `q` gives one relative to `1` with the same `β`. -/
theorem aab {q : F} (hq : Gen q) (α β : ℕ → F) (h : Bailey.IsBaileyPair q q α β) :
    Bailey.IsBaileyPair 1 q (aabα q α) β := by
  rw [isBaileyPair_iff hq hq.poch_qq] at h
  rw [isBaileyPair_iff hq (one_mul_poch_ne hq)]
  intro n
  rw [h n]
  have hq1 : (1 : F) - q ≠ 0 := sub_ne_zero.mpr (by simpa using (hq.2 1 le_rfl).symm)
  have hne : ∀ j : ℕ, (1 : F) - q ^ (j + 1) ≠ 0 := fun j ↦
    sub_ne_zero.mpr (hq.2 _ (by omega)).symm
  set A : ℕ → F := fun k ↦ (1 - q) / (1 - q ^ (2 * k + 1)) with hA
  set B : ℕ → F := fun k ↦ q ^ (2 * k + 1) * (1 - q) / (1 - q ^ (2 * k + 1)) with hB
  set D : ℕ → F := fun k ↦ (q; q)_(n - k) * (1 * q; q)_(n + k) with hD
  have hA0 : A 0 = 1 := by simp only [hA, mul_zero, zero_add, pow_one]; exact div_self hq1
  have t1 : ∑ k ∈ range (n + 1), aabα q α k / D k = ∑ k ∈ range n,
      (A (k + 1) * α (k + 1) / D (k + 1) - B k * α k / D (k + 1)) + α 0 / D 0 := by
    rw [sum_range_succ']
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [aabα, hA, hB, show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
    ring
  have t2 : ∑ k ∈ range (n + 1), A k * α k / D k =
      ∑ k ∈ range n, A (k + 1) * α (k + 1) / D (k + 1) + A 0 * α 0 / D 0 := sum_range_succ' _ _
  have t3 : ∑ k ∈ range (n + 1), A k * α k / D k =
      ∑ k ∈ range n, A k * α k / D k + A n * α n / D n := sum_range_succ _ _
  have hsplit : ∑ k ∈ range (n + 1), aabα q α k / D k =
      ∑ k ∈ range n, (A k * α k / D k - B k * α k / D (k + 1)) + A n * α n / D n := by
    rw [t1, sum_sub_distrib, sum_sub_distrib]
    rw [hA0, one_mul] at t2
    linear_combination t3 - t2
  have hR : ∑ r ∈ range (n + 1), aabα q α r / ((q; q)_(n - r) * (1 * q; q)_(n + r)) =
      ∑ k ∈ range (n + 1), aabα q α k / D k := rfl
  rw [hR, hsplit, sum_range_succ]
  congr 1
  · refine sum_congr rfl fun k hk ↦ ?_
    obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - k - 1, by have := mem_range.mp hk; omega⟩
    simp only [hA, hB, hD, one_mul, show k + 1 + d - k = d + 1 by omega,
      show k + 1 + d - (k + 1) = d by omega, show k + 1 + d + (k + 1) = (k + 1 + d + k) + 1 by ring,
      poch_succ_q]
    rw [show (q; q)_(k + 1 + d + k) * (1 - q ^ (k + 1 + d + k + 1)) =
      (q; q)_(k + 1 + d + k + 1) from (poch_succ_q q _).symm, qPochhammer_succ (a := q)]
    have := hq.poch_q d
    have := hq.poch_q (k + 1 + d + k)
    have := hq.poch_qq (k + 1 + d + k)
    have := hne d
    have := hne (2 * k)
    have := hne (k + 1 + d + k)
    rw [poch_q_eq hq (k + 1 + d + k)]
    field_simp
    ring
  · simp only [hA, hD, one_mul, Nat.sub_self, show n + n = 2 * n by ring]
    have := hq.poch_qq (2 * n)
    have := hq.poch_q 0
    have := hne (2 * n)
    rw [poch_q_eq hq (2 * n)]
    field_simp

/-! ## Assembly: Theorem 1.1 (i) of Lovejoy -/

/-- `(Aj² + Bj)/2`. -/
def PQ (A B : ℤ) (j : ℤ) : ℤ := (A * j ^ 2 + B * j) / 2

lemma two_PQ (A B j : ℤ) (h : Even (A + B)) : 2 * PQ A B j = A * j ^ 2 + B * j := by
  apply Int.mul_ediv_cancel'
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self (j - 1)
  obtain ⟨c, hc⟩ := h
  exact ⟨A * t + c * j, by linear_combination A * ht + j * hc⟩

lemma PQ_zero (A B : ℤ) : PQ A B 0 = 0 := by simp [PQ]

lemma sum_αsym_Icc (g : ℤ → F) (n : ℕ) :
    ∑ j ∈ range (n + 1), αsym g j = ∑ ν ∈ Icc (-(n : ℤ)) n, g ν := by
  induction n with
  | zero => simp [αsym]
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h1 : Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-(n : ℤ) - 1) (insert ((n : ℤ) + 1) (Icc (-(n : ℤ)) n)) := by
      rw [insert_Icc_right_eq_Icc_add_one (by omega), insert_Icc_left_eq_Icc_sub_one (by omega)]
      congr 1; push_cast; ring
    rw [h1, sum_insert (by rw [mem_insert, mem_Icc]; omega), sum_insert (by rw [mem_Icc]; omega),
      αsym,
      ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero n))]
    push_cast
    rw [show -(n : ℤ) - 1 = -((n : ℤ) + 1) by ring]
    ring

lemma αsym_zero_eq {g : ℤ → F} : αsym g 0 = g 0 := by simp [αsym]

/-- The chain relative to `1` raises `A` by `2`. -/
lemma chain_PQ (q : F) (hq : q ≠ 0) (A B : ℤ) (h : Even (A + B)) (n : ℕ) :
    (1 : F) ^ n * q ^ (n ^ 2) * αsym (gP q (PQ A B)) n = αsym (gP q (PQ (A + 2) B)) n := by
  have e : ∀ j : ℤ, PQ (A + 2) B j = PQ A B j + j ^ 2 := fun j ↦ by
    have h1 := two_PQ A B j h
    have h2 := two_PQ (A + 2) B j (by rw [show A + 2 + B = A + B + 2 by ring]; exact h.add even_two)
    linarith
  rcases n with _ | n
  · simp [αsym, gP, PQ_zero]
  · have h1 : q ^ ((n + 1) ^ 2) = q ^ (((n + 1 : ℕ) : ℤ) ^ 2) := by
      rw [← zpow_natCast]; congr 1
    have h2 : q ^ ((n + 1) ^ 2) = q ^ ((-((n + 1 : ℕ) : ℤ)) ^ 2) := by
      rw [h1]; congr 1
    simp only [αsym, ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero n)), gP, e,
      zpow_add₀ hq, one_pow, one_mul]
    rw [mul_add]
    nth_rewrite 1 [h1]
    rw [h2]
    ring

/-- After `r` rounds of (chain, change of base) from the unit pair: `A = B = 2r + 1`. -/
noncomputable def βR (q : F) : ℕ → ℕ → F
  | 0 => fun n ↦ if n = 0 then 1 else 0
  | r + 1 => fun n ↦ q ^ n * ∑ j ∈ range (n + 1), (1 : F) ^ j * q ^ (j ^ 2) *
      bInv (q; q)_(n - j) * βR q r j

lemma unit_PQ (q : F) : RogersRamanujan.α₁ q = αsym (gP q (PQ 1 1)) := by
  funext n
  rcases n with _ | n
  · simp [RogersRamanujan.α₁, αsym, gP, PQ_zero]
  · have h1 := V73.choose_two_cast (n + 1)
    have e1 : PQ 1 1 ((n + 1 : ℕ) : ℤ) = (((n + 1).choose 2 + (n + 1) : ℕ) : ℤ) := by
      have := two_PQ 1 1 ((n + 1 : ℕ) : ℤ) ⟨1, rfl⟩
      push_cast at h1 this ⊢; linarith
    have e2 : PQ 1 1 (-((n + 1 : ℕ) : ℤ)) = (((n + 1).choose 2 : ℕ) : ℤ) := by
      have := two_PQ 1 1 (-((n + 1 : ℕ) : ℤ)) ⟨1, rfl⟩
      push_cast at h1 this ⊢; linarith
    simp only [RogersRamanujan.α₁, αsym, ite_eq_right_of_eq_false _ _ (eq_false
      (Nat.succ_ne_zero n)), gP, e1, e2, zpow_natCast, zpow_neg]
    rw [← inv_pow, inv_neg, inv_one]
    ring

theorem stageR {q : F} (hq : Gen q) (r : ℕ) :
    Bailey.IsBaileyPair 1 q (αsym (gP q (PQ (2 * r + 1) (2 * r + 1)))) (βR q r) := by
  induction r with
  | zero =>
    have := isBaileyPair_α₁_β (q := q)
      (fun k ↦ isUnit_iff_ne_zero.mpr (hq.poch_q k))
    rw [unit_PQ q] at this
    convert this using 2
    · simp
    · funext n; simp [βR, RogersRamanujan.β]
  | succ r ih =>
    have hc := chain hq (one_mul_poch_ne hq) _ _ ih
    have hA : Even ((2 * r + 1 : ℤ) + (2 * r + 1)) := ⟨2 * r + 1, rfl⟩
    rw [show (fun n ↦ (1 : F) ^ n * q ^ (n ^ 2) * αsym (gP q (PQ (2 * r + 1) (2 * r + 1))) n) =
      αsym (gP q (PQ ((2 * r + 1) + 2) (2 * r + 1))) from
        funext (chain_PQ q hq.ne_zero _ _ hA)] at hc
    have hb := bis hq (PQ ((2 * r + 1) + 2) (2 * r + 1)) (fun j ↦ by
      have h1 := two_PQ ((2 * r + 1) + 2) (2 * r + 1) j ⟨2 * r + 2, by ring⟩
      have h2 := two_PQ ((2 * r + 1) + 2) (2 * r + 1) (-j - 1) ⟨2 * r + 2, by ring⟩
      linarith) _ hc
    have e : (fun j ↦ PQ ((2 * r + 1) + 2) (2 * r + 1) j + j) =
        PQ (2 * ((r + 1 : ℕ) : ℤ) + 1) (2 * ((r + 1 : ℕ) : ℤ) + 1) := funext fun j ↦ by
      have h1 := two_PQ ((2 * r + 1) + 2) (2 * r + 1) j ⟨2 * r + 2, by ring⟩
      have h2 := two_PQ (2 * ((r + 1 : ℕ) : ℤ) + 1) (2 * ((r + 1 : ℕ) : ℤ) + 1) j
        ⟨2 * r + 3, by push_cast; ring⟩
      push_cast at h2 ⊢; linarith
    rw [e] at hb
    exact hb

/-- The `β` of the chain (`qBaileyLemma_limit`). -/
noncomputable def chainβ (a q : F) (β : ℕ → F) (n : ℕ) : F :=
  ∑ j ∈ range (n + 1), a ^ j * q ^ (j ^ 2) * bInv (q; q)_(n - j) * β j

theorem chain_iter {a q : F} (hq : Gen q) (ha : ∀ k, (a * q; q)_k ≠ 0) (α β : ℕ → F)
    (h : Bailey.IsBaileyPair a q α β) (c : ℕ) :
    Bailey.IsBaileyPair a q (fun n ↦ (a ^ n * q ^ (n ^ 2)) ^ c * α n) ((chainβ a q)^[c] β) := by
  induction c with
  | zero => simpa using h
  | succ c ih =>
    rw [Function.iterate_succ_apply']
    have := chain hq ha _ _ ih
    have e : (fun n ↦ (a ^ n * q ^ (n ^ 2)) ^ (c + 1) * α n) =
        fun n ↦ a ^ n * q ^ (n ^ 2) * ((a ^ n * q ^ (n ^ 2)) ^ c * α n) := funext fun n ↦ by ring
    rw [e]
    exact this

lemma gP_shift {q : F} (hq0 : q ≠ 0) (P Q : ℤ → ℤ) (h : ∀ j, Q j = j ^ 2 + P j) (j : ℤ) :
    gP q Q j = q ^ (j ^ 2) * gP q P j := by
  rw [gP, gP, h, zpow_add₀ hq0]; ring

lemma gP_inv (q : F) (P : ℤ → ℤ) : gP q⁻¹ P = gP q (fun j ↦ -P j) := by
  funext j; simp [gP, zpow_neg]

lemma αsym_mul (q : F) (g h : ℤ → F) (hg : ∀ j : ℤ, h j = q ^ (j ^ 2) * g j) (n : ℕ) :
    q ^ (n ^ 2) * αsym g n = αsym h n := by
  rcases n with _ | n
  · simp [αsym, hg]
  · have h1 : q ^ ((n + 1) ^ 2) = q ^ (((n + 1 : ℕ) : ℤ) ^ 2) := by
      rw [← zpow_natCast]; congr 1
    have h2 : q ^ ((n + 1) ^ 2) = q ^ ((-((n + 1 : ℕ) : ℤ)) ^ 2) := by
      rw [h1]; congr 1
    simp only [αsym, ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero n)), hg]
    rw [mul_add]
    nth_rewrite 1 [h1]
    rw [h2]

lemma PQ_add_two (A B : ℤ) (h : Even (A + B)) (j : ℤ) : PQ (A + 2) B j = j ^ 2 + PQ A B j := by
  have h1 := two_PQ A B j h
  have h2 := two_PQ (A + 2) B j (by rw [show A + 2 + B = A + B + 2 by ring]; exact h.add even_two)
  linarith

lemma PQ_dual (A B : ℤ) (h : Even (A + B)) (j : ℤ) : PQ (2 - A) (-B) j = j ^ 2 + -PQ A B j := by
  have h1 := two_PQ A B j h
  have h2 := two_PQ (2 - A) (-B) j
    (by rw [show 2 - A + -B = 2 - (A + B) by ring]; exact even_two.sub h)
  linarith

lemma pow_αsym_PQ {q : F} (hq0 : q ≠ 0) (A B : ℤ) (h : Even (A + B)) (c n : ℕ) :
    ((1 : F) ^ n * q ^ (n ^ 2)) ^ c * αsym (gP q (PQ A B)) n =
      αsym (gP q (PQ (A + 2 * c) B)) n := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ', mul_assoc, ih, one_pow, one_mul]
    apply αsym_mul
    intro j
    apply gP_shift hq0
    intro i
    rw [show A + 2 * ((c + 1 : ℕ) : ℤ) = (A + 2 * c) + 2 by push_cast; ring]
    exact PQ_add_two _ _
      (by rw [show A + 2 * c + B = A + B + 2 * c by ring]; exact h.add (even_two_mul _)) i

/-- `r` rounds of Step 2, then `c` chains: `A = 2r + 2c + 1`, `B = 2r + 1`. -/
theorem stageC {q : F} (hq : Gen q) (r c : ℕ) :
    Bailey.IsBaileyPair 1 q (αsym (gP q (PQ (2 * r + 1 + 2 * c) (2 * r + 1))))
      ((chainβ 1 q)^[c] (βR q r)) := by
  have := chain_iter hq (one_mul_poch_ne hq) _ _ (stageR hq r) c
  have e : (fun n : ℕ ↦ ((1 : F) ^ n * q ^ (n ^ 2)) ^ c *
      αsym (gP q (PQ (2 * r + 1) (2 * r + 1))) n) =
      αsym (gP q (PQ (2 * r + 1 + 2 * c) (2 * r + 1))) :=
    funext (pow_αsym_PQ hq.ne_zero _ _ ⟨2 * r + 1, rfl⟩ c)
  rw [e] at this
  exact this

/-- Lovejoy's `β` in Theorem 1.1 (i), built step by step. -/
noncomputable def βL (q : F) (r c K : ℕ) : ℕ → F :=
  (chainβ q q)^[K] fun n ↦ q ^ (-((n : ℤ) ^ 2 + n)) * (chainβ 1 q⁻¹)^[c] (βR q⁻¹ r) n

/-- Lovejoy's Theorem 1.1 (i) as a Bailey pair relative to `q`, before the sums are expanded. -/
theorem lovejoy_i {q : F} (hq : Gen q) (r c K : ℕ) :
    Bailey.IsBaileyPair q q (fun n ↦ (q ^ n * q ^ (n ^ 2)) ^ K * (q ^ (n ^ 2) *
      (1 - q ^ (2 * n + 1)) / (1 - q) * ∑ ν ∈ Icc (-(n : ℤ)) n,
        gP q (PQ (-(2 * r + 1 + 2 * c)) (-(2 * r + 1))) ν)) (βL q r c K) := by
  have h1 := stageC hq.inv r c
  have h2 := dual hq _ _ h1
  have hE : Even ((2 * (r : ℤ) + 1 + 2 * c) + (2 * r + 1)) := ⟨2 * r + 1 + c, by ring⟩
  have e2 : (fun n : ℕ ↦ q ^ (n ^ 2) * αsym (gP q⁻¹ (PQ (2 * r + 1 + 2 * c) (2 * r + 1))) n) =
      αsym (gP q (PQ (2 - (2 * r + 1 + 2 * c)) (-(2 * r + 1)))) := funext fun n ↦ by
    apply αsym_mul
    intro j
    rw [gP_inv]
    exact gP_shift hq.ne_zero _ _ (PQ_dual _ _ hE) j
  rw [e2] at h2
  have h3 := lattice hq _ _ h2
  have e3 : ∀ n : ℕ, ∑ j ∈ range (n + 1),
      αsym (gP q (PQ (2 - (2 * r + 1 + 2 * c)) (-(2 * r + 1)))) j / q ^ (j ^ 2) =
      ∑ ν ∈ Icc (-(n : ℤ)) n, gP q (PQ (-(2 * r + 1 + 2 * c)) (-(2 * r + 1))) ν := fun n ↦ by
    rw [← sum_αsym_Icc]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [eq_comm, eq_div_iff (pow_ne_zero _ hq.ne_zero), mul_comm]
    refine αsym_mul q _ _ (fun i ↦ gP_shift hq.ne_zero _ _ (fun m ↦ ?_) i) j
    rw [show 2 - (2 * (r : ℤ) + 1 + 2 * c) = -(2 * r + 1 + 2 * c) + 2 by ring]
    exact PQ_add_two _ _ ⟨-(2 * r + 1 + c), by ring⟩ m
  simp_rw [e3] at h3
  exact chain_iter hq hq.poch_qq _ _ h3 K

/-! ## Specialisation to `q = X`: the pair `(α2, β2)` of Theorem 113 -/

section Laurent

open Theorem31 V105 WithZero
open scoped LaurentSeries

variable {K : Type*} [Field K]

lemma gen_pp : Gen (pp : K⸨X⸩) := ⟨pp_ne_zero, fun j hj h ↦ by
  have := congrArg Valued.v h
  rw [Theorem31.v_pp_pow, map_one, ← exp_zero, exp_inj] at this
  omega⟩

/-- `α2` (Theorem 113, relative to `q`) is the `α` of `lovejoy_i` with `r = k − ℓ`, `c = ℓ`,
`K = k`. -/
lemma α2_eq (k ℓ n : ℕ) (hℓ : ℓ ≤ k) :
    α2 (K := K) k ℓ n = (pp ^ n * pp ^ (n ^ 2)) ^ k * (pp ^ (n ^ 2) * (1 - pp ^ (2 * n + 1)) /
      (1 - pp) * ∑ ν ∈ Icc (-(n : ℤ)) n,
        gP pp (PQ (-(2 * ((k - ℓ : ℕ) : ℤ) + 1 + 2 * ℓ)) (-(2 * ((k - ℓ : ℕ) : ℤ) + 1))) ν) := by
  rw [α2]
  have hs : ∀ ν ∈ Icc (-(n : ℤ)) n, (-1 : K⸨X⸩) ^ ν * (pp : K⸨X⸩) ^ (-eν k ℓ ν) =
      gP pp (PQ (-(2 * ((k - ℓ : ℕ) : ℤ) + 1 + 2 * ℓ)) (-(2 * ((k - ℓ : ℕ) : ℤ) + 1))) ν :=
    fun ν _ ↦ by
      rw [gP]
      congr 2
      have h1 := two_eν k ℓ ν
      have h2 := two_PQ (-(2 * ((k - ℓ : ℕ) : ℤ) + 1 + 2 * ℓ)) (-(2 * ((k - ℓ : ℕ) : ℤ) + 1)) ν
        ⟨-(2 * ((k - ℓ : ℕ) : ℤ) + 1 + ℓ), by ring⟩
      push_cast [hℓ] at h2 ⊢
      linarith
  rw [sum_congr rfl hs]
  have he : (pp : K⸨X⸩) ^ (((k : ℤ) + 1) * n ^ 2 + k * n) =
      (pp ^ n * pp ^ (n ^ 2)) ^ k * pp ^ (n ^ 2) := by
    rw [← pow_add, ← pow_mul, ← pow_add, ← zpow_natCast]
    congr 1
    push_cast
    ring
  rw [he]
  ring

/-- **`β2` is Lovejoy's `β`** (Theorem 1.1 (i) of Lovejoy 2014, `ℓ_L = k − ℓ`, `K = k`):
`β2 k ℓ` is obtained from the unit pair by `k − ℓ` rounds of (chain, change of base), `ℓ`
chains, the dual pair, the lattice step and `k` chains relative to `q`. -/
theorem β2_eq (k ℓ : ℕ) (hℓ : ℓ ≤ k) : β2 (K := K) k ℓ = βL pp (k - ℓ) ℓ k := by
  have hp := lovejoy_i (gen_pp (K := K)) (k - ℓ) ℓ k
  have hp' : Bailey.IsBaileyPair (pp : K⸨X⸩) pp (α2 k ℓ) (βL pp (k - ℓ) ℓ k) := by
    convert hp using 1
    funext n
    exact α2_eq k ℓ n hℓ
  rw [isBaileyPair_iff gen_pp gen_pp.poch_qq] at hp'
  funext n
  rw [hp' n, β2]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [show ((pp : K⸨X⸩); pp)_(n + r + 1) = (1 - pp) * (pp * pp; pp)_(n + r) from
    qPochhammer_succ]
  have := (gen_pp (K := K)).poch_q (n - r)
  have := (gen_pp (K := K)).poch_qq (n + r)
  have : (1 : K⸨X⸩) - pp ≠ 0 := sub_ne_zero.mpr (by simpa using ((gen_pp (K := K)).2 1 le_rfl).symm)
  field_simp

end Laurent

end MockTheta.Lovejoy
