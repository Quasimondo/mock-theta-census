module

public import MockTheta.LovejoyPairs
import Mathlib.Tactic

/-!
# v244 Lemma P329 (a): two elementary Bailey pairs

Over a field `F` in which `q ≠ 0` is not a root of unity (`Lovejoy.Gen q`):

* `t2_unit_sum`: the unit Bailey pair relative to any `b` with `(bq; q)_k ≠ 0`,
  `Σ_{k≤m} (1 − bq^{2k})(b)_k(−1)^k q^{C(k,2)}/((1 − b)(q)_k(q)_{m−k}(bq)_{m+k}) = δ_{m0}`, written
  with `(bq)_{k−1}` in place of `(b)_k/(1 − b)`, by a telescoping sum;
* `t2_bailey_inversion`: **Bailey inversion** (Andrews, *Pacific J. Math.* 114 (1984), (2.2)): if
  `α₀ = β₀` and `α_r = (1 − aq^{2r}) Σ_{j≤r} (aq)_{r+j−1}/(q)_{r−j} (−1)^{r−j} q^{C(r−j,2)} β_j`
  (`r ≥ 1`), then `(α, β)` is a Bailey pair relative to `a`;
* `lemmaP329_a`: the two pairs of v244, by the proof there (Bailey inversion and the coupled
  recurrences of `S_r = W(2r, r)` and `T_r = W(2r − 1, r − 1)`).
-/

@[expose] public section

open Finset
open scoped QTheory

namespace MockTheta.T2

variable {F : Type*} [Field F]

/-! ## The unit Bailey pair relative to `b`, by telescoping -/

/-- The terms of the unit Bailey relation relative to `b`: `1/((q)_m(bq)_m)` at `k = 0`, and
`(1 − bq^{2k})(bq)_{k−1}(−1)^k q^{C(k,2)}/((q)_k(q)_{m−k}(bq)_{m+k})` for `k ≥ 1`. -/
noncomputable def t2_u (q b : F) (m k : ℕ) : F :=
  if k = 0 then 1 / ((q; q)_m * (b * q; q)_m) else
    (1 - b * q ^ (2 * k)) * (b * q; q)_(k - 1) * (-1) ^ k * q ^ k.choose 2 /
      ((q; q)_k * (q; q)_(m - k) * (b * q; q)_(m + k))

section unit

variable {q b : F} (hq : ∀ k, (q; q)_k ≠ 0) (hb : ∀ k, (b * q; q)_k ≠ 0)
include hq hb

omit hb in
lemma t2_one_sub_ne (n : ℕ) : 1 - q * q ^ n ≠ 0 := by
  have := hq (n + 1); rw [qPochhammer_succ'] at this; exact right_ne_zero_of_mul this

omit hq in
lemma t2_one_sub_b_ne (n : ℕ) : 1 - b * q * q ^ n ≠ 0 := by
  have := hb (n + 1); rw [qPochhammer_succ'] at this; exact right_ne_zero_of_mul this

/-- The partial sums: for `m = K + 1 + p`,
`Σ_{k≤K} u_k = (−1)^K q^{C(K+1,2)}(bq)_K/((q)_K(q)_p(bq)_{m+K}(1 − q^m))`. -/
lemma t2_u_partial (K p : ℕ) :
    ∑ k ∈ range (K + 1), t2_u q b (K + 1 + p) k =
      (-1) ^ K * q ^ (K + 1).choose 2 * (b * q; q)_K /
        ((q; q)_K * (q; q)_p * (b * q; q)_(K + 1 + p + K) * (1 - q * q ^ (K + p))) := by
  induction K generalizing p with
  | zero =>
    have h1 := t2_one_sub_ne hq p
    have e : (q; q)_(0 + 1 + p) = (q; q)_p * (1 - q * q ^ (0 + p)) := by
      rw [show 0 + 1 + p = p + 1 by ring, qPochhammer_succ', zero_add]
    simp only [t2_u, e]
    rw [show 0 + 1 + p + 0 = 0 + 1 + p by ring]
    field_simp
    simp
  | succ K ih =>
    rw [sum_range_succ, show K + 1 + 1 + p = K + 1 + (p + 1) by ring, ih (p + 1)]
    have hK := hq K
    have hp := hq p
    have hbK := hb K
    have hb2 := hb (K + 1 + (p + 1) + K)
    have n1 := t2_one_sub_ne hq (K + (p + 1))
    have n2 := t2_one_sub_ne hq K
    have n3 := t2_one_sub_ne hq p
    have n4 := t2_one_sub_b_ne hb (K + 1 + (p + 1) + K)
    have e1 : (q; q)_(K + 1) = (q; q)_K * (1 - q * q ^ K) := qPochhammer_succ'
    have e2 : (q; q)_(p + 1) = (q; q)_p * (1 - q * q ^ p) := qPochhammer_succ'
    have e3 : (b * q; q)_(K + 1 + (p + 1) + (K + 1)) =
        (b * q; q)_(K + 1 + (p + 1) + K) * (1 - b * q * q ^ (K + 1 + (p + 1) + K)) := by
      rw [show K + 1 + (p + 1) + (K + 1) = K + 1 + (p + 1) + K + 1 by ring, qPochhammer_succ']
    have e4 : (b * q; q)_(K + 1) = (b * q; q)_K * (1 - b * q * q ^ K) := qPochhammer_succ'
    have e5 : (K + 1 + 1).choose 2 = (K + 1).choose 2 + (K + 1) := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
    have e6 : K + 1 + (p + 1) - (K + 1) = p + 1 := by omega
    simp only [t2_u, show K + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel, e6, e1, e2, e3,
      e4, e5]
    rw [show K + 1 + p = K + (p + 1) by ring]
    field_simp
    ring

/-- **The unit Bailey pair relative to `b`**: `Σ_{k≤m} u_k = δ_{m0}`. -/
theorem t2_unit_sum (m : ℕ) : ∑ k ∈ range (m + 1), t2_u q b m k = if m = 0 then 1 else 0 := by
  rcases m with _ | K
  · simp [t2_u]
  rw [sum_range_succ, show K + 1 = K + 1 + 0 by ring, t2_u_partial hq hb K 0]
  have hK := hq K
  have hb2 := hb (K + 1 + 0 + K)
  have n1 := t2_one_sub_ne hq (K + 0)
  have n4 := t2_one_sub_b_ne hb (K + 1 + 0 + K)
  have e1 : (q; q)_(K + 1) = (q; q)_K * (1 - q * q ^ K) := qPochhammer_succ'
  have e3 : (b * q; q)_(K + 1 + 0 + (K + 1 + 0)) =
      (b * q; q)_(K + 1 + 0 + K) * (1 - b * q * q ^ (K + 1 + 0 + K)) := by
    rw [show K + 1 + 0 + (K + 1 + 0) = K + 1 + 0 + K + 1 by ring, qPochhammer_succ']
  simp only [t2_u, show K + 1 + 0 ≠ 0 by omega, ite_false, Nat.add_sub_cancel, Nat.sub_self,
    qPochhammer_zero, e3, add_zero] at *
  rw [e1]
  field_simp
  ring

end unit

/-! ## Bailey inversion -/

/-- The coefficients of Bailey inversion: `G(0, 0) = 1`, and for `r ≥ 1`
`G(r, j) = (1 − aq^{2r})(aq)_{r+j−1}/(q)_{r−j} · (−1)^{r−j} q^{C(r−j,2)}`. -/
noncomputable def t2_G (a q : F) (r j : ℕ) : F :=
  if r = 0 then (if j = 0 then 1 else 0) else
    (1 - a * q ^ (2 * r)) * (a * q; q)_(r + j - 1) / (q; q)_(r - j) * (-1) ^ (r - j) *
      q ^ (r - j).choose 2

/-- The `α` of Bailey inversion: `α_r = Σ_{j≤r} G(r, j) β_j`. -/
noncomputable def t2_inv (a q : F) (β : ℕ → F) (r : ℕ) : F :=
  ∑ j ∈ range (r + 1), t2_G a q r j * β j

lemma t2_poch_split (a q : F) (j k : ℕ) :
    (a * q; q)_(2 * j + k) = (a * q; q)_(2 * j) * (a * q ^ (2 * j) * q; q)_k := by
  rw [add_comm, qPochhammer_add]; congr 2; ring

lemma t2_G_mul (a q : F) (hq : ∀ k, (q; q)_k ≠ 0) (ha : ∀ k, (a * q; q)_k ≠ 0) (j m k : ℕ)
    (hk : k ≤ m) :
    t2_G a q (j + k) j / ((q; q)_(j + m - (j + k)) * (a * q; q)_(j + m + (j + k))) =
      t2_u q (a * q ^ (2 * j)) m k := by
  have hA := ha (2 * j)
  have hS : ∀ i, (a * q; q)_(2 * j + i) = (a * q; q)_(2 * j) * (a * q ^ (2 * j) * q; q)_i :=
    t2_poch_split a q j
  have hbi : ∀ i, (a * q ^ (2 * j) * q; q)_i ≠ 0 := fun i h ↦
    ha (2 * j + i) (by rw [hS, h, mul_zero])
  rw [show j + m - (j + k) = m - k by omega, show j + m + (j + k) = 2 * j + (m + k) by ring, hS]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [t2_G, t2_u]
    · have e : (a * q; q)_(2 * j) = (a * q; q)_(2 * j - 1) * (1 - a * q ^ (2 * j)) := by
        rw [show 2 * j = 2 * j - 1 + 1 by omega, qPochhammer_succ', mul_assoc, ← pow_succ']
        rw [show 2 * j - 1 + 1 = 2 * j by omega]
      simp only [t2_G, t2_u, add_zero, Nat.sub_self, qPochhammer_zero, pow_zero,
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
    simp only [t2_G, t2_u, show j + k ≠ 0 by omega, show k ≠ 0 by omega, ite_false,
      show j + k - j = k by omega, e]
    have := hbi (m + k)
    have := hq (m - k)
    have := hq k
    rw [show a * q ^ (2 * j) * q ^ (2 * k) = a * q ^ (2 * (j + k)) by ring]
    field_simp

/-- **Bailey inversion** (Andrews 1984, (2.2), the direction used in v244): with `α₀ = β₀` and
`α_r = (1 − aq^{2r}) Σ_{j≤r} (aq)_{r+j−1}/(q)_{r−j} (−1)^{r−j} q^{C(r−j,2)} β_j` for `r ≥ 1`,
`(α, β)` is a Bailey pair relative to `a`. -/
theorem t2_bailey_inversion {a q : F} (hq : Lovejoy.Gen q) (ha : ∀ k, (a * q; q)_k ≠ 0)
    (β : ℕ → F) : Bailey.IsBaileyPair a q (t2_inv a q β) β := by
  rw [Lovejoy.isBaileyPair_iff hq ha]
  intro n
  have hq' : ∀ k, (q; q)_k ≠ 0 := hq.poch_q
  simp only [t2_inv, sum_div]
  simp only [range_eq_Ico]
  rw [← sum_Ico_Ico_comm]
  have hin : ∀ j ∈ Ico 0 (n + 1), ∑ r ∈ Ico j (n + 1),
      t2_G a q r j * β j / ((q; q)_(n - r) * (a * q; q)_(n + r)) =
        β j * (if n - j = 0 then 1 else 0) := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, n = j + m := ⟨n - j, by have := (mem_Ico.1 hj).2; omega⟩
    have hb : ∀ k, (a * q ^ (2 * j) * q; q)_k ≠ 0 := fun k h ↦
      ha (2 * j + k) (by rw [t2_poch_split, h, mul_zero])
    rw [sum_Ico_eq_sum_range, show j + m + 1 - j = m + 1 by omega, Nat.add_sub_cancel_left,
      ← t2_unit_sum hq' hb m, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [← t2_G_mul a q hq' ha j m k (by have := mem_range.1 hk; omega)]
    ring
  rw [sum_congr rfl hin, sum_eq_single n]
  · simp
  · intro j hj hjn
    have := (mem_Ico.1 hj).2
    simp only [show n - j ≠ 0 by omega, ite_false, mul_zero]
  · intro h; exact absurd (mem_Ico.2 ⟨Nat.zero_le _, Nat.lt_succ_self n⟩) h

/-! ## The sums `W(N, M)` and the coupled recurrences -/

/-- `W(N, M) = Σ_{k≤M} (−1)^k q^{C(k,2)} (q)_{N−k}/(q)_k`. -/
noncomputable def t2_W (q : F) (N M : ℕ) : F :=
  ∑ k ∈ range (M + 1), (-1) ^ k * q ^ k.choose 2 * (q; q)_(N - k) / (q; q)_k

lemma t2_choose_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring

section W

variable {q : F} (hq : ∀ k, (q; q)_k ≠ 0)
include hq

/-- (†) of v244: `W(N, M) + q^N W(N − 1, M) = W(N − 1, M) + q^{N−1} W(N − 2, M − 1)` for
`N ≥ 2`, `1 ≤ M ≤ N − 1`. -/
lemma t2_W_rec (N M : ℕ) (hM : M ≤ N) :
    t2_W q (N + 2) (M + 1) + q ^ (N + 2) * t2_W q (N + 1) (M + 1) =
      t2_W q (N + 1) (M + 1) + q ^ (N + 1) * t2_W q N M := by
  have key : ∀ k ∈ range (M + 1 + 1),
      (-1) ^ k * q ^ k.choose 2 * (q; q)_(N + 2 - k) / (q; q)_k +
        q ^ (N + 2) * ((-1) ^ k * q ^ k.choose 2 * (q; q)_(N + 1 - k) / (q; q)_k) -
        (-1) ^ k * q ^ k.choose 2 * (q; q)_(N + 1 - k) / (q; q)_k =
      if k = 0 then 0 else
        q ^ (N + 1) * ((-1) ^ (k - 1) * q ^ (k - 1).choose 2 * (q; q)_(N - (k - 1)) /
          (q; q)_(k - 1)) := by
    intro k hk
    have hk' := mem_range.1 hk
    rcases k with _ | m
    · simp only [Nat.sub_zero, qPochhammer_zero, ite_true, pow_zero, Nat.choose_zero_succ,
        one_mul, div_one]
      rw [show N + 2 = N + 1 + 1 by ring, qPochhammer_succ']
      ring
    · obtain ⟨p, rfl⟩ : ∃ p, N = m + p := ⟨N - m, by omega⟩
      have hm := hq m
      have n1 := t2_one_sub_ne hq m
      have e1 : (q; q)_(m + 1) = (q; q)_m * (1 - q * q ^ m) := qPochhammer_succ'
      have e2 : (q; q)_(m + p + 2 - (m + 1)) = (q; q)_p * (1 - q * q ^ p) := by
        rw [show m + p + 2 - (m + 1) = p + 1 by omega, qPochhammer_succ']
      have e3 : m + p + 1 - (m + 1) = p := by omega
      have e4 : m + p - (m + 1 - 1) = p := by omega
      have e5 : (m + 1).choose 2 = m.choose 2 + m := by
        rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
      simp only [show m + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel, e1, e2, e3, e5,
        Nat.add_sub_cancel_left]
      field_simp
      ring
  have h1 := sum_congr rfl key
  have h2 : t2_W q (N + 2) (M + 1) + q ^ (N + 2) * t2_W q (N + 1) (M + 1) -
      t2_W q (N + 1) (M + 1) = ∑ k ∈ range (M + 1 + 1),
        ((-1) ^ k * q ^ k.choose 2 * (q; q)_(N + 2 - k) / (q; q)_k +
          q ^ (N + 2) * ((-1) ^ k * q ^ k.choose 2 * (q; q)_(N + 1 - k) / (q; q)_k) -
          (-1) ^ k * q ^ k.choose 2 * (q; q)_(N + 1 - k) / (q; q)_k) := by
    simp only [t2_W, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  have h3 : ∑ k ∈ range (M + 1 + 1), (if k = 0 then (0 : F) else
      q ^ (N + 1) * ((-1) ^ (k - 1) * q ^ (k - 1).choose 2 * (q; q)_(N - (k - 1)) /
        (q; q)_(k - 1))) = q ^ (N + 1) * t2_W q N M := by
    rw [sum_range_succ']
    simp [t2_W, mul_sum]
  linear_combination h2 + h1 + h3

lemma t2_W_top (m : ℕ) :
    t2_W q (2 * m + 2) (m + 1) = t2_W q (2 * m + 2) m + (-1) ^ (m + 1) * q ^ (m + 1).choose 2 := by
  rw [t2_W, sum_range_succ, ← t2_W, show 2 * m + 2 - (m + 1) = m + 1 by omega,
    mul_div_assoc, div_self (hq _), mul_one]

/-- The coupled recurrences of v244 for `S_r = W(2r, r)` and `T_{r+1} = W(2r + 1, r)`:
`T_{r+1} + q^{2r+1}S_r = (−1)^r q^{C(r+1,2)}` and
`S_{r+1} + q^{2r+2}T_{r+1} = (−1)^{r+1}q^{C(r+2,2)}`. -/
lemma t2_ST_rec (r : ℕ) :
    t2_W q (2 * r + 1) r + q ^ (2 * r + 1) * t2_W q (2 * r) r = (-1) ^ r * q ^ (r + 1).choose 2 ∧
    t2_W q (2 * r + 2) (r + 1) + q ^ (2 * r + 2) * t2_W q (2 * r + 1) r =
      (-1) ^ (r + 1) * q ^ (r + 2).choose 2 := by
  induction r with
  | zero =>
    have h1 := hq 1
    simp only [t2_W, range_one, sum_singleton, sum_range_succ, qPochhammer_succ', qPochhammer_zero]
    have h1' : (1 - q) ≠ 0 := by simpa using h1
    constructor
    · simp [Nat.choose]
    · field_simp
      simp [Nat.choose]; ring
  | succ r ih =>
    have hA : t2_W q (2 * (r + 1) + 1) (r + 1) +
        q ^ (2 * (r + 1) + 1) * t2_W q (2 * (r + 1)) (r + 1) =
        (-1) ^ (r + 1) * q ^ (r + 1 + 1).choose 2 := by
      have h := t2_W_rec hq (2 * r + 1) r (by omega)
      rw [show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by ring, show 2 * r + 1 + 1 = 2 * (r + 1) by ring,
        show 2 * (r + 1) = 2 * r + 2 by ring] at h
      rw [show 2 * (r + 1) = 2 * r + 2 by ring, show 2 * r + 2 + 1 = 2 * r + 1 + 2 by ring]
      rw [show 2 * r + 1 + 2 = 2 * r + 2 + 1 by ring]
      linear_combination h + ih.2
    refine ⟨hA, ?_⟩
    have h := t2_W_rec hq (2 * r + 2) r (by omega)
    have t1 := t2_W_top hq (r + 1)
    have t2 := t2_W_top hq r
    have e5 : (r + 1 + 2).choose 2 = (r + 1).choose 2 + (r + 1) + (r + 2) := by
      rw [show r + 1 + 2 = r + 2 + 1 by ring, t2_choose_succ, show r + 2 = r + 1 + 1 by ring,
        t2_choose_succ]
    have e6 : (r + 1 + 1).choose 2 = (r + 1).choose 2 + (r + 1) := t2_choose_succ _
    rw [show 2 * (r + 1) + 2 = 2 * (r + 1) + 2 from rfl,
      show 2 * (r + 1) + 2 = 2 * r + 2 + 2 by ring, show 2 * (r + 1) + 1 = 2 * r + 2 + 1 by ring]
    rw [show 2 * (r + 1) + 2 = 2 * r + 2 + 2 by ring] at t1
    rw [show 2 * (r + 1) + 1 = 2 * r + 2 + 1 by ring, show 2 * (r + 1) = 2 * r + 2 by ring] at hA
    rw [e5]
    rw [e6] at hA t1
    linear_combination h + t1 - q ^ (2 * r + 2 + 1) * t2 + hA
end W

/-! ## The closed forms `R_r^{(1)}`, `R_r^{(0)}` -/

/-- `s(3s + 1)/2`. -/
def t2_pent (s : ℤ) : ℤ := s * (3 * s + 1) / 2

lemma t2_pent_two (s : ℤ) : 2 * t2_pent s = s * (3 * s + 1) := by
  have : (2 : ℤ) ∣ s * (3 * s + 1) := by
    have h := Int.even_mul_succ_self s
    rw [show s * (3 * s + 1) = s * (s + 1) + 2 * (s * s) by ring]
    exact dvd_add (even_iff_two_dvd.1 h) (dvd_mul_right 2 _)
  rw [t2_pent, Int.mul_ediv_cancel' this]

lemma t2_two_choose (n : ℕ) : 2 * ((n.choose 2 : ℕ) : ℤ) = n * n - n := by
  induction n with
  | zero => simp
  | succ n ih => rw [t2_choose_succ]; push_cast at ih ⊢; linear_combination ih

/-- `(−1)^s q^{E − s(3s+1)/2}`. -/
noncomputable def t2_f (q : F) (E s : ℤ) : F := (-1) ^ s * q ^ (E - t2_pent s)

/-- `R^{(1)}_r = q^{2r²+r} Σ_{s=−r}^{r} (−1)^s q^{−s(3s+1)/2}`. -/
noncomputable def t2_R1 (q : F) (r : ℕ) : F :=
  ∑ s ∈ Icc (-(r : ℤ)) r, t2_f q (2 * r ^ 2 + r) s

/-- `R^{(0)}_{r+1} = −q^{2(r+1)²−(r+1)} Σ_{s=−(r+1)}^{r} (−1)^s q^{−s(3s+1)/2}`. -/
noncomputable def t2_R0 (q : F) (r : ℕ) : F :=
  -∑ s ∈ Icc (-((r : ℤ) + 1)) r, t2_f q (2 * ((r : ℤ) + 1) ^ 2 - (r + 1)) s

lemma t2_f_mul {q : F} (hq : q ≠ 0) (n : ℕ) (E s : ℤ) :
    q ^ n * t2_f q E s = t2_f q (n + E) s := by
  simp only [t2_f]
  rw [show (n : ℤ) + E - t2_pent s = n + (E - t2_pent s) by ring, zpow_add₀ hq, zpow_natCast]
  ring

lemma t2_neg_one_zpow_neg (n : ℕ) : (-1 : F) ^ (-(n : ℤ)) = (-1) ^ n := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one]

lemma t2_R_rec {q : F} (hq : q ≠ 0) (r : ℕ) :
    t2_R0 q r + q ^ (2 * r + 1) * t2_R1 q r = (-1) ^ r * q ^ (r + 1).choose 2 ∧
    t2_R1 q (r + 1) + q ^ (2 * r + 2) * t2_R0 q r = (-1) ^ (r + 1) * q ^ (r + 2).choose 2 := by
  have hL : Icc (-((r : ℤ) + 1)) r = insert (-(r : ℤ) - 1) (Icc (-(r : ℤ)) r) := by
    rw [Finset.insert_Icc_left_eq_Icc_sub_one (by omega)]; congr 1; ring
  have hR : Icc (-((r : ℤ) + 1)) ((r : ℤ) + 1) = insert ((r : ℤ) + 1) (Icc (-((r : ℤ) + 1)) r) := by
    rw [Finset.insert_Icc_right_eq_Icc_add_one (by omega)]
  have nL : (-(r : ℤ) - 1) ∉ Icc (-(r : ℤ)) r := by simp
  have nR : ((r : ℤ) + 1) ∉ Icc (-((r : ℤ) + 1)) r := by simp
  constructor
  · simp only [t2_R0, t2_R1, mul_sum, t2_f_mul hq, hL, sum_insert nL]
    have e : ∀ s ∈ Icc (-(r : ℤ)) r, t2_f q (((2 * r + 1 : ℕ) : ℤ) + (2 * (r : ℤ) ^ 2 + r)) s =
        t2_f q (2 * ((r : ℤ) + 1) ^ 2 - (r + 1)) s := fun s _ ↦ by congr 1; push_cast; ring
    rw [sum_congr rfl e]
    have hp := t2_pent_two (-(r : ℤ) - 1)
    have hc := t2_two_choose (r + 1)
    have ex : 2 * ((r : ℤ) + 1) ^ 2 - (r + 1) - t2_pent (-(r : ℤ) - 1) =
        ((r + 1).choose 2 : ℕ) := by
      have : 2 * (2 * ((r : ℤ) + 1) ^ 2 - (r + 1) - t2_pent (-(r : ℤ) - 1)) =
          2 * (((r + 1).choose 2 : ℕ) : ℤ) := by
        rw [hc]; push_cast; linear_combination (-1 : ℤ) * hp
      exact Int.eq_of_mul_eq_mul_left (by norm_num) this
    have ht : t2_f q (2 * ((r : ℤ) + 1) ^ 2 - (r + 1)) (-(r : ℤ) - 1) =
        (-1) ^ (r + 1) * q ^ (r + 1).choose 2 := by
      rw [t2_f, ex, zpow_natCast, show (-(r : ℤ) - 1) = -((r + 1 : ℕ) : ℤ) by push_cast; ring,
        t2_neg_one_zpow_neg]
    rw [ht]; ring
  · simp only [t2_R0, t2_R1, mul_neg, mul_sum, t2_f_mul hq]
    rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; ring, hR, sum_insert nR]
    have e : ∀ s ∈ Icc (-((r : ℤ) + 1)) r,
        t2_f q (((2 * r + 2 : ℕ) : ℤ) + (2 * ((r : ℤ) + 1) ^ 2 - (r + 1))) s =
        t2_f q (2 * ((r : ℤ) + 1) ^ 2 + ((r : ℤ) + 1)) s := fun s _ ↦ by congr 1; push_cast; ring
    rw [sum_congr rfl e]
    have hp := t2_pent_two ((r : ℤ) + 1)
    have hc := t2_two_choose (r + 2)
    have ex : 2 * ((r : ℤ) + 1) ^ 2 + ((r : ℤ) + 1) - t2_pent ((r : ℤ) + 1) =
        ((r + 2).choose 2 : ℕ) := by
      have : 2 * (2 * ((r : ℤ) + 1) ^ 2 + ((r : ℤ) + 1) - t2_pent ((r : ℤ) + 1)) =
          2 * (((r + 2).choose 2 : ℕ) : ℤ) := by
        rw [hc]; push_cast; linear_combination (-1 : ℤ) * hp
      exact Int.eq_of_mul_eq_mul_left (by norm_num) this
    have ht : t2_f q (2 * ((r : ℤ) + 1) ^ 2 + ((r : ℤ) + 1)) ((r : ℤ) + 1) =
        (-1) ^ (r + 1) * q ^ (r + 2).choose 2 := by
      rw [t2_f, ex, zpow_natCast, show (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast]
    rw [ht]; ring

/-- `S_r = W(2r, r) = R^{(1)}_r` and `T_{r+1} = W(2r + 1, r) = R^{(0)}_{r+1}`. -/
lemma t2_W_eq_R {q : F} (hq : ∀ k, (q; q)_k ≠ 0) (hq0 : q ≠ 0) (r : ℕ) :
    t2_W q (2 * r) r = t2_R1 q r ∧ t2_W q (2 * r + 1) r = t2_R0 q r := by
  have hT : ∀ r, t2_W q (2 * r) r = t2_R1 q r → t2_W q (2 * r + 1) r = t2_R0 q r := fun r h ↦ by
    linear_combination (t2_ST_rec hq r).1 - (t2_R_rec hq0 r).1 - q ^ (2 * r + 1) * h
  induction r with
  | zero =>
    have h0 : t2_W q (2 * 0) 0 = t2_R1 q 0 := by
      simp [t2_W, t2_R1, t2_f, t2_pent]
    exact ⟨h0, hT 0 h0⟩
  | succ r ih =>
    have h : t2_W q (2 * (r + 1)) (r + 1) = t2_R1 q (r + 1) := by
      rw [show 2 * (r + 1) = 2 * r + 2 by ring]
      linear_combination (t2_ST_rec hq r).2 - (t2_R_rec hq0 r).2 - q ^ (2 * r + 2) * ih.2
    exact ⟨h, hT _ h⟩

/-! ## The two pairs -/

/-- `α^{(1)}_r = q^{2r²+r} (1 − q^{2r+1})/(1 − q) Σ_{s=−r}^{r} (−1)^s q^{−s(3s+1)/2}`. -/
noncomputable def t2_α1 (q : F) (r : ℕ) : F :=
  q ^ (2 * r ^ 2 + r) * ((1 - q ^ (2 * r + 1)) / (1 - q)) *
    ∑ s ∈ Icc (-(r : ℤ)) r, (-1) ^ s * q ^ (-t2_pent s)

/-- `α^{(0)}_0 = 0`, `α^{(0)}_r = q^{2r²−r}(q^{2r} − 1) Σ_{s=−r}^{r−1} (−1)^s q^{−s(3s+1)/2}`. -/
noncomputable def t2_α0 (q : F) (r : ℕ) : F :=
  if r = 0 then 0 else
    q ^ (2 * (r : ℤ) ^ 2 - r) * (q ^ (2 * r) - 1) *
      ∑ s ∈ Icc (-(r : ℤ)) (r - 1), (-1) ^ s * q ^ (-t2_pent s)

lemma t2_sum_f {q : F} (hq0 : q ≠ 0) (E : ℤ) (A : Finset ℤ) :
    ∑ s ∈ A, t2_f q E s = q ^ E * ∑ s ∈ A, (-1) ^ s * q ^ (-t2_pent s) := by
  rw [mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [t2_f, sub_eq_add_neg, zpow_add₀ hq0]; ring

section pairs

variable {q : F} (hq : Lovejoy.Gen q)
include hq

lemma t2_α1_eq (r : ℕ) : t2_α1 q r = t2_inv q q (fun _ ↦ 1) r := by
  have hq' : ∀ k, (q; q)_k ≠ 0 := hq.poch_q
  have h1 : 1 - q ≠ 0 := by simpa using hq' 1
  have hR : t2_α1 q r = (1 - q ^ (2 * r + 1)) / (1 - q) * t2_R1 q r := by
    rw [t2_α1, t2_R1, t2_sum_f hq.ne_zero, show (2 * (r : ℤ) ^ 2 + r) = ((2 * r ^ 2 + r : ℕ) : ℤ)
      by push_cast; ring, zpow_natCast]; ring
  rw [hR, ← (t2_W_eq_R hq' hq.ne_zero r).1]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [t2_W, t2_inv, t2_G, h1]
  simp only [t2_inv, t2_W, mul_one, mul_sum]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := mem_range.1 hk
  have hk0 := hq' k
  have hk1 := hq' (r - k)
  simp only [t2_G, show r ≠ 0 by omega, ite_false, Nat.add_sub_cancel]
  rw [show 2 * r - (r - k) = r + k - 1 + 1 by omega, qPochhammer_succ]
  field_simp
  ring

lemma t2_α0_eq (r : ℕ) :
    t2_α0 q r = t2_inv 1 q (fun n ↦ if n = 0 then 0 else 1) r := by
  have hq' : ∀ k, (q; q)_k ≠ 0 := hq.poch_q
  rcases r with _ | s
  · simp [t2_α0, t2_inv, t2_G]
  have hR : t2_α0 q (s + 1) = (1 - q ^ (2 * (s + 1))) * t2_R0 q s := by
    simp only [t2_α0, show s + 1 ≠ 0 by omega, ite_false]
    rw [t2_R0, t2_sum_f hq.ne_zero]
    push_cast
    rw [show ((s : ℤ) + 1 - 1) = s by ring]
    ring
  rw [hR, ← (t2_W_eq_R hq' hq.ne_zero s).2]
  simp only [t2_inv, t2_W, mul_sum]
  rw [sum_range_succ' _ (s + 1)]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true, mul_zero,
    add_zero, mul_one]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := mem_range.1 hk
  have hk1 := hq' (s - k)
  simp only [t2_G, show s + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel, one_mul,
    show s + 1 - (k + 1) = s - k by omega, show s + 1 + (k + 1) - 1 = s + k + 1 by omega,
    show 2 * s + 1 - (s - k) = s + k + 1 by omega]
  field_simp

/-- **Lemma P329 (a)** (v244): `(α^{(1)}, 1)` is a Bailey pair relative to `a = q`, and
`(α^{(0)}, 𝟏_{n≥1})` is a Bailey pair relative to `a = 1`: for all `n ≥ 0`,
`Σ_{r≤n} α^{(1)}_r/((q)_{n−r}(q²;q)_{n+r}) = 1` and
`Σ_{r≤n} α^{(0)}_r/((q)_{n−r}(q)_{n+r}) = 0` for `n = 0`, `1` for `n ≥ 1`.

[formalises: v244 Lemma P329 (a)]

Scope: over any field `F` with `q ≠ 0` not a root of unity (`Lovejoy.Gen q`; e.g. `q = X` in
`K⸨X⸩`), Bailey pairs as `Bailey.IsBaileyPair` of the RogersRamanujan library (spelled out with
field division in `Lovejoy.isBaileyPair_iff`); `α^{(1)}`, `α^{(0)}` as `t2_α1`, `t2_α0`, with the
exponents `−s(3s+1)/2` as integer powers. The proof is that of v244: Bailey inversion (cited there
from Andrews 1984; proved here, `t2_bailey_inversion`, from the unit pair relative to `aq^{2j}`,
`t2_unit_sum`) and the coupled recurrences of `S_r`, `T_r` from (†) (`t2_W_rec`, `t2_ST_rec`,
`t2_R_rec`, `t2_W_eq_R`). Part (b) (the Hecke–Rogers identities) is not formalised here. -/
theorem lemmaP329_a :
    Bailey.IsBaileyPair q q (t2_α1 q) (fun _ ↦ 1) ∧
    Bailey.IsBaileyPair 1 q (t2_α0 q) (fun n ↦ if n = 0 then 0 else 1) := by
  constructor
  · have h := t2_bailey_inversion hq hq.poch_qq (fun _ ↦ 1)
    rwa [show t2_inv q q (fun _ ↦ 1) = t2_α1 q from funext fun r ↦ (t2_α1_eq hq r).symm] at h
  · have h := t2_bailey_inversion (a := 1) hq (by simpa using hq.poch_q)
      (fun n ↦ if n = 0 then 0 else 1)
    rwa [show t2_inv 1 q (fun n ↦ if n = 0 then 0 else 1) = t2_α0 q from
      funext fun r ↦ (t2_α0_eq hq r).symm] at h

end pairs

end MockTheta.T2
