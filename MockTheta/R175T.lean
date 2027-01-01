module

public import MockTheta.R175
public import MockTheta.R187
import Mathlib.Tactic

/-!
# v175 Lemma P169 and Theorem 172 (b): the polynomials `T_s`

`T_s(k; p) = Σ_{l∈ℤ} (−1)^l p^{l²} [s choose k − 2l]_p`, with the Gaussian binomial
`[s choose a]_p` (`qChoose`, set to `0` for `a < 0`).
-/

@[expose] public section

open Finset
open scoped LaurentSeries

namespace MockTheta.RK

open MockTheta.Theorem31

section T

variable {F : Type*} [Field F]

lemma rk_ite_pos {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

lemma rk_ite_neg {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

/-- `[s choose a]_p` for an integer `a` (`0` for `a < 0`). -/
noncomputable def rk_gb (p : F) (s : ℕ) (a : ℤ) : F := if 0 ≤ a then qChoose p s a.toNat else 0

lemma rk_gb_of_neg {p : F} {s : ℕ} {a : ℤ} (ha : a < 0) : rk_gb p s a = 0 := by
  simp [rk_gb, not_le.2 ha]

lemma rk_gb_of_gt {p : F} {s : ℕ} {a : ℤ} (ha : (s : ℤ) < a) : rk_gb p s a = 0 := by
  rw [rk_gb, rk_ite_pos (by omega)]
  exact qChoose_eq_zero_of_lt (by omega)

lemma rk_gb_zero (p : F) (a : ℤ) : rk_gb p 0 a = if a = 0 then 1 else 0 := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [rk_gb_of_neg h, rk_ite_neg (h.ne)]
  · simp [rk_gb]
  · rw [rk_gb_of_gt (by simpa using h), rk_ite_neg (h.ne')]

/-- The `q`-Pascal rule for integer `a`. -/
lemma rk_gb_succ (p : F) (s : ℕ) (a : ℤ) :
    rk_gb p (s + 1) a = rk_gb p s (a - 1) + p ^ a * rk_gb p s a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [rk_gb_of_neg h, rk_gb_of_neg (by omega), rk_gb_of_neg h, mul_zero, add_zero]
  · simp [rk_gb, qChoose_zero]
  · obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b + 1 := ⟨(a - 1).toNat, by omega⟩
    rw [rk_gb, rk_gb, rk_gb, rk_ite_pos (by omega), rk_ite_pos (by omega), rk_ite_pos (by omega),
      show ((b : ℤ) + 1).toNat = b + 1 by omega, show ((b : ℤ) + 1 - 1).toNat = b by omega,
      qChoose_succ_succ, show (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]

lemma rk_gb_symm (p : F) (s : ℕ) (a : ℤ) : rk_gb p s (s - a) = rk_gb p s a := by
  by_cases h : 0 ≤ a ∧ a ≤ s
  · obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b := ⟨a.toNat, by omega⟩
    rw [rk_gb, rk_gb, rk_ite_pos (by omega), rk_ite_pos (by omega),
      show ((s : ℤ) - b).toNat = s - b by omega, Int.toNat_natCast]
    exact qChoose_symm (by omega)
  · rcases not_and_or.1 h with h | h
    · rw [rk_gb_of_gt (by omega), rk_gb_of_neg (by omega)]
    · rw [rk_gb_of_neg (by omega), rk_gb_of_gt (by omega)]

/-- The terms of `T_s(k; p)`. -/
noncomputable def rk_Tt (p : F) (s : ℕ) (k l : ℤ) : F :=
  (-1) ^ l * p ^ (l ^ 2) * rk_gb p s (k - 2 * l)

/-- `T_s(k; p) = Σ_{l∈ℤ} (−1)^l p^{l²} [s choose k − 2l]_p`. -/
noncomputable def rk_Ts (p : F) (s : ℕ) (k : ℤ) : F := ∑ᶠ l : ℤ, rk_Tt p s k l

lemma rk_Tt_support (p : F) (s : ℕ) (k : ℤ) : (Function.support (rk_Tt p s k)).Finite := by
  refine (Set.finite_Icc (min 0 k - s) (max 0 k)).subset fun l hl ↦ ?_
  simp only [Function.mem_support, rk_Tt] at hl
  by_contra h
  simp only [Set.mem_Icc, not_and_or, not_le] at h
  apply hl
  rcases h with h | h
  · rw [rk_gb_of_gt (by omega), mul_zero]
  · rw [rk_gb_of_neg (by omega), mul_zero]

lemma rk_T_zero (p : F) (k : ℤ) :
    rk_Ts p 0 k = if Even k then (-1) ^ (k / 2) * p ^ ((k / 2) ^ 2) else 0 := by
  rw [rk_Ts]
  split_ifs with hk
  · obtain ⟨l, rfl⟩ := hk
    rw [finsum_eq_single _ l fun m hm ↦ by
      rw [rk_Tt, rk_gb_zero, rk_ite_neg ((by omega)), mul_zero]]
    rw [rk_Tt, rk_gb_zero, rk_ite_pos (by ring), show (l + l) / 2 = l by omega, mul_one]
  · refine finsum_eq_zero_of_forall_eq_zero fun l ↦ ?_
    rw [rk_Tt, rk_gb_zero, rk_ite_neg ((fun h ↦ hk ⟨l, by omega⟩)),
      mul_zero]

/-- **Lemma P169 (a)**, the recurrence: `T_{s+1}(k) = T_s(k − 1) − p^{k−1}T_s(k − 2)`. -/
lemma rk_T_succ {p : F} (hp : p ≠ 0) (s : ℕ) (k : ℤ) :
    rk_Ts p (s + 1) k = rk_Ts p s (k - 1) - p ^ (k - 1) * rk_Ts p s (k - 2) := by
  have h1 : rk_Ts p (s + 1) k = ∑ᶠ l : ℤ, (rk_Tt p s (k - 1) l +
      (-1) ^ l * p ^ (l ^ 2 + (k - 2 * l)) * rk_gb p s (k - 2 * l)) := by
    rw [rk_Ts]
    refine finsum_congr fun l ↦ ?_
    rw [rk_Tt, rk_Tt, rk_gb_succ, zpow_add₀ hp, show k - 2 * l - 1 = k - 1 - 2 * l by ring]
    ring
  have h2 : p ^ (k - 1) * rk_Ts p s (k - 2) = -∑ᶠ l : ℤ,
      (-1) ^ l * p ^ (l ^ 2 + (k - 2 * l)) * rk_gb p s (k - 2 * l) := by
    rw [rk_Ts, mul_finsum, ← finsum_comp_equiv (Equiv.subRight (1 : ℤ)), ← finsum_neg_distrib]
    refine finsum_congr fun l ↦ ?_
    simp only [Equiv.subRight_apply, rk_Tt]
    rw [show k - 2 - 2 * (l - 1) = k - 2 * l by ring, zpow_sub₀ (by norm_num : (-1 : F) ≠ 0),
      show (l - 1) ^ 2 = l ^ 2 + (k - 2 * l) - (k - 1) by ring,
      zpow_sub₀ hp (l ^ 2 + (k - 2 * l)) (k - 1), zpow_one]
    have hy : p ^ (k - 1) ≠ 0 := zpow_ne_zero _ hp
    generalize p ^ (k - 1) = y at hy ⊢
    generalize p ^ (l ^ 2 + (k - 2 * l)) = x
    field_simp
  have hs2 : (Function.support fun l : ℤ ↦
      (-1) ^ l * p ^ (l ^ 2 + (k - 2 * l)) * rk_gb p s (k - 2 * l)).Finite := by
    refine (rk_Tt_support p s k).subset fun l hl ↦ ?_
    simp only [Function.mem_support, rk_Tt] at hl ⊢
    intro h
    apply hl
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rw [h, zero_mul, zero_mul]
      · exact absurd h (zpow_ne_zero _ hp)
    · rw [h, mul_zero]
  rw [h1, finsum_add_distrib (rk_Tt_support p s (k - 1)) hs2, h2, ← rk_Ts]
  ring

/-- **Lemma P169 (a)**, the symmetry `T_s(s − k) = T_s(k)`. -/
lemma rk_T_symm (p : F) (s : ℕ) (k : ℤ) : rk_Ts p s (s - k) = rk_Ts p s k := by
  rw [rk_Ts, rk_Ts, ← finsum_comp_equiv (Equiv.neg ℤ)]
  refine finsum_congr fun l ↦ ?_
  simp only [Equiv.neg_apply, rk_Tt]
  rw [rk_neg_one_zpow_neg, neg_sq, ← rk_gb_symm p s (k - 2 * l)]
  congr 2; ring

lemma rk_T0_step {p : F} (hp : p ≠ 0) (k : ℤ) :
    rk_Ts p 0 (k + 2) = -p ^ (k + 1) * rk_Ts p 0 k := by
  rw [rk_T_zero, rk_T_zero]
  by_cases hk : Even k
  · have hk2 : Even (k + 2) := hk.add even_two
    rw [rk_ite_pos hk, rk_ite_pos hk2]
    obtain ⟨l, rfl⟩ := hk
    rw [show (l + l + 2) / 2 = l + 1 by omega, show (l + l) / 2 = l by omega,
      zpow_add_one₀ (by norm_num : (-1 : F) ≠ 0), show (l + 1) ^ 2 = l ^ 2 + (l + l + 1) by ring,
      zpow_add₀ hp]
    ring
  · have hk2 : ¬ Even (k + 2) := fun h ↦ hk (by simpa using h.sub even_two)
    rw [rk_ite_neg hk, rk_ite_neg hk2, mul_zero]

/-! ### Lemma P169 (b), (c): `p` a primitive root of even order -/

section Root

variable {p : F} {M : ℕ} (hp : IsPrimitiveRoot p (2 * M)) (hM : 0 < M)
include hp hM

lemma rk_p_ne : p ≠ 0 := hp.ne_zero (by omega)

lemma rk_pM : p ^ M = -1 := by
  have := hp.pow_of_dvd (by omega : M ≠ 0) (dvd_mul_left M 2)
  rw [Nat.mul_div_cancel _ hM] at this
  exact this.eq_neg_one_of_two_right

lemma rk_pzM (l : ℤ) : p ^ ((M : ℤ) * l) = (-1) ^ l := by
  rw [zpow_mul, zpow_natCast, rk_pM hp hM]

/-- `(−1)^l p^{l²}` has the period `M = N/2` in `l`. -/
lemma rk_c_period (l : ℤ) : (-1 : F) ^ (l + M) * p ^ ((l + M) ^ 2) = (-1) ^ l * p ^ (l ^ 2) := by
  have hp0 := rk_p_ne hp hM
  rw [show (l + M) ^ 2 = l ^ 2 + (M : ℤ) * (2 * l + M) by ring, zpow_add₀ hp0, rk_pzM hp hM,
    zpow_add₀ (by norm_num : (-1 : F) ≠ 0), zpow_add₀ (by norm_num : (-1 : F) ≠ 0),
    zpow_mul, zpow_natCast]
  rw [show ((-1 : F) ^ (2 : ℤ)) = 1 by norm_num, one_zpow]
  have h2 : ((-1 : F) ^ M) * (-1) ^ M = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination ((-1 : F) ^ l * p ^ (l ^ 2)) * h2

/-- **Lemma P169 (b)**, periodicity: `T_s(k + N) = T_s(k)`. -/
lemma rk_T_period (s : ℕ) (k : ℤ) : rk_Ts p s (k + (2 * M : ℕ)) = rk_Ts p s k := by
  rw [rk_Ts, rk_Ts, ← finsum_comp_equiv (Equiv.addRight (M : ℤ))]
  refine finsum_congr fun l ↦ ?_
  simp only [Equiv.coe_addRight, rk_Tt]
  rw [rk_c_period hp hM l]
  congr 2; push_cast; ring

/-- A sum of `M` consecutive values of `(−1)^l p^{l²}` is `g(p)`. -/
lemma rk_window (l₀ : ℤ) : ∑ j ∈ range M, (-1 : F) ^ (l₀ + j) * p ^ ((l₀ + j) ^ 2) =
    ∑ j ∈ range M, (-1 : F) ^ j * p ^ (j ^ 2) := by
  have key : ∀ l : ℤ, ∑ j ∈ range M, (-1 : F) ^ (l + 1 + j) * p ^ ((l + 1 + j) ^ 2) =
      ∑ j ∈ range M, (-1 : F) ^ (l + j) * p ^ ((l + j) ^ 2) := fun l ↦ by
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [sum_range_succ, sum_range_succ' (fun j ↦ (-1 : F) ^ (l + j) * p ^ ((l + j) ^ 2))]
    have := rk_c_period hp hM l
    push_cast at this ⊢
    rw [show l + 1 + (M' : ℤ) = l + (M' + 1) by ring, this]
    simp only [add_zero]
    congr 1
    exact sum_congr rfl fun j _ ↦ by rw [show l + 1 + (j : ℤ) = l + (j + 1) by ring]
  have h0 : ∀ l : ℤ, ∑ j ∈ range M, (-1 : F) ^ (l + j) * p ^ ((l + j) ^ 2) =
      ∑ j ∈ range M, (-1 : F) ^ ((0 : ℤ) + j) * p ^ (((0 : ℤ) + j) ^ 2) := by
    intro l
    induction l using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [key, ih]
    | pred i ih => rw [← ih, ← key, show -(i : ℤ) - 1 + 1 = -i by ring]
  rw [h0 l₀]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [zero_add, zpow_natCast, show ((j : ℤ)) ^ 2 = ((j ^ 2 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast]

omit hp hM in
lemma rk_gb_eq_sum (s : ℕ) (x : ℤ) :
    rk_gb p s x = ∑ a ∈ range (s + 1), if x = a then qChoose p s a else 0 := by
  by_cases h : 0 ≤ x ∧ x ≤ s
  · obtain ⟨b, rfl⟩ : ∃ b : ℕ, x = b := ⟨x.toNat, by omega⟩
    rw [sum_eq_single b (fun a _ hab ↦ rk_ite_neg (by omega)) (fun hb ↦ by simp at hb; omega),
      rk_ite_pos rfl, rk_gb, rk_ite_pos (by omega), Int.toNat_natCast]
  · rw [sum_eq_zero fun a ha ↦ rk_ite_neg (by simp at ha; omega)]
    rcases not_and_or.1 h with h | h
    · exact rk_gb_of_neg (by omega)
    · exact rk_gb_of_gt (by omega)

omit hp hM in
lemma rk_T_box (s N : ℕ) (k : ℕ) (hk : k ≤ N) :
    rk_Ts p s k = ∑ l ∈ Icc (-(s : ℤ)) N, rk_Tt p s k l := by
  rw [rk_Ts]
  refine finsum_eq_sum_of_support_subset _ fun l hl ↦ ?_
  simp only [Function.mem_support, rk_Tt] at hl
  simp only [coe_Icc, Set.mem_Icc]
  by_contra h
  apply hl
  rcases not_and_or.1 h with h | h
  · rw [rk_gb_of_gt (by omega), mul_zero]
  · rw [rk_gb_of_neg (by omega), mul_zero]

/-- **Lemma P169 (b)**, the sum: `Σ_{k mod N} T_s(k) = g(p)·H_s(p)`. -/
lemma rk_T_sum (s : ℕ) : ∑ k ∈ range (2 * M), rk_Ts p s k =
    (∑ l ∈ range M, (-1 : F) ^ l * p ^ (l ^ 2)) * ∑ a ∈ range (s + 1), qChoose p s a := by
  have e1 : ∑ k ∈ range (2 * M), rk_Ts p s k = ∑ k ∈ range (2 * M),
      ∑ l ∈ Icc (-(s : ℤ)) (2 * M : ℕ), ∑ a ∈ range (s + 1),
        (-1 : F) ^ l * p ^ (l ^ 2) * (if (k : ℤ) - 2 * l = a then qChoose p s a else 0) :=
    sum_congr rfl fun k hk ↦ by
      rw [rk_T_box s (2 * M) k (by simp at hk; omega)]
      exact sum_congr rfl fun l _ ↦ by rw [rk_Tt, rk_gb_eq_sum, mul_sum]
  rw [e1, sum_comm]
  have e2 : ∀ l ∈ Icc (-(s : ℤ)) (2 * M : ℕ), ∑ k ∈ range (2 * M), ∑ a ∈ range (s + 1),
      (-1 : F) ^ l * p ^ (l ^ 2) * (if (k : ℤ) - 2 * l = a then qChoose p s a else 0) =
      ∑ a ∈ range (s + 1), qChoose p s a *
        (if 0 ≤ a + 2 * l ∧ a + 2 * l < 2 * M then (-1 : F) ^ l * p ^ (l ^ 2) else 0) := by
    intro l _
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    split_ifs with h
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = a + 2 * l := ⟨(a + 2 * l).toNat, by omega⟩
      rw [sum_eq_single k (fun k' _ hk' ↦ by rw [rk_ite_neg (by omega), mul_zero])
        (fun hk' ↦ by simp at hk'; omega), rk_ite_pos (by omega)]
      ring
    · rw [mul_zero]
      exact sum_eq_zero fun k hk ↦ by
        rw [rk_ite_neg (by simp at hk; omega), mul_zero]
  rw [sum_congr rfl e2, sum_comm, mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [← mul_sum, mul_comm]
  congr 1
  -- the window `l₀ ≤ l < l₀ + M`, `l₀ = −⌊a/2⌋`
  rw [← sum_filter]
  have hfil : (Icc (-(s : ℤ)) (2 * M : ℕ)).filter (fun l : ℤ ↦ 0 ≤ (a : ℤ) + 2 * l ∧
      (a : ℤ) + 2 * l < 2 * M) = (range M).image (fun j : ℕ ↦ -((a : ℤ) / 2) + j) := by
    ext l
    simp only [mem_filter, mem_Icc, mem_image, mem_range]
    simp at ha
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨(l + (a : ℤ) / 2).toNat, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [hfil, sum_image fun x _ y _ h ↦ by simpa using h]
  exact rk_window hp hM _

omit hM in
lemma rk_pPoch_ne {j : ℕ} (hj : j < 2 * M) : qPochhammer p p j ≠ 0 := by
  rw [qPochhammer, prod_ne_zero_iff]
  intro i hi
  rw [← pow_succ', sub_ne_zero]
  exact fun h ↦ hp.pow_ne_one_of_pos_of_lt (by omega) (by simp at hi; omega) h.symm

/-- `[N − 1 choose a]_p = (−1)^a p^{−a(a+1)/2}`. -/
lemma rk_qChoose_top (a : ℕ) (ha : a < 2 * M) :
    qChoose p (2 * M - 1) a = (-1) ^ a * p ^ (-(((a + 1).choose 2 : ℕ) : ℤ)) := by
  have hp0 := rk_p_ne hp hM
  induction a with
  | zero => simp [qChoose_zero]
  | succ a ih =>
    have ih := ih (by omega)
    have h1 := qChoose_mul_qPochhammer_mul_qPochhammer (q := p) (n := 2 * M - 1) (k := a)
      (by omega)
    have h2 := qChoose_mul_qPochhammer_mul_qPochhammer (q := p) (n := 2 * M - 1) (k := a + 1)
      (by omega)
    rw [← h2, show 2 * M - 1 - a = (2 * M - 1 - (a + 1)) + 1 by omega, qPochhammer_succ',
      qPochhammer_succ', ih] at h1
    have hX : qPochhammer p p a * qPochhammer p p (2 * M - 1 - (a + 1)) ≠ 0 :=
      mul_ne_zero (rk_pPoch_ne hp (by omega)) (rk_pPoch_ne hp (by omega))
    have hN : p ^ (2 * M) = 1 := hp.pow_eq_one
    have hq : p * p ^ (2 * M - 1 - (a + 1)) = (p ^ (a + 1))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ', ← pow_add, show 2 * M - 1 - (a + 1) + 1 + (a + 1) = 2 * M by omega, hN]
    have hne : 1 - p * p ^ a ≠ 0 := by
      rw [← pow_succ', sub_ne_zero]
      exact fun h ↦ hp.pow_ne_one_of_pos_of_lt (by omega) ha h.symm
    rw [hq] at h1
    have hc : ((a + 1 + 1).choose 2 : ℕ) = (a + 1).choose 2 + (a + 1) := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
    rw [hc, Nat.cast_add, neg_add, zpow_add₀ hp0, zpow_neg (p) ((a + 1 : ℕ) : ℤ), zpow_natCast,
      pow_succ]
    have hpa : p ^ (a + 1) ≠ 0 := pow_ne_zero _ hp0
    refine mul_right_cancel₀ hne (mul_right_cancel₀ hX ?_)
    rw [← pow_succ'] at h1 ⊢
    field_simp at h1 ⊢
    linear_combination -h1

lemma rk_gb_top (x : ℤ) (h0 : 0 ≤ x) (h1 : x < 2 * M) :
    rk_gb p (2 * M - 1) x = (-1) ^ x * p ^ (-(x * (x + 1) / 2)) := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, x = a := ⟨x.toNat, by omega⟩
  rw [rk_gb, rk_ite_pos h0, Int.toNat_natCast, rk_qChoose_top hp hM a (by omega), zpow_natCast]
  congr 3
  have := Nat.choose_two_right (a + 1)
  rw [this, Nat.add_sub_cancel, mul_comm]
  push_cast
  ring

/-- **Lemma P169 (c)**: for `4 ∣ N`, `T_{N−1}(N/2) = T_{N−1}(N/2 − 1) = 0`. -/
lemma rk_T_top (hM2 : Even M) :
    rk_Ts p (2 * M - 1) M = 0 ∧ rk_Ts p (2 * M - 1) (M - 1) = 0 := by
  have hp0 := rk_p_ne hp hM
  have hneg1 : (-1 : F) ≠ 1 := by
    intro h
    have := hp.pow_ne_one_of_pos_of_lt hM.ne' (by omega)
    rw [rk_pM hp hM] at this
    exact this h
  have h2 : (2 : F) ≠ 0 := by
    intro h; apply hneg1; linear_combination -h
  obtain ⟨u, hu⟩ := hM2
  have hsupp : ∀ l : ℤ, ¬ (0 ≤ (M : ℤ) - 2 * l ∧ (M : ℤ) - 2 * l < 2 * M) →
      rk_Tt p (2 * M - 1) M l = 0 := fun l hl ↦ by
    rw [rk_Tt]
    rcases not_and_or.1 hl with h | h
    · rw [rk_gb_of_neg (by omega), mul_zero]
    · rw [rk_gb_of_gt (by omega), mul_zero]
  have hinv : ∀ l : ℤ, rk_Tt p (2 * M - 1) M (1 - l) = -rk_Tt p (2 * M - 1) M l := fun l ↦ by
    by_cases hl : 0 ≤ (M : ℤ) - 2 * l ∧ (M : ℤ) - 2 * l < 2 * M
    · have hl' : 0 ≤ (M : ℤ) - 2 * (1 - l) ∧ (M : ℤ) - 2 * (1 - l) < 2 * M := by omega
      rw [rk_Tt, rk_Tt, rk_gb_top hp hM _ hl.1 hl.2, rk_gb_top hp hM _ hl'.1 hl'.2]
      set x := (M : ℤ) - 2 * l with hx
      have ev : ∀ y : ℤ, 2 * (y * (y + 1) / 2) = y * (y + 1) := fun y ↦
        Int.mul_ediv_cancel' (Int.even_mul_succ_self y).two_dvd
      have e1 := ev x
      have e2 := ev ((M : ℤ) - 2 * (1 - l))
      have hexp : (1 - l) ^ 2 + -(((M : ℤ) - 2 * (1 - l)) * ((M : ℤ) - 2 * (1 - l) + 1) / 2) =
          (l ^ 2 + -(x * (x + 1) / 2)) + (M : ℤ) * 2 * (1 - 2 * l) := by
        nlinarith
      have hpN : p ^ ((M : ℤ) * 2 * (1 - 2 * l)) = 1 := by
        rw [mul_assoc, zpow_mul, zpow_natCast, rk_pM hp hM, zpow_mul]
        norm_num
      have hs : (-1 : F) ^ (1 - l) * (-1) ^ ((M : ℤ) - 2 * (1 - l)) =
          -((-1) ^ l * (-1) ^ x) := by
        rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), hx,
          show 1 - l + ((M : ℤ) - 2 * (1 - l)) = (l + ((M : ℤ) - 2 * l)) + (2 * (l - 1) + 1)
            by ring, zpow_add₀ (by norm_num), zpow_add_one₀ (by norm_num), zpow_mul]
        norm_num
      have : p ^ ((1 - l) ^ 2) * p ^ (-(((M : ℤ) - 2 * (1 - l)) * ((M : ℤ) - 2 * (1 - l) + 1)
          / 2)) = p ^ (l ^ 2) * p ^ (-(x * (x + 1) / 2)) := by
        rw [← zpow_add₀ hp0, ← zpow_add₀ hp0, hexp, zpow_add₀ hp0, hpN, mul_one]
      calc _ = ((-1 : F) ^ (1 - l) * (-1) ^ ((M : ℤ) - 2 * (1 - l))) *
            (p ^ ((1 - l) ^ 2) * p ^ (-(((M : ℤ) - 2 * (1 - l)) *
              ((M : ℤ) - 2 * (1 - l) + 1) / 2))) := by ring
        _ = _ := by rw [hs, this]; ring
    · rw [hsupp l hl, hsupp (1 - l) (by omega), neg_zero]
  have hT : rk_Ts p (2 * M - 1) M = 0 := by
    have h := finsum_comp_equiv (f := rk_Tt p (2 * M - 1) M)
      ((Equiv.neg ℤ).trans (Equiv.addLeft 1))
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addLeft] at h
    have h' : ∑ᶠ l : ℤ, rk_Tt p (2 * M - 1) M (1 + -l) = -rk_Ts p (2 * M - 1) M := by
      rw [rk_Ts, ← finsum_neg_distrib]
      exact finsum_congr fun l ↦ by rw [← sub_eq_add_neg, hinv]
    rw [h', ← rk_Ts] at h
    exact mul_left_cancel₀ h2 (by linear_combination -h)
  refine ⟨hT, ?_⟩
  have := rk_T_symm p (2 * M - 1) M
  rw [show ((2 * M - 1 : ℕ) : ℤ) - M = M - 1 by omega] at this
  rw [this, hT]

end Root

end T

/-! ## Theorem 172 (b) -/

variable {K : Type*} [Field K]

/-- The Laurent polynomials in `q` with integer coefficients. -/
noncomputable def rk_Lq : Subring K⸨X⸩ := Subring.closure {(pp : K⸨X⸩), (pp : K⸨X⸩)⁻¹}

lemma rk_zpow_mem (z : ℤ) : (pp : K⸨X⸩) ^ z ∈ rk_Lq (K := K) := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]; exact pow_mem (Subring.subset_closure (by simp)) n
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem (Subring.subset_closure (by simp)) n

/-- `x ∈ 𝒮`: `x = A + B·f₀ + C·f₁` with Laurent polynomials `A, B, C` in `q` over `ℤ`. -/
def rk_inS (x : K⸨X⸩) : Prop :=
  ∃ A ∈ rk_Lq (K := K), ∃ B ∈ rk_Lq (K := K), ∃ C ∈ rk_Lq (K := K),
    x = A + B * rk_P 0 + C * rk_P 2

lemma rk_inS_add {x y : K⸨X⸩} (hx : rk_inS x) (hy : rk_inS y) : rk_inS (x + y) := by
  obtain ⟨A, hA, B, hB, C, hC, rfl⟩ := hx
  obtain ⟨A', hA', B', hB', C', hC', rfl⟩ := hy
  exact ⟨A + A', add_mem hA hA', B + B', add_mem hB hB', C + C', add_mem hC hC', by ring⟩

lemma rk_inS_mul {c x : K⸨X⸩} (hc : c ∈ rk_Lq (K := K)) (hx : rk_inS x) : rk_inS (c * x) := by
  obtain ⟨A, hA, B, hB, C, hC, rfl⟩ := hx
  exact ⟨c * A, mul_mem hc hA, c * B, mul_mem hc hB, c * C, mul_mem hc hC, by ring⟩

lemma rk_inS_neg {x : K⸨X⸩} (hx : rk_inS x) : rk_inS (-x) := by
  have := rk_inS_mul (neg_mem (one_mem _)) hx
  rwa [neg_one_mul] at this

lemma rk_inS_sub {x y : K⸨X⸩} (hx : rk_inS x) (hy : rk_inS y) : rk_inS (x - y) := by
  rw [sub_eq_add_neg]; exact rk_inS_add hx (rk_inS_neg hy)

lemma rk_inS_int (n : ℤ) : rk_inS (n : K⸨X⸩) :=
  ⟨n, intCast_mem _ n, 0, zero_mem _, 0, zero_mem _, by ring⟩

lemma rk_inS_zero : rk_inS (0 : K⸨X⸩) := by simpa using rk_inS (K := K) |> fun _ ↦ rk_inS_int 0

/-- Every `Φ(e)`, `e` even, is in `𝒮` (Lemma P156 of v161). -/
lemma rk_inS_P (t : ℤ) : rk_inS (rk_P (2 * t) : K⸨X⸩) := by
  have h0 : rk_inS (rk_P 0 : K⸨X⸩) :=
    ⟨0, zero_mem _, 1, one_mem _, 0, zero_mem _, by ring⟩
  have h1 : rk_inS (rk_P 2 : K⸨X⸩) :=
    ⟨0, zero_mem _, 0, zero_mem _, 1, one_mem _, by ring⟩
  have h2 : rk_inS (2 : K⸨X⸩) := by exact_mod_cast rk_inS_int (K := K) 2
  suffices H : ∀ t : ℤ, rk_inS (rk_P (2 * t) : K⸨X⸩) ∧ rk_inS (rk_P (2 * t + 2) : K⸨X⸩) from
    (H t).1
  intro t
  induction t using Int.induction_on with
  | zero => simpa using ⟨h0, h1⟩
  | succ i ih =>
    have e := rk_P_R (K := K) (e := 2 * (i : ℤ)) (even_two_mul (i : ℤ))
    rw [show (2 + 2 * (i : ℤ)) / 2 = 1 + i by omega] at e
    refine ⟨by rw [show 2 * ((i : ℤ) + 1) = 2 * i + 2 by ring]; exact ih.2, ?_⟩
    rw [show 2 * ((i : ℤ) + 1) + 2 = 2 * i + 4 by ring]
    have : (rk_P (2 * (i : ℤ) + 4) : K⸨X⸩) =
        pp ^ (-(1 + (i : ℤ))) * (rk_P (2 * (i : ℤ)) + rk_P (2 * (i : ℤ) + 2) - 2) := by
      rw [e, zpow_neg, add_sub_cancel_left, ← mul_assoc,
        inv_mul_cancel₀ (zpow_ne_zero _ pp_ne_zero), one_mul]
    rw [this]
    exact rk_inS_mul (rk_zpow_mem _) (rk_inS_sub (rk_inS_add ih.1 ih.2) h2)
  | pred i ih =>
    have e := rk_P_R (K := K) (e := 2 * (-(i : ℤ) - 1)) (even_two_mul _)
    rw [show (2 + 2 * (-(i : ℤ) - 1)) / 2 = -i by omega,
      show 2 * (-(i : ℤ) - 1) + 2 = 2 * -i by ring,
      show 2 * (-(i : ℤ) - 1) + 4 = 2 * -i + 2 by ring] at e
    refine ⟨?_, by rw [show 2 * (-(i : ℤ) - 1) + 2 = 2 * -i by ring]; exact ih.1⟩
    have : (rk_P (2 * (-(i : ℤ) - 1)) : K⸨X⸩) = 2 + pp ^ (-(i : ℤ)) * rk_P (2 * -i + 2) -
        rk_P (2 * -i) := by linear_combination e
    rw [this]
    exact rk_inS_sub (rk_inS_add h2 (rk_inS_mul (rk_zpow_mem _) ih.2)) ih.1

/-- `T_s(k; 1/q)`. -/
noncomputable abbrev rk_Tsq (s : ℕ) (k : ℤ) : K⸨X⸩ := rk_Ts ((pp : K⸨X⸩)⁻¹) s k

lemma rk_ppinv_ne : ((pp : K⸨X⸩)⁻¹) ≠ 0 := inv_ne_zero pp_ne_zero

/-- Theorem 172 (b) for `s = 0`: `𝔉(−2k, 2k) − T₀(k; 1/q)·𝔉(0, 0) ∈ 𝒮`. -/
lemma rk_T172b_zero (k : ℤ) :
    rk_inS ((rk_G (-2 * k) (2 * k) : K⸨X⸩) - rk_Tsq 0 k * rk_G 0 0) := by
  have hstep : ∀ k : ℤ, rk_inS ((rk_G (-2 * k) (2 * k) : K⸨X⸩) +
      pp ^ (1 + k) * rk_G (-2 * (k + 2)) (2 * (k + 2))) := fun k ↦ by
    rw [show -2 * (k + 2) = -2 * k - 4 by ring, show 2 * (k + 2) = 2 * k + 4 by ring,
      rk_T172a]
    refine rk_inS_add ?_ ?_
    · have := rk_inS_P (K := K) (-k)
      rw [show 2 * -k = -2 * k by ring] at this
      simpa [two_mul] using rk_inS_add this this
    · have := rk_inS_mul (rk_zpow_mem (K := K) (1 + k)) (rk_inS_P (K := K) (k + 2))
      rw [show 2 * (k + 2) = 2 * k + 4 by ring] at this
      have h2 := rk_inS_add this this
      convert h2 using 1; ring
  have hT : ∀ k : ℤ, rk_Tsq (K := K) 0 (k + 2) = -pp ^ (-(k + 1)) * rk_Tsq 0 k := fun k ↦ by
    rw [rk_Tsq, rk_T0_step rk_ppinv_ne, inv_zpow', rk_Tsq]
  let D : ℤ → K⸨X⸩ := fun k ↦ rk_G (-2 * k) (2 * k) - rk_Tsq 0 k * rk_G 0 0
  have up : ∀ k, rk_inS (D k) → rk_inS (D (k + 2)) := fun k hk ↦ by
    have e : D (k + 2) = pp ^ (-(1 + k)) * ((rk_G (-2 * k) (2 * k) +
        pp ^ (1 + k) * rk_G (-2 * (k + 2)) (2 * (k + 2))) - D k) := by
      simp only [D, hT, show -(k + 1) = -(1 + k) by ring]
      have : (pp : K⸨X⸩) ^ (-(1 + k)) * pp ^ (1 + k) = 1 := by
        rw [← zpow_add₀ pp_ne_zero]; simp
      linear_combination (-(rk_G (-2 * (k + 2)) (2 * (k + 2)))) * this
    rw [e]
    exact rk_inS_mul (rk_zpow_mem _) (rk_inS_sub (hstep k) hk)
  have down : ∀ k, rk_inS (D (k + 2)) → rk_inS (D k) := fun k hk ↦ by
    have e : D k = (rk_G (-2 * k) (2 * k) + pp ^ (1 + k) * rk_G (-2 * (k + 2)) (2 * (k + 2))) -
        pp ^ (1 + k) * D (k + 2) := by
      simp only [D, hT, show -(k + 1) = -(1 + k) by ring]
      have : (pp : K⸨X⸩) ^ (1 + k) * pp ^ (-(1 + k)) = 1 := by
        rw [← zpow_add₀ pp_ne_zero]; simp
      linear_combination (rk_Tsq 0 k * rk_G 0 0) * this
    rw [e]
    exact rk_inS_sub (hstep k) (rk_inS_mul (rk_zpow_mem _) hk)
  have d0 : rk_inS (D 0) := by
    have : D 0 = 0 := by simp [D, rk_Tsq, rk_T_zero]
    rw [this]; exact_mod_cast rk_inS_int (K := K) 0
  have d1 : rk_inS (D 1) := by
    simp only [D, rk_Tsq, rk_T_zero, rk_ite_neg Int.not_even_one, zero_mul, sub_zero]
    rw [show (-2 : ℤ) * 1 = -2 by ring, show (2 : ℤ) * 1 = 2 by ring, corollary32.1]
    have := rk_inS_P (K := K) 1
    rw [mul_one] at this
    simpa [two_mul] using rk_inS_add this this
  suffices H : ∀ k : ℤ, rk_inS (D k) ∧ rk_inS (D (k + 1)) from (H k).1
  intro k
  induction k using Int.induction_on with
  | zero => exact ⟨d0, by simpa using d1⟩
  | succ i ih => exact ⟨ih.2, by rw [show (i : ℤ) + 1 + 1 = i + 2 by ring]; exact up _ ih.1⟩
  | pred i ih =>
    refine ⟨down _ (by rw [show -(i : ℤ) - 1 + 2 = -i + 1 by ring]; exact ih.2), ?_⟩
    rw [show -(i : ℤ) - 1 + 1 = -i by ring]; exact ih.1

/-- Theorem 172 (b): for `s = −(i + j) ≥ 0`, `𝔉(2i, 2j) − (−1)^s T_s(−i; 1/q)·𝔉(0, 0) ∈ 𝒮`. -/
lemma rk_T172b (s : ℕ) : ∀ i j : ℤ, -(i + j) = s →
    rk_inS ((rk_G (2 * i) (2 * j) : K⸨X⸩) - (-1) ^ s * rk_Tsq s (-i) * rk_G 0 0) := by
  induction s with
  | zero =>
    intro i j h
    obtain rfl : j = -i := by omega
    have := rk_T172b_zero (K := K) (-i)
    rw [show -2 * -i = 2 * i by ring, show 2 * -i = 2 * -i by rfl] at this
    simpa using this
  | succ s ih =>
    intro i j h
    have h1 := ih (i + 1) j (by push_cast at h ⊢; omega)
    have h2 := ih (i + 2) (j - 1) (by push_cast at h ⊢; omega)
    have e := rk_G_R1' (K := K) i j
    have hT := rk_T_succ (rk_ppinv_ne (K := K)) s (-i)
    rw [show -i - 1 = -(i + 1) by ring, show -i - 2 = -(i + 2) by ring, inv_zpow',
      show - -(i + 1) = 1 + i by ring] at hT
    rw [show 2 * (i + 1) = 2 * i + 2 by ring] at h1
    rw [show 2 * (i + 2) = 2 * i + 4 by ring, show 2 * (j - 1) = 2 * j - 2 by ring] at h2
    have key : (rk_G (2 * i) (2 * j) : K⸨X⸩) - (-1) ^ (s + 1) * rk_Tsq (s + 1) (-i) * rk_G 0 0 =
        2 * rk_P (2 * j) + pp ^ (1 + i) * (rk_G (2 * i + 4) (2 * j - 2) -
          (-1) ^ s * rk_Tsq s (-(i + 2)) * rk_G 0 0) -
        (rk_G (2 * i + 2) (2 * j) - (-1) ^ s * rk_Tsq s (-(i + 1)) * rk_G 0 0) := by
      rw [rk_Tsq, hT, pow_succ]
      linear_combination e
    rw [key]
    refine rk_inS_sub (rk_inS_add ?_ (rk_inS_mul (rk_zpow_mem _) h2)) h1
    have := rk_inS_P (K := K) j
    simpa [two_mul] using rk_inS_add this this

/-- **Lemma P169** (v175): (a) `T₀(k) = (−1)^{k/2}p^{k²/4}` for even `k` and `0` for odd `k`;
`T_s(k) = T_{s−1}(k − 1) − p^{k−1}·T_{s−1}(k − 2)`; `T_s(s − k) = T_s(k)`. (b) If `p` is a
primitive `N`-th root of unity, `N` even: `T_s(k + N) = T_s(k)` and
`Σ_{k mod N} T_s(k) = g(p)·H_s(p)`, `g(p) = Σ_{l=0}^{N/2−1} (−1)^l p^{l²}`,
`H_s(p) = Σ_a [s choose a]_p`. (c) For such `p` and `4 ∣ N`: `T_{N−1}(N/2) = T_{N−1}(N/2 − 1) = 0`.

Scope: over any field `F`; `T_s(k; p) = rk_Ts p s k` with `[s choose a]_p = qChoose p s a`
(`0` outside `0 ≤ a ≤ s`); `N = 2M` with `M > 0`; the recurrence is stated for `s + 1` and
needs `p ≠ 0`; the sum over `k mod N` is over `k = 0, …, N − 1`.

[formalises: v175 Lemma P169] -/
theorem lemmaP169 {F : Type*} [Field F] :
    (∀ (p : F) (k : ℤ), rk_Ts p 0 k = if Even k then (-1) ^ (k / 2) * p ^ ((k / 2) ^ 2) else 0) ∧
    (∀ {p : F}, p ≠ 0 → ∀ (s : ℕ) (k : ℤ),
      rk_Ts p (s + 1) k = rk_Ts p s (k - 1) - p ^ (k - 1) * rk_Ts p s (k - 2)) ∧
    (∀ (p : F) (s : ℕ) (k : ℤ), rk_Ts p s (s - k) = rk_Ts p s k) ∧
    (∀ {p : F} {M : ℕ}, IsPrimitiveRoot p (2 * M) → 0 < M →
      (∀ (s : ℕ) (k : ℤ), rk_Ts p s (k + (2 * M : ℕ)) = rk_Ts p s k) ∧
      (∀ s : ℕ, ∑ k ∈ range (2 * M), rk_Ts p s k =
        (∑ l ∈ range M, (-1 : F) ^ l * p ^ (l ^ 2)) * ∑ a ∈ range (s + 1), qChoose p s a) ∧
      (Even M → rk_Ts p (2 * M - 1) M = 0 ∧ rk_Ts p (2 * M - 1) (M - 1) = 0)) :=
  ⟨rk_T_zero, fun hp ↦ rk_T_succ hp, rk_T_symm, fun hp hM ↦
    ⟨rk_T_period hp hM, rk_T_sum hp hM, rk_T_top hp hM⟩⟩

/-- **Theorem 172** (v175), for the class of d1151, `𝔉 = rk_G`, `Φ = rk_P`: (a) for every
integer `k`, `𝔉(−2k, 2k) + q^{1+k}·𝔉(−2k − 4, 2k + 4) = 2Φ(−2k) + 2q^{1+k}·Φ(2k + 4)`;
(b) for integers `i, j` with `s = −(i + j) ≥ 0`, `𝔉(2i, 2j) = (−1)^s·T_s(−i; 1/q)·𝔉(0, 0)` plus an
element of `𝒮`; (c) for every integer `i`,
`𝔉(2i, 2i + 4) = (q^{1+i} − 1)·𝔉(2i + 2, 2i + 4) + 2Φ(2i + 4)`, and
`𝔉(2, 2) = q²(q³ − 1)(q² − 1)·𝔉(4, 6) − (1 + q³)·𝔉(2, 4) + 2Φ(2) + 2q³Φ(4) + 2q⁵Φ(6)`.

Scope: in `K((q))`, `K` any field; `𝒮 = rk_inS`: the elements `A + B·f₀ + C·f₁` with `A, B, C`
in the subring generated by `q` and `q⁻¹` (the Laurent polynomials over `ℤ`), `f₀ = Φ(0)`,
`f₁ = Φ(2)`; `T_s(k; 1/q) = rk_Ts q⁻¹ s k` (Lemma P169).

[formalises: v175 Theorem 172] -/
theorem theorem172 {K : Type*} [Field K] :
    (∀ k : ℤ, (rk_G (-2 * k) (2 * k) : K⸨X⸩) + pp ^ (1 + k) * rk_G (-2 * k - 4) (2 * k + 4) =
      2 * rk_P (-2 * k) + 2 * pp ^ (1 + k) * rk_P (2 * k + 4)) ∧
    (∀ (s : ℕ) (i j : ℤ), -(i + j) = s →
      rk_inS ((rk_G (2 * i) (2 * j) : K⸨X⸩) - (-1) ^ s * rk_Ts (pp⁻¹) s (-i) * rk_G 0 0)) ∧
    (∀ i : ℤ, (rk_G (2 * i) (2 * i + 4) : K⸨X⸩) =
      (pp ^ (1 + i) - 1) * rk_G (2 * i + 2) (2 * i + 4) + 2 * rk_P (2 * i + 4)) ∧
    (rk_G 2 2 : K⸨X⸩) = pp ^ 2 * (pp ^ 3 - 1) * (pp ^ 2 - 1) * rk_G 4 6 -
      (1 + pp ^ 3) * rk_G 2 4 + 2 * rk_P 2 + 2 * pp ^ 3 * rk_P 4 + 2 * pp ^ 5 * rk_P 6 :=
  ⟨theorem172_ac.1, rk_T172b, theorem172_ac.2⟩

end MockTheta.RK
