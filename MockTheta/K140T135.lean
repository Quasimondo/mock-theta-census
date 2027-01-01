module

public import MockTheta.M29
public import MockTheta.K137Basic
import Mathlib.Tactic

/-!
# Theorem 135 of v140: the terms `T_ℓ[s, κ]` of the rule for `k = 4`

The rule is that of `MockTheta.Rule` (v101 §1, v105 §2) for `B_α` (`b = 0`) with `k = 4`
(`K' = 2`), grouped by `(s, κ)` as in `MockTheta.RuleGroup`: `T_ℓ[s, κ] = Tgen ℓ 0 2 (s + κ) κ`
(the `T_ℓ[s, κ]` of v136 and v143). By `(T)` of v146 (`T_eq`),
`(−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Q^{s(s+1)/2}·Σ_m Q^{−ms}·Φ₃(m, s + κ)`, and `Φ₃` unfolds to the
triple sum over `n₁ ≤ n₂ ≤ m` of v136 (`kf_phi3`). The change of variables of v140 (`m = M − n₁ −
n₂`, then `a = n₁`, `d = n₁ + n₂`) and the identity of exponents give
`Q^F·P^{(χ₁,χ₂)}_{M,κ}` with `P` the double sum of v137 §4 (`kf_P`).
-/

@[expose] public section

open Finset

namespace MockTheta.K4

open MockTheta.Paths

variable {F : Type*} [Field F]

/-! ## The recursion `(R)` unfolded for `k = 4`, `b = 0` -/

lemma kf_ite_pos {α : Sort*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

lemma kf_ite_neg {α : Sort*} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

lemma kf_gG_zero (q : F) (n : ℕ) : gG q 0 (n : ℤ) = 1 := by
  simp [gG, qChoose_self]

lemma kf_phi1 (q : F) (ℓ n : ℕ) (C : ℤ) :
    PhiR q ℓ 0 1 n C = if C = 2 * n + chi ℓ 0 then q ^ (n ^ 2 - n + chi ℓ 0 * n) else 0 := by
  simp only [PhiR, CharP.cast_eq_zero, add_zero]
  by_cases h : C = 2 * n + chi ℓ 0
  · have h0 : C - 2 * n - chi ℓ 0 = 0 := by omega
    rw [kf_ite_neg (by omega), kf_ite_pos h, h0, sum_eq_single 0 (fun x _ hx ↦ by simp [hx])
      (fun h ↦ absurd (mem_range.2 (by omega)) h)]
    simp [kf_gG_zero]
  · rw [kf_ite_neg h]
    split_ifs
    · rfl
    · rw [sum_eq_zero fun x _ ↦ ?_, mul_zero]
      rw [ite_eq_right_iff.2 fun h' ↦ absurd h'.2 (by omega), mul_zero]

lemma kf_phi2 (q : F) (ℓ n₂ : ℕ) (C : ℤ) :
    PhiR q ℓ 0 2 n₂ C = ∑ n₁ ∈ range (n₂ + 1),
      if C = 2 * (n₁ + n₂ : ℕ) + chi ℓ 0 + chi ℓ 1 then
        q ^ (n₂ ^ 2 - n₂ + chi ℓ 1 * n₂) * (gG q (2 * n₁ + chi ℓ 0) ((n₂ : ℤ) - n₁) *
          q ^ (n₁ ^ 2 - n₁ + chi ℓ 0 * n₁))
      else 0 := by
  rw [PhiR]
  simp only [CharP.cast_eq_zero, add_zero, kf_phi1]
  split_ifs with h
  · exact (sum_eq_zero fun n₁ _ ↦ kf_ite_neg (by push_cast; omega) _ _).symm
  · rw [mul_sum]
    refine sum_congr rfl fun n₁ _ ↦ ?_
    by_cases hc : C = 2 * (n₁ + n₂ : ℕ) + chi ℓ 0 + chi ℓ 1
    · rw [kf_ite_pos hc, kf_ite_pos (by push_cast at hc ⊢; omega),
        show (C - 2 * n₂ - chi ℓ 1).toNat = 2 * n₁ + chi ℓ 0 by push_cast at hc; omega]
    · rw [kf_ite_neg hc, kf_ite_neg (by push_cast at hc ⊢; omega), mul_zero, mul_zero]

lemma kf_phi3 (q : F) (ℓ m : ℕ) (C : ℤ) :
    PhiR q ℓ 0 3 m C = ∑ n₂ ∈ range (m + 1), ∑ n₁ ∈ range (n₂ + 1),
      if C = 2 * (n₁ + n₂ + m : ℕ) + chi ℓ 0 + chi ℓ 1 + chi ℓ 2 then
        q ^ (m ^ 2 - m + chi ℓ 2 * m) * (gG q (2 * (n₁ + n₂) + chi ℓ 0 + chi ℓ 1)
          ((m : ℤ) - n₂) * (q ^ (n₂ ^ 2 - n₂ + chi ℓ 1 * n₂) *
            (gG q (2 * n₁ + chi ℓ 0) ((n₂ : ℤ) - n₁) * q ^ (n₁ ^ 2 - n₁ + chi ℓ 0 * n₁))))
      else 0 := by
  rw [PhiR]
  simp only [CharP.cast_eq_zero, add_zero, kf_phi2]
  split_ifs with h
  · exact (sum_eq_zero fun n₂ _ ↦ sum_eq_zero fun n₁ _ ↦
      kf_ite_neg (by push_cast; omega) _ _).symm
  · rw [mul_sum]
    refine sum_congr rfl fun n₂ _ ↦ ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun n₁ _ ↦ ?_
    by_cases hc : C = 2 * (n₁ + n₂ + m : ℕ) + chi ℓ 0 + chi ℓ 1 + chi ℓ 2
    · rw [kf_ite_pos hc, kf_ite_pos (by push_cast at hc ⊢; omega),
        show (C - 2 * m - chi ℓ 2).toNat = 2 * (n₁ + n₂) + chi ℓ 0 + chi ℓ 1 by
          push_cast at hc; omega]
    · rw [kf_ite_neg hc, kf_ite_neg (by push_cast at hc ⊢; omega), mul_zero, mul_zero]

/-! ## The change of variables -/

/-- `F = M² + M(χ₁ + χ₂ + 2χ₃ − κ) + χ + χ₁χ₂ + χ₁χ₃ + χ₂χ₃ − κχ + κ(κ−1)/2` of Theorem 135. -/
def kf_F135 (c₁ c₂ c₃ M : ℤ) (κ : ℕ) : ℤ :=
  M ^ 2 + M * (c₁ + c₂ + 2 * c₃ - κ) + (c₁ + c₂ + c₃) + c₁ * c₂ + c₁ * c₃ + c₂ * c₃ -
    κ * (c₁ + c₂ + c₃) + (κ.choose 2 : ℕ)

lemma kf_cast_e (n c : ℕ) : ((n ^ 2 - n + c * n : ℕ) : ℤ) = (n : ℤ) ^ 2 - n + c * n := by
  have : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  push_cast [Nat.cast_sub this]; ring

lemma kf_gG_eq (q : F) (C j : ℕ) : gG q C (j : ℤ) = kf_gb q ((C : ℤ) + j) C := by
  rw [gG, kf_ite_neg (by omega), Int.toNat_natCast,
    show ((C : ℤ) + j) = ((C + j : ℕ) : ℤ) by push_cast; ring, kf_gb_nat,
    ← qChoose_symm (show C ≤ C + j by omega), show C + j - C = j by omega]

/-- The term `(n₁, n₂, m)` of the triple sum is `Q^F` times the term `(d, a) = (n₁ + n₂, n₁)` of
`P^{(χ₁,χ₂)}_{M,κ}`. -/
lemma kf_T135_val (q : F) (hq : q ≠ 0) (c₁ c₂ c₃ : ℕ) (h₁ : c₁ ≤ 1) (h₂ : c₂ ≤ 1) (h₃ : c₃ ≤ 1)
    (s κ M n₁ n₂ m : ℕ) (hs : s + κ = 2 * M + (c₁ + c₂ + c₃)) (hM : n₁ + n₂ + m = M)
    (h12 : n₁ ≤ n₂) (h2m : n₂ ≤ m) :
    q ^ (s + 1).choose 2 * ((q ^ (m * s))⁻¹ * (q ^ (m ^ 2 - m + c₃ * m) *
      (gG q (2 * (n₁ + n₂) + c₁ + c₂) ((m : ℤ) - n₂) * (q ^ (n₂ ^ 2 - n₂ + c₂ * n₂) *
        (gG q (2 * n₁ + c₁) ((n₂ : ℤ) - n₁) * q ^ (n₁ ^ 2 - n₁ + c₁ * n₁)))))) =
    q ^ kf_F135 c₁ c₂ c₃ M κ * kf_Pt q c₁ c₂ M κ (n₁ + n₂) n₁ := by
  obtain ⟨u, rfl⟩ : ∃ u, m = n₂ + u := ⟨m - n₂, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, n₂ = n₁ + v := ⟨n₂ - n₁, by omega⟩
  have g1 := kf_gG_eq q (2 * (n₁ + (n₁ + v)) + c₁ + c₂) u
  have g2 := kf_gG_eq q (2 * n₁ + c₁) v
  rw [show ((n₁ + v + u : ℕ) : ℤ) - (n₁ + v : ℕ) = (u : ℕ) by push_cast; ring,
    show ((n₁ + v : ℕ) : ℤ) - (n₁ : ℕ) = (v : ℕ) by push_cast; ring, g1, g2]
  unfold kf_Pt
  rw [show (((2 * (n₁ + (n₁ + v)) + c₁ + c₂ : ℕ) : ℤ) + u) = (M : ℤ) + n₁ + c₁ + c₂ by
      push_cast; omega,
    show (((2 * (n₁ + (n₁ + v)) + c₁ + c₂ : ℕ) : ℤ)) = 2 * ((n₁ + (n₁ + v) : ℕ) : ℤ) + c₁ + c₂ by
      push_cast; ring,
    show (((2 * n₁ + c₁ : ℕ) : ℤ) + v) = ((n₁ + (n₁ + v) : ℕ) : ℤ) + c₁ by push_cast; ring,
    show (((2 * n₁ + c₁ : ℕ) : ℤ)) = 2 * (n₁ : ℤ) + c₁ by push_cast; ring]
  have hpow : q ^ (s + 1).choose 2 * ((q ^ ((n₁ + v + u) * s))⁻¹ *
      (q ^ ((n₁ + v + u) ^ 2 - (n₁ + v + u) + c₃ * (n₁ + v + u)) *
        (q ^ ((n₁ + v) ^ 2 - (n₁ + v) + c₂ * (n₁ + v)) * q ^ (n₁ ^ 2 - n₁ + c₁ * n₁)))) =
      q ^ kf_F135 c₁ c₂ c₃ M κ * q ^ kf_E c₁ c₂ κ n₁ (n₁ + (n₁ + v)) := by
    simp only [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq]
    congr 1
    rw [kf_cast_e, kf_cast_e, kf_cast_e]
    refine (Int.cast_inj (α := ℚ)).1 ?_
    unfold kf_F135 kf_E
    push_cast
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    have hκ : (κ : ℚ) = 2 * M + c₁ + c₂ + c₃ - s := by
      have : ((s + κ : ℕ) : ℚ) = ((2 * M + (c₁ + c₂ + c₃) : ℕ) : ℚ) := by rw [hs]
      push_cast at this; linarith
    have hM' : (M : ℚ) = 3 * n₁ + 2 * v + u := by
      have : ((n₁ + (n₁ + v) + (n₁ + v + u) : ℕ) : ℚ) = (M : ℚ) := by rw [hM]
      push_cast at this; linarith
    rw [hκ, hM']
    push_cast
    interval_cases c₁ <;> interval_cases c₂ <;> interval_cases c₃ <;> push_cast <;> ring
  linear_combination (kf_gb q ((M : ℤ) + n₁ + c₁ + c₂) (2 * ((n₁ + (n₁ + v) : ℕ) : ℤ) + c₁ + c₂) *
    kf_gb q (((n₁ + (n₁ + v) : ℕ) : ℤ) + c₁) (2 * (n₁ : ℤ) + c₁)) * hpow

lemma kf_gG_neg (q : F) (C : ℕ) {d : ℤ} (h : d < 0) : gG q C d = 0 := by
  rw [gG, kf_ite_pos h]

lemma kf_chi_le (ℓ i : ℕ) : chi ℓ i ≤ 1 := by unfold chi; split_ifs <;> omega

/-- `χ = χ₁ + χ₂ + χ₃`. -/
def kf_chi (ℓ : ℕ) : ℕ := chi ℓ 0 + chi ℓ 1 + chi ℓ 2

/-- The term `(m, n₂, n₁)` of `Q^{s(s+1)/2}·Σ_m Q^{−ms}·Φ₃(m, s + κ)`. -/
noncomputable def kf_tt (q : F) (ℓ s κ : ℕ) (x : ℕ × ℕ × ℕ) : F :=
  q ^ (s + 1).choose 2 * ((q ^ (x.1 * s))⁻¹ *
    if ((s + κ : ℕ) : ℤ) = 2 * (x.2.2 + x.2.1 + x.1 : ℕ) + chi ℓ 0 + chi ℓ 1 + chi ℓ 2 then
      q ^ (x.1 ^ 2 - x.1 + chi ℓ 2 * x.1) * (gG q (2 * (x.2.2 + x.2.1) + chi ℓ 0 + chi ℓ 1)
        ((x.1 : ℤ) - x.2.1) * (q ^ (x.2.1 ^ 2 - x.2.1 + chi ℓ 1 * x.2.1) *
          (gG q (2 * x.2.2 + chi ℓ 0) ((x.2.1 : ℤ) - x.2.2) *
            q ^ (x.2.2 ^ 2 - x.2.2 + chi ℓ 0 * x.2.2))))
    else 0)

lemma kf_tt_sum (q : F) (ℓ s κ B : ℕ) :
    q ^ (s + 1).choose 2 * ∑ m ∈ range B, (q ^ (m * s))⁻¹ * PhiR q ℓ 0 3 m ((s + κ : ℕ) : ℤ) =
      ∑ x ∈ range B ×ˢ (range B ×ˢ range B), kf_tt q ℓ s κ x := by
  rw [sum_product, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [sum_product, kf_phi3]
  simp only [mul_sum]
  have hz : ∀ n₂ n₁ : ℕ, (n₂ ≤ m → n₂ < n₁) ∨ m < n₂ → kf_tt q ℓ s κ (m, n₂, n₁) = 0 := by
    intro n₂ n₁ h
    dsimp only [kf_tt]
    split_ifs
    · rcases h with h | h
      · by_cases h' : n₂ ≤ m
        · rw [kf_gG_neg q (2 * n₁ + chi ℓ 0) (d := (n₂ : ℤ) - n₁) (by have := h h'; omega)]
          ring
        · rw [kf_gG_neg q _ (by omega)]; ring
      · rw [kf_gG_neg q _ (by omega)]; ring
    · ring
  rw [← sum_subset (range_subset_range.2 (show m + 1 ≤ B by have := mem_range.1 hm; omega))
    fun n₂ _ h ↦ sum_eq_zero fun n₁ _ ↦ hz n₂ n₁ (Or.inr (by simp at h; omega))]
  refine sum_congr rfl fun n₂ hn₂ ↦ ?_
  rw [← sum_subset (range_subset_range.2 (show n₂ + 1 ≤ B by
      have := mem_range.1 hn₂; have := mem_range.1 hm; omega))
    fun n₁ _ h ↦ hz n₂ n₁ (Or.inl fun _ ↦ by simp at h; omega)]
  refine sum_congr rfl fun n₁ _ ↦ ?_
  rfl

lemma kf_tt_ne (q : F) (ℓ s κ M : ℕ) (hs : s + κ = 2 * M + (chi ℓ 0 + chi ℓ 1 + chi ℓ 2))
    (x : ℕ × ℕ × ℕ) (h : kf_tt q ℓ s κ x ≠ 0) :
    x.2.2 + x.2.1 + x.1 = M ∧ x.2.2 ≤ x.2.1 ∧ x.2.1 ≤ x.1 := by
  obtain ⟨m, n₂, n₁⟩ := x
  dsimp only [kf_tt] at h ⊢
  split_ifs at h with hc
  · refine ⟨by push_cast at hc; omega, ?_, ?_⟩
    · by_contra h'
      rw [kf_gG_neg q (2 * n₁ + chi ℓ 0) (d := (n₂ : ℤ) - n₁) (by omega)] at h
      exact h (by ring)
    · by_contra h'
      rw [kf_gG_neg q _ (d := (m : ℤ) - n₂) (by omega)] at h
      exact h (by ring)
  · exact absurd (by ring) h

lemma kf_tt_eq (q : F) (hq : q ≠ 0) (ℓ s κ M : ℕ)
    (hs : s + κ = 2 * M + (chi ℓ 0 + chi ℓ 1 + chi ℓ 2)) (m n₂ n₁ : ℕ) (hM : n₁ + n₂ + m = M)
    (h12 : n₁ ≤ n₂) (h2m : n₂ ≤ m) :
    kf_tt q ℓ s κ (m, n₂, n₁) =
      q ^ kf_F135 (chi ℓ 0) (chi ℓ 1) (chi ℓ 2) M κ *
        kf_Pt q (chi ℓ 0) (chi ℓ 1) M κ (n₁ + n₂) n₁ := by
  dsimp only [kf_tt]
  rw [kf_ite_pos (by push_cast; omega)]
  exact kf_T135_val q hq _ _ _ (kf_chi_le ℓ 0) (kf_chi_le ℓ 1) (kf_chi_le ℓ 2) s κ M n₁ n₂ m hs hM
    h12 h2m

/-- The sum of `(T)` for `k = 4`, `b = 0` is `Q^F·P^{(χ₁,χ₂)}_{M,κ}`, `M = (s + κ − χ)/2`, or `0`
when `s + κ − χ` is odd or negative. -/
lemma kf_T135_core (q : F) (hq : q ≠ 0) (ℓ s κ B : ℕ) (hB : s + κ < B) :
    q ^ (s + 1).choose 2 * ∑ m ∈ range B, (q ^ (m * s))⁻¹ * PhiR q ℓ 0 3 m ((s + κ : ℕ) : ℤ) =
      if (2 : ℤ) ∣ ((s + κ : ℕ) : ℤ) - kf_chi ℓ ∧ (kf_chi ℓ : ℤ) ≤ (s + κ : ℕ) then
        q ^ kf_F135 (chi ℓ 0) (chi ℓ 1) (chi ℓ 2) ((((s + κ : ℕ) : ℤ) - kf_chi ℓ) / 2) κ *
          kf_P q (chi ℓ 0) (chi ℓ 1) ((((s + κ : ℕ) : ℤ) - kf_chi ℓ) / 2) κ
      else 0 := by
  rw [kf_tt_sum]
  have h0 := kf_chi_le ℓ 0
  have h1 := kf_chi_le ℓ 1
  have h2 := kf_chi_le ℓ 2
  split_ifs with hc
  swap
  · refine sum_eq_zero fun x _ ↦ ?_
    dsimp only [kf_tt]
    rw [kf_ite_neg (fun h ↦ hc ⟨⟨x.2.2 + x.2.1 + x.1, by unfold kf_chi; push_cast at h ⊢; omega⟩,
      by unfold kf_chi; push_cast at h ⊢; omega⟩)]
    ring
  obtain ⟨⟨M', hM'⟩, hle⟩ := hc
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, M' = M :=
    ⟨M'.toNat, by unfold kf_chi at hM' hle; push_cast at *; omega⟩
  have hM : (((s + κ : ℕ) : ℤ) - kf_chi ℓ) / 2 = M := by omega
  have hs : s + κ = 2 * M + (chi ℓ 0 + chi ℓ 1 + chi ℓ 2) := by
    unfold kf_chi at hM'; push_cast at hM'; omega
  rw [hM, kf_P, Int.toNat_natCast, mul_sum]
  simp only [mul_sum]
  rw [← sum_product']
  have hMB : M < B := by omega
  refine sum_bij_ne_zero (fun x _ _ ↦ (x.2.2 + x.2.1, x.2.2)) ?_ ?_ ?_ ?_
  · intro x _ hx
    have := kf_tt_ne q ℓ s κ M hs x hx
    simp only [mem_product, mem_range]
    omega
  · intro x _ hx y _ hy hxy
    have h1 := kf_tt_ne q ℓ s κ M hs x hx
    have h2 := kf_tt_ne q ℓ s κ M hs y hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨m, n₂, n₁⟩ := x
    obtain ⟨m', n₂', n₁'⟩ := y
    simp only at h1 h2 hxy
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨d, a⟩ _ hb
    have hP : kf_Pt q (chi ℓ 0) (chi ℓ 1) M κ d a ≠ 0 := right_ne_zero_of_mul hb
    unfold kf_Pt at hP
    have g1 := kf_gb_ne_zero q (right_ne_zero_of_mul (left_ne_zero_of_mul hP))
    have g2 := kf_gb_ne_zero q (right_ne_zero_of_mul hP)
    have h3 := kf_chi_le ℓ 0
    refine ⟨(M - d, d - a, a), ?_, ?_, ?_⟩
    · simp only [mem_product, mem_range]; omega
    · rw [kf_tt_eq q hq ℓ s κ M hs _ _ _ (by omega) (by omega) (by omega),
        show a + (d - a) = d by omega]
      exact hb
    · change (a + (d - a), a) = (d, a)
      rw [show a + (d - a) = d by omega]
  · intro x _ hx
    have h1 := kf_tt_ne q ℓ s κ M hs x hx
    obtain ⟨m, n₂, n₁⟩ := x
    exact kf_tt_eq q hq ℓ s κ M hs m n₂ n₁ h1.1 h1.2.1 h1.2.2

end MockTheta.K4

namespace MockTheta.K4

open MockTheta.V152 MockTheta.Paths MockTheta.ZS MockTheta.RS PowerSeries
open scoped QTheory LaurentSeries

variable {K : Type*} [Field K]

/-- **Theorem 135** (v140): for `k = 4`, every `ℓ` and all `s, κ ≥ 0`,
`(−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Q^F·P^{(χ₁,χ₂)}_{M,κ}` with `M = (s + κ − χ)/2` when `s + κ − χ` is
even and non-negative, and `T_ℓ[s, κ] = 0` otherwise.

Scope: in `K⸨X⸩` with `Q = s²` (`Q = (sL)²`), over any field `K`; `T_ℓ[s, κ]` is the grouped
coefficient `Tgen ℓ 0 2 (s + κ) κ` of the tuples of the rule of v101 (`MockTheta.Rule`, `k = 4`,
the family of `B_α`), as in Observation M29 (`M29a`); `P^{(χ₁,χ₂)}_{M,κ}` is the double sum of v137
§4 (`kf_P`, with `a = n₁`, `d = n₁ + n₂`), which is the `(n₁, n₂)` sum of the addendum; the
statement holds for every `ℓ` (`χ_i = [ℓ > i]`), the addendum's `1 ≤ ℓ ≤ 4` included.

[formalises: v140 Theorem 135]
[formalises: v136 Observation M27 (a)] -/
theorem kf_theorem135 (ℓ s κ : ℕ) :
    (-1 : K⸨X⸩) ^ s * HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_s) *
      HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
      Tgen (K := K) ℓ 0 2 ((s : ℤ) + κ) κ =
    if (2 : ℤ) ∣ ((s + κ : ℕ) : ℤ) - kf_chi ℓ ∧ (kf_chi ℓ : ℤ) ≤ (s + κ : ℕ) then
      ((sL : K⸨X⸩) ^ 2) ^ kf_F135 (chi ℓ 0) (chi ℓ 1) (chi ℓ 2)
          ((((s + κ : ℕ) : ℤ) - kf_chi ℓ) / 2) κ *
        kf_P ((sL : K⸨X⸩) ^ 2) (chi ℓ 0) (chi ℓ 1) ((((s + κ : ℕ) : ℤ) - kf_chi ℓ) / 2) κ
    else 0 := by
  rw [T_eq ℓ 0 2 (by norm_num) s κ]
  exact kf_T135_core _ sL2_ne_zero ℓ s κ _ (by omega)

end MockTheta.K4
