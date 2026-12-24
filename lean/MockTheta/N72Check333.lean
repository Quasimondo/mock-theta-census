module

public import MockTheta.N72Check330
import Mathlib.Tactic

/-!
# v245 Lemma P333 for small `D` (kernel check)

The identity of v245 Lemma P333,
`Σ_y (−1)^y H(D − 5y²) + nh₅(D) = ¼·Σ_{d∣D} (d/5)d` for `D ≡ 3 (mod 4)`, `(D/5) = 1`, checked by
kernel evaluation for `D < 130`: the class numbers by the fast formula `hurwitzFast`
(`n72_n25H_eq_fast`), the sum over `y` cut to `|y| ≤ √D`, and the box of `nh₅` cut to
`k ≤ √D`, `x ≤ 4√D`. This is the finite part of the valence argument (the coefficients below
Sturm's bound `120` on `Γ₀(400)`).
-/

@[expose] public section

open Finset

namespace MockTheta.N72

open MockTheta.N25 QSeries.ClassNumber

/-- The `y`-sum of P333 with the fast class numbers and `|y| ≤ √D`. -/
def n72_gLhsF (D : ℕ) : ℚ :=
  ∑ y ∈ Icc (-(Nat.sqrt D : ℤ)) (Nat.sqrt D), (-1 : ℚ) ^ y.natAbs *
    (if (D : ℤ) - 5 * y ^ 2 ≤ 0 then 0 else hurwitzFast ((D : ℤ) - 5 * y ^ 2).toNat)

/-- `nh₅` over the small box `k ≤ √D`, `x ≤ 4√D`. -/
def n72_gNhF (D : ℕ) : ℤ :=
  ∑ p ∈ ((Icc (1 : ℤ) (Nat.sqrt D)) ×ˢ (Icc (1 : ℤ) (4 * Nat.sqrt D))).filter
    (fun p : ℤ × ℤ ↦ 20 * p.1 ^ 2 - p.2 ^ 2 = (D : ℤ) ∧ p.2 < 4 * p.1), (5 * p.1 - p.2)

lemma n72_g_lhs_eq (D : ℕ) :
    ∑ y ∈ Icc (-(D : ℤ)) D, (-1 : ℚ) ^ y.natAbs * n25_H (D - 5 * y ^ 2) = n72_gLhsF D := by
  unfold n72_gLhsF
  have hsub : Icc (-(Nat.sqrt D : ℤ)) (Nat.sqrt D) ⊆ Icc (-(D : ℤ)) D := by
    have : (Nat.sqrt D : ℤ) ≤ D := by exact_mod_cast Nat.sqrt_le_self D
    intro y hy
    simp only [mem_Icc] at hy ⊢
    omega
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun y _ ↦ ?_
    rw [n72_n25H_eq_fast]
  · intro y hy hy'
    simp only [mem_Icc, not_and_or, not_le] at hy'
    have h : (Nat.sqrt D : ℤ) < |y| := by
      rcases hy' with h | h
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; exact h
    have := n72_sqrt_lt h
    have h0 : (D : ℤ) - 5 * y ^ 2 ≤ 0 := by nlinarith
    simp [n72_n25H_eq_fast, h0]

lemma n72_g_nh_eq (D : ℕ) : n25_nh5 D = n72_gNhF D := by
  unfold n25_nh5 n72_gNhF
  congr 1
  ext ⟨k, x⟩
  simp only [mem_filter, mem_product, mem_Icc]
  have hs : (Nat.sqrt D : ℤ) ≤ D := by exact_mod_cast Nat.sqrt_le_self D
  constructor
  · rintro ⟨⟨⟨hk, -⟩, ⟨hx, -⟩⟩, h, hxk⟩
    have hkD : k ≤ (Nat.sqrt D : ℤ) := by
      by_contra hc
      push Not at hc
      have := n72_sqrt_lt (y := k) (by rw [abs_of_pos (by omega)]; exact hc)
      have hx2 : x ^ 2 < (4 * k) ^ 2 := pow_lt_pow_left₀ hxk (by omega) two_ne_zero
      nlinarith
    exact ⟨⟨⟨hk, hkD⟩, ⟨hx, by omega⟩⟩, h, hxk⟩
  · rintro ⟨⟨⟨hk, hk'⟩, ⟨hx, hx'⟩⟩, h, hxk⟩
    exact ⟨⟨⟨hk, by omega⟩, ⟨hx, by omega⟩⟩, h, hxk⟩

/-- The checked predicate: `P333(D)` in the fast form, trivially true off the class. -/
def n72_P333ok (D : ℕ) : Prop :=
  D % 4 = 3 → (D % 5 = 1 ∨ D % 5 = 4) → n72_gLhsF D + n72_gNhF D = (n25_σχ5 D : ℚ) / 4

instance (D : ℕ) : Decidable (n72_P333ok D) := by unfold n72_P333ok; infer_instance

set_option maxRecDepth 100000 in
lemma n72_g333_0 : ∀ r < 10, n72_P333ok (r + 0) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_g333_1 : ∀ r < 10, n72_P333ok (r + 10) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_g333_2 : ∀ r < 10, n72_P333ok (r + 20) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_g333_3 : ∀ r < 10, n72_P333ok (r + 30) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_g333_4 : ∀ r < 10, n72_P333ok (r + 40) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_g333_5 : ∀ r < 10, n72_P333ok (r + 50) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_g333_6 : ∀ r < 10, n72_P333ok (r + 60) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_g333_7 : ∀ r < 10, n72_P333ok (r + 70) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_g333_8 : ∀ r < 10, n72_P333ok (r + 80) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_g333_9 : ∀ r < 10, n72_P333ok (r + 90) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_g333_10 : ∀ r < 10, n72_P333ok (r + 100) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_g333_11 : ∀ r < 10, n72_P333ok (r + 110) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_g333_12 : ∀ r < 10, n72_P333ok (r + 120) := by decide +kernel

lemma n72_g333_all : ∀ k < 13, ∀ r < 10, n72_P333ok (r + 10 * k) := by
  intro k hk
  interval_cases k
  · exact n72_g333_0
  · exact n72_g333_1
  · exact n72_g333_2
  · exact n72_g333_3
  · exact n72_g333_4
  · exact n72_g333_5
  · exact n72_g333_6
  · exact n72_g333_7
  · exact n72_g333_8
  · exact n72_g333_9
  · exact n72_g333_10
  · exact n72_g333_11
  · exact n72_g333_12

/-- **v245 Lemma P333 for `D < 130`**: for `D ≡ 3 (mod 4)` with `D ≡ ±1 (mod 5)` and `D < 130`,
`Σ_y (−1)^y H(D − 5y²) + nh₅(D) = ¼·Σ_{d∣D} (d/5)d` (kernel evaluation). -/
theorem n72_P333_lt {D : ℕ} (hD : D < 130) (h4 : D % 4 = 3) (h5 : D % 5 = 1 ∨ D % 5 = 4) :
    ∑ y ∈ Icc (-(D : ℤ)) D, (-1 : ℚ) ^ y.natAbs * n25_H (D - 5 * y ^ 2) + n25_nh5 D =
      (n25_σχ5 D : ℚ) / 4 := by
  rw [n72_g_lhs_eq, n72_g_nh_eq]
  have h := n72_g333_all (D / 10) (by omega) (D % 10) (Nat.mod_lt _ (by norm_num))
  rw [Nat.mod_add_div] at h
  exact h h4 h5

end MockTheta.N72
