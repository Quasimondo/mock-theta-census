module

public import MockTheta.N25T263
public import QSeries.ClassNumber.HurwitzFast
import Mathlib.Tactic

/-!
# v244 Lemma P330 for small `D` (kernel check)

The identity of v244 Lemma P330, `Σ_y (−1)^y H(D − 15y²) = Σ_{𝓕(D)} (−1)^{y−1}(3y − x)` for
`D ≡ 3 (mod 4)`, `(D/5) = 1`, checked by kernel evaluation for `D < 600`: the class numbers by
the fast formula `hurwitzFast` (`n72_n25H_eq_fast`), the sum over `y` cut to `|y| ≤ √D`, and
`𝓕(D)` to the box `x ≤ 3√D`, `y ≤ √D`. This is the finite part of the valence argument of the
text (the coefficients below Sturm's bound).
-/

@[expose] public section

open Finset

namespace MockTheta.N72

open MockTheta.N25 MockTheta.Z4 QSeries.ClassNumber QSeries.Arithmetic.BQF

lemma n72_z4red_eq (D : ℕ) : z4_red D = red D := rfl

/-- `n25_H m = H(m)` for `m > 0`, computed by `hurwitzFast`. -/
lemma n72_n25H_eq_fast (m : ℤ) :
    n25_H m = if m ≤ 0 then 0 else hurwitzFast m.toNat := by
  unfold n25_H
  split_ifs with h1 h2 h2
  · omega
  · have hpos : 0 < m.toNat := by omega
    rw [← hurwitzH_eq_fast, hurwitzH_of_pos hpos, z4_H3, n72_z4red_eq, sum_div]
    refine sum_congr rfl fun f _ ↦ ?_
    unfold formWeight
    split_ifs <;> norm_num
  · rfl
  · omega

/-- The left side of P330 with the fast class numbers and `|y| ≤ √D`. -/
def n72_lhsF (D : ℕ) : ℚ :=
  ∑ y ∈ Icc (-(Nat.sqrt D : ℤ)) (Nat.sqrt D), (-1 : ℚ) ^ y.natAbs *
    (if (D : ℤ) - 15 * y ^ 2 ≤ 0 then 0 else hurwitzFast ((D : ℤ) - 15 * y ^ 2).toNat)

/-- The right side of P330 over the small box. -/
def n72_rhsF (D : ℕ) : ℚ :=
  ∑ p ∈ ((Icc (1 : ℤ) (3 * Nat.sqrt D)) ×ˢ (Icc (1 : ℤ) (Nat.sqrt D))).filter
    (fun p : ℤ × ℤ ↦ 15 * p.2 ^ 2 - p.1 ^ 2 = (D : ℤ) ∧ p.1 < 3 * p.2),
    (-1 : ℚ) ^ (p.2 - 1).natAbs * (3 * p.2 - p.1)

lemma n72_sqrt_lt {D : ℕ} {y : ℤ} (hy : (Nat.sqrt D : ℤ) < |y|) : (D : ℤ) < y ^ 2 := by
  have h1 : D < (Nat.sqrt D + 1) ^ 2 := Nat.lt_succ_sqrt' D
  have h2 : ((Nat.sqrt D : ℤ) + 1) ≤ |y| := by omega
  have h3 : ((Nat.sqrt D : ℤ) + 1) ^ 2 ≤ |y| ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  rw [sq_abs] at h3
  have h1' : (D : ℤ) < ((Nat.sqrt D : ℤ) + 1) ^ 2 := by exact_mod_cast h1
  linarith

lemma n72_lhs_eq (D : ℕ) :
    ∑ y ∈ Icc (-(D : ℤ)) D, (-1 : ℚ) ^ y.natAbs * n25_H (D - 15 * y ^ 2) = n72_lhsF D := by
  unfold n72_lhsF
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
    have h0 : (D : ℤ) - 15 * y ^ 2 ≤ 0 := by nlinarith
    simp [n72_n25H_eq_fast, h0]

lemma n72_rhs_eq (D : ℕ) :
    ∑ p ∈ n25_dFD D, (-1 : ℚ) ^ (p.2 - 1).natAbs * (3 * p.2 - p.1) = n72_rhsF D := by
  unfold n72_rhsF
  congr 1
  ext ⟨x, y⟩
  rw [n25_d_mem_FD]
  simp only [mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨h, hy, hx, hxy⟩
    have hyD : y ≤ (Nat.sqrt D : ℤ) := by
      by_contra hc
      push Not at hc
      have := n72_sqrt_lt (y := y) (by rw [abs_of_pos hy]; exact hc)
      nlinarith
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, hyD⟩⟩, h, hxy⟩
  · rintro ⟨⟨⟨hx, -⟩, ⟨hy, -⟩⟩, h, hxy⟩
    exact ⟨h, by omega, by omega, hxy⟩

/-- The checked predicate: `P330(D)` in the fast form, trivially true off the class. -/
def n72_P330ok (D : ℕ) : Prop :=
  D % 4 = 3 → (D % 5 = 1 ∨ D % 5 = 4) → n72_lhsF D = n72_rhsF D

instance (D : ℕ) : Decidable (n72_P330ok D) := by unfold n72_P330ok; infer_instance

set_option maxRecDepth 100000 in
lemma n72_c330_0 : ∀ r < 10, n72_P330ok (r + 0) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_1 : ∀ r < 10, n72_P330ok (r + 10) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_2 : ∀ r < 10, n72_P330ok (r + 20) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_3 : ∀ r < 10, n72_P330ok (r + 30) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_4 : ∀ r < 10, n72_P330ok (r + 40) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_5 : ∀ r < 10, n72_P330ok (r + 50) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_6 : ∀ r < 10, n72_P330ok (r + 60) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_7 : ∀ r < 10, n72_P330ok (r + 70) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_8 : ∀ r < 10, n72_P330ok (r + 80) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_9 : ∀ r < 10, n72_P330ok (r + 90) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_10 : ∀ r < 10, n72_P330ok (r + 100) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_11 : ∀ r < 10, n72_P330ok (r + 110) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_12 : ∀ r < 10, n72_P330ok (r + 120) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_13 : ∀ r < 10, n72_P330ok (r + 130) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_14 : ∀ r < 10, n72_P330ok (r + 140) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_15 : ∀ r < 10, n72_P330ok (r + 150) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_16 : ∀ r < 10, n72_P330ok (r + 160) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_17 : ∀ r < 10, n72_P330ok (r + 170) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_18 : ∀ r < 10, n72_P330ok (r + 180) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_19 : ∀ r < 10, n72_P330ok (r + 190) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_20 : ∀ r < 10, n72_P330ok (r + 200) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_21 : ∀ r < 10, n72_P330ok (r + 210) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_22 : ∀ r < 10, n72_P330ok (r + 220) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_23 : ∀ r < 10, n72_P330ok (r + 230) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_24 : ∀ r < 10, n72_P330ok (r + 240) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_25 : ∀ r < 10, n72_P330ok (r + 250) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_26 : ∀ r < 10, n72_P330ok (r + 260) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_27 : ∀ r < 10, n72_P330ok (r + 270) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_28 : ∀ r < 10, n72_P330ok (r + 280) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_29 : ∀ r < 10, n72_P330ok (r + 290) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_30 : ∀ r < 10, n72_P330ok (r + 300) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_31 : ∀ r < 10, n72_P330ok (r + 310) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_32 : ∀ r < 10, n72_P330ok (r + 320) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_33 : ∀ r < 10, n72_P330ok (r + 330) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_34 : ∀ r < 10, n72_P330ok (r + 340) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_35 : ∀ r < 10, n72_P330ok (r + 350) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_36 : ∀ r < 10, n72_P330ok (r + 360) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_37 : ∀ r < 10, n72_P330ok (r + 370) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_38 : ∀ r < 10, n72_P330ok (r + 380) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_39 : ∀ r < 10, n72_P330ok (r + 390) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_40 : ∀ r < 10, n72_P330ok (r + 400) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_41 : ∀ r < 10, n72_P330ok (r + 410) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_42 : ∀ r < 10, n72_P330ok (r + 420) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_43 : ∀ r < 10, n72_P330ok (r + 430) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_44 : ∀ r < 10, n72_P330ok (r + 440) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_45 : ∀ r < 10, n72_P330ok (r + 450) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_46 : ∀ r < 10, n72_P330ok (r + 460) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_47 : ∀ r < 10, n72_P330ok (r + 470) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_48 : ∀ r < 10, n72_P330ok (r + 480) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_49 : ∀ r < 10, n72_P330ok (r + 490) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_50 : ∀ r < 10, n72_P330ok (r + 500) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_51 : ∀ r < 10, n72_P330ok (r + 510) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_52 : ∀ r < 10, n72_P330ok (r + 520) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_53 : ∀ r < 10, n72_P330ok (r + 530) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_54 : ∀ r < 10, n72_P330ok (r + 540) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_55 : ∀ r < 10, n72_P330ok (r + 550) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_56 : ∀ r < 10, n72_P330ok (r + 560) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_57 : ∀ r < 10, n72_P330ok (r + 570) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_58 : ∀ r < 10, n72_P330ok (r + 580) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_c330_59 : ∀ r < 10, n72_P330ok (r + 590) := by decide +kernel

lemma n72_c330_all : ∀ k < 60, ∀ r < 10, n72_P330ok (r + 10 * k) := by
  intro k hk
  interval_cases k
  · exact n72_c330_0
  · exact n72_c330_1
  · exact n72_c330_2
  · exact n72_c330_3
  · exact n72_c330_4
  · exact n72_c330_5
  · exact n72_c330_6
  · exact n72_c330_7
  · exact n72_c330_8
  · exact n72_c330_9
  · exact n72_c330_10
  · exact n72_c330_11
  · exact n72_c330_12
  · exact n72_c330_13
  · exact n72_c330_14
  · exact n72_c330_15
  · exact n72_c330_16
  · exact n72_c330_17
  · exact n72_c330_18
  · exact n72_c330_19
  · exact n72_c330_20
  · exact n72_c330_21
  · exact n72_c330_22
  · exact n72_c330_23
  · exact n72_c330_24
  · exact n72_c330_25
  · exact n72_c330_26
  · exact n72_c330_27
  · exact n72_c330_28
  · exact n72_c330_29
  · exact n72_c330_30
  · exact n72_c330_31
  · exact n72_c330_32
  · exact n72_c330_33
  · exact n72_c330_34
  · exact n72_c330_35
  · exact n72_c330_36
  · exact n72_c330_37
  · exact n72_c330_38
  · exact n72_c330_39
  · exact n72_c330_40
  · exact n72_c330_41
  · exact n72_c330_42
  · exact n72_c330_43
  · exact n72_c330_44
  · exact n72_c330_45
  · exact n72_c330_46
  · exact n72_c330_47
  · exact n72_c330_48
  · exact n72_c330_49
  · exact n72_c330_50
  · exact n72_c330_51
  · exact n72_c330_52
  · exact n72_c330_53
  · exact n72_c330_54
  · exact n72_c330_55
  · exact n72_c330_56
  · exact n72_c330_57
  · exact n72_c330_58
  · exact n72_c330_59

/-- **v244 Lemma P330 for `D < 600`**: for `D ≡ 3 (mod 4)` with `D ≡ ±1 (mod 5)` and `D < 600`,
`Σ_y (−1)^y H(D − 15y²) = Σ_{𝓕(D)} (−1)^{y−1}(3y − x)` (kernel evaluation).
[formalises: v244 Lemma P330 (the finite check for D < 600)] -/
theorem n72_P330_lt {D : ℕ} (hD : D < 600) (h4 : D % 4 = 3) (h5 : D % 5 = 1 ∨ D % 5 = 4) :
    ∑ y ∈ Icc (-(D : ℤ)) D, (-1 : ℚ) ^ y.natAbs * n25_H (D - 15 * y ^ 2) =
      ∑ p ∈ n25_dFD D, (-1 : ℚ) ^ (p.2 - 1).natAbs * (3 * p.2 - p.1) := by
  rw [n72_lhs_eq, n72_rhs_eq]
  have h := n72_c330_all (D / 10) (by omega) (D % 10) (Nat.mod_lt _ (by norm_num))
  rw [Nat.mod_add_div] at h
  exact h h4 h5

end MockTheta.N72
