module

public import MockTheta.T247
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-!
# v247 Lemma P336, part 2: integrality and `c_D(E_B) ≡ 3H(D) (mod 2)`

`3H(D)` for `D > 0` is the sum over the reduced positive definite forms `[a, b, c]` of
discriminant `b² − 4ac = −D` (`|b| ≤ a ≤ c`, `b ≥ 0` if `|b| = a` or `a = c`) of the weight `3`,
`1` for `a = b = c`, `3/2` for `b = 0, a = c` (`z4_H3`); by the reduction theory of Gauss this is
three times the Hurwitz class number.

The proof is elementary and avoids Hurwitz's formula and genus theory (which v247 uses):
* for `D ≡ 3 (mod 4)`, `b` is odd, `[a, b, c] ↦ [a, −b, c]` pairs the non-ambiguous reduced
  forms, and the ambiguous ones (`b = a` or `a = c`) correspond to the factorisations `D = de`,
  `d < e` (`d = a`, resp. `d = 2a − b`); so `3H(D) ≡ τ(D)/2 (mod 2)`;
* `c_D(E_B) = (3 + (−5)^aχ₅(M))σ₁^{χ₄₀}(M)/8` (part 2 of `T2.lemmaP336`), and pairing the
  divisors `d ↔ M/d` of `M` gives `(3 + (−5)^aχ₅(M))σ₁^{χ₄₀}(M) ≡ 8·τ(D)/2 (mod 16)` from a check
  of residues mod 80.

This is the same conclusion as v247's: `3H(D)` is odd iff `τ(D) ≡ 2 (mod 4)`, iff
`D = p^{4e+1}u²` with one prime `p`.
-/

@[expose] public section

open Finset

namespace MockTheta.Z4

/-! ## Reduced forms and `3H(D)` -/

/-- The reduced positive definite forms `[a, b, c]` with `b² − 4ac = −D`: `|b| ≤ a ≤ c`, and
`b ≥ 0` if `|b| = a` or `a = c` (all of them lie in the box, `z4_mem_red`). -/
def z4_red (D : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((Icc (1 : ℤ) (D : ℤ)) ×ˢ (Icc (-(D : ℤ)) (D : ℤ)) ×ˢ (Icc (1 : ℤ) (D : ℤ))).filter fun f ↦
    f.2.1 ^ 2 + D = 4 * f.1 * f.2.2 ∧ |f.2.1| ≤ f.1 ∧ f.1 ≤ f.2.2 ∧
      ((|f.2.1| = f.1 ∨ f.1 = f.2.2) → 0 ≤ f.2.1)

/-- `3H(D)`: the reduced forms of discriminant `−D` with weight `3`, `1` for `a = b = c`
(the class of `a(x² + xy + y²)`), `3/2` for `b = 0`, `a = c` (the class of `a(x² + y²)`). -/
noncomputable def z4_H3 (D : ℕ) : ℚ :=
  ∑ f ∈ z4_red D, if f.2.1 = f.1 ∧ f.1 = f.2.2 then 1 else
    if f.2.1 = 0 ∧ f.1 = f.2.2 then 3 / 2 else 3

lemma z4_mem_red {D : ℕ} (hD : 0 < D) (a b c : ℤ) : (a, b, c) ∈ z4_red D ↔
    b ^ 2 + D = 4 * a * c ∧ |b| ≤ a ∧ a ≤ c ∧ ((|b| = a ∨ a = c) → 0 ≤ b) := by
  simp only [z4_red, mem_filter, mem_product, mem_Icc]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨h1, h2, h3, h4⟩
    have ha : 0 ≤ a := (abs_nonneg b).trans h2
    have hD' : (0 : ℤ) < D := by exact_mod_cast hD
    have hb1 := neg_abs_le b
    have hb2 := le_abs_self b
    have ha1 : 1 ≤ a := by
      by_contra h
      have : a = 0 := by omega
      subst this; nlinarith [sq_nonneg b]
    have hbb : b ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hac : a * a ≤ a * c := mul_le_mul_of_nonneg_left h3 ha
    have hc : c ≤ a * c := by nlinarith
    refine ⟨⟨⟨ha1, by nlinarith⟩, ⟨by linarith, by nlinarith⟩, ⟨by linarith, by nlinarith⟩⟩,
      h1, h2, h3, h4⟩

lemma z4_red_odd {D : ℕ} (hD : D % 4 = 3) {f : ℤ × ℤ × ℤ} (hf : f ∈ z4_red D) :
    f.2.1 % 2 = 1 := by
  unfold z4_red at hf
  obtain ⟨-, h1, -⟩ := mem_filter.1 hf
  rcases Int.even_or_odd f.2.1 with ⟨k, hk⟩ | ⟨k, hk⟩
  · exfalso
    rw [hk] at h1
    have : (D : ℤ) = 4 * (f.1 * f.2.2 - k ^ 2) := by linear_combination h1
    omega
  · omega

/-- The ambiguous forms: `|b| = a` or `a = c`. -/
abbrev z4_amb (f : ℤ × ℤ × ℤ) : Prop := |f.2.1| = f.1 ∨ f.1 = f.2.2

/-- The divisors `d` of `D` with `d² < D`. -/
def z4_small (D : ℕ) : Finset ℕ := D.divisors.filter fun d ↦ d * d < D

lemma z4_mod4 {d e : ℕ} (h : d * e % 4 = 3) : (d + e) % 4 = 0 := by
  have : d % 4 * (e % 4) % 4 = 3 := by rw [← Nat.mul_mod]; exact h
  have hd := Nat.mod_lt d (show 0 < 4 by norm_num)
  have he := Nat.mod_lt e (show 0 < 4 by norm_num)
  interval_cases hd' : d % 4 <;> interval_cases he' : e % 4 <;> simp_all <;> omega

/-- The ambiguous reduced forms correspond to the divisors `d < √D`. -/
lemma z4_card_amb {D : ℕ} (hD : D % 4 = 3) :
    ((z4_red D).filter z4_amb).card = (z4_small D).card := by
  have hD0 : 0 < D := by omega
  have prep : ∀ a b c, (a, b, c) ∈ (z4_red D).filter z4_amb → b ^ 2 + D = 4 * a * c ∧
      0 < b ∧ b ≤ a ∧ a ≤ c ∧ (b = a ∨ a = c) ∧ b % 2 = 1 := by
    intro a b c hf
    obtain ⟨hf, hamb⟩ := mem_filter.1 hf
    have hodd := z4_red_odd hD hf
    rw [z4_mem_red hD0] at hf
    obtain ⟨h1, h2, h3, h4⟩ := hf
    have hb0 : 0 ≤ b := h4 hamb
    simp only [z4_amb] at hamb hodd ⊢
    rw [abs_of_nonneg hb0] at hamb h2
    exact ⟨h1, by omega, h2, h3, hamb, hodd⟩
  have prepd : ∀ d ∈ z4_small D, ∃ e, D = d * e ∧ 0 < d ∧ d < e ∧ (d + e) % 4 = 0 := by
    intro d hd
    simp only [z4_small, mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨⟨e, he⟩, -⟩, hlt⟩ := hd
    have hd0 : 0 < d := by rcases Nat.eq_zero_or_pos d with h | h <;> simp_all
    subst he
    exact ⟨e, rfl, hd0, by nlinarith, z4_mod4 hD⟩
  refine card_nbij' (fun f ↦ if f.2.1 = f.1 then f.1.toNat else (2 * f.1 - f.2.1).toNat)
    (fun d ↦ if 3 * (d : ℤ) ≤ ((D / d : ℕ) : ℤ) then
      ((d : ℤ), (d : ℤ), ((d : ℤ) + ((D / d : ℕ) : ℤ)) / 4) else
      (((d : ℤ) + ((D / d : ℕ) : ℤ)) / 4, (((D / d : ℕ) : ℤ) - d) / 2,
        ((d : ℤ) + ((D / d : ℕ) : ℤ)) / 4)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ hf
    obtain ⟨h1, hb1, h2, h3, hamb, -⟩ := prep a b c (mem_coe.1 hf)
    simp only [mem_coe, z4_small, mem_filter, Nat.mem_divisors]
    by_cases hba : b = a
    · subst hba
      rw [ite_eq_left rfl]
      refine ⟨⟨⟨((4 * c - b).toNat), ?_⟩, by omega⟩, ?_⟩
      · zify
        rw [Int.toNat_of_nonneg (show 0 ≤ b by omega),
          Int.toNat_of_nonneg (show 0 ≤ 4 * c - b by omega)]
        linear_combination h1
      · zify; rw [Int.toNat_of_nonneg (by omega)]; nlinarith
    · rw [ite_eq_right hba]
      have hac : a = c := by omega
      subst hac
      refine ⟨⟨⟨((2 * a + b).toNat), ?_⟩, by omega⟩, ?_⟩
      · zify
        rw [Int.toNat_of_nonneg (show 0 ≤ 2 * a - b by omega),
          Int.toNat_of_nonneg (show 0 ≤ 2 * a + b by omega)]
        linear_combination h1
      · zify; rw [Int.toNat_of_nonneg (by omega)]
        have : b < a := lt_of_le_of_ne h2 hba
        nlinarith
  · intro d hd
    obtain ⟨e, rfl, hd0, hde, h4⟩ := prepd d (mem_coe.1 hd)
    dsimp only
    rw [Nat.mul_div_cancel_left _ hd0]
    have hz : ((d : ℤ) + e) % 4 = 0 := by omega
    have hq : 4 * (((d : ℤ) + e) / 4) = d + e := by omega
    simp only [mem_coe, mem_filter, z4_amb]
    by_cases h3 : 3 * (d : ℤ) ≤ e
    · rw [ite_eq_left h3]
      refine ⟨(z4_mem_red hD0 _ _ _).2 ⟨?_, ?_, ?_, ?_⟩, Or.inl ?_⟩
      · push_cast; linear_combination (-(d : ℤ)) * hq
      · simp
      · omega
      · intro; positivity
      · simp
    · rw [ite_eq_right h3]
      have h2 : 2 * (((e : ℤ) - d) / 2) = e - d := by omega
      refine ⟨(z4_mem_red hD0 _ _ _).2 ⟨?_, ?_, le_rfl, ?_⟩, Or.inr rfl⟩
      · push_cast
        nlinarith
      · rw [abs_of_nonneg (by omega)]; omega
      · intro; omega
  · rintro ⟨a, b, c⟩ hf
    obtain ⟨h1, hb1, h2, h3, hamb, -⟩ := prep a b c (mem_coe.1 hf)
    dsimp only
    by_cases hba : b = a
    · rw [hba] at h1
      have e1 : D / a.toNat = (4 * c - a).toNat := by
        refine Nat.div_eq_of_eq_mul_left (by omega) ?_
        zify
        rw [Int.toNat_of_nonneg (show 0 ≤ a by omega),
          Int.toNat_of_nonneg (show 0 ≤ 4 * c - a by omega)]
        linear_combination h1
      rw [ite_eq_left hba, e1, Int.toNat_of_nonneg (show 0 ≤ a by omega),
        Int.toNat_of_nonneg (show 0 ≤ 4 * c - a by omega),
        ite_eq_left (show 3 * a ≤ 4 * c - a by omega)]
      simp only [Prod.mk.injEq, true_and]
      exact ⟨hba.symm, by omega⟩
    · rw [ite_eq_right hba]
      have hac : a = c := by omega
      subst hac
      have e1 : D / (2 * a - b).toNat = (2 * a + b).toNat := by
        refine Nat.div_eq_of_eq_mul_left (by omega) ?_
        zify
        rw [Int.toNat_of_nonneg (show 0 ≤ 2 * a - b by omega),
          Int.toNat_of_nonneg (show 0 ≤ 2 * a + b by omega)]
        linear_combination h1
      have : b < a := lt_of_le_of_ne h2 hba
      rw [e1, Int.toNat_of_nonneg (show 0 ≤ 2 * a - b by omega),
        Int.toNat_of_nonneg (show 0 ≤ 2 * a + b by omega),
        ite_eq_right (show ¬ 3 * (2 * a - b) ≤ 2 * a + b by omega)]
      simp only [Prod.mk.injEq]
      omega
  · intro d hd
    obtain ⟨e, rfl, hd0, hde, h4⟩ := prepd d (mem_coe.1 hd)
    dsimp only
    rw [Nat.mul_div_cancel_left _ hd0]
    by_cases h3 : 3 * (d : ℤ) ≤ e
    · rw [ite_eq_left h3]; simp
    · rw [ite_eq_right h3]
      dsimp only
      rw [ite_eq_right (show ¬ (((e : ℤ) - d) / 2 = ((d : ℤ) + e) / 4) by omega)]
      have : 2 * (((d : ℤ) + e) / 4) - ((e : ℤ) - d) / 2 = d := by omega
      rw [this]; simp

/-- The non-ambiguous reduced forms come in pairs `[a, ±b, c]`. -/
lemma z4_card_nonamb {D : ℕ} (hD : D % 4 = 3) :
    ∃ k, ((z4_red D).filter fun f ↦ ¬ z4_amb f).card = 2 * k := by
  set N := (z4_red D).filter fun f ↦ ¬ z4_amb f
  have hD0 : 0 < D := by omega
  refine ⟨(N.filter fun f ↦ 0 < f.2.1).card, ?_⟩
  rw [← card_filter_add_card_filter_not (fun f : ℤ × ℤ × ℤ ↦ 0 < f.2.1), two_mul]
  congr 1
  refine card_nbij' (fun f ↦ (f.1, -f.2.1, f.2.2)) (fun f ↦ (f.1, -f.2.1, f.2.2)) ?_ ?_
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  all_goals
    rintro ⟨a, b, c⟩ hf
    simp only [N, mem_coe, mem_filter, z4_amb, z4_mem_red hD0] at hf ⊢
    obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5⟩, h6⟩ := hf
    have hb := z4_red_odd hD ((z4_mem_red hD0 a b c).2 ⟨h1, h2, h3, h4⟩)
    simp only at hb
    refine ⟨⟨⟨by linear_combination h1, by rwa [abs_neg], h3, ?_⟩, ?_⟩, ?_⟩
    · rw [abs_neg]; exact fun h ↦ (h5 h).elim
    · rw [abs_neg]; exact h5
    · omega

/-- **`3H(D) ≡ τ(D)/2 (mod 2)`** for `D ≡ 3 (mod 4)`: `3H(D)` is an integer `m` with
`m ≡ #{d | D : d² < D} (mod 2)`. -/
theorem z4_H3_mod {D : ℕ} (hD : D % 4 = 3) :
    ∃ m : ℤ, z4_H3 D = m ∧ m ≡ (z4_small D).card [ZMOD 2] := by
  refine ⟨(z4_red D).card + 2 * ((z4_red D).filter fun f ↦ ¬ (f.2.1 = f.1 ∧ f.1 = f.2.2)).card,
    ?_, ?_⟩
  · rw [z4_H3, card_filter, Nat.cast_sum, mul_sum, card_eq_sum_ones, Nat.cast_sum]
    push_cast
    rw [← sum_add_distrib]
    refine sum_congr rfl fun f hf ↦ ?_
    have hb := z4_red_odd hD hf
    have hb0 : f.2.1 ≠ 0 := by omega
    by_cases h : f.2.1 = f.1 ∧ f.1 = f.2.2
    · simp [h]
    · simp [h, hb0]; norm_num
  · have e := card_filter_add_card_filter_not (s := z4_red D) z4_amb
    obtain ⟨k, hk⟩ := z4_card_nonamb hD
    rw [z4_card_amb hD] at e
    rw [← e, hk, Int.modEq_iff_dvd]
    exact ⟨-(k : ℤ) - ((z4_red D).filter fun f ↦ ¬ (f.2.1 = f.1 ∧ f.1 = f.2.2)).card,
      by push_cast; ring⟩

/-! ## The divisor sums mod 16 -/

open MockTheta.T2

lemma z4_ne_sq {M : ℕ} (hM : M % 4 = 3) (k : ℕ) : k * k ≠ M := by
  intro h
  have : k % 4 * (k % 4) % 4 = 3 := by rw [← Nat.mul_mod, h, hM]
  have hk := Nat.mod_lt k (show 0 < 4 by norm_num)
  interval_cases k % 4 <;> simp_all

/-- Pairing the divisors `d ↔ M/d` of a non-square `M`. -/
lemma z4_sum_pair {M : ℕ} (hM : ∀ k, k * k ≠ M) (f : ℕ → ℤ) :
    ∑ d ∈ M.divisors, f d = ∑ d ∈ z4_small M, (f d + f (M / d)) := by
  rw [sum_add_distrib, z4_small, ← sum_filter_add_sum_filter_not M.divisors (fun d ↦ d * d < M)]
  congr 1
  refine sum_nbij' (fun d ↦ M / d) (fun d ↦ M / d) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨⟨e, he⟩, hM0⟩, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero fun h ↦ hM0 (by rw [he, h, zero_mul])
    have hdd : M / d = e := by rw [he, Nat.mul_div_cancel_left _ hd0]
    rw [hdd]
    refine ⟨⟨⟨d, by rw [he, mul_comm]⟩, hM0⟩, ?_⟩
    have := hM d
    have : d * e < d * d := lt_of_le_of_ne (by omega) (fun h ↦ this (by rw [← h, he]))
    have : e < d := Nat.lt_of_mul_lt_mul_left this
    have he0 : 0 < e := Nat.pos_of_ne_zero fun h ↦ hM0 (by simp [he, h])
    rw [he]; nlinarith
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨⟨e, he⟩, hM0⟩, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero fun h ↦ hM0 (by rw [he, h, zero_mul])
    have hdd : M / d = e := by rw [he, Nat.mul_div_cancel_left _ hd0]
    rw [hdd]
    refine ⟨⟨⟨d, by rw [he, mul_comm]⟩, hM0⟩, ?_⟩
    have : d < e := by nlinarith
    nlinarith
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 hd.1.2
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 hd.1.2
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    rw [Nat.div_div_self hd.1.1 hd.1.2]

lemma z4_card_divisors {M : ℕ} (hM : ∀ k, k * k ≠ M) :
    M.divisors.card = 2 * (z4_small M).card := by
  have := z4_sum_pair hM (fun _ ↦ 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast (by linarith : ((M.divisors.card : ℕ) : ℤ) = 2 * (z4_small M).card)

lemma z4_pair_mod {M : ℕ} (hM : ∀ k, k * k ≠ M) (f : ℕ → ℤ) (n w r : ℤ)
    (h : ∀ d e, d * e = M → n ∣ w * (f d + f e) - r) :
    n ∣ w * ∑ d ∈ M.divisors, f d - r * (z4_small M).card := by
  rw [z4_sum_pair hM, mul_sum, card_eq_sum_ones, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
  refine dvd_sum fun d hd ↦ ?_
  simp only [z4_small, mem_filter, Nat.mem_divisors] at hd
  simpa using h d (M / d) (Nat.mul_div_cancel' hd.1.1)

lemma z4_χ40_mod (d : ℕ) : t2_χ40 d = t2_χ40 (d % 80) := by
  simp only [t2_χ40]
  rw [t2_χ8_mod d, t2_χ5_mod d, t2_χ8_mod (d % 80), t2_χ5_mod (d % 80),
    Nat.mod_mod_of_dvd _ (by norm_num : 8 ∣ 80), Nat.mod_mod_of_dvd _ (by norm_num : 5 ∣ 80)]

lemma z4_χ5_mod80 (d : ℕ) : t2_χ5 d = t2_χ5 (d % 80) := by
  rw [t2_χ5_mod d, t2_χ5_mod (d % 80), Nat.mod_mod_of_dvd _ (by norm_num : 5 ∣ 80)]

/-- Reduction of `(w)(χ₄₀(d)d + χ₄₀(e)e)` mod 16 to the residues of `d`, `e` mod 80. -/
lemma z4_red80 (w : ℤ) (d e : ℕ) : (16 : ℤ) ∣ w * (t2_χ40 d * d + t2_χ40 e * e) -
    w * (t2_χ40 (d % 80) * ((d % 80 : ℕ) : ℤ) + t2_χ40 (e % 80) * ((e % 80 : ℕ) : ℤ)) := by
  rw [← z4_χ40_mod, ← z4_χ40_mod]
  have h1 : (16 : ℤ) ∣ (d : ℤ) - ((d % 80 : ℕ) : ℤ) := by omega
  have h2 : (16 : ℤ) ∣ (e : ℤ) - ((e % 80 : ℕ) : ℤ) := by omega
  have : w * (t2_χ40 d * d + t2_χ40 e * e) -
      w * (t2_χ40 d * ((d % 80 : ℕ) : ℤ) + t2_χ40 e * ((e % 80 : ℕ) : ℤ)) =
      w * t2_χ40 d * ((d : ℤ) - ((d % 80 : ℕ) : ℤ)) +
        w * t2_χ40 e * ((e : ℤ) - ((e % 80 : ℕ) : ℤ)) := by ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

lemma z4_key3 : ∀ r < 80, ∀ r' < 80, r * r' % 8 = 3 → r % 5 ≠ 0 → r' % 5 ≠ 0 →
    ((3 + t2_χ5 r * t2_χ5 r') * (t2_χ40 r * r + t2_χ40 r' * r') - 8) % 16 = 0 := by
  intro r hr r' hr'
  interval_cases r <;> interval_cases r' <;> decide

lemma z4_key7 : ∀ r < 80, ∀ r' < 80, r * r' % 8 = 7 → r % 5 ≠ 0 → r' % 5 ≠ 0 →
    ((3 - 5 * (t2_χ5 r * t2_χ5 r')) * (t2_χ40 r * r + t2_χ40 r' * r')) % 16 = 0 ∧
    ((3 - 13 * (t2_χ5 r * t2_χ5 r')) * (t2_χ40 r * r + t2_χ40 r' * r')) % 16 = 0 := by
  intro r hr r' hr'
  interval_cases r <;> interval_cases r' <;> decide

lemma z4_mod80_8 (d e : ℕ) : d % 80 * (e % 80) % 8 = d * e % 8 := by
  rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (by norm_num : 8 ∣ 80),
    Nat.mod_mod_of_dvd _ (by norm_num : 8 ∣ 80), ← Nat.mul_mod]

lemma z4_res3 {d e : ℕ} (hde : d * e % 8 = 3) (hd : ¬ 5 ∣ d) (he : ¬ 5 ∣ e) :
    (16 : ℤ) ∣ (3 + t2_χ5 (d * e)) * (t2_χ40 d * d + t2_χ40 e * e) - 8 := by
  have k := z4_key3 (d % 80) (Nat.mod_lt _ (by norm_num)) (e % 80) (Nat.mod_lt _ (by norm_num))
    (by rw [z4_mod80_8]; exact hde) (by omega) (by omega)
  rw [t2_χ5_mul, z4_χ5_mod80 d, z4_χ5_mod80 e]
  have r := z4_red80 (3 + t2_χ5 (d % 80) * t2_χ5 (e % 80)) d e
  have := dvd_add r (Int.dvd_of_emod_eq_zero k)
  convert this using 1; ring

lemma z4_res7 {d e : ℕ} (c : ℤ) (hc : c = 5 ∨ c = 13) (hde : d * e % 8 = 7) (hd : ¬ 5 ∣ d)
    (he : ¬ 5 ∣ e) : (16 : ℤ) ∣ (3 - c * t2_χ5 (d * e)) * (t2_χ40 d * d + t2_χ40 e * e) := by
  have k := z4_key7 (d % 80) (Nat.mod_lt _ (by norm_num)) (e % 80) (Nat.mod_lt _ (by norm_num))
    (by rw [z4_mod80_8]; exact hde) (by omega) (by omega)
  rw [t2_χ5_mul, z4_χ5_mod80 d, z4_χ5_mod80 e]
  have r := z4_red80 (3 - c * (t2_χ5 (d % 80) * t2_χ5 (e % 80))) d e
  have k' : (16 : ℤ) ∣ (3 - c * (t2_χ5 (d % 80) * t2_χ5 (e % 80))) *
      (t2_χ40 (d % 80) * ((d % 80 : ℕ) : ℤ) + t2_χ40 (e % 80) * ((e % 80 : ℕ) : ℤ)) := by
    rcases hc with rfl | rfl
    · exact Int.dvd_of_emod_eq_zero k.1
    · exact Int.dvd_of_emod_eq_zero k.2
  have := dvd_add r k'
  convert this using 1; ring

lemma z4_χ40_sq {d : ℕ} (h2 : d % 2 = 1) (h5 : ¬ 5 ∣ d) : t2_χ40 d = 1 ∨ t2_χ40 d = -1 := by
  have h : t2_χ40 d * t2_χ40 d = 1 := by
    simp only [t2_χ40]
    linear_combination t2_χ5 d * t2_χ5 d * t2_χ8_sq_of_odd h2 + t2_χ5_sq_of_not_dvd h5
  exact Int.eq_one_or_neg_one_of_mul_eq_one h

lemma z4_pow_even (j : ℕ) : 5 ^ (2 * j) % 16 = 1 ∨ 5 ^ (2 * j) % 16 = 9 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

lemma z4_pow_odd (j : ℕ) : 5 ^ (2 * j + 1) % 16 = 5 ∨ 5 ^ (2 * j + 1) % 16 = 13 := by
  rw [pow_succ, Nat.mul_mod]
  rcases z4_pow_even j with h | h <;> rw [h] <;> norm_num

/-- `c_D(E_B) = (3 + (−5)^aχ₅(M))σ₁^{χ₄₀}(M)/8` is an integer `k ≡ τ(D)/2 (mod 2)`,
`D = 5^aM ≡ 3 (mod 8)`, `5 ∤ M`. -/
theorem z4_EB_int_mod (a M : ℕ) (hM : ¬ 5 ∣ M) (hD : (5 ^ a * M) % 8 = 3) :
    ∃ k : ℤ, (3 + (-5 : ℚ) ^ a * t2_χ5 M) / 8 * t2_E1 M = k ∧
      k ≡ (z4_small (5 ^ a * M)).card [ZMOD 2] := by
  have h54 : 5 ^ a % 4 = 1 := by rw [Nat.pow_mod]; norm_num
  have hM4 : M % 4 = 3 := by
    have : 5 ^ a * M % 4 = 3 := by omega
    rw [Nat.mul_mod, h54, one_mul, Nat.mod_mod] at this; exact this
  have hsq := z4_ne_sq hM4
  have hDsq := z4_ne_sq (show (5 ^ a * M) % 4 = 3 by omega)
  have hc : (5 ^ a).Coprime M :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 hM)
  have hcard : (z4_small (5 ^ a * M)).card = (a + 1) * (z4_small M).card := by
    have e1 := z4_card_divisors hDsq
    rw [Nat.Coprime.card_divisors_mul hc, Nat.divisors_prime_pow Nat.prime_five, card_map,
      card_range, z4_card_divisors hsq] at e1
    linarith
  have hE : t2_E1 M = ∑ d ∈ M.divisors, t2_χ40 d * (d : ℤ) := rfl
  -- the divisors of `M` are odd and prime to 5
  have hdiv : ∀ d e : ℕ, d * e = M → d % 2 = 1 ∧ e % 2 = 1 ∧ ¬ 5 ∣ d ∧ ¬ 5 ∣ e := by
    intro d e hde
    refine ⟨?_, ?_, fun h ↦ hM (hde ▸ h.mul_right e), fun h ↦ hM (hde ▸ h.mul_left d)⟩
    · by_contra h
      have h2 : 2 ∣ d := by omega
      have : 2 ∣ M := by rw [← hde]; exact h2.mul_right e
      omega
    · by_contra h
      have h2 : 2 ∣ e := by omega
      have : 2 ∣ M := by rw [← hde]; exact h2.mul_left d
      omega
  have hE2 : (2 : ℤ) ∣ t2_E1 M := by
    have := z4_pair_mod hsq (fun d ↦ t2_χ40 d * (d : ℤ)) 2 1 0 fun d e hde ↦ by
      obtain ⟨hd, he, hd5, he5⟩ := hdiv d e hde
      rcases z4_χ40_sq hd hd5 with h | h <;> rcases z4_χ40_sq he he5 with h' | h' <;>
        simp only [h, h'] <;> omega
    simpa [hE] using this
  rcases Nat.even_or_odd' a with ⟨j, rfl | rfl⟩
  · -- `a` even: `M ≡ 3 (mod 8)`
    have hp := z4_pow_even j
    have hM8 : M % 8 = 3 := by
      have h58 : 5 ^ (2 * j) % 8 = 1 := by
        rw [← Nat.mod_mod_of_dvd _ (by norm_num : 8 ∣ 16)]; omega
      rw [Nat.mul_mod, h58, one_mul, Nat.mod_mod] at hD; exact hD
    have P := z4_pair_mod hsq (fun d ↦ t2_χ40 d * (d : ℤ)) 16 (3 + t2_χ5 M) 8 fun d e hde ↦ by
      obtain ⟨-, -, hd5, he5⟩ := hdiv d e hde
      have := z4_res3 (d := d) (e := e) (by rw [hde]; exact hM8) hd5 he5
      rwa [hde] at this
    rw [← hE] at P
    have h8 : (8 : ℤ) ∣ (5 : ℤ) ^ (2 * j) - 1 := by
      have : ((5 ^ (2 * j) : ℕ) : ℤ) = (5 : ℤ) ^ (2 * j) := by push_cast; ring
      rw [← this]; omega
    obtain ⟨t, ht⟩ : (16 : ℤ) ∣ (3 + (5 : ℤ) ^ (2 * j) * t2_χ5 M) * t2_E1 M -
        8 * (z4_small M).card := by
      have := dvd_add P (dvd_mul_of_dvd_left (mul_dvd_mul h8 hE2) (t2_χ5 M))
      convert this using 1; ring
    refine ⟨(z4_small M).card + 2 * t, ?_, ?_⟩
    · rw [Even.neg_pow ⟨j, by ring⟩]
      have : ((3 + (5 : ℤ) ^ (2 * j) * t2_χ5 M) * t2_E1 M : ℤ) =
          8 * (z4_small M).card + 16 * t := by linarith
      have hq := congrArg (fun x : ℤ ↦ (x : ℚ)) this
      push_cast at hq ⊢
      linarith
    · rw [hcard, Int.modEq_iff_dvd]
      exact ⟨(j : ℤ) * (z4_small M).card - t, by push_cast; ring⟩
  · -- `a` odd: `M ≡ 7 (mod 8)`
    have hp := z4_pow_odd j
    have hM8 : M % 8 = 7 := by
      have h58 : 5 ^ (2 * j + 1) % 8 = 5 := by
        rw [← Nat.mod_mod_of_dvd _ (by norm_num : 8 ∣ 16)]; omega
      rw [Nat.mul_mod, h58] at hD
      have := Nat.mod_lt M (show 0 < 8 by norm_num)
      interval_cases h : M % 8 <;> simp_all
    set c : ℤ := ((5 ^ (2 * j + 1) % 16 : ℕ) : ℤ) with hcdef
    have hc' : c = 5 ∨ c = 13 := by rcases hp with h | h <;> simp [hcdef, h]
    have P := z4_pair_mod hsq (fun d ↦ t2_χ40 d * (d : ℤ)) 16 (3 - c * t2_χ5 M) 0
      fun d e hde ↦ by
        obtain ⟨-, -, hd5, he5⟩ := hdiv d e hde
        have := z4_res7 (d := d) (e := e) c hc' (by rw [hde]; exact hM8) hd5 he5
        rw [hde] at this; simpa using this
    rw [← hE] at P
    have h16 : (16 : ℤ) ∣ (5 : ℤ) ^ (2 * j + 1) - c := by
      have : ((5 ^ (2 * j + 1) : ℕ) : ℤ) = (5 : ℤ) ^ (2 * j + 1) := by push_cast; ring
      rw [← this, hcdef]; omega
    obtain ⟨t, ht⟩ : (16 : ℤ) ∣ (3 - (5 : ℤ) ^ (2 * j + 1) * t2_χ5 M) * t2_E1 M := by
      have := dvd_sub P (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h16 (t2_χ5 M)) (t2_E1 M))
      convert this using 1; ring
    refine ⟨2 * t, ?_, ?_⟩
    · rw [Odd.neg_pow ⟨j, rfl⟩]
      have hq := congrArg (fun x : ℤ ↦ (x : ℚ)) ht
      push_cast at hq ⊢
      linarith
    · rw [hcard, Int.modEq_iff_dvd]
      exact ⟨(j + 1 : ℤ) * (z4_small M).card - t, by push_cast; ring⟩

/-- **Lemma P336** (v247). (1) `c_n(E_B) = 0` for `n = 0`, `n` even, or `n ≡ 1, 7 (mod 8)`;
(2) for every `D = 5^aM ≡ 3 (mod 8)`, `5 ∤ M`:
`c_D(E_B) = (3 + (−5)^aχ₅(M))/8 · σ₁^{χ₄₀}(M) ∈ ℤ`, and `c_D(E_B) ≡ 3H(D) (mod 2)`.

Scope: `E_B` coefficientwise as in `T2.lemmaP336` (`t2_EB b n`, the constant term `b` of `E₁`
arbitrary), `σ₁^{χ₄₀}` is `t2_E1`. `3H(D)` is `z4_H3 D`: the reduced forms of discriminant `−D`
with the weights `3`, `1` (`a = b = c`), `3/2` (`b = 0`, `a = c`), which is `3H(D)` by Gauss's
reduction theory (each class has exactly one reduced form; not formalised here). The proof of the
congruence is elementary (`3H(D) ≡ τ(D)/2 ≡ c_D(E_B) (mod 2)`), not v247's through Hurwitz's
formula and genus theory. That `E_B` is a modular form is not part of the lemma's claims.
[formalises: v247 Lemma P336] -/
theorem lemmaP336 (b : ℚ) :
    (∀ n : ℕ, (n = 0 ∨ 2 ∣ n ∨ n % 8 = 1 ∨ n % 8 = 7) → t2_EB b n = 0) ∧
    ∀ a M : ℕ, ¬ 5 ∣ M → (5 ^ a * M) % 8 = 3 →
      t2_EB b (5 ^ a * M) = (3 + (-5 : ℚ) ^ a * t2_χ5 M) / 8 * t2_E1 M ∧
      ∃ k : ℤ, t2_EB b (5 ^ a * M) = k ∧
        ∃ m : ℤ, z4_H3 (5 ^ a * M) = m ∧ k ≡ m [ZMOD 2] := by
  obtain ⟨h1, h2⟩ := T2.lemmaP336 b
  refine ⟨h1, fun a M hM hD ↦ ⟨h2 a M hM hD, ?_⟩⟩
  obtain ⟨k, hk, hkm⟩ := z4_EB_int_mod a M hM hD
  obtain ⟨m, hm, hmm⟩ := z4_H3_mod (show (5 ^ a * M) % 4 = 3 by omega)
  exact ⟨k, (h2 a M hM hD).trans hk, m, hm, hkm.trans hmm.symm⟩

end MockTheta.Z4
