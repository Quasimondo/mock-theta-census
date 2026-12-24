module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic

/-!
# Divisor sums of `±1`-valued characters modulo `4`, and points in the four quadrants

Two elementary counting tools for representation numbers:

* `sum_divisors_modEq_four`: if `f : ℕ → ℤ` is completely multiplicative, `f(d) = ±1` for all
  `d ∣ N`, `f(N) = 1` and `N` is not a square, then `Σ_{d∣N} f(d) ≡ 2#{d ∣ N : d² < N} (mod 4)`.
  The divisors pair up as `d ↔ N/d` with `f(N/d) = f(d)`, and each `f(d)` is odd.
* `card_quadrants`: if `s² + ck² = M` (`c > 0`) has no solution with `s = 0` or `k = 0`, then
  the number of integer solutions is `4` times the number of positive solutions (both counted in
  the box `[−M, M]²`, respectively `[1, M]²`).
-/

@[expose] public section

open Finset

namespace QSeries.Arithmetic.DivisorPairing

/-- **Pairing of divisors modulo `4`**: for a completely multiplicative `f` with `f(d) = ±1` on
the divisors of a non-square `N` and `f(N) = 1`, `Σ_{d∣N} f(d) ≡ 2#{d ∣ N : d² < N} (mod 4)`. -/
theorem sum_divisors_modEq_four {f : ℕ → ℤ} (hf : ∀ a b, f (a * b) = f a * f b) {N : ℕ}
    (hN : N ≠ 0) (hsq : ∀ m, m * m ≠ N) (hpm : ∀ d ∈ N.divisors, f d = 1 ∨ f d = -1)
    (hfN : f N = 1) :
    ∑ d ∈ N.divisors, f d ≡ 2 * ((N.divisors.filter fun d ↦ d * d < N).card : ℤ) [ZMOD 4] := by
  set S := N.divisors.filter fun d ↦ d * d < N with hS
  have hpair : ∀ d ∈ N.divisors, f (N / d) = f d := by
    intro d hd
    have hdN : d * (N / d) = N := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have h1 : f d * f (N / d) = 1 := by rw [← hf, hdN, hfN]
    rcases hpm d hd with h | h <;> rw [h] at h1 ⊢ <;> linarith
  have hsplit : ∑ d ∈ N.divisors, f d = ∑ d ∈ S, f d + ∑ d ∈ S, f (N / d) := by
    rw [← sum_filter_add_sum_filter_not N.divisors fun d ↦ d * d < N]
    congr 1
    have hd0 : ∀ d ∈ N.divisors, 0 < d := fun d hd ↦ Nat.pos_of_mem_divisors hd
    have hcomp : ∀ d ∈ N.divisors, N / d ∈ N.divisors := fun d hd ↦
      Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hN⟩
    have hmul : ∀ d ∈ N.divisors, d * (N / d) = N := fun d hd ↦
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    refine sum_nbij' (fun d ↦ N / d) (fun d ↦ N / d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rw [mem_filter] at hd
      rw [hS, mem_filter]
      refine ⟨hcomp d hd.1, ?_⟩
      have h1 := hmul d hd.1
      have h2 := hd0 d hd.1
      have hne : d ≠ N / d := fun h ↦ hsq d (by rw [← h1, ← h])
      by_contra hc
      rcases lt_or_gt_of_ne hne with h | h
      · exact hd.2 (by nlinarith)
      · have h3 : 0 < N / d := Nat.pos_of_ne_zero fun h0 ↦ hN (by rw [← h1, h0, mul_zero])
        exact hc (by nlinarith)
    · intro d hd
      rw [hS, mem_filter] at hd
      rw [mem_filter]
      refine ⟨hcomp d hd.1, fun hc ↦ ?_⟩
      have h1 := hmul d hd.1
      have h2 := hd0 d hd.1
      nlinarith
    · intro d hd
      rw [mem_filter] at hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd.1) hN
    · intro d hd
      rw [hS, mem_filter] at hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd.1) hN
    · intro d hd
      rw [mem_filter] at hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd.1) hN]
  rw [hsplit, sum_congr rfl fun d hd ↦ hpair d (mem_filter.1 hd).1, ← two_mul]
  refine Int.ModEq.mul_left' (c := 2) (n := 2) ?_
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine Int.ModEq.sum fun d hd ↦ ?_
  rcases hpm d (mem_filter.1 hd).1 with h | h <;> rw [h]
  · rfl
  · decide

lemma abs_le_sq (s : ℤ) : |s| ≤ s ^ 2 := by
  have h1 := Int.le_self_sq s
  have h2 := Int.le_self_sq (-s)
  rw [neg_sq] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

lemma abs_le_of_sq_add {c s k : ℤ} {M : ℕ} (hc : 0 < c) (h : s ^ 2 + c * k ^ 2 = M) :
    |s| ≤ M ∧ |k| ≤ M := by
  have h1 := abs_le_sq s
  have h2 := abs_le_sq k
  have h3 := sq_nonneg s
  have h4 := sq_nonneg k
  have h5 : k ^ 2 ≤ c * k ^ 2 := le_mul_of_one_le_left h4 hc
  constructor <;> linarith

lemma sign_mul_of_pos {e a : ℤ} (he : e = 1 ∨ e = -1) (ha : 0 < a) : Int.sign (e * a) = e := by
  rcases he with rfl | rfl
  · simp [Int.sign_eq_one_of_pos ha]
  · simp [Int.sign_eq_one_of_pos ha]

/-- **Points in the four quadrants**: if `s² + ck² = M` (`c > 0`) has no solution with `s = 0` or
`k = 0`, then it has `4` times as many integer solutions as positive ones. -/
theorem card_quadrants {c : ℤ} (hc : 0 < c) (M : ℕ)
    (h0 : ∀ s k : ℤ, s ^ 2 + c * k ^ 2 = M → s ≠ 0 ∧ k ≠ 0) :
    ((Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M).filter
        (fun p : ℤ × ℤ ↦ p.1 ^ 2 + c * p.2 ^ 2 = M)).card =
      4 * ((Icc (1 : ℤ) M ×ˢ Icc (1 : ℤ) M).filter
        (fun p : ℤ × ℤ ↦ p.1 ^ 2 + c * p.2 ^ 2 = M)).card := by
  set E : Finset (ℤ × ℤ) := ({1, -1} : Finset ℤ) ×ˢ ({1, -1} : Finset ℤ) with hE
  have hE4 : E.card = 4 := by rw [hE]; decide
  rw [mul_comm, ← hE4, ← card_product]
  refine card_nbij' (fun p ↦ ((|p.1|, |p.2|), (Int.sign p.1, Int.sign p.2)))
    (fun q ↦ (q.2.1 * q.1.1, q.2.2 * q.1.2)) ?_ ?_ ?_ ?_
  · rintro ⟨s, k⟩ hp
    simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hp
    obtain ⟨hs0, hk0⟩ := h0 s k hp.2
    obtain ⟨hs, hk⟩ := abs_le_of_sq_add hc hp.2
    simp only [coe_product, Set.mem_prod, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq,
      hE, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, sq_abs]
    refine ⟨⟨⟨⟨abs_pos.2 hs0, hs⟩, abs_pos.2 hk0, hk⟩, hp.2⟩, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hs0 with h | h
      · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
      · exact Or.inl (Int.sign_eq_one_of_pos h)
    · rcases lt_or_gt_of_ne hk0 with h | h
      · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
      · exact Or.inl (Int.sign_eq_one_of_pos h)
  · rintro ⟨⟨a, b⟩, e, f⟩ hq
    simp only [coe_product, Set.mem_prod, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq,
      hE, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    obtain ⟨⟨⟨⟨ha1, haM⟩, hb1, hbM⟩, hab⟩, he, hf⟩ := hq
    have hee : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
    have hff : f ^ 2 = 1 := by rcases hf with rfl | rfl <;> norm_num
    have heq : (e * a) ^ 2 + c * (f * b) ^ 2 = M := by
      rw [mul_pow, mul_pow, hee, hff, one_mul, one_mul]; exact hab
    obtain ⟨hs, hk⟩ := abs_le_of_sq_add hc heq
    simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq]
    exact ⟨⟨abs_le.1 hs, abs_le.1 hk⟩, heq⟩
  · rintro ⟨s, k⟩ -
    simp only [Int.sign_mul_abs]
  · rintro ⟨⟨a, b⟩, e, f⟩ hq
    simp only [coe_product, Set.mem_prod, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq,
      hE, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    obtain ⟨⟨⟨⟨ha1, -⟩, hb1, -⟩, -⟩, he, hf⟩ := hq
    have hea : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
    have hfa : |f| = 1 := by rcases hf with rfl | rfl <;> norm_num
    simp only [abs_mul, hea, hfa, one_mul, abs_of_pos (show 0 < a by omega),
      abs_of_pos (show 0 < b by omega), sign_mul_of_pos he (show 0 < a by omega),
      sign_mul_of_pos hf (show 0 < b by omega)]

end QSeries.Arithmetic.DivisorPairing
