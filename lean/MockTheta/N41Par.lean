module

public import MockTheta.N40Par
public import QSeries.Arithmetic.SqrtNegFive
public import QSeries.Arithmetic.DivisorPairing
import Mathlib.Tactic

/-!
# Small divisors as representation numbers, and the ternary form `u² + 5y² + 5j²`

Two of the three steps of the proof of `n40_ParT270` (`N41T270`):

* `n41_pos5_mod`: for `N ≡ 3 (mod 4)`, `N ≡ ±2 (mod 5)`, the number of positive solutions of
  `u² + 5y² = 2N` is `≡ #small(N) (mod 2)`. By `card_sq_add_five_sq` (ideals of `ℤ[√−5]`) the
  number of all integer solutions is `2Σ_{d∣2N} χ₋₂₀(d) = 2Σ_{d∣N} χ₋₂₀(d)`, four times the
  positive ones (`card_quadrants`), and `Σ_{d∣N} χ₋₂₀(d) ≡ 2#small(N) (mod 4)` since
  `χ₋₂₀(N) = 1` (`sum_divisors_modEq_four`).
* `n41_sum_pos5_mod`: for `D ≡ 3 (mod 8)`, `Σ_{j ≥ 1 odd, 5j² < D} #{u, y ≥ 1 : u² + 5y² =
  D − 5j²}` is the number of positive solutions of `u² + 5y² + 5j² = D` (every solution has `j`
  odd), and the involution `y ↔ j` shows that this is `≡ #{u, y ≥ 1 : u² + 10y² = D} (mod 2)`.

Here `n41_pos c M` is the set of positive solutions of `u² + cy² = M`.
-/

@[expose] public section

open Finset

namespace MockTheta.N41

open MockTheta.Z4 QSeries.Arithmetic

/-- The positive solutions of `u² + cy² = M` (they lie in the box `[1, M]²`). -/
def n41_pos (c : ℤ) (M : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (1 : ℤ) M ×ˢ Icc (1 : ℤ) M).filter (fun p ↦ p.1 ^ 2 + c * p.2 ^ 2 = M)

lemma n41_mem_pos {c : ℤ} (hc : 0 < c) {M : ℕ} {p : ℤ × ℤ} :
    p ∈ n41_pos c M ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ^ 2 + c * p.2 ^ 2 = M := by
  rw [n41_pos, mem_filter, mem_product, mem_Icc, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, h2, -⟩, h⟩
    exact ⟨h1, h2, h⟩
  · rintro ⟨h1, h2, h⟩
    obtain ⟨hs, hk⟩ := DivisorPairing.abs_le_of_sq_add hc h
    exact ⟨⟨⟨h1, (le_abs_self _).trans hs⟩, h2, (le_abs_self _).trans hk⟩, h⟩

lemma n41_sq_mod4 (s : ℤ) : s ^ 2 % 4 = 0 ∨ s ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd' s with ⟨r, rfl | rfl⟩ <;> ring_nf <;> omega

lemma n41_sq_mod4_even {s : ℤ} (h : s % 2 = 0) : s ^ 2 % 4 = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, s = 2 * r := ⟨s / 2, by omega⟩
  ring_nf; omega

lemma n41_nat_sq_mod8 {j : ℕ} (h : j % 2 = 1) : j ^ 2 % 8 = 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, j = 2 * r + 1 := ⟨j / 2, by omega⟩
  have : (2 * r + 1) ^ 2 = 8 * (r * (r + 1) / 2) + 1 := by
    have h2 : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
    have : r * (r + 1) / 2 * 2 = r * (r + 1) := Nat.div_mul_cancel h2
    nlinarith
  omega

lemma n41_nat_nsq {N : ℕ} (h : N % 4 = 3) (m : ℕ) : m * m ≠ N := by
  rintro rfl
  have : m * m % 4 = m % 4 * (m % 4) % 4 := Nat.mul_mod _ _ _
  have hm := Nat.mod_lt m (show 0 < 4 by norm_num)
  interval_cases hr : m % 4 <;> omega

/-! ## Step 1: `#small(N)` modulo `2` as a representation number -/

open SqrtNegFive in
lemma n41_rD_two (N : ℕ) (hN : N ≠ 0) : rD (2 * N) = rD N := by
  rw [← rI_eq_rD (by omega), rI_two, rI_eq_rD hN]

open SqrtNegFive GoldenInt in
/-- For `N ≡ 3 (mod 4)`, `N ≡ ±2 (mod 5)`: `#{u, y ≥ 1 : u² + 5y² = 2N} ≡ #small(N) (mod 2)`. -/
theorem n41_pos5_mod {N : ℕ} (h4 : N % 4 = 3) (h5 : N % 5 = 2 ∨ N % 5 = 3) :
    ((n41_pos 5 (2 * N)).card : ℤ) ≡ (z4_small N).card [ZMOD 2] := by
  have hN : N ≠ 0 := by omega
  have hq := DivisorPairing.card_quadrants (c := 5) (by norm_num) (2 * N) (by
    intro s k h
    have hs := n41_sq_mod4 s
    have hk := n41_sq_mod4 k
    push_cast at h
    constructor
    · rintro rfl; omega
    · rintro rfl; omega)
  have hc := card_sq_add_five_sq (M := 2 * N) (by omega)
  have hm := DivisorPairing.sum_divisors_modEq_four (f := fun d ↦ chi4 d * chi5 d)
    (fun a b ↦ by simp only [chi4_mul, chi5_mul]; ring) hN (n41_nat_nsq h4) (by
      intro d hd
      have hdvd := Nat.dvd_of_mem_divisors hd
      have h2 : d % 2 = 1 := by
        rcases Nat.even_or_odd d with he | ho
        · exact absurd (he.two_dvd.trans hdvd) (by omega)
        · exact Nat.odd_iff.1 ho
      have h5' : d % 5 ≠ 0 := fun h0 ↦ by
        have := (Nat.dvd_of_mod_eq_zero h0).trans hdvd
        omega
      simp only [chi4, chi5]
      split_ifs <;> omega) (by
      simp only [chi4, chi5]
      split_ifs <;> omega)
  have e : ∑ d ∈ (2 * N).divisors, chi4 d * chi5 d = ∑ d ∈ N.divisors, chi4 d * chi5 d :=
    n41_rD_two N hN
  change _ = 4 * (n41_pos 5 (2 * N)).card at hq
  rw [hq, e] at hc
  have h4c : ((4 * (n41_pos 5 (2 * N)).card : ℕ) : ℤ) = 4 * ((n41_pos 5 (2 * N)).card : ℤ) := by
    push_cast; ring
  rw [h4c] at hc
  have hm' : ∑ d ∈ N.divisors, chi4 d * chi5 d ≡ 2 * ((z4_small N).card : ℤ) [ZMOD 4] := hm
  unfold Int.ModEq at hm' ⊢
  omega

/-! ## Step 2: the involution `y ↔ j` on `u² + 5y² + 5j² = D` -/

/-- The positive solutions of `u² + 5y² + 5j² = D`. -/
def n41_T (D : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Icc (1 : ℤ) D ×ˢ Icc (1 : ℤ) D ×ˢ Icc (1 : ℤ) D).filter
    (fun t ↦ t.1 ^ 2 + 5 * t.2.1 ^ 2 + 5 * t.2.2 ^ 2 = D)

lemma n41_mem_T {D : ℕ} {t : ℤ × ℤ × ℤ} : t ∈ n41_T D ↔
    1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ t.1 ^ 2 + 5 * t.2.1 ^ 2 + 5 * t.2.2 ^ 2 = D := by
  rw [n41_T, mem_filter, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, ⟨h2, -⟩, h3, -⟩, h⟩
    exact ⟨h1, h2, h3, h⟩
  · rintro ⟨h1, h2, h3, h⟩
    have a1 := Int.le_self_sq t.1
    have a2 := Int.le_self_sq t.2.1
    have a3 := Int.le_self_sq t.2.2
    have := sq_nonneg t.1
    have := sq_nonneg t.2.1
    have := sq_nonneg t.2.2
    exact ⟨⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩, h3, by linarith⟩, h⟩

/-- `#T(D) ≡ #{u, y ≥ 1 : u² + 10y² = D} (mod 2)`: the involution `(u, y, j) ↦ (u, j, y)` has
the fixed points `(u, y, y)`. -/
lemma n41_T_card_mod (D : ℕ) : ((n41_T D).card : ℤ) ≡ (n41_pos 10 D).card [ZMOD 2] := by
  have h10 : (0 : ℤ) < 10 := by norm_num
  have hA : ((n41_T D).filter fun t ↦ t.2.1 < t.2.2).card =
      (((n41_T D).filter fun t ↦ ¬ t.2.1 < t.2.2).filter fun t ↦ ¬ t.2.1 = t.2.2).card := by
    refine card_nbij' (fun t ↦ (t.1, t.2.2, t.2.1)) (fun t ↦ (t.1, t.2.2, t.2.1)) ?_ ?_ ?_ ?_
    · rintro ⟨u, y, j⟩ ht
      simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, n41_mem_T] at ht ⊢
      obtain ⟨⟨h1, h2, h3, h⟩, hlt⟩ := ht
      refine ⟨⟨⟨h1, h3, h2, by linarith⟩, ?_⟩, ?_⟩ <;> omega
    · rintro ⟨u, y, j⟩ ht
      simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, n41_mem_T] at ht ⊢
      obtain ⟨⟨⟨h1, h2, h3, h⟩, hlt⟩, hne⟩ := ht
      exact ⟨⟨h1, h3, h2, by linarith⟩, by omega⟩
    · intro t _
      rfl
    · intro t _
      rfl
  have hB : (((n41_T D).filter fun t ↦ ¬ t.2.1 < t.2.2).filter fun t ↦ t.2.1 = t.2.2).card =
      (n41_pos 10 D).card := by
    refine card_nbij' (fun t ↦ (t.1, t.2.1)) (fun p ↦ (p.1, p.2, p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨u, y, j⟩ ht
      simp only [coe_filter, Set.mem_ofPred_eq, n41_mem_T, mem_filter, mem_coe,
        n41_mem_pos h10] at ht ⊢
      obtain ⟨⟨⟨h1, h2, h3, h⟩, -⟩, rfl⟩ := ht
      exact ⟨h1, h2, by linarith⟩
    · rintro ⟨u, y⟩ hp
      simp only [coe_filter, Set.mem_ofPred_eq, n41_mem_T, mem_filter, mem_coe,
        n41_mem_pos h10] at hp ⊢
      obtain ⟨h1, h2, h⟩ := hp
      exact ⟨⟨⟨h1, h2, h2, by linarith⟩, lt_irrefl _⟩, trivial⟩
    · rintro ⟨u, y, j⟩ ht
      simp only [coe_filter, Set.mem_ofPred_eq, mem_filter] at ht
      simp only [ht.2]
    · intro p _
      rfl
  have e1 := card_filter_add_card_filter_not (s := n41_T D) (fun t ↦ t.2.1 < t.2.2)
  have e2 := card_filter_add_card_filter_not (s := (n41_T D).filter fun t ↦ ¬ t.2.1 < t.2.2)
    (fun t ↦ t.2.1 = t.2.2)
  have : (n41_T D).card =
      2 * ((n41_T D).filter fun t ↦ t.2.1 < t.2.2).card + (n41_pos 10 D).card := by omega
  rw [this]
  unfold Int.ModEq
  push_cast
  omega

/-- `#T(D) = Σ_{j ≥ 1 odd, 5j² < D} #{u, y ≥ 1 : u² + 5y² = D − 5j²}` for `D ≡ 3 (mod 8)`. -/
lemma n41_T_card_sum {D : ℕ} (h8 : D % 8 = 3) :
    ((n41_T D).card : ℤ) = ∑ j ∈ (range (D + 1)).filter (fun j ↦ j % 2 = 1 ∧ 5 * j ^ 2 < D),
      ((n41_pos 5 (D - 5 * j ^ 2)).card : ℤ) := by
  have h5 : (0 : ℤ) < 5 := by norm_num
  have hmap : ∀ t ∈ n41_T D, t.2.2.toNat ∈
      (range (D + 1)).filter (fun j ↦ j % 2 = 1 ∧ 5 * j ^ 2 < D) := by
    rintro ⟨u, y, j⟩ ht
    rw [n41_mem_T] at ht
    obtain ⟨h1, h2, h3, h⟩ := ht
    simp only at h1 h2 h3 h ⊢
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
    rw [Int.toNat_natCast, mem_filter, mem_range]
    have hu := n41_sq_mod4 u
    have hy := n41_sq_mod4 y
    have a1 : 1 ≤ u ^ 2 := by nlinarith
    have a2 : 1 ≤ y ^ 2 := by nlinarith
    have hn : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
    have hc : ((n : ℤ)) ^ 2 = ((n ^ 2 : ℕ) : ℤ) := by push_cast; ring
    have hpar : n % 2 = 1 := by
      by_contra hc'
      have : ((n : ℤ)) ^ 2 % 4 = 0 := n41_sq_mod4_even (by omega)
      omega
    refine ⟨?_, hpar, ?_⟩ <;> omega
  rw [card_eq_sum_card_fiberwise hmap]
  push_cast
  refine sum_congr rfl fun n hn ↦ ?_
  rw [mem_filter, mem_range] at hn
  obtain ⟨-, hodd, hlt⟩ := hn
  have hcast : (((D - 5 * n ^ 2 : ℕ)) : ℤ) = D - 5 * (n : ℤ) ^ 2 := by
    rw [Nat.cast_sub hlt.le]; push_cast; ring
  congr 1
  refine card_nbij' (fun t ↦ (t.1, t.2.1)) (fun p ↦ (p.1, p.2, (n : ℤ))) ?_ ?_ ?_ ?_
  · rintro ⟨u, y, j⟩ ht
    simp only [coe_filter, Set.mem_ofPred_eq, n41_mem_T, mem_coe, n41_mem_pos h5] at ht ⊢
    obtain ⟨⟨h1, h2, h3, h⟩, hj⟩ := ht
    have : j = n := by omega
    subst this
    exact ⟨h1, h2, by rw [hcast]; linarith⟩
  · rintro ⟨u, y⟩ hp
    simp only [coe_filter, Set.mem_ofPred_eq, n41_mem_T, mem_coe, n41_mem_pos h5] at hp ⊢
    obtain ⟨h1, h2, h⟩ := hp
    rw [hcast] at h
    exact ⟨⟨h1, h2, by omega, by linarith⟩, Int.toNat_natCast n⟩
  · rintro ⟨u, y, j⟩ ht
    simp only [coe_filter, Set.mem_ofPred_eq, n41_mem_T] at ht
    obtain ⟨⟨-, -, h3, -⟩, hj⟩ := ht
    have : j = n := by omega
    simp only [this]
  · intro p _
    rfl

/-- **Step 2.** For `D ≡ 3 (mod 8)`:
`Σ_{j ≥ 1 odd, 5j² < D} #{u, y ≥ 1 : u² + 5y² = D − 5j²} ≡ #{u, y ≥ 1 : u² + 10y² = D}
(mod 2)`. -/
theorem n41_sum_pos5_mod {D : ℕ} (h8 : D % 8 = 3) :
    ∑ j ∈ (range (D + 1)).filter (fun j ↦ j % 2 = 1 ∧ 5 * j ^ 2 < D),
      ((n41_pos 5 (D - 5 * j ^ 2)).card : ℤ) ≡ (n41_pos 10 D).card [ZMOD 2] := by
  rw [← n41_T_card_sum h8]
  exact n41_T_card_mod D

end MockTheta.N41
