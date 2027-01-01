module

public import MockTheta.N25Defs
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic

/-!
# v244 Lemma P331: `H(D − 15y²)` is even for odd `y`

For `D ≡ 11, 59 (mod 60)` and odd `y` with `15y² < D`, the Hurwitz class number `H(D − 15y²)`
is an even integer; consequently
`Σ_{y∈ℤ} (−1)^y H(D − 15y²) ≡ Σ_{k∈ℤ} (−1)^k H(D − 60k²) (mod 4)` (`n25_lemmaP331`).

The proof is elementary, with reduced forms (as `Z4.z4_H3_mod` for `D ≡ 3 (mod 4)`), and avoids
Hurwitz's formula and genus theory, which the text uses. Let `N = D − 15y² = 4n`; then
`N ≡ 2 (mod 3)` and `N ≡ ±1 (mod 5)`.

* `N ≠ 3a²`, `N ≠ 4a²`, so every reduced form has weight `1` and `H(N)` is the number of reduced
  forms `[a, b, c]`, `b² − 4ac = −N` (`n25_d_H_eq`);
* `[a, b, c] ↦ [a, −b, c]` pairs the reduced forms with `b ≠ 0`, `|b| ≠ a`, `a ≠ c`
  (`n25_d_card_nonamb`);
* the forms with `b = 0` correspond to the divisors `d` of `n` with `d² < n` (`d = a`;
  `n25_d_card_zero`), the forms with `b ≠ 0` and (`b = a` or `a = c`) to those of them with
  `d ≡ n/d (mod 2)` (`b = 2β`, `d = β` resp. `d = a − β`; `n25_d_card_amb`);
* so `H(N) ≡ #{d ∣ n : d² < n, d ≢ n/d (mod 2)} (mod 2)`; this set is empty for odd `n`, and
  for `n = 2^k m` (`k ≥ 1`, `m` odd) it corresponds to the divisors of `m` (the odd one of `d`,
  `n/d`), whose number is even unless `m` is a square; but `N = 2^{k+2}j²` is impossible mod `3`
  (`k` even) and mod `5` (`k` odd) (`n25_d_card_T`).
-/

@[expose] public section

open Finset

namespace MockTheta.N25

open MockTheta.Z4

/-! ## Squares mod 2, 3, 5 -/

lemma n25_d_pow_two_emod (x m : ℤ) : x ^ 2 % m = (x % m) ^ 2 % m := by
  rw [pow_two, Int.mul_emod, ← pow_two]

lemma n25_d_int_sq_mod3 (g : ℤ) : g ^ 2 % 3 = 0 ∨ g ^ 2 % 3 = 1 := by
  have h := n25_d_pow_two_emod g 3
  have h' : g % 3 = 0 ∨ g % 3 = 1 ∨ g % 3 = 2 := by omega
  rcases h' with h' | h' | h' <;> rw [h'] at h <;> omega

lemma n25_d_nat_sq_mod3 (g : ℕ) : g * g % 3 = 0 ∨ g * g % 3 = 1 := by
  have h : g * g % 3 = g % 3 * (g % 3) % 3 := Nat.mul_mod _ _ _
  have h' : g % 3 = 0 ∨ g % 3 = 1 ∨ g % 3 = 2 := by omega
  rcases h' with h' | h' | h' <;> rw [h'] at h <;> omega

lemma n25_d_nat_sq_mod5 (g : ℕ) : g * g % 5 = 0 ∨ g * g % 5 = 1 ∨ g * g % 5 = 4 := by
  have h : g * g % 5 = g % 5 * (g % 5) % 5 := Nat.mul_mod _ _ _
  have h' : g % 5 = 0 ∨ g % 5 = 1 ∨ g % 5 = 2 ∨ g % 5 = 3 ∨ g % 5 = 4 := by omega
  rcases h' with h' | h' | h' | h' | h' <;> rw [h'] at h <;> omega

/-! ## `H(N)` as the number of reduced forms -/

lemma n25_d_red_eq {N : ℕ} {f : ℤ × ℤ × ℤ} (hf : f ∈ z4_red N) :
    f.2.1 ^ 2 + N = 4 * f.1 * f.2.2 := (mem_filter.1 hf).2.1

lemma n25_d_red_zero : z4_red 0 = ∅ := by simp [z4_red]

/-- For `N ≡ 2 (mod 3)` every reduced form has weight `1`: `3H(N) = 3·#(reduced forms)`. -/
lemma n25_d_H3_eq_card {N : ℕ} (h3 : N % 3 = 2) : z4_H3 N = 3 * ((z4_red N).card : ℚ) := by
  rw [z4_H3, card_eq_sum_ones, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun f hf ↦ ?_
  have h1 := n25_d_red_eq hf
  have hs := n25_d_int_sq_mod3 f.1
  have n1 : ¬ (f.2.1 = f.1 ∧ f.1 = f.2.2) := by
    rintro ⟨e1, e2⟩
    rw [e1, ← e2] at h1
    have : (N : ℤ) = 3 * f.1 ^ 2 := by linear_combination h1
    omega
  have n2 : ¬ (f.2.1 = 0 ∧ f.1 = f.2.2) := by
    rintro ⟨e1, e2⟩
    rw [e1, ← e2] at h1
    have : (N : ℤ) = 4 * f.1 ^ 2 := by linear_combination h1
    omega
  rw [ite_eq_right n1, ite_eq_right n2]
  norm_num

/-- `H(N) = #(reduced forms of discriminant −N)` for `N ≡ 2 (mod 3)` (both are `0` for
`N ≤ 0`). -/
lemma n25_d_H_eq (N : ℤ) (h3 : N % 3 = 2) :
    n25_H N = (((z4_red N.toNat).card : ℤ) : ℚ) := by
  rw [n25_H]
  split_ifs with h
  · rw [n25_d_H3_eq_card (by omega)]; push_cast; ring
  · rw [show N.toNat = 0 by omega, n25_d_red_zero]; simp

/-! ## The reduced forms of discriminant `−4n` -/

/-- In a reduced form of discriminant `−4n`, `b` is even. -/
lemma n25_d_red_even {n : ℕ} {f : ℤ × ℤ × ℤ} (hf : f ∈ z4_red (4 * n)) : f.2.1 % 2 = 0 := by
  have h1 := n25_d_red_eq hf
  have h := n25_d_pow_two_emod f.2.1 2
  have h1' : f.2.1 ^ 2 + 4 * (n : ℤ) = 4 * (f.1 * f.2.2) := by
    push_cast at h1; linear_combination h1
  have h' : f.2.1 % 2 = 0 ∨ f.2.1 % 2 = 1 := by omega
  rcases h' with h' | h'
  · exact h'
  · rw [h'] at h; omega

lemma n25_d_small_spec {n d : ℕ} (hd : d ∈ z4_small n) :
    ∃ e, n = d * e ∧ 0 < d ∧ d < e ∧ n / d = e := by
  simp only [z4_small, mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨⟨e, he⟩, hn0⟩, hlt⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h ↦ hn0 (by rw [he, h, zero_mul])
  subst he
  exact ⟨e, rfl, hd0, by nlinarith, Nat.mul_div_cancel_left _ hd0⟩

lemma n25_d_mem_small {n d e : ℕ} (hn : n = d * e) (hd : 0 < d) (hde : d < e) :
    d ∈ z4_small n ∧ n / d = e := by
  subst hn
  refine ⟨?_, Nat.mul_div_cancel_left _ hd⟩
  simp only [z4_small, mem_filter, Nat.mem_divisors]
  exact ⟨⟨Dvd.intro _ rfl, Nat.mul_ne_zero (by omega) (by omega)⟩, by nlinarith⟩

lemma n25_d_mem_small_int {n : ℕ} {d e : ℤ} (hn : (n : ℤ) = d * e) (hd : 0 < d)
    (hde : d < e) : d.toNat ∈ z4_small n ∧ n / d.toNat = e.toNat := by
  obtain ⟨d', rfl⟩ := Int.eq_ofNat_of_zero_le hd.le
  obtain ⟨e', rfl⟩ := Int.eq_ofNat_of_zero_le (hd.le.trans hde.le)
  simp only [Int.toNat_natCast]
  exact n25_d_mem_small (by exact_mod_cast hn) (by exact_mod_cast hd) (by exact_mod_cast hde)

/-- The divisors `d` of `n` with `d² < n` and `d ≡ n/d (mod 2)`. -/
def n25_dE (n : ℕ) : Finset ℕ := (z4_small n).filter fun d ↦ d % 2 = (n / d) % 2

/-- The divisors `d` of `n` with `d² < n` and `d ≢ n/d (mod 2)`. -/
def n25_dT (n : ℕ) : Finset ℕ := (z4_small n).filter fun d ↦ ¬ d % 2 = (n / d) % 2

/-- The reduced forms with `b ≠ 0`, `|b| ≠ a`, `a ≠ c` come in pairs `[a, ±b, c]`. -/
lemma n25_d_card_nonamb {N : ℕ} (hN : 0 < N) :
    ∃ k, ((z4_red N).filter fun f ↦ f.2.1 ≠ 0 ∧ ¬ z4_amb f).card = 2 * k := by
  set C := (z4_red N).filter fun f ↦ f.2.1 ≠ 0 ∧ ¬ z4_amb f
  refine ⟨(C.filter fun f ↦ 0 < f.2.1).card, ?_⟩
  rw [← card_filter_add_card_filter_not (fun f : ℤ × ℤ × ℤ ↦ 0 < f.2.1), two_mul]
  congr 1
  refine card_nbij' (fun f ↦ (f.1, -f.2.1, f.2.2)) (fun f ↦ (f.1, -f.2.1, f.2.2)) ?_ ?_
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  all_goals
    rintro ⟨a, b, c⟩ hf
    simp only [C, mem_coe, mem_filter, z4_amb, z4_mem_red hN] at hf ⊢
    obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6⟩, h7⟩ := hf
    refine ⟨⟨⟨by linear_combination h1, by rwa [abs_neg], h3, ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [abs_neg]; exact fun h ↦ (h6 h).elim
    · omega
    · rw [abs_neg]; exact h6
    · omega

/-- The reduced forms `[a, 0, c]` of discriminant `−4n` correspond to the divisors `d = a` of
`n` with `d² < n` (`n` not a square). -/
lemma n25_d_card_zero {n : ℕ} (hn : 0 < n) (hsq : ∀ k : ℕ, k * k ≠ n) :
    ((z4_red (4 * n)).filter fun f ↦ f.2.1 = 0).card = (z4_small n).card := by
  have hN : 0 < 4 * n := by omega
  have prep : ∀ a b c, (a, b, c) ∈ (z4_red (4 * n)).filter (fun f ↦ f.2.1 = 0) →
      b = 0 ∧ (n : ℤ) = a * c ∧ 0 < a ∧ a < c := by
    intro a b c hf
    obtain ⟨hf, hb0⟩ := mem_filter.1 hf
    rw [z4_mem_red hN] at hf
    obtain ⟨h1, h2, h3, -⟩ := hf
    simp only at hb0
    subst hb0
    have h1' : 4 * (n : ℤ) = 4 * (a * c) := by push_cast at h1; linear_combination h1
    have hac : (n : ℤ) = a * c := by omega
    have ha0 : 0 ≤ a := by simpa using h2
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have ha : 0 < a := by
      rcases ha0.eq_or_lt with h | h
      · rw [← h, zero_mul] at hac; omega
      · exact h
    have hne : a ≠ c := by
      rintro rfl
      obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha0
      exact hsq a' (by exact_mod_cast hac.symm)
    exact ⟨rfl, hac, ha, lt_of_le_of_ne h3 hne⟩
  refine card_nbij' (fun f ↦ f.1.toNat) (fun d ↦ ((d : ℤ), 0, ((n / d : ℕ) : ℤ))) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ hf
    obtain ⟨-, hac, ha, hlt⟩ := prep a b c (mem_coe.1 hf)
    exact (n25_d_mem_small_int hac ha hlt).1
  · intro d hd
    obtain ⟨e, rfl, hd0, hde, hq⟩ := n25_d_small_spec (mem_coe.1 hd)
    dsimp only
    rw [hq]
    refine mem_coe.2 (mem_filter.2 ⟨(z4_mem_red hN _ _ _).2
      ⟨by push_cast; ring, ?_, ?_, fun _ ↦ le_rfl⟩, rfl⟩)
    · simp
    · exact_mod_cast hde.le
  · rintro ⟨a, b, c⟩ hf
    obtain ⟨rfl, hac, ha, hlt⟩ := prep a b c (mem_coe.1 hf)
    obtain ⟨-, m2⟩ := n25_d_mem_small_int hac ha hlt
    dsimp only
    rw [m2, Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg (by omega)]
  · intro d hd
    simp

/-- The reduced forms `[a, b, c]` of discriminant `−4n` with `b ≠ 0` and (`b = a` or `a = c`)
correspond to the divisors `d` of `n` with `d² < n`, `d ≡ n/d (mod 2)`: with `b = 2β`,
`d = β` if `b = a`, and `d = a − β` if `a = c`. -/
lemma n25_d_card_amb {n : ℕ} (hn : 0 < n) :
    ((z4_red (4 * n)).filter fun f ↦ f.2.1 ≠ 0 ∧ z4_amb f).card = (n25_dE n).card := by
  have hN : 0 < 4 * n := by omega
  have prep : ∀ a b c, (a, b, c) ∈ (z4_red (4 * n)).filter (fun f ↦ f.2.1 ≠ 0 ∧ z4_amb f) →
      ∃ β : ℤ, b = 2 * β ∧ 0 < β ∧ β ^ 2 + n = a * c ∧ 2 * β ≤ a ∧ a ≤ c ∧
        (2 * β = a ∨ a = c) := by
    intro a b c hf
    obtain ⟨hf, hb0, hamb⟩ := mem_filter.1 hf
    have hev := n25_d_red_even hf
    rw [z4_mem_red hN] at hf
    obtain ⟨h1, h2, h3, h4⟩ := hf
    have hb : 0 ≤ b := h4 hamb
    simp only [z4_amb] at hamb hev hb0
    rw [abs_of_nonneg hb] at hamb h2
    obtain ⟨β, rfl⟩ : ∃ β, b = 2 * β := ⟨b / 2, by omega⟩
    refine ⟨β, rfl, by omega, ?_, h2, h3, hamb⟩
    have : 4 * (β ^ 2 + (n : ℤ)) = 4 * (a * c) := by push_cast at h1; linear_combination h1
    omega
  have prepd : ∀ d ∈ n25_dE n, ∃ e, n = d * e ∧ 0 < d ∧ d < e ∧ n / d = e ∧
      (d + e) % 2 = 0 := by
    intro d hd
    obtain ⟨hd, hp⟩ := mem_filter.1 hd
    obtain ⟨e, he, hd0, hde, hq⟩ := n25_d_small_spec hd
    rw [hq] at hp
    exact ⟨e, he, hd0, hde, hq, by omega⟩
  refine card_nbij' (fun f ↦ if f.2.1 = f.1 then (f.2.1 / 2).toNat else (f.1 - f.2.1 / 2).toNat)
    (fun d ↦ if 3 * (d : ℤ) ≤ ((n / d : ℕ) : ℤ) then
      (2 * (d : ℤ), 2 * (d : ℤ), ((d : ℤ) + ((n / d : ℕ) : ℤ)) / 2) else
      (((d : ℤ) + ((n / d : ℕ) : ℤ)) / 2, ((n / d : ℕ) : ℤ) - d,
        ((d : ℤ) + ((n / d : ℕ) : ℤ)) / 2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ hf
    obtain ⟨β, rfl, hβ, h1, h2, h3, hamb⟩ := prep a b c (mem_coe.1 hf)
    simp only [mem_coe, n25_dE, mem_filter]
    rw [show 2 * β / 2 = β by omega]
    by_cases hba : 2 * β = a
    · rw [ite_eq_left hba]
      subst hba
      obtain ⟨m1, m2⟩ := n25_d_mem_small_int (n := n) (d := β) (e := 2 * c - β)
        (by linear_combination h1) hβ (by omega)
      refine ⟨m1, ?_⟩
      rw [m2]; omega
    · rw [ite_eq_right hba]
      have hac : a = c := by omega
      subst hac
      obtain ⟨m1, m2⟩ := n25_d_mem_small_int (n := n) (d := a - β) (e := a + β)
        (by linear_combination h1) (by omega) (by omega)
      refine ⟨m1, ?_⟩
      rw [m2]; omega
  · intro d hd
    obtain ⟨e, rfl, hd0, hde, hq, hp⟩ := prepd d (mem_coe.1 hd)
    dsimp only
    rw [hq]
    have h2 : 2 * (((d : ℤ) + e) / 2) = d + e := by omega
    simp only [mem_coe, mem_filter, z4_amb]
    by_cases h3 : 3 * (d : ℤ) ≤ e
    · rw [ite_eq_left h3]
      refine ⟨(z4_mem_red hN _ _ _).2 ⟨?_, ?_, ?_, ?_⟩, by dsimp only; omega, Or.inl ?_⟩
      · push_cast; linear_combination (-4 * (d : ℤ)) * h2
      · rw [abs_of_nonneg (by omega)]
      · omega
      · intro; omega
      · dsimp only; rw [abs_of_nonneg (by omega)]
    · rw [ite_eq_right h3]
      refine ⟨(z4_mem_red hN _ _ _).2 ⟨?_, ?_, le_rfl, ?_⟩, by dsimp only; omega, Or.inr rfl⟩
      · push_cast
        linear_combination (-(2 * (((d : ℤ) + e) / 2) + (d + e))) * h2
      · rw [abs_of_nonneg (by omega)]; omega
      · intro; omega
  · rintro ⟨a, b, c⟩ hf
    obtain ⟨β, rfl, hβ, h1, h2, h3, hamb⟩ := prep a b c (mem_coe.1 hf)
    dsimp only
    rw [show 2 * β / 2 = β by omega]
    by_cases hba : 2 * β = a
    · subst hba
      obtain ⟨-, m2⟩ := n25_d_mem_small_int (n := n) (d := β) (e := 2 * c - β)
        (by linear_combination h1) hβ (by omega)
      rw [ite_eq_left rfl, m2, Int.toNat_of_nonneg hβ.le, Int.toNat_of_nonneg (by omega),
        ite_eq_left (by omega)]
      simp only [Prod.mk.injEq, true_and]
      omega
    · have hac : a = c := by omega
      subst hac
      obtain ⟨-, m2⟩ := n25_d_mem_small_int (n := n) (d := a - β) (e := a + β)
        (by linear_combination h1) (by omega) (by omega)
      rw [ite_eq_right hba, m2, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
        ite_eq_right (by omega)]
      simp only [Prod.mk.injEq]
      omega
  · intro d hd
    obtain ⟨e, rfl, hd0, hde, hq, hp⟩ := prepd d (mem_coe.1 hd)
    dsimp only
    rw [hq]
    by_cases h3 : 3 * (d : ℤ) ≤ e
    · rw [ite_eq_left h3]; simp
    · rw [ite_eq_right h3]
      dsimp only
      rw [ite_eq_right (show ¬ ((e : ℤ) - d = ((d : ℤ) + e) / 2) by omega)]
      have : ((d : ℤ) + e) / 2 - ((e : ℤ) - d) / 2 = d := by omega
      rw [this]; simp

/-- The number of factorisations `n = de`, `d < e`, with `d ≢ e (mod 2)` is even, if
`4n ≡ 2 (mod 3)` and `4n ≡ ±1 (mod 5)`: for `n = 2^k m` (`k ≥ 1`, `m` odd) they correspond to
the divisors of `m`, and `m` is not a square. -/
lemma n25_d_card_T {n : ℕ} (hn : 0 < n) (h3 : (4 * n) % 3 = 2)
    (h5 : (4 * n) % 5 = 1 ∨ (4 * n) % 5 = 4) : Even (n25_dT n).card := by
  rcases Nat.even_or_odd n with he | ho
  swap
  · have : n25_dT n = ∅ := by
      refine filter_eq_empty_iff.2 fun d hd ↦ ?_
      obtain ⟨e, rfl, -, -, hq⟩ := n25_d_small_spec hd
      rw [hq, not_not]
      obtain ⟨h1, h2⟩ := Nat.odd_mul.1 ho
      rw [Nat.odd_iff] at h1 h2
      omega
    rw [this]; simp
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at he
    exact (Nat.not_even_iff_odd.2 hm) he
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  have hPe : 2 ^ k % 2 = 0 := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [pow_succ]; omega
  have hsq : ∀ j, j * j ≠ m := by
    rintro j rfl
    rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · have e : 4 * (2 ^ (2 * i) * (j * j)) = 2 ^ (i + 1) * j * (2 ^ (i + 1) * j) := by ring
      rw [e] at h3
      have := n25_d_nat_sq_mod3 (2 ^ (i + 1) * j)
      omega
    · have e : 4 * (2 ^ (2 * i + 1) * (j * j)) =
          2 * (2 ^ (i + 1) * j * (2 ^ (i + 1) * j)) := by ring
      rw [e] at h5
      have := n25_d_nat_sq_mod5 (2 ^ (i + 1) * j)
      omega
  have hcop : ∀ u : ℕ, u % 2 = 1 → u ∣ 2 ^ k * m → u ∣ m := fun u hu hd ↦
    (Nat.Coprime.dvd_mul_left (Nat.Coprime.pow_right k
      (Nat.coprime_two_right.2 (Nat.odd_iff.2 hu)))).1 hd
  have hmo : ∀ u t : ℕ, m = u * t → u % 2 = 1 ∧ t % 2 = 1 := by
    rintro u t rfl
    obtain ⟨h1, h2⟩ := Nat.odd_mul.1 hm
    exact ⟨Nat.odd_iff.1 h1, Nat.odd_iff.1 h2⟩
  have key : (n25_dT (2 ^ k * m)).card = m.divisors.card := by
    refine card_nbij' (fun d ↦ if d % 2 = 1 then d else 2 ^ k * m / d)
      (fun u ↦ if u * u < 2 ^ k * m then u else 2 ^ k * m / u) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd, hp⟩ := mem_filter.1 (mem_coe.1 hd)
      obtain ⟨e, he', hd0, hde, hq⟩ := n25_d_small_spec hd
      rw [hq] at hp
      simp only [mem_coe, Nat.mem_divisors]
      by_cases h : d % 2 = 1
      · rw [ite_eq_left h]
        exact ⟨hcop d h (he' ▸ Dvd.intro _ rfl), hm0⟩
      · rw [ite_eq_right h, hq]
        exact ⟨hcop e (by omega) (he' ▸ Dvd.intro_left _ rfl), hm0⟩
    · intro u hu
      obtain ⟨⟨t, rfl⟩, -⟩ := Nat.mem_divisors.1 (mem_coe.1 hu)
      obtain ⟨hu2, ht2⟩ := hmo u t rfl
      have hu0 : 0 < u := by omega
      have hw : (2 ^ k * t) % 2 = 0 := by rw [Nat.mul_mod, hPe]; simp
      have hfac : 2 ^ k * (u * t) = u * (2 ^ k * t) := by ring
      simp only [mem_coe, n25_dT, mem_filter]
      by_cases h : u * u < 2 ^ k * (u * t)
      · rw [ite_eq_left h]
        obtain ⟨m1, m2⟩ := n25_d_mem_small hfac hu0
          (by rw [hfac] at h; exact Nat.lt_of_mul_lt_mul_left h)
        exact ⟨m1, by rw [m2]; omega⟩
      · rw [ite_eq_right h, hfac, Nat.mul_div_cancel_left _ hu0]
        have hle : 2 ^ k * t ≤ u := by
          rw [hfac, not_lt] at h; exact Nat.le_of_mul_le_mul_left h hu0
        have hw0 : 0 < 2 ^ k * t := Nat.mul_pos (by positivity) (by omega)
        obtain ⟨m1, m2⟩ := n25_d_mem_small (n := u * (2 ^ k * t)) (d := 2 ^ k * t) (e := u)
          (by ring) hw0 (lt_of_le_of_ne hle (by omega))
        exact ⟨m1, by rw [m2]; omega⟩
    · intro d hd
      obtain ⟨hd, hp⟩ := mem_filter.1 (mem_coe.1 hd)
      obtain ⟨e, he', hd0, hde, hq⟩ := n25_d_small_spec hd
      dsimp only
      by_cases h : d % 2 = 1
      · rw [ite_eq_left h, ite_eq_left (by rw [he']; nlinarith)]
      · rw [ite_eq_right h, hq, ite_eq_right (by rw [he']; nlinarith), he',
          Nat.mul_div_cancel _ (by omega)]
    · intro u hu
      obtain ⟨⟨t, rfl⟩, -⟩ := Nat.mem_divisors.1 (mem_coe.1 hu)
      obtain ⟨hu2, ht2⟩ := hmo u t rfl
      have hu0 : 0 < u := by omega
      have hw : (2 ^ k * t) % 2 = 0 := by rw [Nat.mul_mod, hPe]; simp
      have hfac : 2 ^ k * (u * t) = u * (2 ^ k * t) := by ring
      have hw0 : 0 < 2 ^ k * t := Nat.mul_pos (by positivity) (by omega)
      dsimp only
      by_cases h : u * u < 2 ^ k * (u * t)
      · rw [ite_eq_left h, ite_eq_left hu2]
      · rw [ite_eq_right h, hfac, Nat.mul_div_cancel_left _ hu0, ite_eq_right (by omega),
          Nat.mul_div_cancel _ hw0]
  rw [key, z4_card_divisors hsq]
  exact even_two_mul _

/-- The number of reduced forms of discriminant `−4n` is even if `4n ≡ 2 (mod 3)` and
`4n ≡ ±1 (mod 5)`. -/
lemma n25_d_card_red_even {n : ℕ} (hn : 0 < n) (h3 : (4 * n) % 3 = 2)
    (h5 : (4 * n) % 5 = 1 ∨ (4 * n) % 5 = 4) : Even (z4_red (4 * n)).card := by
  have hsq : ∀ k : ℕ, k * k ≠ n := by
    rintro k rfl
    have := n25_d_nat_sq_mod3 k
    omega
  have e1 := card_filter_add_card_filter_not (s := z4_red (4 * n))
    (fun f : ℤ × ℤ × ℤ ↦ f.2.1 = 0)
  have e2 := card_filter_add_card_filter_not
    (s := (z4_red (4 * n)).filter fun f : ℤ × ℤ × ℤ ↦ ¬ f.2.1 = 0) z4_amb
  rw [filter_filter, filter_filter] at e2
  have e3 := card_filter_add_card_filter_not (s := z4_small n)
    (fun d : ℕ ↦ d % 2 = (n / d) % 2)
  have c1 := n25_d_card_zero hn hsq
  have c2 := n25_d_card_amb hn
  obtain ⟨k, c3⟩ := n25_d_card_nonamb (N := 4 * n) (by omega)
  obtain ⟨t, c4⟩ := n25_d_card_T hn h3 h5
  simp only [n25_dE, n25_dT, ne_eq] at c2 c3 c4
  rw [c1] at e1
  rw [c2, c3] at e2
  exact ⟨((z4_small n).filter fun d : ℕ ↦ d % 2 = (n / d) % 2).card + t + k, by omega⟩

/-! ## Alternating sums over `ℤ` -/

lemma n25_d_sum_symm (G : ℤ → ℤ) (hG : ∀ y, G (-y) = G y) (M : ℕ) :
    ∑ y ∈ Icc (-(M : ℤ)) M, G y = G 0 + 2 * ∑ j ∈ range M, G (j + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have e : Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert ((M : ℤ) + 1) (insert (-((M : ℤ) + 1)) (Icc (-(M : ℤ)) M)) := by
      ext y
      simp only [mem_Icc, mem_insert]
      push_cast
      omega
    rw [e, sum_insert, sum_insert, ih, sum_range_succ, hG]
    · ring
    · simp only [mem_Icc, not_and, not_le]; omega
    · simp only [mem_insert, mem_Icc, not_or, not_and, not_le]; omega

lemma n25_d_sum_pair (g : ℕ → ℤ) (M : ℕ) :
    ∑ j ∈ range (2 * M), g j = ∑ i ∈ range M, (g (2 * i) + g (2 * i + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- For an even function `F` on `ℤ` that vanishes outside `[−D, D]` and has even values at the
odd integers: `Σ_y (−1)^y F(y) ≡ Σ_k (−1)^k F(2k) (mod 4)`. -/
lemma n25_d_alt_sum (F : ℤ → ℤ) (D : ℕ) (hev : ∀ y, F (-y) = F y)
    (h0 : ∀ y : ℤ, (D : ℤ) < y → F y = 0) (hodd : ∀ y : ℤ, Odd y → 2 ∣ F y) :
    ∑ y ∈ Icc (-(D : ℤ)) D, (-1) ^ y.natAbs * F y ≡
      ∑ k ∈ Icc (-(D : ℤ)) D, (-1) ^ k.natAbs * F (2 * k) [ZMOD 4] := by
  rw [n25_d_sum_symm (fun y ↦ (-1) ^ y.natAbs * F y) (fun y ↦ by simp only [Int.natAbs_neg, hev]) D,
    n25_d_sum_symm (fun k ↦ (-1) ^ k.natAbs * F (2 * k))
      (fun k ↦ by simp only [Int.natAbs_neg, mul_neg, hev]) D]
  have sg : ∀ (m : ℕ) (x : ℤ), (-1) ^ m * x ≡ x [ZMOD 2] := by
    intro m x
    rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h]
    · rw [one_mul]
    · rw [Int.modEq_iff_dvd]; exact ⟨x, by ring⟩
  have t1 : ∑ j ∈ range D, F ((j : ℤ) + 1) = ∑ j ∈ range (2 * D), F ((j : ℤ) + 1) := by
    rw [two_mul, sum_range_add, left_eq_add]
    exact sum_eq_zero fun x _ ↦ h0 _ (by push_cast; omega)
  have t2 := n25_d_sum_pair (fun j ↦ F ((j : ℤ) + 1)) D
  have key : ∑ j ∈ range D, (-1) ^ ((j : ℤ) + 1).natAbs * F ((j : ℤ) + 1) ≡
      ∑ j ∈ range D, (-1) ^ ((j : ℤ) + 1).natAbs * F (2 * ((j : ℤ) + 1)) [ZMOD 2] := by
    refine (Int.ModEq.sum fun j _ ↦ sg _ _).trans (Int.ModEq.trans ?_
      (Int.ModEq.sum fun j _ ↦ sg _ _).symm)
    rw [t1, t2]
    refine Int.ModEq.sum fun i _ ↦ ?_
    have ho : (2 : ℤ) ∣ F (((2 * i : ℕ) : ℤ) + 1) := hodd _ ⟨i, by push_cast; ring⟩
    rw [show (((2 * i + 1 : ℕ) : ℤ) + 1) = 2 * ((i : ℤ) + 1) by push_cast; ring]
    rw [Int.modEq_iff_dvd]
    obtain ⟨u, hu⟩ := ho
    exact ⟨-u, by rw [hu]; ring⟩
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 key
  rw [Int.modEq_iff_dvd]
  exact ⟨t, by simp only [Int.natAbs_zero, pow_zero, one_mul, mul_zero]; linear_combination 2 * ht⟩

/-! ## Lemma P331 -/

/-- `H(D − 15y²)` is an even integer for `D ≡ 11, 59 (mod 60)` and odd `y` with `15y² < D`: the
number of reduced forms is even. -/
lemma n25_d_even_card (D : ℕ) (hD : D % 60 = 11 ∨ D % 60 = 59) (y : ℤ) (hy : Odd y)
    (hlt : 15 * y ^ 2 < (D : ℤ)) : Even (z4_red ((D : ℤ) - 15 * y ^ 2).toNat).card := by
  have h4 := Int.sq_emod_four_eq_one_of_odd hy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ((D : ℤ) - 15 * y ^ 2).toNat = 4 * n :=
    ⟨((D : ℤ) - 15 * y ^ 2).toNat / 4, by omega⟩
  rw [hn]
  exact n25_d_card_red_even (by omega) (by omega) (by omega)

/-- **Lemma P331** (v244): for `D ≡ 11, 59 (mod 60)` and odd `y` with `15y² < D`,
`H(D − 15y²)` is an even integer; consequently
`Σ_{y∈ℤ} (−1)^y H(D − 15y²) ≡ Σ_{k∈ℤ} (−1)^k H(D − 60k²) (mod 4)`.

Scope: `H` is `n25_H = Z4.z4_H3 / 3` (the reduced forms with the weights `1`, `1/3` for
`a = b = c`, `1/2` for `b = 0`, `a = c`; `0` at arguments `≤ 0`; the value `H(0) = −1/12` does
not occur, as `D − 15y² ≠ 0`). The sums over `ℤ` are the finite sums over `|y| ≤ D`, `|k| ≤ D`
(all other terms vanish), with `(−1)^y` as `(−1)^{|y|}`; the congruence is stated for integers
`a`, `b` equal to the two rational sums. The proof is not the text's (Hurwitz's formula and
genus theory) but an elementary count of reduced forms (see the module docstring); that `n25_H`
is the Hurwitz class number rests on Gauss's reduction theory, which is not formalised.
[formalises: v244 Lemma P331] -/
theorem n25_lemmaP331 (D : ℕ) (hD : D % 60 = 11 ∨ D % 60 = 59) :
    (∀ y : ℤ, Odd y → 15 * y ^ 2 < (D : ℤ) → ∃ k : ℤ, n25_H (D - 15 * y ^ 2) = 2 * k) ∧
    ∃ a b : ℤ, ∑ y ∈ Icc (-(D : ℤ)) D, (-1 : ℚ) ^ y.natAbs * n25_H (D - 15 * y ^ 2) = a ∧
      ∑ k ∈ Icc (-(D : ℤ)) D, (-1 : ℚ) ^ k.natAbs * n25_H (D - 60 * k ^ 2) = b ∧
      a ≡ b [ZMOD 4] := by
  set F : ℤ → ℤ := fun y ↦ ((z4_red ((D : ℤ) - 15 * y ^ 2).toNat).card : ℤ) with hF
  have hH : ∀ y : ℤ, n25_H (D - 15 * y ^ 2) = ((F y : ℤ) : ℚ) := fun y ↦
    n25_d_H_eq _ (by omega)
  refine ⟨fun y hy hlt ↦ ?_, ∑ y ∈ Icc (-(D : ℤ)) D, (-1) ^ y.natAbs * F y,
    ∑ k ∈ Icc (-(D : ℤ)) D, (-1) ^ k.natAbs * F (2 * k), ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := n25_d_even_card D hD y hy hlt
    refine ⟨k, ?_⟩
    rw [hH, hF]
    simp only [hk]
    push_cast; ring
  · push_cast
    exact sum_congr rfl fun y _ ↦ by rw [hH]
  · push_cast
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show (D : ℤ) - 60 * k ^ 2 = D - 15 * (2 * k) ^ 2 by ring, hH]
  · refine n25_d_alt_sum F D (fun y ↦ by simp only [hF, neg_sq]) (fun y hy ↦ ?_) fun y hy ↦ ?_
    · have : ((D : ℤ) - 15 * y ^ 2).toNat = 0 := by
        have : y ≤ y ^ 2 := by nlinarith
        omega
      simp only [hF, this, n25_d_red_zero, card_empty, Nat.cast_zero]
    · by_cases hlt : 15 * y ^ 2 < (D : ℤ)
      · exact Int.natCast_dvd_natCast.2 (even_iff_two_dvd.1 (n25_d_even_card D hD y hy hlt))
      · have : ((D : ℤ) - 15 * y ^ 2).toNat = 0 := by omega
        simp only [hF, this, n25_d_red_zero, card_empty, Nat.cast_zero, dvd_zero]

end MockTheta.N25
