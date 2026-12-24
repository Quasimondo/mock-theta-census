module

public import MockTheta.N25Hyp
import Mathlib.Tactic

/-!
# v245 Theorem 264: the arithmetic of the divisor sums

Elementary lemmas on divisors for the mod-4 classification of `φ₁₀`, `ψ₁₀`
(`docs/addendum-v245.md` §2), all by the pairing `d ↔ m/d` of the divisors of `m`:

* `n25_b_pair`: a sum over the divisors of `m` vanishes if the terms of `d` and `m/d` cancel
  (and the term of a fixed point `d² = m` vanishes);
* `n25_b_odd_card_iff`: the number of divisors with a property that is stable under `d ↦ m/d` is
  odd iff `m = s²` with `s` of that kind; hence `τ(m)` is odd iff `m` is a square
  (`n25_b_tau_odd`), and for `m ≡ 1 (mod 4)` the number `d₃(m)` of divisors `≡ 3 (mod 4)` is odd
  iff `m = s²`, `s ≡ 3 (mod 4)` (`n25_b_d3_one`); for `m ≡ 3 (mod 4)`, `τ(m) = 2d₃(m)`
  (`n25_b_d3_three`);
* `n25_b_tau_form`: `τ(n) ≡ 2 (mod 4)` iff `n = p^{4e+1}k²` with `p` prime, `p ∤ k`;
* `n25_b_d3_form`, `n25_b_d3_sq`: the parity of `d₃(m)` for odd `m`, not a square, resp. a
  square;
* `n25_b_chi_sum`: for `M ≡ ±1 (mod 5)`,
  `Σ_{d∣M} χ₅(d) + Σ_{d∣M} χ₋₄(d)χ₅(d) − 2·[M = □] ≡ 2d₃(M_odd) (mod 4)`.
-/

@[expose] public section

open Finset

namespace MockTheta.N25

open QSeries.Arithmetic.GoldenInt

/-! ## The pairing `d ↔ m/d` -/

/-- A sum over the divisors `d` of `m` with a property `P` that is stable under `d ↦ m/d`
vanishes if the terms of `d` and `m/d` cancel and the term of a fixed point `d² = m` is `0`. -/
lemma n25_b_pair {R : Type*} [AddCommGroup R] (m : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → R) (hP : ∀ d e, d * e = m → P d → P e)
    (hf : ∀ d e, d * e = m → P d → d ≠ e → f d + f e = 0)
    (hf0 : ∀ d, d * d = m → P d → f d = 0) :
    ∑ d ∈ m.divisors with P d, f d = 0 := by
  refine Finset.sum_involution (fun d _ ↦ m / d) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    have hde : d * (m / d) = m := Nat.mul_div_cancel' hd.1.1
    by_cases h : d = m / d
    · rw [← h] at hde ⊢
      rw [hf0 d hde hd.2, add_zero]
    · exact hf d _ hde hd.2 h
  · intro d hd hne h
    simp only [mem_filter, Nat.mem_divisors] at hd
    have hde : d * (m / d) = m := Nat.mul_div_cancel' hd.1.1
    rw [h] at hde
    exact hne (hf0 d hde hd.2)
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd ⊢
    exact ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hd.1.2⟩, hP d _ (Nat.mul_div_cancel' hd.1.1) hd.2⟩
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 hd.1.2

/-- The number of divisors of `m` with a property stable under `d ↦ m/d` is odd iff `m = s²`
with `s` of that kind. -/
lemma n25_b_odd_card_iff (m : ℕ) (hm : 0 < m) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ d e, d * e = m → P d → P e) :
    Odd (m.divisors.filter P).card ↔ ∃ s, P s ∧ s * s = m := by
  have key : ∑ d ∈ m.divisors with P d, ((1 : ZMod 2) - if d * d = m then 1 else 0) = 0 := by
    refine n25_b_pair m P _ hP (fun d e hde _ hne ↦ ?_)
      (fun d hd _ ↦ by rw [ite_eq_left hd, sub_self])
    have hd : 0 < d := Nat.pos_of_mul_pos_right (hde ▸ hm)
    have he : 0 < e := Nat.pos_of_mul_pos_left (hde ▸ hm)
    rw [ite_eq_right, ite_eq_right]
    · decide
    · intro h; rw [← hde] at h; exact hne (Nat.eq_of_mul_eq_mul_right he h).symm
    · intro h; rw [← hde] at h; exact hne (Nat.eq_of_mul_eq_mul_left hd h)
  rw [sum_sub_distrib, sum_const, nsmul_one, sub_eq_zero] at key
  rw [← ZMod.natCast_eq_one_iff_odd, key]
  constructor
  · intro h
    by_contra hne
    rw [sum_eq_zero] at h
    · exact zero_ne_one h
    · intro d hd
      rw [mem_filter] at hd
      exact ite_eq_right fun h' ↦ hne ⟨d, hd.2, h'⟩
  · rintro ⟨s, hs, rfl⟩
    rw [sum_eq_single s]
    · simp
    · intro b _ hb
      exact ite_eq_right fun h ↦ hb (Nat.mul_self_inj.1 h)
    · intro h
      exact absurd (mem_filter.2 ⟨Nat.mem_divisors.2 ⟨dvd_mul_right s s, hm.ne'⟩, hs⟩) h

/-- `τ(m)` is odd iff `m` is a square. -/
lemma n25_b_tau_odd (m : ℕ) (hm : 0 < m) : Odd m.divisors.card ↔ IsSquare m := by
  have h := n25_b_odd_card_iff m hm (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
  rw [filter_true] at h
  rw [h]
  exact ⟨fun ⟨s, _, hs⟩ ↦ ⟨s, hs.symm⟩, fun ⟨s, hs⟩ ↦ ⟨s, trivial, hs.symm⟩⟩

/-- Residues modulo 4 of the factors of an odd number. -/
lemma n25_b_mod4 {d e m : ℕ} (hde : d * e = m) :
    (m % 4 = 1 → (d % 4 = 1 ∧ e % 4 = 1) ∨ (d % 4 = 3 ∧ e % 4 = 3)) ∧
    (m % 4 = 3 → (d % 4 = 1 ∧ e % 4 = 3) ∨ (d % 4 = 3 ∧ e % 4 = 1)) := by
  have h := Nat.mul_mod d e 4
  rw [hde] at h
  have hd := Nat.mod_lt d (by norm_num : 4 > 0)
  have he := Nat.mod_lt e (by norm_num : 4 > 0)
  generalize d % 4 = x at *
  generalize e % 4 = y at *
  interval_cases x <;> interval_cases y <;> omega

/-- For `m ≡ 1 (mod 4)`: `d₃(m)` is odd iff `m = s²` with `s ≡ 3 (mod 4)`. -/
lemma n25_b_d3_one (m : ℕ) (hm : m % 4 = 1) :
    Odd (n25_d3 m) ↔ ∃ s, s % 4 = 3 ∧ s * s = m :=
  n25_b_odd_card_iff m (by omega) (fun d ↦ d % 4 = 3) fun d e hde hd ↦ by
    have := (n25_b_mod4 hde).1 hm; omega

/-- For `m ≡ 3 (mod 4)`: `τ(m) = 2d₃(m)`. -/
lemma n25_b_d3_three (m : ℕ) (hm : m % 4 = 3) : m.divisors.card = 2 * n25_d3 m := by
  have h1 := card_filter_add_card_filter_not (s := m.divisors) (fun d ↦ d % 4 = 3)
  have h2 : (m.divisors.filter fun d ↦ ¬ d % 4 = 3).card = n25_d3 m := by
    refine card_nbij' (m / ·) (m / ·) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd ⊢
      have := (n25_b_mod4 (Nat.mul_div_cancel' hd.1.1)).2 hm
      exact ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hd.1.2⟩, by omega⟩
    · intro d hd
      simp only [coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd ⊢
      have := (n25_b_mod4 (Nat.mul_div_cancel' hd.1.1)).2 hm
      exact ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hd.1.2⟩, by omega⟩
    · intro d hd
      simp only [coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 hd.1.2
    · intro d hd
      simp only [coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 hd.1.2
  rw [n25_d3]
  rw [n25_d3] at h2
  omega

/-! ## `τ(n) ≡ 2 (mod 4)` -/

lemma n25_b_tau_form_mp (n : ℕ) : n.divisors.card % 4 = 2 →
    ∃ p e k, p.Prime ∧ ¬ p ∣ k ∧ n = p ^ (4 * e + 1) * k ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p a hp ha =>
    rw [Nat.divisors_prime_pow hp, card_map, card_range]
    intro h
    refine ⟨p, a / 4, 1, hp, hp.one_lt.ne' ∘ Nat.dvd_one.1, ?_⟩
    rw [show 4 * (a / 4) + 1 = a by omega]; simp
  | zero => simp
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.Coprime.card_divisors_mul hab]
    intro h
    have hcases : (a.divisors.card % 4 = 2 ∧ Odd b.divisors.card) ∨
        (Odd a.divisors.card ∧ b.divisors.card % 4 = 2) := by
      rw [Nat.odd_iff, Nat.odd_iff]
      have h' := Nat.mul_mod a.divisors.card b.divisors.card 4
      have hx := Nat.mod_lt a.divisors.card (by norm_num : 4 > 0)
      have hy := Nat.mod_lt b.divisors.card (by norm_num : 4 > 0)
      rw [h] at h'
      have h2x : a.divisors.card % 2 = a.divisors.card % 4 % 2 := by omega
      have h2y : b.divisors.card % 2 = b.divisors.card % 4 % 2 := by omega
      rw [h2x, h2y]
      generalize a.divisors.card % 4 = x at *
      generalize b.divisors.card % 4 = y at *
      interval_cases x <;> interval_cases y <;> omega
    have hnd : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b → False := fun p hp h1 h2 ↦ by
      have := Nat.dvd_gcd h1 h2
      rw [hab] at this
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨p, e, k, hp, hk, rfl⟩ := iha h1
      obtain ⟨l, rfl⟩ := (n25_b_tau_odd b (by omega)).1 h2
      refine ⟨p, e, k * l, hp, fun hd ↦ ?_, by ring⟩
      rcases hp.dvd_mul.1 hd with h | h
      · exact hk h
      · exact hnd p hp (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)
          (dvd_mul_of_dvd_left h _)
    · obtain ⟨p, e, k, hp, hk, rfl⟩ := ihb h2
      obtain ⟨l, rfl⟩ := (n25_b_tau_odd a (by omega)).1 h1
      refine ⟨p, e, k * l, hp, fun hd ↦ ?_, by ring⟩
      rcases hp.dvd_mul.1 hd with h | h
      · exact hk h
      · exact hnd p hp (dvd_mul_of_dvd_left h _)
          (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)

/-- `τ(n) ≡ 2 (mod 4)` iff `n = p^{4e+1}k²` with `p` prime, `p ∤ k`. -/
lemma n25_b_tau_form (n : ℕ) (hn : 0 < n) : n.divisors.card % 4 = 2 ↔
    ∃ p e k, p.Prime ∧ ¬ p ∣ k ∧ n = p ^ (4 * e + 1) * k ^ 2 := by
  refine ⟨n25_b_tau_form_mp n, ?_⟩
  rintro ⟨p, e, k, hp, hk, rfl⟩
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hco : Nat.Coprime (p ^ (4 * e + 1)) (k ^ 2) :=
    Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hk)
  have hodd : Odd (k ^ 2).divisors.card :=
    (n25_b_tau_odd _ (by positivity)).2 ⟨k, sq k⟩
  rw [Nat.Coprime.card_divisors_mul hco, Nat.divisors_prime_pow hp, card_map, card_range,
    Nat.mul_mod]
  rw [Nat.odd_iff] at hodd
  have hy := Nat.mod_lt (k ^ 2).divisors.card (by norm_num : 4 > 0)
  have h2y : (k ^ 2).divisors.card % 2 = (k ^ 2).divisors.card % 4 % 2 := by omega
  rw [h2y] at hodd
  have hx : (4 * e + 1 + 1) % 4 = 2 := by omega
  rw [hx]
  generalize (k ^ 2).divisors.card % 4 = y at *
  interval_cases y <;> omega

/-! ## The parity of `d₃(m)` for odd `m` -/

lemma n25_b_three_pow (j : ℕ) : 3 ^ (2 * j + 1) % 4 = 3 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, pow_add]; omega

/-- `p^{4e+1}k² ≡ 3 (mod 4)` for odd `k` and `p ≡ 3 (mod 4)`; and if `p^{4e+1}k²` is odd and
`≡ 3 (mod 4)`, then `p ≡ 3 (mod 4)`. -/
lemma n25_b_form_mod (p e k : ℕ) (hodd : (p ^ (4 * e + 1) * k ^ 2) % 2 = 1) :
    (p ^ (4 * e + 1) * k ^ 2) % 4 = 3 ↔ p % 4 = 3 := by
  have hk : k % 2 = 1 := by
    by_contra h
    have : 2 ∣ p ^ (4 * e + 1) * k ^ 2 :=
      dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mod_eq_zero (by omega)) (by norm_num)) _
    omega
  have hp : p % 2 = 1 := by
    by_contra h
    have : 2 ∣ p ^ (4 * e + 1) * k ^ 2 :=
      dvd_mul_of_dvd_left (dvd_pow (Nat.dvd_of_mod_eq_zero (by omega)) (by omega)) _
    omega
  have hk2 : k ^ 2 % 4 = 1 := by
    rw [sq, Nat.mul_mod]
    have : k % 4 = 1 ∨ k % 4 = 3 := by omega
    rcases this with h | h <;> rw [h]
  have hpp : p ^ (4 * e + 1) % 4 = p % 4 := by
    rw [Nat.pow_mod]
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h | h <;> rw [h]
    · simp
    · rw [show 4 * e + 1 = 2 * (2 * e) + 1 by ring]; exact n25_b_three_pow _
  rw [Nat.mul_mod, hk2, hpp]
  omega

/-- For odd `m`, not a square: `d₃(m)` is odd iff `m = p^{4e+1}k²` with a prime
`p ≡ 3 (mod 4)`, `p ∤ k`. -/
lemma n25_b_d3_form (m : ℕ) (hodd : m % 2 = 1) (hsq : ¬ IsSquare m) :
    Odd (n25_d3 m) ↔
      ∃ p e k, p.Prime ∧ p % 4 = 3 ∧ ¬ p ∣ k ∧ m = p ^ (4 * e + 1) * k ^ 2 := by
  constructor
  · intro h
    have h4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · obtain ⟨s, -, hs⟩ := (n25_b_d3_one m h4).1 h
      exact absurd ⟨s, hs.symm⟩ hsq
    · have hτ := n25_b_d3_three m h4
      rw [Nat.odd_iff] at h
      obtain ⟨p, e, k, hp, hk, rfl⟩ := (n25_b_tau_form m (by omega)).1 (by omega)
      exact ⟨p, e, k, hp, (n25_b_form_mod p e k hodd).1 h4, hk, rfl⟩
  · rintro ⟨p, e, k, hp, hp4, hk, rfl⟩
    have h4 := (n25_b_form_mod p e k hodd).2 hp4
    have hτ := n25_b_d3_three _ h4
    have := (n25_b_tau_form _ (by omega)).2 ⟨p, e, k, hp, hk, rfl⟩
    rw [Nat.odd_iff]
    omega

/-- For odd `t`: `d₃(t²)` is odd iff `t ≡ 3 (mod 4)`. -/
lemma n25_b_d3_sq (t : ℕ) (hodd : t % 2 = 1) : Odd (n25_d3 (t * t)) ↔ t % 4 = 3 := by
  have h4 : (t * t) % 4 = 1 := by
    rw [Nat.mul_mod]
    have : t % 4 = 1 ∨ t % 4 = 3 := by omega
    rcases this with h | h <;> rw [h]
  rw [n25_b_d3_one _ h4]
  exact ⟨fun ⟨s, hs, hst⟩ ↦ by rwa [← Nat.mul_self_inj.1 hst], fun h ↦ ⟨t, h, rfl⟩⟩

/-! ## The character sums -/

lemma n25_b_χ4_odd {d : ℕ} (hd : d % 2 = 1) :
    (n25_χ4 d = 1 ∧ d % 4 = 1) ∨ (n25_χ4 d = -1 ∧ d % 4 = 3) := by
  unfold n25_χ4
  have : d % 4 = 1 ∨ d % 4 = 3 := by omega
  rcases this with h | h <;> simp [h]

lemma n25_b_χ4_even {d : ℕ} (hd : d % 2 = 0) : n25_χ4 d = 0 := by
  unfold n25_χ4
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma n25_b_chi5_val (d : ℕ) : (chi5 d = 1 ∧ (d % 5 = 1 ∨ d % 5 = 4)) ∨
    (chi5 d = -1 ∧ (d % 5 = 2 ∨ d % 5 = 3)) ∨ (chi5 d = 0 ∧ d % 5 = 0) := by
  have c := chi5_of_mod (p := d)
  have : d % 5 = 1 ∨ d % 5 = 4 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 0 := by omega
  rcases this with h | h | h | h | h
  · exact Or.inl ⟨c.1 (Or.inl h), Or.inl h⟩
  · exact Or.inl ⟨c.1 (Or.inr h), Or.inr h⟩
  · exact Or.inr (Or.inl ⟨c.2.1 (Or.inl h), Or.inl h⟩)
  · exact Or.inr (Or.inl ⟨c.2.1 (Or.inr h), Or.inr h⟩)
  · exact Or.inr (Or.inr ⟨c.2.2 h, h⟩)

/-- `2d₃(m) = Σ_{d∣m} (1 − χ₋₄(d))` for odd `m`. -/
lemma n25_b_d3_sum (m : ℕ) (hodd : m % 2 = 1) :
    ∑ d ∈ m.divisors, (1 - n25_χ4 d) = 2 * (n25_d3 m : ℤ) := by
  rw [n25_d3, card_filter, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  obtain ⟨e, rfl⟩ := (Nat.mem_divisors.1 hd).1
  have hd2 : d % 2 = 1 := by
    by_contra h
    have : 2 ∣ d * e := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero (by omega)) _
    omega
  rcases n25_b_χ4_odd hd2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> simp [h']

/-- `Σ_{d∣m} [d² = m] = [m = □]`. -/
lemma n25_b_sum_sq (m : ℕ) (hm : 0 < m) :
    ∑ d ∈ m.divisors, (if d * d = m then (1 : ℤ) else 0) = if IsSquare m then 1 else 0 := by
  split_ifs with h
  · obtain ⟨s, rfl⟩ := h
    rw [sum_eq_single s]
    · simp
    · intro b _ hb
      exact ite_eq_right fun h ↦ hb (Nat.mul_self_inj.1 h)
    · intro h
      exact absurd (Nat.mem_divisors.2 ⟨dvd_mul_right s s, hm.ne'⟩) h
  · exact sum_eq_zero fun d _ ↦ ite_eq_right fun hd ↦ h ⟨d, hd.symm⟩

/-- Factors of an odd number are odd. -/
lemma n25_b_odd_of_mul {d e m : ℕ} (hde : d * e = m) (hodd : m % 2 = 1) :
    d % 2 = 1 ∧ e % 2 = 1 := by
  have := Nat.mul_mod d e 2
  rw [hde] at this
  constructor <;> by_contra h
  · rw [show d % 2 = 0 by omega] at this; omega
  · rw [show e % 2 = 0 by omega] at this; omega

/-- Odd `m ≡ ±1 (mod 5)`:
`Σ_{d∣m} χ₅(d) + Σ_{d∣m} χ₋₄(d)χ₅(d) − 2·[m = □] ≡ 2d₃(m) (mod 4)`. -/
lemma n25_b_oddA (m : ℕ) (hodd : m % 2 = 1) (h5 : m % 5 = 1 ∨ m % 5 = 4) :
    (4 : ℤ) ∣ rD m + ∑ d ∈ m.divisors, n25_χ4 d * chi5 d -
      2 * (if IsSquare m then 1 else 0) - 2 * (n25_d3 m : ℤ) := by
  have hm : 0 < m := by omega
  set g : ℕ → ℤ := fun d ↦ chi5 d + n25_χ4 d * chi5 d - 2 * (if d * d = m then 1 else 0) -
    (1 - n25_χ4 d) with hg
  have hval : ∀ d e, d * e = m → (4 : ℤ) ∣ chi5 d + n25_χ4 d * chi5 d - (1 - n25_χ4 d) +
      (chi5 e + n25_χ4 e * chi5 e - (1 - n25_χ4 e)) ∧
      (4 : ℤ) ∣ chi5 d + n25_χ4 d * chi5 d - 2 - (1 - n25_χ4 d) := by
    intro d e hde
    obtain ⟨hd2, he2⟩ := n25_b_odd_of_mul hde hodd
    have hm5 := chi5_mul d e
    rw [hde, (chi5_of_mod (p := m)).1 h5] at hm5
    rcases n25_b_χ4_odd hd2 with ⟨hu, -⟩ | ⟨hu, -⟩ <;>
      rcases n25_b_χ4_odd he2 with ⟨hv, -⟩ | ⟨hv, -⟩ <;>
      rcases n25_b_chi5_val d with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rcases n25_b_chi5_val e with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨h2, -⟩ <;>
      rw [h1, h2] at hm5 <;> rw [hu, hv, h1, h2] <;> first | (exfalso; omega) | decide
  have key : ∑ d ∈ m.divisors with True, ((g d : ℤ) : ZMod 4) = 0 := by
    refine n25_b_pair m (fun _ ↦ True) _ (fun _ _ _ _ ↦ trivial) (fun d e hde _ hne ↦ ?_)
      (fun d hd _ ↦ ?_)
    · have hd : 0 < d := Nat.pos_of_mul_pos_right (hde ▸ hm)
      have he : 0 < e := Nat.pos_of_mul_pos_left (hde ▸ hm)
      have h1 : ¬ d * d = m := fun h ↦ by
        rw [← hde] at h; exact hne (Nat.eq_of_mul_eq_mul_left hd h)
      have h2 : ¬ e * e = m := fun h ↦ by
        rw [← hde] at h; exact hne (Nat.eq_of_mul_eq_mul_right he h).symm
      rw [← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hg, ite_eq_right h1, ite_eq_right h2]
      have := (hval d e hde).1
      omega
    · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hg, ite_eq_left hd]
      have := (hval d d hd).2
      omega
  rw [filter_true, ← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd] at key
  have e : ∑ d ∈ m.divisors, g d = rD m + ∑ d ∈ m.divisors, n25_χ4 d * chi5 d -
      2 * (if IsSquare m then 1 else 0) - 2 * (n25_d3 m : ℤ) := by
    rw [← n25_b_d3_sum m hodd, ← n25_b_sum_sq m hm, rD, mul_sum, ← sum_add_distrib,
      ← sum_sub_distrib, ← sum_sub_distrib]
  rwa [e] at key

/-- Odd `m ≡ ±2 (mod 5)`: `Σ_{d∣m} χ₋₄(d)χ₅(d) ≡ 2d₃(m) (mod 4)`. -/
lemma n25_b_oddB (m : ℕ) (hodd : m % 2 = 1) (h5 : m % 5 = 2 ∨ m % 5 = 3) :
    (4 : ℤ) ∣ ∑ d ∈ m.divisors, n25_χ4 d * chi5 d - 2 * (n25_d3 m : ℤ) := by
  have hm : 0 < m := by omega
  set g : ℕ → ℤ := fun d ↦ n25_χ4 d * chi5 d - (1 - n25_χ4 d) with hg
  have key : ∑ d ∈ m.divisors with True, ((g d : ℤ) : ZMod 4) = 0 := by
    refine n25_b_pair m (fun _ ↦ True) _ (fun _ _ _ _ ↦ trivial) (fun d e hde _ _ ↦ ?_)
      (fun d hd _ ↦ ?_)
    · obtain ⟨hd2, he2⟩ := n25_b_odd_of_mul hde hodd
      have hm5 := chi5_mul d e
      rw [hde, (chi5_of_mod (p := m)).2.1 h5] at hm5
      rw [← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hg]
      rcases n25_b_χ4_odd hd2 with ⟨hu, -⟩ | ⟨hu, -⟩ <;>
        rcases n25_b_χ4_odd he2 with ⟨hv, -⟩ | ⟨hv, -⟩ <;>
        rcases n25_b_chi5_val d with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        rcases n25_b_chi5_val e with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨h2, -⟩ <;>
        rw [h1, h2] at hm5 <;> rw [hu, hv, h1, h2] <;> first | (exfalso; omega) | decide
    · exfalso
      have hm5 := chi5_mul d d
      rw [hd, (chi5_of_mod (p := m)).2.1 h5] at hm5
      rcases n25_b_chi5_val d with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at hm5 <;> omega
  rw [filter_true, ← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd] at key
  have e : ∑ d ∈ m.divisors, g d =
      ∑ d ∈ m.divisors, n25_χ4 d * chi5 d - 2 * (n25_d3 m : ℤ) := by
    rw [← n25_b_d3_sum m hodd, ← sum_sub_distrib]
  rwa [e] at key

/-! ## The 2-part -/

lemma n25_b_rD_two (N : ℕ) (hN : 0 < N) : rD (2 * N) = if 2 ∣ N then rD (N / 2) else 0 := by
  rw [rD_mul_prime Nat.prime_two hN.ne', (chi5_of_mod (p := 2)).2.1 (by norm_num)]
  split_ifs <;> ring

/-- `r(2^a m) = [a even]·r(m)` for `m ≥ 1` (`2` is inert in `ℚ(√5)`). -/
lemma n25_b_rD_pow (m : ℕ) (hodd : m % 2 = 1) :
    ∀ a : ℕ, rD (2 ^ a * m) = if Even a then rD m else 0
  | 0 => by simp
  | 1 => by
    rw [pow_one, n25_b_rD_two m (by omega), ite_eq_right (by omega), ite_eq_right (by decide)]
  | a + 2 => by
    have hpos : 0 < 2 ^ a * m := Nat.mul_pos (by positivity) (by omega)
    rw [show 2 ^ (a + 2) * m = 2 * (2 * (2 ^ a * m)) by ring, n25_b_rD_two _ (by omega),
      ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by norm_num),
      n25_b_rD_pow m hodd a]
    simp [Nat.even_add]

/-- `Σ_{d∣2^a m} χ₋₄(d)χ₅(d) = Σ_{d∣m} χ₋₄(d)χ₅(d)` for odd `m`. -/
lemma n25_b_R_pow (a m : ℕ) (hodd : m % 2 = 1) :
    ∑ d ∈ (2 ^ a * m).divisors, n25_χ4 d * chi5 d = ∑ d ∈ m.divisors, n25_χ4 d * chi5 d := by
  have hm : m ≠ 0 := by omega
  symm
  refine sum_subset (Nat.divisors_subset_of_dvd (mul_ne_zero (by positivity) hm)
    (dvd_mul_left m (2 ^ a))) fun d hd hnd ↦ ?_
  have hd2 : d % 2 = 0 := by
    by_contra h
    apply hnd
    rw [Nat.mem_divisors] at hd ⊢
    have hco : Nat.Coprime d (2 ^ a) :=
      Nat.Coprime.pow_right a (Nat.coprime_two_right.2 (Nat.odd_iff.2 (by omega)))
    exact ⟨hco.dvd_of_dvd_mul_left hd.1, hm⟩
  rw [n25_b_χ4_even hd2, zero_mul]

lemma n25_b_two_pow_mod5 (j : ℕ) : (2 ^ (2 * j) % 5 = 1 ∨ 2 ^ (2 * j) % 5 = 4) ∧
    (2 ^ (2 * j + 1) % 5 = 2 ∨ 2 ^ (2 * j + 1) % 5 = 3) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, show 2 * (j + 1) = 2 * j + 2 by ring,
      pow_add, pow_add (2 : ℕ) (2 * j + 1) 2]
    omega

/-- `M` is a square iff `v₂(M)` is even and the odd part of `M` is a square. -/
lemma n25_b_sq_iff (M : ℕ) :
    IsSquare M ↔ Even (M.factorization 2) ∧ IsSquare (n25_oddPart M) := by
  rw [Nat.isSquare_iff_even_factorization, Nat.isSquare_iff_even_factorization, n25_oddPart,
    Nat.factorization_ordCompl]
  constructor
  · intro h
    refine ⟨h 2 Nat.prime_two, fun q hq ↦ ?_⟩
    by_cases hq2 : q = 2
    · subst hq2; simp
    · rw [Finsupp.erase_ne hq2]; exact h q hq
  · rintro ⟨h2, h⟩ q hq
    by_cases hq2 : q = 2
    · subst hq2; exact h2
    · have := h q hq
      rwa [Finsupp.erase_ne hq2] at this

lemma n25_b_oddPart_spec (M : ℕ) (hM : 0 < M) :
    2 ^ M.factorization 2 * n25_oddPart M = M ∧ n25_oddPart M % 2 = 1 := by
  refine ⟨Nat.ordProj_mul_ordCompl_eq_self M 2, ?_⟩
  have := Nat.not_dvd_ordCompl Nat.prime_two hM.ne'
  rw [n25_oddPart]
  omega

lemma n25_b_oddPart_mul (a b : ℕ) : n25_oddPart (a * b) = n25_oddPart a * n25_oddPart b :=
  Nat.ordCompl_mul a b 2

/-- **The parity of `N₊ + N₋`**: for `M ≡ ±1 (mod 5)`,
`Σ_{d∣M} χ₅(d) + Σ_{d∣M} χ₋₄(d)χ₅(d) − 2·[M = □] ≡ 2d₃(M_odd) (mod 4)`. -/
lemma n25_b_chi_sum (M : ℕ) (hM : M % 5 = 1 ∨ M % 5 = 4) :
    rD M + ∑ d ∈ M.divisors, n25_χ4 d * chi5 d - 2 * (if IsSquare M then 1 else 0) ≡
      2 * (n25_d3 (n25_oddPart M) : ℤ) [ZMOD 4] := by
  obtain ⟨hMm, hodd⟩ := n25_b_oddPart_spec M (by omega)
  have hsq := n25_b_sq_iff M
  have h5 := Nat.mul_mod (2 ^ M.factorization 2) (n25_oddPart M) 5
  rw [hMm] at h5
  have hm5 := Nat.mod_lt (n25_oddPart M) (by norm_num : 5 > 0)
  rw [Int.modEq_iff_dvd]
  have hrD := n25_b_rD_pow _ hodd (M.factorization 2)
  have hR := n25_b_R_pow (M.factorization 2) _ hodd
  rw [hMm] at hrD hR
  rw [hrD, hR]
  rcases Nat.even_or_odd' (M.factorization 2) with ⟨j, hj | hj⟩
  · have hev : Even (M.factorization 2) := ⟨j, by omega⟩
    have h2 := (n25_b_two_pow_mod5 j).1
    rw [← hj] at h2
    have hm : n25_oddPart M % 5 = 1 ∨ n25_oddPart M % 5 = 4 := by
      generalize n25_oddPart M % 5 = y at *
      rcases h2 with h2 | h2 <;> rw [h2] at h5 <;> interval_cases y <;> omega
    have hA := n25_b_oddA _ hodd hm
    rw [ite_eq_left hev]
    have e : (if IsSquare M then (1 : ℤ) else 0) = if IsSquare (n25_oddPart M) then 1 else 0 := by
      by_cases h : IsSquare (n25_oddPart M)
      · rw [ite_eq_left h, ite_eq_left (hsq.2 ⟨hev, h⟩)]
      · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (hsq.1 h').2]
    rw [e]
    omega
  · have hod : ¬ Even (M.factorization 2) := by
      rw [Nat.not_even_iff_odd]; exact ⟨j, hj⟩
    have h2 := (n25_b_two_pow_mod5 j).2
    rw [← hj] at h2
    have hm : n25_oddPart M % 5 = 2 ∨ n25_oddPart M % 5 = 3 := by
      generalize n25_oddPart M % 5 = y at *
      rcases h2 with h2 | h2 <;> rw [h2] at h5 <;> interval_cases y <;> omega
    have hB := n25_b_oddB _ hodd hm
    rw [ite_eq_right hod, ite_eq_right fun h' ↦ hod (hsq.1 h').1]
    omega

end MockTheta.N25
