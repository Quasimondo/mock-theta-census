module

public import MockTheta.N25Hyp
import Mathlib.Tactic

/-!
# v245 Theorem 266, v247 Corollary 111: the common part of the proofs

For a coefficient sequence `c : ℕ → ℤ` and `M(n) = 5n + 1` or `5n − 1` with the convolution
identity `(θ₄c)[n] = n25_cone5 (M n)` (v245 Lemma P332) and the mod-4 law `n25_Mod4Law c M`
(v245 Theorem 264), and for `D = M(n) ≡ 3 (mod 4)`:

* `n25_e_conv_θ4`: `(θ₄c)[n] = c(n) + 2Σ_{1 ≤ r, r² ≤ n} (−1)^r c(n − r²)`;
* `n25_e_H_eq`: `H(D) = #z4_red D ∈ ℤ` for `D ≡ 3 (mod 4)`, `D ≡ ±1 (mod 5)` (no reduced form
  of weight `1` or `3/2`), and `H(D) ≡ τ(D)/2 (mod 2)` (`n25_e_card_red_mod`);
* `n25_e_law_two`, `n25_e_law_three`, `n25_e_law_six`: the mod-4 law at `M ≡ 2 (mod 8)`
  (`c ≡ 0`), at `M ≡ 3 (mod 4)` (`c ≡ 2H(M)`) and at `M ≡ 6 (mod 8)` (`c ≡ 2·3H(M/2)`), all
  modulo `4`;
* `n25_e_P333`: Lemma P333 with the vanishing terms (`y` odd) removed;
* `n25_e_core`: `H(D) = h ∈ ℤ`, `σ₁^{χ₅}(D) = 4(h + 2S + nh₅(D))` and
  `c(n) ≡ n25_cone5 D + 4S + 2Σ_{r odd, r² ≤ n} c(n − r²) (mod 8)` with
  `S = Σ_{m ≥ 1} H(D − 20m²)`.
-/

@[expose] public section

open Finset

namespace MockTheta.N25

open MockTheta.Z4 QSeries.Arithmetic.GoldenInt

/-! ## Residues -/

lemma n25_e_not_sq4 {M : ℕ} (h : M % 4 = 2 ∨ M % 4 = 3) (k : ℕ) : k * k ≠ M := by
  intro e
  have hk := Nat.mod_lt k (show 0 < 4 by norm_num)
  have h1 : k % 4 * (k % 4) % 4 = M % 4 := by rw [← Nat.mul_mod, e]
  interval_cases k % 4 <;> omega

lemma n25_e_not_sq5 {M : ℕ} (h : M % 5 = 2 ∨ M % 5 = 3) (k : ℕ) : k * k ≠ M := by
  intro e
  have hk := Nat.mod_lt k (show 0 < 5 by norm_num)
  have h1 : k % 5 * (k % 5) % 5 = M % 5 := by rw [← Nat.mul_mod, e]
  interval_cases k % 5 <;> omega

lemma n25_e_sq_mod5 (a : ℤ) : a ^ 2 % 5 = 0 ∨ a ^ 2 % 5 = 1 ∨ a ^ 2 % 5 = 4 := by
  have h : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h | h <;> rw [h] <;> norm_num

lemma n25_e_sqTerm_zero {M : ℕ} (h : ∀ k, k * k ≠ M) : n25_sqTerm M = 0 :=
  ite_eq_right fun ⟨r, hr⟩ ↦ h r hr.symm

lemma n25_e_mod4_one {d e : ℕ} (h : d * e % 4 = 1) : d % 4 = 3 ↔ e % 4 = 3 := by
  have h1 : d % 4 * (e % 4) % 4 = 1 := by rw [← Nat.mul_mod]; exact h
  have hd := Nat.mod_lt d (show 0 < 4 by norm_num)
  have he := Nat.mod_lt e (show 0 < 4 by norm_num)
  interval_cases d % 4 <;> interval_cases e % 4 <;> simp_all

lemma n25_e_mod4_three {d e : ℕ} (h : d * e % 4 = 3) :
    (d % 4 = 3 ∧ e % 4 = 1) ∨ (d % 4 = 1 ∧ e % 4 = 3) := by
  have h1 : d % 4 * (e % 4) % 4 = 3 := by rw [← Nat.mul_mod]; exact h
  have hd := Nat.mod_lt d (show 0 < 4 by norm_num)
  have he := Nat.mod_lt e (show 0 < 4 by norm_num)
  interval_cases d % 4 <;> interval_cases e % 4 <;> simp_all

lemma n25_e_odd_sq {r : ℕ} (h : r % 2 = 1) : ∃ w, r ^ 2 = 8 * w + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
  obtain ⟨w, hw⟩ := Nat.even_mul_succ_self k
  exact ⟨w, by linear_combination 4 * hw⟩

/-! ## The inversion of `θ₄` -/

/-- `(θ₄c)[n] = c(n) + 2Σ_{r ≥ 1, r² ≤ n} (−1)^r c(n − r²)`. -/
lemma n25_e_conv_θ4 (c : ℕ → ℤ) (n : ℕ) :
    n25_conv n25_θ4c c n = c n + 2 * ∑ r ∈ Icc 1 n.sqrt, (-1) ^ r * c (n - r ^ 2) := by
  unfold n25_conv
  have hinj : Set.InjOn (fun r : ℕ ↦ r ^ 2) (Icc 1 n.sqrt : Finset ℕ) := fun a _ b _ h ↦
    Nat.pow_left_injective (by norm_num) h
  have hsub : insert 0 ((Icc 1 n.sqrt).image fun r ↦ r ^ 2) ⊆ range (n + 1) := by
    intro x hx
    rw [mem_insert, mem_image] at hx
    rcases hx with rfl | ⟨r, hr, rfl⟩
    · simp
    · rw [mem_Icc] at hr
      have h1 : r * r ≤ n := Nat.le_sqrt.1 hr.2
      rw [mem_range, sq]; omega
  have h0 : (0 : ℕ) ∉ (Icc 1 n.sqrt).image fun r ↦ r ^ 2 := by
    rw [mem_image]
    rintro ⟨r, hr, h⟩
    rw [mem_Icc] at hr
    have : r = 0 := by simpa using h
    omega
  rw [← sum_subset hsub, sum_insert h0, sum_image hinj, mul_sum]
  · congr 1
    · simp [n25_θ4c]
    · refine sum_congr rfl fun r hr ↦ ?_
      rw [mem_Icc] at hr
      have hr0 : r ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
      rw [n25_θ4c, ite_eq_right hr0, ite_eq_left ⟨r, sq r⟩, Nat.sqrt_eq' r]
      ring
  · intro x hx hx'
    rw [mem_insert, mem_image, not_or] at hx'
    have hsq : ¬ IsSquare x := by
      rintro ⟨r, rfl⟩
      refine hx'.2 ⟨r, ?_, sq r⟩
      rw [mem_range] at hx
      rw [mem_Icc, Nat.le_sqrt]
      refine ⟨Nat.pos_of_ne_zero fun h ↦ hx'.1 (by rw [h]), by omega⟩
    rw [n25_θ4c, ite_eq_right hx'.1, ite_eq_right hsq, zero_mul]

/-! ## Class numbers -/

lemma n25_e_red_empty {D : ℕ} (h : D % 4 = 1 ∨ D % 4 = 2) : z4_red D = ∅ := by
  unfold z4_red
  rw [filter_eq_empty_iff]
  rintro ⟨a, b, c⟩ - ⟨h1, -⟩
  dsimp only at h1
  rcases Int.even_or_odd b with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk] at h1
    have : (D : ℤ) = 4 * (a * c - k ^ 2) := by linear_combination h1
    omega
  · rw [hk] at h1
    have : (D : ℤ) = 4 * (a * c - k ^ 2 - k) - 1 := by linear_combination h1
    omega

lemma n25_e_red_zero : z4_red 0 = ∅ := by
  simp [z4_red]

/-- `3H(D) = 0` for `D ≡ 1, 2 (mod 4)` (no forms of discriminant `−D`). -/
lemma n25_e_H3_zero {D : ℕ} (h : D % 4 = 1 ∨ D % 4 = 2) : z4_H3 D = 0 := by
  rw [z4_H3, n25_e_red_empty h, sum_empty]

/-- `3H(D) = 3·#(reduced forms)` for `D ≡ 3 (mod 4)`, `D ≡ ±1 (mod 5)`: the forms `[a, a, a]`
(`D = 3a²`) and `[a, 0, a]` do not occur. -/
lemma n25_e_H3_eq {D : ℕ} (h4 : D % 4 = 3) (h5 : D % 5 = 1 ∨ D % 5 = 4) :
    z4_H3 D = 3 * ((z4_red D).card : ℚ) := by
  rw [z4_H3, card_eq_sum_ones, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun f hf ↦ ?_
  have hb := z4_red_odd h4 hf
  have h1 : ¬ (f.2.1 = f.1 ∧ f.1 = f.2.2) := by
    rintro ⟨e1, e2⟩
    unfold z4_red at hf
    obtain ⟨-, h1, -⟩ := mem_filter.1 hf
    rw [e1, ← e2] at h1
    have h3 : (D : ℤ) = 3 * f.1 ^ 2 := by linear_combination h1
    have := n25_e_sq_mod5 f.1
    omega
  have h2 : ¬ (f.2.1 = 0 ∧ f.1 = f.2.2) := fun h ↦ by omega
  rw [ite_eq_right h1, ite_eq_right h2]
  simp

/-- `H(D) = #(reduced forms) ∈ ℤ` for `D ≡ 3 (mod 4)`, `D ≡ ±1 (mod 5)`. -/
lemma n25_e_H_eq {D : ℕ} (h4 : D % 4 = 3) (h5 : D % 5 = 1 ∨ D % 5 = 4) :
    n25_H (D : ℤ) = (((z4_red D).card : ℤ) : ℚ) := by
  have hD : (0 : ℤ) < (D : ℤ) := by omega
  rw [n25_H, ite_eq_left hD, Int.toNat_natCast, n25_e_H3_eq h4 h5]
  push_cast
  ring

/-- `H(D) ≡ τ(D)/2 (mod 2)` for `D ≡ 3 (mod 4)`, `D ≡ ±1 (mod 5)`. -/
lemma n25_e_card_red_mod {D : ℕ} (h4 : D % 4 = 3) (h5 : D % 5 = 1 ∨ D % 5 = 4) :
    ((z4_red D).card : ℤ) ≡ (z4_small D).card [ZMOD 2] := by
  obtain ⟨m, hm, hmm⟩ := z4_H3_mod h4
  rw [n25_e_H3_eq h4 h5] at hm
  have h3 : 3 * ((z4_red D).card : ℤ) = m := by exact_mod_cast hm
  unfold Int.ModEq at hmm ⊢
  omega

/-- `H(N) = 0` for `N ≤ 0` and for `N ≡ 1, 2 (mod 4)`. -/
lemma n25_e_H_zero {N : ℤ} (h : N ≤ 0 ∨ N % 4 = 1 ∨ N % 4 = 2) : n25_H N = 0 := by
  rw [n25_H]
  split_ifs with h0
  · rw [n25_e_H3_zero (by omega), zero_div]
  · rfl

/-! ## Divisors `≡ 3 (mod 4)` and the odd part -/

lemma n25_e_d3_sum (m : ℕ) :
    (n25_d3 m : ℤ) = ∑ d ∈ m.divisors, (if d % 4 = 3 then (1 : ℤ) else 0) := by
  simp only [n25_d3, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- `#{d ∣ m : d ≡ 3 (mod 4)}` is even for a non-square `m ≡ 1 (mod 4)`. -/
lemma n25_e_d3_even {m : ℕ} (h4 : m % 4 = 1) (hsq : ∀ k, k * k ≠ m) :
    (2 : ℤ) ∣ (n25_d3 m : ℤ) := by
  rw [n25_e_d3_sum, z4_sum_pair hsq]
  refine dvd_sum fun d hd ↦ ?_
  simp only [z4_small, mem_filter, Nat.mem_divisors] at hd
  have hde : d * (m / d) % 4 = 1 := by rw [Nat.mul_div_cancel' hd.1.1]; exact h4
  have := n25_e_mod4_one hde
  by_cases h : d % 4 = 3
  · rw [ite_eq_left h, ite_eq_left (this.1 h)]; norm_num
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (this.2 h'))]; norm_num

/-- `#{d ∣ m : d ≡ 3 (mod 4)} = τ(m)/2` for `m ≡ 3 (mod 4)`. -/
lemma n25_e_d3_eq {m : ℕ} (h4 : m % 4 = 3) : n25_d3 m = (z4_small m).card := by
  have e := n25_e_d3_sum m
  rw [z4_sum_pair (n25_e_not_sq4 (Or.inr h4))] at e
  have e2 : ∑ d ∈ z4_small m, ((if d % 4 = 3 then (1 : ℤ) else 0) +
      (if m / d % 4 = 3 then (1 : ℤ) else 0)) = ∑ d ∈ z4_small m, 1 := by
    refine sum_congr rfl fun d hd ↦ ?_
    simp only [z4_small, mem_filter, Nat.mem_divisors] at hd
    have hde : d * (m / d) % 4 = 3 := by rw [Nat.mul_div_cancel' hd.1.1]; exact h4
    rcases n25_e_mod4_three hde with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1, ite_eq_right (by omega)]; norm_num
    · rw [ite_eq_right (by omega), ite_eq_left h2]; norm_num
  rw [e2] at e
  have e3 : (n25_d3 m : ℤ) = ((z4_small m).card : ℤ) := by rw [e]; simp
  exact_mod_cast e3

lemma n25_e_oddPart_odd {m : ℕ} (h : m % 2 = 1) : n25_oddPart m = m := by
  rw [n25_oddPart, Nat.factorization_eq_zero_of_not_dvd (by omega), pow_zero, Nat.div_one]

lemma n25_e_oddPart_two_mul {m : ℕ} (h : m % 2 = 1) : n25_oddPart (2 * m) = m := by
  have hm : m ≠ 0 := by omega
  have h0 : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  rw [n25_oddPart, Nat.factorization_mul (by norm_num) hm, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, h0, pow_one,
    Nat.mul_div_cancel_left _ (by norm_num)]

/-! ## The mod-4 law in the three cases that occur -/

variable {c : ℕ → ℤ} {M : ℕ → ℕ}

/-- `M ≡ 2 (mod 8)`, `M ≡ ±1 (mod 5)`: `c ≡ 0 (mod 4)`. -/
lemma n25_e_law_two (hlaw : n25_Mod4Law c M) {n : ℕ} (h8 : M n % 8 = 2)
    (h5 : M n % 5 = 1 ∨ M n % 5 = 4) : (4 : ℤ) ∣ c n := by
  have h := hlaw n (by omega)
  obtain ⟨m, hm⟩ : ∃ m, M n = 2 * m := ⟨M n / 2, by omega⟩
  rw [hm] at h8 h5
  rw [n25_e_sqTerm_zero (n25_e_not_sq4 (by omega)), hm, n25_e_oddPart_two_mul (by omega),
    zero_add] at h
  obtain ⟨t, ht⟩ := n25_e_d3_even (m := m) (by omega) (n25_e_not_sq5 (by omega))
  rw [ht] at h
  have := h.dvd
  omega

/-- `M ≡ 3 (mod 4)`, `M ≡ ±1 (mod 5)`: `c ≡ 2H(M) (mod 4)`. -/
lemma n25_e_law_three (hlaw : n25_Mod4Law c M) {n : ℕ} (h4 : M n % 4 = 3)
    (h5 : M n % 5 = 1 ∨ M n % 5 = 4) : (4 : ℤ) ∣ c n - 2 * ((z4_red (M n)).card : ℤ) := by
  have h := hlaw n (by omega)
  rw [n25_e_sqTerm_zero (n25_e_not_sq4 (by omega)), n25_e_oddPart_odd (by omega),
    n25_e_d3_eq h4, zero_add] at h
  have h1 := h.dvd
  have h2 := (n25_e_card_red_mod h4 h5).dvd
  omega

/-- `M ≡ 6 (mod 8)`: `c ≡ 2·3H(M/2) (mod 4)`, `3H(M/2) ∈ ℤ`. -/
lemma n25_e_law_six (hlaw : n25_Mod4Law c M) {n : ℕ} (h8 : M n % 8 = 6) :
    ∃ m : ℤ, z4_H3 (M n / 2) = m ∧ (4 : ℤ) ∣ c n - 2 * m := by
  have h := hlaw n (by omega)
  obtain ⟨d, hd⟩ : ∃ d, M n = 2 * d := ⟨M n / 2, by omega⟩
  rw [hd] at h8
  have hd4 : d % 4 = 3 := by omega
  rw [n25_e_sqTerm_zero (n25_e_not_sq4 (by omega)), hd, n25_e_oddPart_two_mul (by omega),
    n25_e_d3_eq hd4, zero_add] at h
  obtain ⟨m, hm, hmm⟩ := z4_H3_mod hd4
  refine ⟨m, by rw [hd, Nat.mul_div_cancel_left _ (by norm_num)]; exact hm, ?_⟩
  have h1 := h.dvd
  have h2 := hmm.dvd
  omega

/-! ## `M(n − r²)` -/

lemma n25_e_M_mod5 (hM : (∀ n, M n = 5 * n + 1) ∨ (∀ n, M n = 5 * n - 1)) {n : ℕ}
    (h : 0 < M n) : M n % 5 = 1 ∨ M n % 5 = 4 := by
  rcases hM with h' | h' <;> have := h' n <;> omega

lemma n25_e_M_sub (hM : (∀ n, M n = 5 * n + 1) ∨ (∀ n, M n = 5 * n - 1)) {n t : ℕ}
    (h : t ≤ n) : (M (n - t) = M n - 5 * t ∧ 0 < M (n - t)) ∨
      (t = n ∧ M 0 = 0 ∧ M n - 5 * t = 0) := by
  rcases hM with h' | h' <;> have h1 := h' n <;> have h2 := h' (n - t) <;> have h3 := h' 0 <;>
    omega

lemma n25_e_c_zero (hconv : ∀ n, n25_conv n25_θ4c c n = n25_cone5 (M n)) (h0 : M 0 = 0) :
    c 0 = 0 := by
  have := hconv 0
  simpa [n25_conv, n25_θ4c, h0, n25_cone5, n25_coneSet] using this

/-! ## Lemma P333 without the vanishing terms -/

lemma n25_e_sum_symm (g : ℤ → ℚ) (hg : ∀ y, g (-y) = g y) (N : ℕ) :
    ∑ y ∈ Icc (-(N : ℤ)) N, g y = g 0 + 2 * ∑ y ∈ Icc 1 N, g (y : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (((N + 1 : ℕ) : ℤ)) (insert (-((N + 1 : ℕ) : ℤ)) (Icc (-(N : ℤ)) N)) := by
      ext y
      simp only [mem_insert, mem_Icc]
      push_cast
      omega
    rw [e, sum_insert (by simp only [mem_insert, mem_Icc]; push_cast; omega),
      sum_insert (by simp only [mem_Icc]; push_cast; omega), ih,
      sum_Icc_succ_top (by omega), hg]
    ring

/-- The class number sum of Lemma P333 for `D ≡ 3 (mod 4)`, `D ≡ ±1 (mod 5)`: the terms with
`y` odd vanish, and `H(D − 20m²) = #z4_red (D − 20m²)` (`ℕ`-subtraction). -/
lemma n25_e_H_sub {D : ℕ} (h4 : D % 4 = 3) (h5 : D % 5 = 1 ∨ D % 5 = 4) (y : ℕ) :
    n25_H ((D : ℤ) - 5 * (y : ℤ) ^ 2) =
      if y % 2 = 0 then (((z4_red (D - 5 * y ^ 2)).card : ℤ) : ℚ) else 0 := by
  have hy : (y : ℤ) ^ 2 = ((y ^ 2 : ℕ) : ℤ) := by push_cast; ring
  rw [hy]
  split_ifs with h2
  · obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k := ⟨y / 2, by omega⟩
    have hk : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    rw [hk]
    generalize k ^ 2 = t
    by_cases hlt : 5 * (4 * t) < D
    · have e : (D : ℤ) - 5 * ((4 * t : ℕ) : ℤ) = ((D - 5 * (4 * t) : ℕ) : ℤ) := by
        push_cast; omega
      rw [e, n25_e_H_eq (by omega) (by omega)]
    · rw [n25_e_H_zero (Or.inl (by push_cast; omega)),
        show D - 5 * (4 * t) = 0 by omega, n25_e_red_zero]
      simp
  · obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k + 1 := ⟨y / 2, by omega⟩
    have hk : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    rw [hk]
    generalize k ^ 2 + k = t
    refine n25_e_H_zero ?_
    push_cast
    omega

/-- Lemma P333 for `D ≡ 3 (mod 4)`, `D ≡ ±1 (mod 5)` in the form
`H(D) + 2Σ_{m ≥ 1} H(D − 20m²) + nh₅(D) = σ₁^{χ₅}(D)/4`, as an identity of integers. -/
lemma n25_e_P333 (hP : n25_HypP333) {D : ℕ} (h4 : D % 4 = 3) (h5 : D % 5 = 1 ∨ D % 5 = 4) :
    n25_σχ5 D = 4 * (((z4_red D).card : ℤ) +
      2 * ∑ y ∈ (Icc 1 D).filter (fun y ↦ y % 2 = 0), ((z4_red (D - 5 * y ^ 2)).card : ℤ) +
      n25_nh5 D) := by
  have h := hP D h4 h5
  rw [n25_e_sum_symm _ (fun y ↦ by rw [Int.natAbs_neg, neg_sq])] at h
  simp only [Int.natAbs_zero, pow_zero, one_mul, Int.natAbs_natCast] at h
  have e : ∑ y ∈ Icc 1 D, (-1 : ℚ) ^ y * n25_H ((D : ℤ) - 5 * (y : ℤ) ^ 2) =
      ((∑ y ∈ (Icc 1 D).filter (fun y ↦ y % 2 = 0),
        ((z4_red (D - 5 * y ^ 2)).card : ℤ) : ℤ) : ℚ) := by
    rw [sum_filter, Int.cast_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [n25_e_H_sub h4 h5]
    split_ifs with h2
    · rw [Even.neg_one_pow (Nat.even_iff.2 h2), one_mul]
    · simp
  have h0 : n25_H ((D : ℤ) - 5 * 0 ^ 2) = (((z4_red D).card : ℤ) : ℚ) := by
    rw [← n25_e_H_eq h4 h5]; norm_num
  rw [e, h0] at h
  have h' : ((n25_σχ5 D : ℤ) : ℚ) = ((4 * (((z4_red D).card : ℤ) +
      2 * ∑ y ∈ (Icc 1 D).filter (fun y ↦ y % 2 = 0), ((z4_red (D - 5 * y ^ 2)).card : ℤ) +
      n25_nh5 D) : ℤ) : ℚ) := by
    push_cast at h ⊢
    linarith
  exact_mod_cast h'

/-! ## The common part of the two proofs -/

lemma n25_e_le_M (hM : (∀ n, M n = 5 * n + 1) ∨ (∀ n, M n = 5 * n - 1)) {n : ℕ}
    (h : 0 < M n) : n ≤ M n := by
  rcases hM with h' | h' <;> have := h' n <;> omega

/-- For `D = M(n) ≡ 3 (mod 4)`: `H(D) = h ∈ ℤ`, `h ≡ τ(D)/2 (mod 2)`,
`σ₁^{χ₅}(D) = 4(h + 2S + nh₅(D))` (Lemma P333) and
`c(n) ≡ n25_cone5 D + 4S + 2Σ_{r odd, r² ≤ n} c(n − r²) (mod 8)`, where
`S = Σ_{m ≥ 1} H(D − 20m²) ∈ ℤ`. -/
lemma n25_e_core (hM : (∀ n, M n = 5 * n + 1) ∨ (∀ n, M n = 5 * n - 1))
    (hconv : ∀ n, n25_conv n25_θ4c c n = n25_cone5 (M n)) (hlaw : n25_Mod4Law c M)
    (hP : n25_HypP333) {n : ℕ} (h4 : M n % 4 = 3) :
    ∃ h S : ℤ, n25_H (M n : ℤ) = h ∧ h ≡ (z4_small (M n)).card [ZMOD 2] ∧
      n25_σχ5 (M n) = 4 * (h + 2 * S + n25_nh5 (M n)) ∧
      (8 : ℤ) ∣ c n - (n25_cone5 (M n) + 4 * S +
        2 * ∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 1), c (n - r ^ 2)) := by
  have h5 := n25_e_M_mod5 hM (n := n) (by omega)
  have hnD := n25_e_le_M hM (n := n) (by omega)
  refine ⟨(z4_red (M n)).card, ∑ y ∈ (Icc 1 n.sqrt).filter (fun y ↦ y % 2 = 0),
    ((z4_red (M n - 5 * y ^ 2)).card : ℤ), n25_e_H_eq h4 h5, n25_e_card_red_mod h4 h5, ?_, ?_⟩
  · have eS : ∑ y ∈ (Icc 1 n.sqrt).filter (fun y ↦ y % 2 = 0),
        ((z4_red (M n - 5 * y ^ 2)).card : ℤ) =
        ∑ y ∈ (Icc 1 (M n)).filter (fun y ↦ y % 2 = 0),
          ((z4_red (M n - 5 * y ^ 2)).card : ℤ) := by
      refine sum_subset (fun y hy ↦ ?_) (fun y hy hy' ↦ ?_)
      · rw [mem_filter, mem_Icc] at hy ⊢
        have := Nat.sqrt_le_self n
        exact ⟨⟨hy.1.1, by omega⟩, hy.2⟩
      · rw [mem_filter, mem_Icc] at hy hy'
        have h1 : n.sqrt < y := by
          by_contra hle
          exact hy' ⟨⟨hy.1.1, by omega⟩, hy.2⟩
        rw [Nat.sqrt_lt, ← sq] at h1
        have h0 : M n - 5 * y ^ 2 = 0 := by
          rcases hM with h' | h' <;> have := h' n <;> omega
        rw [h0, n25_e_red_zero]
        rfl
    rw [n25_e_P333 hP h4 h5, eS]
  · have e := hconv n
    rw [n25_e_conv_θ4, ← sum_filter_add_sum_filter_not (Icc 1 n.sqrt) (fun r ↦ r % 2 = 0)] at e
    have e1 : ∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 0), (-1) ^ r * c (n - r ^ 2) =
        ∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 0), c (n - r ^ 2) :=
      sum_congr rfl fun r hr ↦ by
        rw [Even.neg_one_pow (Nat.even_iff.2 (mem_filter.1 hr).2), one_mul]
    have e2 : ∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ ¬ r % 2 = 0), (-1) ^ r * c (n - r ^ 2) =
        -∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 1), c (n - r ^ 2) := by
      rw [← sum_neg_distrib, filter_congr (q := fun r ↦ r % 2 = 1) (fun r _ ↦ by omega)]
      refine sum_congr rfl fun r hr ↦ ?_
      rw [Odd.neg_one_pow (Nat.odd_iff.2 (mem_filter.1 hr).2), neg_one_mul]
    have key : (4 : ℤ) ∣ ∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 0), c (n - r ^ 2) -
        2 * ∑ y ∈ (Icc 1 n.sqrt).filter (fun y ↦ y % 2 = 0),
          ((z4_red (M n - 5 * y ^ 2)).card : ℤ) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine dvd_sum fun r hr ↦ ?_
      rw [mem_filter, mem_Icc, Nat.le_sqrt, ← sq] at hr
      obtain ⟨⟨hr1, hr2⟩, hr3⟩ := hr
      obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
      have hk : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      rw [hk] at hr2 ⊢
      generalize k ^ 2 = t at hr2 ⊢
      rcases n25_e_M_sub hM hr2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · have := n25_e_law_three hlaw (n := n - 4 * t) (by omega) (n25_e_M_mod5 hM h2)
        rwa [h1] at this
      · rw [h3, n25_e_red_zero, h1, Nat.sub_self, n25_e_c_zero hconv h2]
        simp
    rw [e1, e2] at e
    obtain ⟨t, ht⟩ := key
    exact ⟨-t - ∑ y ∈ (Icc 1 n.sqrt).filter (fun y ↦ y % 2 = 0),
      ((z4_red (M n - 5 * y ^ 2)).card : ℤ), by linarith⟩

end MockTheta.N25
