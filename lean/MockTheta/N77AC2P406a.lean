module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic

/-!
# v287 Lemma P406 (1): the characters `χ_j^{(p)}` for a prime `p ≥ 5`

`ψ_M^{(a)}(n) = [n ≡ a] − [n ≡ −a] (mod M)` (`n77_ac2_psiM`) and
`χ_j^{(p)} = Σ_r ψ_{12p}^{(a_r)}` with `a₁ = 6j − p`, `a₂ = 7p − 6j`, `a₃ = 6j + p`,
`a₄ = 5p − 6j` (`n77_ac2_chiP`); `(12/m)` is `n77_ac2_k12` (`+1` on `±1`, `−1` on `±5` mod 12).
Part (1): if `m ≡ 6εk (mod p)` with `1 ≤ k ≤ (p−1)/2`, `ε = ±1`, then
`χ_j(m) = [j = k]·ε(−1)^k(12/p)(12/m)`; `χ_j(m) = 0` if `gcd(m, 6p) > 1`; and every `m` prime to
`p` has exactly one such pair `(k, ε)`. The proof is the text's: the Chinese remainder theorem
splits `n ≡ ±a_r (mod 12p)` into a condition mod `p` (which picks `k = j` and the sign `ε`) and a
condition mod 12 (a finite check).
-/

@[expose] public section

noncomputable section

namespace MockTheta.N77

/-- `[n ≡ a (mod M)]`. -/
def n77_ac2_ind (M a n : ℤ) : ℤ := if n ≡ a [ZMOD M] then 1 else 0

/-- `ψ_M^{(a)}(n) = [n ≡ a] − [n ≡ −a] (mod M)`. -/
def n77_ac2_psiM (M a n : ℤ) : ℤ := n77_ac2_ind M a n - n77_ac2_ind M (-a) n

/-- `χ_j^{(p)}(n) = Σ_{r=1}^4 ψ_{12p}^{(a_r)}(n)`. -/
def n77_ac2_chiP (p j : ℕ) (n : ℤ) : ℤ :=
  n77_ac2_psiM (12 * p) (6 * j - p) n + n77_ac2_psiM (12 * p) (7 * p - 6 * j) n +
    n77_ac2_psiM (12 * p) (6 * j + p) n + n77_ac2_psiM (12 * p) (5 * p - 6 * j) n

/-- The Kronecker symbol `(12/m)`: `+1` on `m ≡ ±1`, `−1` on `m ≡ ±5 (mod 12)`, else `0`. -/
def n77_ac2_k12 (m : ℤ) : ℤ :=
  if m % 12 = 1 ∨ m % 12 = 11 then 1 else if m % 12 = 5 ∨ m % 12 = 7 then -1 else 0

section prime

variable {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
include hp hp5

lemma n77_ac2_p_mod (n : ℕ) (hn : n ∣ 12) (hn1 : 1 < n) : ¬ (n : ℤ) ∣ p := by
  intro h
  have h' : n ∣ p := by exact_mod_cast h
  rcases (Nat.dvd_prime hp).1 h' with h1 | h1
  · omega
  · subst h1
    have := Nat.le_of_dvd (by norm_num) hn
    interval_cases n <;> first | omega | norm_num at hp

lemma n77_ac2_p2 : (p : ℤ) % 2 = 1 := by
  have := n77_ac2_p_mod hp hp5 2 (by norm_num) (by norm_num); omega

lemma n77_ac2_p3 : (p : ℤ) % 3 ≠ 0 := by
  have := n77_ac2_p_mod hp hp5 3 (by norm_num) (by norm_num); omega

lemma n77_ac2_coprime12 : (12 : ℤ).natAbs.Coprime (p : ℤ).natAbs := by
  rw [Int.natAbs_natCast]
  change Nat.Coprime 12 p
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h ↦ ?_)
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases p <;> first | omega | norm_num at hp

lemma n77_ac2_crt (n a : ℤ) : n ≡ a [ZMOD 12 * p] ↔ n ≡ a [ZMOD 12] ∧ n ≡ a [ZMOD p] :=
  (Int.modEq_and_modEq_iff_modEq_mul (n77_ac2_coprime12 hp hp5)).symm

/-- `p ∣ 6x` forces `p ∣ x`. -/
lemma n77_ac2_dvd_six {x : ℤ} (h : (p : ℤ) ∣ 6 * x) : (p : ℤ) ∣ x := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpz.dvd_or_dvd h with h6 | hx
  · exact absurd h6 (by
      intro h6
      have h6' : p ∣ 2 * 3 := by exact_mod_cast h6
      rcases (Nat.Prime.dvd_mul hp).1 h6' with h2 | h3
      · have := Nat.le_of_dvd (by norm_num) h2; omega
      · have := Nat.le_of_dvd (by norm_num) h3; omega)
  · exact hx

lemma n77_ac2_six_eq {k j : ℕ} (hk : 1 ≤ k) (hk2 : 2 * k < p) (hj : 1 ≤ j) (hj2 : 2 * j < p)
    (h : (6 * k : ℤ) ≡ 6 * j [ZMOD p]) : k = j := by
  have h1 := n77_ac2_dvd_six hp hp5 (x := (j : ℤ) - k)
    (by rw [show 6 * ((j : ℤ) - k) = 6 * j - 6 * k by ring]; exact Int.ModEq.dvd h)
  have h2 : (j : ℤ) - k = 0 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
  omega

lemma n77_ac2_six_ne {k j : ℕ} (hk : 1 ≤ k) (hk2 : 2 * k < p) (hj : 1 ≤ j) (hj2 : 2 * j < p) :
    ¬ (6 * k : ℤ) ≡ -(6 * j) [ZMOD p] := by
  intro h
  have h1 := n77_ac2_dvd_six hp hp5 (x := -(j : ℤ) - k)
    (by rw [show 6 * (-(j : ℤ) - k) = -(6 * j) - 6 * k by ring]; exact Int.ModEq.dvd h)
  have h2 : -(j : ℤ) - k = 0 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
  omega

end prime

/-- The finite check mod 12. -/
lemma n77_ac2_mod12 (m P J : ℤ) (hP2 : P % 2 = 1) (hP3 : P % 3 ≠ 0) :
    ((if m ≡ 6 * J - P [ZMOD 12] then 1 else 0) - (if m ≡ 6 * J - 7 * P [ZMOD 12] then 1 else 0) +
      (if m ≡ 6 * J + P [ZMOD 12] then 1 else 0) - (if m ≡ 6 * J - 5 * P [ZMOD 12] then 1 else 0)
      : ℤ) = (if J % 2 = 0 then 1 else -1) * n77_ac2_k12 P * n77_ac2_k12 m := by
  have c1 : (m ≡ 6 * J - P [ZMOD 12]) ↔ m % 12 = (6 * (J % 2) - P % 12) % 12 := by
    unfold Int.ModEq; omega
  have c2 : (m ≡ 6 * J - 7 * P [ZMOD 12]) ↔ m % 12 = (6 * (J % 2) - 7 * (P % 12)) % 12 := by
    unfold Int.ModEq; omega
  have c3 : (m ≡ 6 * J + P [ZMOD 12]) ↔ m % 12 = (6 * (J % 2) + P % 12) % 12 := by
    unfold Int.ModEq; omega
  have c4 : (m ≡ 6 * J - 5 * P [ZMOD 12]) ↔ m % 12 = (6 * (J % 2) - 5 * (P % 12)) % 12 := by
    unfold Int.ModEq; omega
  have hs2 : P % 12 % 2 = 1 := by omega
  have hs3 : P % 12 % 3 ≠ 0 := by omega
  simp only [c1, c2, c3, c4, n77_ac2_k12]
  have hr0 := Int.emod_nonneg m (show (12 : ℤ) ≠ 0 by norm_num)
  have hr1 := Int.emod_lt_of_pos m (show (0 : ℤ) < 12 by norm_num)
  have hs0 := Int.emod_nonneg P (show (12 : ℤ) ≠ 0 by norm_num)
  have hs1 := Int.emod_lt_of_pos P (show (0 : ℤ) < 12 by norm_num)
  have ht0 := Int.emod_nonneg J (show (2 : ℤ) ≠ 0 by norm_num)
  have ht1 := Int.emod_lt_of_pos J (show (0 : ℤ) < 2 by norm_num)
  generalize m % 12 = r at *
  generalize P % 12 = s at *
  generalize J % 2 = t at *
  interval_cases t <;> interval_cases s <;> first | omega | (interval_cases r <;> norm_num)

/-- `(12/m) = 0` unless `gcd(m, 6) = 1`. -/
lemma n77_ac2_k12_zero {m : ℤ} (hm : 2 ∣ m ∨ 3 ∣ m) : n77_ac2_k12 m = 0 := by
  unfold n77_ac2_k12
  split_ifs <;> omega

lemma n77_ac2_k12_neg (m : ℤ) : n77_ac2_k12 (-m) = n77_ac2_k12 m := by
  unfold n77_ac2_k12
  split_ifs <;> omega

lemma n77_ac2_ind_neg (M a n : ℤ) : n77_ac2_ind M a (-n) = n77_ac2_ind M (-a) n := by
  unfold n77_ac2_ind
  congr 1
  exact propext ⟨fun h ↦ by simpa using h.neg, fun h ↦ by simpa using h.neg⟩

lemma n77_ac2_chiP_neg (p j : ℕ) (n : ℤ) : n77_ac2_chiP p j (-n) = -n77_ac2_chiP p j n := by
  simp only [n77_ac2_chiP, n77_ac2_psiM, n77_ac2_ind_neg, neg_neg]
  ring

lemma n77_ac2_neg_one_pow (k : ℕ) : ((-1 : ℤ) ^ k) = if (k : ℤ) % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, ite_eq_left (by obtain ⟨r, hr⟩ := h; omega)]
  · rw [h.neg_one_pow, ite_eq_right (by obtain ⟨r, hr⟩ := h; omega)]

section prime2

variable {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
include hp hp5

/-- Part (1) for `ε = +1`. -/
lemma n77_ac2_chiP_pos {m : ℤ} {k j : ℕ} (hk : 1 ≤ k) (hk2 : 2 * k < p) (hj : 1 ≤ j)
    (hj2 : 2 * j < p) (hm : m ≡ 6 * k [ZMOD p]) :
    n77_ac2_chiP p j m = if j = k then (-1) ^ k * n77_ac2_k12 p * n77_ac2_k12 m else 0 := by
  have hpos : ∀ a : ℤ, a ≡ 6 * j [ZMOD p] → (m ≡ a [ZMOD p] ↔ k = j) := fun a ha ↦
    ⟨fun h ↦ n77_ac2_six_eq hp hp5 hk hk2 hj hj2 (hm.symm.trans (h.trans ha)),
      fun h ↦ by subst h; exact hm.trans ha.symm⟩
  have hneg : ∀ a : ℤ, a ≡ -(6 * j) [ZMOD p] → ¬ m ≡ a [ZMOD p] := fun a ha h ↦
    n77_ac2_six_ne hp hp5 hk hk2 hj hj2 (hm.symm.trans (h.trans ha))
  have e : ∀ a b : ℤ, (p : ℤ) ∣ b - a → a ≡ b [ZMOD p] := fun a b h ↦ Int.modEq_iff_dvd.2 h
  simp only [n77_ac2_chiP, n77_ac2_psiM, n77_ac2_ind, n77_ac2_crt hp hp5]
  rw [show ∀ (P Q : Prop) [Decidable P] [Decidable Q], (if P ∧ Q then (1 : ℤ) else 0) =
    (if P ∧ Q then 1 else 0) from fun _ _ _ _ ↦ rfl]
  have h1 := hpos (6 * j - p) (e _ _ ⟨1, by ring⟩)
  have h2 := hneg (-(6 * j - p)) (e _ _ ⟨-1, by ring⟩)
  have h3 := hneg (7 * p - 6 * j) (e _ _ ⟨-7, by ring⟩)
  have h4 := hpos (-(7 * p - 6 * j)) (e _ _ ⟨7, by ring⟩)
  have h5 := hpos (6 * j + p) (e _ _ ⟨-1, by ring⟩)
  have h6 := hneg (-(6 * j + p)) (e _ _ ⟨1, by ring⟩)
  have h7 := hneg (5 * p - 6 * j) (e _ _ ⟨-5, by ring⟩)
  have h8 := hpos (-(5 * p - 6 * j)) (e _ _ ⟨5, by ring⟩)
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, and_false, ite_false, sub_zero, zero_sub]
  by_cases hjk : j = k
  · subst hjk
    simp only [and_true, ite_true]
    have := n77_ac2_mod12 m p j (n77_ac2_p2 hp hp5) (n77_ac2_p3 hp hp5)
    rw [n77_ac2_neg_one_pow j]
    rw [show -(7 * (p : ℤ) - 6 * j) = 6 * j - 7 * p by ring,
      show -(5 * (p : ℤ) - 6 * j) = 6 * j - 5 * p by ring]
    linear_combination this
  · have hkj : ¬ k = j := fun h ↦ hjk h.symm
    simp [hkj, hjk]

/-- **Part (1)** of v287 Lemma P406: if `m ≡ 6εk (mod p)` with `1 ≤ k ≤ ℓ_p`, `ε = ±1`, then
`χ_j(m) = ε(−1)^k(12/p)(12/m)` for `j = k` and `0` otherwise. -/
lemma n77_ac2_chiP_eq {m : ℤ} {k j : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hk : 1 ≤ k)
    (hk2 : 2 * k < p) (hj : 1 ≤ j) (hj2 : 2 * j < p) (hm : m ≡ 6 * ε * k [ZMOD p]) :
    n77_ac2_chiP p j m = if j = k then ε * (-1) ^ k * n77_ac2_k12 p * n77_ac2_k12 m else 0 := by
  rcases hε with rfl | rfl
  · rw [n77_ac2_chiP_pos hp hp5 hk hk2 hj hj2 (by simpa using hm)]
    simp
  · have hm' : -m ≡ 6 * k [ZMOD p] := by simpa using hm.neg
    have := n77_ac2_chiP_pos hp hp5 hk hk2 hj hj2 hm'
    rw [n77_ac2_chiP_neg, n77_ac2_k12_neg] at this
    rw [show n77_ac2_chiP p j m = -(-n77_ac2_chiP p j m) by ring, this]
    split_ifs <;> ring

/-- `χ_j(m) = 0` if `p ∣ m`. -/
lemma n77_ac2_chiP_dvd {m : ℤ} {j : ℕ} (hj : 1 ≤ j) (hj2 : 2 * j < p) (hm : (p : ℤ) ∣ m) :
    n77_ac2_chiP p j m = 0 := by
  have hne : ∀ a : ℤ, (a ≡ 6 * j [ZMOD p] ∨ a ≡ -(6 * j) [ZMOD p]) → ¬ m ≡ a [ZMOD p] := by
    intro a ha h
    have hm0 : m ≡ 0 [ZMOD p] := (Int.modEq_zero_iff_dvd.2 hm)
    have h0 : (0 : ℤ) ≡ 6 * j [ZMOD p] ∨ (0 : ℤ) ≡ -(6 * j) [ZMOD p] := by
      rcases ha with ha | ha
      · exact Or.inl (hm0.symm.trans (h.trans ha))
      · exact Or.inr (hm0.symm.trans (h.trans ha))
    have hd : (p : ℤ) ∣ 6 * j := by
      rcases h0 with h0 | h0
      · simpa using Int.ModEq.dvd h0
      · have := Int.ModEq.dvd h0
        rw [show -(6 * (j : ℤ)) - 0 = -(6 * j) by ring, dvd_neg] at this
        exact this
    have := Int.le_of_dvd (by omega) (n77_ac2_dvd_six hp hp5 hd)
    omega
  have e : ∀ a b : ℤ, (p : ℤ) ∣ b - a → a ≡ b [ZMOD p] := fun a b h ↦ Int.modEq_iff_dvd.2 h
  simp only [n77_ac2_chiP, n77_ac2_psiM, n77_ac2_ind, n77_ac2_crt hp hp5]
  simp only [hne (6 * j - p) (Or.inl (e _ _ ⟨1, by ring⟩)),
    hne (-(6 * j - p)) (Or.inr (e _ _ ⟨-1, by ring⟩)),
    hne (7 * p - 6 * j) (Or.inr (e _ _ ⟨-7, by ring⟩)),
    hne (-(7 * p - 6 * j)) (Or.inl (e _ _ ⟨7, by ring⟩)),
    hne (6 * j + p) (Or.inl (e _ _ ⟨-1, by ring⟩)),
    hne (-(6 * j + p)) (Or.inr (e _ _ ⟨1, by ring⟩)),
    hne (5 * p - 6 * j) (Or.inr (e _ _ ⟨-5, by ring⟩)),
    hne (-(5 * p - 6 * j)) (Or.inl (e _ _ ⟨5, by ring⟩)), and_false, ite_false]
  norm_num

/-- Every `m` prime to `p` is `≡ 6εk (mod p)` for some `1 ≤ k ≤ ℓ_p`, `ε = ±1`. -/
lemma n77_ac2_exists_keps {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) :
    ∃ k : ℕ, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 1 ≤ k ∧ 2 * k < p ∧ m ≡ 6 * ε * k [ZMOD p] := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  -- an inverse of 6 mod p
  have hcop : IsCoprime (6 : ℤ) p := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime 6 p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h ↦ by
      have h' : p ∣ 2 * 3 := h
      rcases (Nat.Prime.dvd_mul hp).1 h' with h2 | h3
      · have := Nat.le_of_dvd (by norm_num) h2; omega
      · have := Nat.le_of_dvd (by norm_num) h3; omega)
    simpa [Int.gcd] using this
  obtain ⟨u, v, huv⟩ := hcop
  set t : ℤ := (m * u) % p with ht
  have ht0 : 0 ≤ t := Int.emod_nonneg _ hp0.ne'
  have ht1 : t < p := Int.emod_lt_of_pos _ hp0
  have h6t : m ≡ 6 * t [ZMOD p] := by
    have h1 : 6 * t ≡ 6 * (m * u) [ZMOD p] := (Int.mod_modEq _ _).mul_left 6
    have h2 : 6 * (m * u) ≡ m [ZMOD p] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨m * v, by linear_combination (-m) * huv⟩
    exact (h1.trans h2).symm
  have htne : t ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h6t
    exact hm (Int.modEq_zero_iff_dvd.1 h6t)
  rcases le_or_gt (2 * t) p with hle | hgt
  · refine ⟨t.toNat, 1, Or.inl rfl, by omega, ?_, ?_⟩
    · have : 2 * t < p := by
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exfalso; have := n77_ac2_p2 hp hp5; omega
      omega
    · rw [Int.toNat_of_nonneg ht0]; simpa using h6t
  · refine ⟨(p - t).toNat, -1, Or.inr rfl, by omega, by omega, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    refine h6t.trans (Int.modEq_iff_dvd.2 ⟨-6, by ring⟩)

/-- The pair `(k, ε)` is unique. -/
lemma n77_ac2_keps_unique {m : ℤ} {k k' : ℕ} {ε ε' : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hε' : ε' = 1 ∨ ε' = -1) (hk : 1 ≤ k) (hk2 : 2 * k < p) (hk' : 1 ≤ k') (hk2' : 2 * k' < p)
    (h : m ≡ 6 * ε * k [ZMOD p]) (h' : m ≡ 6 * ε' * k' [ZMOD p]) : k = k' ∧ ε = ε' := by
  have hh := h.symm.trans h'
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
  · exact ⟨n77_ac2_six_eq hp hp5 hk hk2 hk' hk2' (by simpa using hh), rfl⟩
  · exact absurd (by simpa using hh) (n77_ac2_six_ne hp hp5 hk hk2 hk' hk2')
  · exact absurd (by simpa using hh.symm) (n77_ac2_six_ne hp hp5 hk' hk2' hk hk2)
  · exact ⟨n77_ac2_six_eq hp hp5 hk hk2 hk' hk2' (by simpa using hh.neg), rfl⟩

/-- **v287 Lemma P406 (1)**: for a prime `p ≥ 5` and `1 ≤ j ≤ ℓ_p`: (a) every `m` with
`p ∤ m` has a unique pair `1 ≤ k ≤ ℓ_p`, `ε = ±1` with `m ≡ 6εk (mod p)`; (b) for such a pair,
`χ_j(m) = ε(−1)^k(12/p)(12/m)` if `j = k` and `0` otherwise; (c) `χ_j(m) = 0` whenever
`gcd(m, 6p) > 1`.
Scope: `ℓ_p` appears as `2k < p`; `χ_j^{(p)}` is built from the four residues of the notation.
[formalises: v287 Lemma P406 (1)] -/
theorem n77_ac2_lemmaP406_one {j : ℕ} (hj : 1 ≤ j) (hj2 : 2 * j < p) :
    (∀ m : ℤ, ¬ (p : ℤ) ∣ m →
      (∃ k : ℕ, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 1 ≤ k ∧ 2 * k < p ∧ m ≡ 6 * ε * k [ZMOD p]) ∧
      ∀ k k' : ℕ, ∀ ε ε' : ℤ, (ε = 1 ∨ ε = -1) → (ε' = 1 ∨ ε' = -1) → 1 ≤ k → 2 * k < p →
        1 ≤ k' → 2 * k' < p → m ≡ 6 * ε * k [ZMOD p] → m ≡ 6 * ε' * k' [ZMOD p] →
        k = k' ∧ ε = ε') ∧
    (∀ m : ℤ, ∀ k : ℕ, ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → 1 ≤ k → 2 * k < p →
      m ≡ 6 * ε * k [ZMOD p] →
      n77_ac2_chiP p j m = if j = k then ε * (-1) ^ k * n77_ac2_k12 p * n77_ac2_k12 m else 0) ∧
    (∀ m : ℤ, 2 ∣ m ∨ 3 ∣ m ∨ (p : ℤ) ∣ m → n77_ac2_chiP p j m = 0) := by
  refine ⟨fun m hm ↦ ⟨n77_ac2_exists_keps hp hp5 hm,
    fun k k' ε ε' hε hε' hk hk2 hk' hk2' h h' ↦
      n77_ac2_keps_unique hp hp5 hε hε' hk hk2 hk' hk2' h h'⟩,
    fun m k ε hε hk hk2 h ↦ n77_ac2_chiP_eq hp hp5 hε hk hk2 hj hj2 h, fun m hm ↦ ?_⟩
  by_cases hpm : (p : ℤ) ∣ m
  · exact n77_ac2_chiP_dvd hp hp5 hj hj2 hpm
  · obtain ⟨k, ε, hε, hk, hk2, h⟩ := n77_ac2_exists_keps hp hp5 hpm
    rw [n77_ac2_chiP_eq hp hp5 hε hk hk2 hj hj2 h,
      n77_ac2_k12_zero (m := m) (by tauto)]
    simp

end prime2

end MockTheta.N77
