module

public import QSeries.Arithmetic.BinQuadGenusPsi
import Mathlib.Tactic

/-!
# Genus theory: `4 ∣ h(−D)` for `ω(D) ≥ 3` and Rédei's congruence for `h(−pq)`

For `D` squarefree with `D ≡ 3 (mod 4)`, `#(red D)` is the class number `h(−D)`. Using the genus
characters `chi q` and the bijections `Ψ D ℓ r` of `red D` from `BinQuadGenusPsi` (which multiply
`chi q` by `(ℓ/q)`), we prove:

* `four_dvd_card_red`: if `D` has at least three prime factors, then `4 ∣ #(red D)` (Gauss:
  `2^{ω(D)−1} ∣ h(−D)`, here only the factor `4`). For primes `p, q ∣ D`, two operations `Ψ`
  permute the four fibres of `(χ_p, χ_q)` transitively.
* `card_red_mul_mod_four` (Rédei): for distinct primes `p, q` with `pq ≡ 3 (mod 4)`,
  `#(red (pq)) ≡ 2 (mod 4)` if `(p/q) = −1` and `≡ 0 (mod 4)` if `(p/q) = 1`. A `Ψ` with
  `(ℓ/q) = −1` shows that both genera have `h/2` elements; the genus `χ_q = 1` has the parity of
  its ambiguous forms (`card_nonamb_even`), and the two ambiguous reduced forms (`card_amb`,
  `card_small_mul`) are `[1, 1, (1 + pq)/4]` with `χ_q = 1` and one representing `p`
  (`amb_value`), with `χ_q = (p/q)`.

The general counting tools are `card_filter_bij`, `card_split` and `card_fib_eq`.
-/

@[expose] public section

open Finset Matrix
open scoped MatrixGroups

namespace QSeries.Arithmetic.BQF

/-! ## Counting with bijections -/

lemma card_filter_bij {S : Finset Form} {Φ Φ' : Form → Form} (h1 : ∀ f ∈ S, Φ f ∈ S)
    (h2 : ∀ f ∈ S, Φ' f ∈ S) (h12 : ∀ f ∈ S, Φ' (Φ f) = f) (h21 : ∀ f ∈ S, Φ (Φ' f) = f)
    {P Q : Form → Prop} [DecidablePred P] [DecidablePred Q] (hPQ : ∀ f ∈ S, P (Φ f) ↔ Q f) :
    (S.filter Q).card = (S.filter P).card := by
  refine card_nbij' Φ Φ' ?_ ?_ ?_ ?_
  · intro f hf
    simp only [coe_filter, Set.mem_ofPred_eq] at hf ⊢
    exact ⟨h1 f hf.1, (hPQ f hf.1).2 hf.2⟩
  · intro f hf
    simp only [coe_filter, Set.mem_ofPred_eq] at hf ⊢
    refine ⟨h2 f hf.1, (hPQ _ (h2 f hf.1)).1 ?_⟩
    rw [h21 f hf.1]
    exact hf.2
  · intro f hf
    exact h12 f (mem_filter.1 hf).1
  · intro f hf
    exact h21 f (mem_filter.1 hf).1

lemma card_split {S : Finset Form} (c : Form → ℤ) (hc : ∀ f ∈ S, c f = 1 ∨ c f = -1) :
    S.card = (S.filter (fun f ↦ c f = 1)).card + (S.filter (fun f ↦ c f = -1)).card := by
  rw [← card_filter_add_card_filter_not (fun f ↦ c f = 1)]
  congr 2
  refine filter_congr fun f hf ↦ ?_
  rcases hc f hf with h | h <;> simp [h]

/-- `Ψ` is a bijection of `red D` which multiplies two functions `c₁, c₂` by `m₁, m₂`: so the
fibres of `(c₁, c₂)` over `(e₁, e₂)` and `(m₁e₁, m₂e₂)` have the same size. -/
lemma card_fib_eq {D : ℕ} (hD : 0 < D) {ℓ r : ℤ} (hG : Good D ℓ r) (c₁ c₂ : Form → ℤ)
    {m₁ m₂ : ℤ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (h₁ : ∀ f ∈ red D, c₁ (Ψ D ℓ r f) = m₁ * c₁ f)
    (h₂ : ∀ f ∈ red D, c₂ (Ψ D ℓ r f) = m₂ * c₂ f) (e₁ e₂ : ℤ) :
    ((red D).filter (fun f ↦ c₁ f = e₁ ∧ c₂ f = e₂)).card =
      ((red D).filter (fun f ↦ c₁ f = m₁ * e₁ ∧ c₂ f = m₂ * e₂)).card := by
  have hPD : ∀ f ∈ red D, PD D f := fun f hf ↦ ((mem_red hD f).1 hf).PD hD
  refine card_filter_bij (fun f hf ↦ Ψ_mem hD hG (hPD f hf))
    (fun f hf ↦ Ψ_mem hD hG.neg (hPD f hf)) (fun f hf ↦ Ψ_inv hD hG ((mem_red hD f).1 hf))
    (fun f hf ↦ by simpa using Ψ_inv hD hG.neg ((mem_red hD f).1 hf)) ?_
  intro f hf
  rw [h₁ f hf, h₂ f hf]
  exact ⟨fun h ↦ ⟨mul_left_cancel₀ hm₁ h.1, mul_left_cancel₀ hm₂ h.2⟩,
    fun h ↦ ⟨by rw [h.1], by rw [h.2]⟩⟩

lemma not_two_of_dvd {D t : ℕ} (hD4 : D % 4 = 3) (ht : t ∣ D) : t ≠ 2 := by
  rintro rfl
  omega

/-- **Gauss**: for `D ≡ 3 (mod 4)` squarefree with at least three prime factors, the number of
reduced forms of discriminant `−D` (the class number `h(−D)`) is divisible by `4`. -/
theorem four_dvd_card_red {D : ℕ} (hD4 : D % 4 = 3) (hsq : Squarefree D)
    (hω : 3 ≤ D.primeFactors.card) : 4 ∣ (red D).card := by
  have hD : 0 < D := by omega
  obtain ⟨p, q, s, hp, hq, hs, hpq, hps, hqs⟩ := Finset.two_lt_card_iff.1 hω
  rw [Nat.mem_primeFactors] at hp hq hs
  have : Fact p.Prime := ⟨hp.1⟩
  have : Fact q.Prime := ⟨hq.1⟩
  have : Fact s.Prime := ⟨hs.1⟩
  obtain ⟨ℓ₁, r₁, hG₁, h1p, -, h1q⟩ := exists_good hD4 hsq hps hp.2.1 hs.2.1
  obtain ⟨ℓ₂, r₂, hG₂, h2q, -, h2p⟩ := exists_good hD4 hsq hqs hq.2.1 hs.2.1
  have h1q' := h1q q hq.2.1 (Ne.symm hpq) hqs
  have h2p' := h2p p hp.2.1 hpq hps
  have hPD : ∀ f ∈ red D, PD D f := fun f hf ↦ ((mem_red hD f).1 hf).PD hD
  have hχ : ∀ {t : ℕ} [Fact t.Prime], t ∣ D → ∀ {ℓ r : ℤ}, Good D ℓ r →
      ∀ f ∈ red D, chi t (Ψ D ℓ r f) = legendreSym t ℓ * chi t f := fun ht _ _ hG f hf ↦
    chi_Ψ hD (not_two_of_dvd hD4 ht) ht hsq hG (hPD f hf)
  set F := fun e₁ e₂ : ℤ ↦ ((red D).filter (fun f ↦ chi p f = e₁ ∧ chi q f = e₂)).card
    with hF
  have hsplit : (red D).card = F 1 1 + F 1 (-1) + F (-1) 1 + F (-1) (-1) := by
    have hc : ∀ t [Fact t.Prime], t ∣ D → ∀ f ∈ red D, chi t f = 1 ∨ chi t f = -1 :=
      fun t _ ht f hf ↦ chi_pm ht hsq (hPD f hf).1
    rw [card_split (chi p) (hc p hp.2.1),
      card_split (S := (red D).filter _) (chi q) (fun f hf ↦ hc q hq.2.1 f (mem_filter.1 hf).1),
      card_split (S := (red D).filter (fun f ↦ chi p f = -1)) (chi q)
        (fun f hf ↦ hc q hq.2.1 f (mem_filter.1 hf).1)]
    simp only [filter_filter, hF]
    ring
  have e1 : F 1 1 = F (-1) 1 := by
    simpa using card_fib_eq hD hG₁ (chi p) (chi q) (by norm_num : (-1 : ℤ) ≠ 0)
      one_ne_zero (fun f hf ↦ by rw [hχ hp.2.1 hG₁ f hf, h1p])
      (fun f hf ↦ by rw [hχ hq.2.1 hG₁ f hf, h1q']) 1 1
  have e2 : F 1 (-1) = F (-1) (-1) := by
    simpa using card_fib_eq hD hG₁ (chi p) (chi q) (by norm_num : (-1 : ℤ) ≠ 0)
      one_ne_zero (fun f hf ↦ by rw [hχ hp.2.1 hG₁ f hf, h1p])
      (fun f hf ↦ by rw [hχ hq.2.1 hG₁ f hf, h1q']) 1 (-1)
  have e3 : F 1 1 = F 1 (-1) := by
    simpa using card_fib_eq hD hG₂ (chi p) (chi q) one_ne_zero
      (by norm_num : (-1 : ℤ) ≠ 0) (fun f hf ↦ by rw [hχ hp.2.1 hG₂ f hf, h2p'])
      (fun f hf ↦ by rw [hχ hq.2.1 hG₂ f hf, h2q]) 1 1
  exact ⟨F 1 1, by omega⟩


/-! ## Ambiguous forms -/

lemma mem_red' {D : ℕ} (hD : 0 < D) (a b c : ℤ) : (a, b, c) ∈ red D ↔
    b ^ 2 + D = 4 * a * c ∧ |b| ≤ a ∧ a ≤ c ∧ ((|b| = a ∨ a = c) → 0 ≤ b) := by
  rw [mem_red hD]
  rfl

lemma red_odd {D : ℕ} (hD : D % 4 = 3) {f : Form} (hf : f ∈ red D) : f.2.1 % 2 = 1 := by
  unfold red at hf
  obtain ⟨-, h1, -⟩ := mem_filter.1 hf
  rcases Int.even_or_odd f.2.1 with ⟨k, hk⟩ | ⟨k, hk⟩
  · exfalso
    rw [hk] at h1
    have : (D : ℤ) = 4 * (f.1 * f.2.2 - k ^ 2) := by linear_combination h1
    omega
  · omega

/-- The ambiguous forms: `|b| = a` or `a = c`. -/
abbrev Amb (f : Form) : Prop := |f.2.1| = f.1 ∨ f.1 = f.2.2

/-- The divisors `d` of `D` with `d² < D`. -/
def small (D : ℕ) : Finset ℕ := D.divisors.filter fun d ↦ d * d < D

lemma mod4_add {d e : ℕ} (h : d * e % 4 = 3) : (d + e) % 4 = 0 := by
  have : d % 4 * (e % 4) % 4 = 3 := by rw [← Nat.mul_mod]; exact h
  have hd := Nat.mod_lt d (show 0 < 4 by norm_num)
  have he := Nat.mod_lt e (show 0 < 4 by norm_num)
  interval_cases hd' : d % 4 <;> interval_cases he' : e % 4 <;> simp_all <;> omega

/-- The ambiguous reduced forms correspond to the divisors `d < √D`. -/
lemma card_amb {D : ℕ} (hD : D % 4 = 3) :
    ((red D).filter Amb).card = (small D).card := by
  have hD0 : 0 < D := by omega
  have prep : ∀ a b c, (a, b, c) ∈ (red D).filter Amb → b ^ 2 + D = 4 * a * c ∧
      0 < b ∧ b ≤ a ∧ a ≤ c ∧ (b = a ∨ a = c) ∧ b % 2 = 1 := by
    intro a b c hf
    obtain ⟨hf, hamb⟩ := mem_filter.1 hf
    have hodd := red_odd hD hf
    rw [mem_red' hD0] at hf
    obtain ⟨h1, h2, h3, h4⟩ := hf
    have hb0 : 0 ≤ b := h4 hamb
    simp only [Amb] at hamb hodd ⊢
    rw [abs_of_nonneg hb0] at hamb h2
    exact ⟨h1, by omega, h2, h3, hamb, hodd⟩
  have prepd : ∀ d ∈ small D, ∃ e, D = d * e ∧ 0 < d ∧ d < e ∧ (d + e) % 4 = 0 := by
    intro d hd
    simp only [small, mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨⟨e, he⟩, -⟩, hlt⟩ := hd
    have hd0 : 0 < d := by rcases Nat.eq_zero_or_pos d with h | h <;> simp_all
    subst he
    exact ⟨e, rfl, hd0, by nlinarith, mod4_add hD⟩
  refine card_nbij' (fun f ↦ if f.2.1 = f.1 then f.1.toNat else (2 * f.1 - f.2.1).toNat)
    (fun d ↦ if 3 * (d : ℤ) ≤ ((D / d : ℕ) : ℤ) then
      ((d : ℤ), (d : ℤ), ((d : ℤ) + ((D / d : ℕ) : ℤ)) / 4) else
      (((d : ℤ) + ((D / d : ℕ) : ℤ)) / 4, (((D / d : ℕ) : ℤ) - d) / 2,
        ((d : ℤ) + ((D / d : ℕ) : ℤ)) / 4)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ hf
    obtain ⟨h1, hb1, h2, h3, hamb, -⟩ := prep a b c (mem_coe.1 hf)
    simp only [mem_coe, small, mem_filter, Nat.mem_divisors]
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
    simp only [mem_coe, mem_filter, Amb]
    by_cases h3 : 3 * (d : ℤ) ≤ e
    · rw [ite_eq_left h3]
      refine ⟨(mem_red' hD0 _ _ _).2 ⟨?_, ?_, ?_, ?_⟩, Or.inl ?_⟩
      · push_cast; linear_combination (-(d : ℤ)) * hq
      · simp
      · omega
      · intro; positivity
      · simp
    · rw [ite_eq_right h3]
      have h2 : 2 * (((e : ℤ) - d) / 2) = e - d := by omega
      refine ⟨(mem_red' hD0 _ _ _).2 ⟨?_, ?_, le_rfl, ?_⟩, Or.inr rfl⟩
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

/-- The non-ambiguous reduced forms in a fibre of a function `c` invariant under
`[a, b, c] ↦ [a, −b, c]` come in pairs `[a, ±b, c]`. -/
lemma card_nonamb_even {D : ℕ} (hD : D % 4 = 3) (χ : Form → ℤ)
    (hχ : ∀ a b c, χ (a, -b, c) = χ (a, b, c)) (e : ℤ) :
    ∃ k, ((red D).filter fun f ↦ χ f = e ∧ ¬ Amb f).card = 2 * k := by
  set N := (red D).filter fun f ↦ χ f = e ∧ ¬ Amb f
  have hD0 : 0 < D := by omega
  refine ⟨(N.filter fun f ↦ 0 < f.2.1).card, ?_⟩
  rw [← card_filter_add_card_filter_not (s := N) (fun f : Form ↦ 0 < f.2.1), two_mul]
  congr 1
  refine card_nbij' (fun f ↦ (f.1, -f.2.1, f.2.2)) (fun f ↦ (f.1, -f.2.1, f.2.2)) ?_ ?_
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  all_goals
    rintro ⟨a, b, c⟩ hf
    simp only [N, coe_filter, Set.mem_ofPred_eq, mem_filter, Amb, mem_red' hD0] at hf ⊢
    obtain ⟨⟨⟨h1, h2, h3, h4⟩, hce, h5⟩, h6⟩ := hf
    have hb := red_odd hD ((mem_red' hD0 a b c).2 ⟨h1, h2, h3, h4⟩)
    simp only at hb
    refine ⟨⟨⟨by linear_combination h1, by rwa [abs_neg], h3, ?_⟩, by rw [hχ]; exact hce, ?_⟩, ?_⟩
    · rw [abs_neg]; exact fun h ↦ (h5 h).elim
    · rw [abs_neg]; exact h5
    · omega


/-! ## Rédei's congruence for `D = pq` -/

lemma small_mul_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q) :
    small (p * q) = {1, p} := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  ext d
  simp only [small, mem_filter, Nat.mem_divisors, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨hd, -⟩, hlt⟩
    obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.1 hd
    rcases (Nat.dvd_prime hp).1 hy with rfl | rfl <;> rcases (Nat.dvd_prime hq).1 hz with rfl | rfl
    · left; rfl
    · exfalso; nlinarith
    · right; ring
    · exfalso; nlinarith
  · rintro (rfl | rfl)
    · exact ⟨⟨one_dvd _, by positivity⟩, by nlinarith⟩
    · exact ⟨⟨dvd_mul_right _ _, by positivity⟩, Nat.mul_lt_mul_of_pos_left h (by omega)⟩

lemma card_small_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (small (p * q)).card = 2 := by
  rcases lt_or_gt_of_ne hpq with h | h
  · rw [small_mul_of_lt hp hq h, card_pair hp.one_lt.ne]
  · rw [mul_comm, small_mul_of_lt hq hp h, card_pair hq.one_lt.ne]

lemma eq_of_mul_eq_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {d e : ℤ} (hd : 0 < d)
    (h : d * e = p * q) : d = 1 ∨ d = p ∨ d = q ∨ d = p * q := by
  have h1 : d.natAbs ∣ p * q := by
    have := Int.natAbs_dvd_natAbs.2 (Dvd.intro e h)
    simpa [Int.natAbs_mul] using this
  have hd' : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd.le
  obtain ⟨y, z, hy, hz, hyz⟩ := Nat.dvd_mul.1 h1
  rw [← hd', ← hyz]
  rcases (Nat.dvd_prime hp).1 hy with rfl | rfl <;> rcases (Nat.dvd_prime hq).1 hz with rfl | rfl
  · left; simp
  · right; right; left; simp
  · right; left; simp
  · right; right; right; push_cast; ring

/-- An ambiguous reduced form of discriminant `−pq` other than `[1, 1, (1 + pq)/4]` represents
`p`. -/
lemma amb_value {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h4 : (p * q) % 4 = 3) {f : Form}
    (hf : f ∈ red (p * q)) (hamb : Amb f) (hne : f ≠ (1, 1, (((p * q : ℕ) : ℤ) + 1) / 4)) :
    ∃ x y, val f x y = p := by
  have hD0 : 0 < p * q := by omega
  have hodd := red_odd h4 hf
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  obtain ⟨a, b, c⟩ := f
  rw [mem_red' hD0] at hf
  obtain ⟨h1, h2, h3, h4'⟩ := hf
  simp only [Amb] at hamb hodd
  have hb0 : 0 ≤ b := h4' hamb
  rw [abs_of_nonneg hb0] at hamb h2
  push_cast at h1 hne
  have hq0 : (q : ℤ) ≠ 0 := by positivity
  by_cases hba : b = a
  · subst hba
    have e : b * (4 * c - b) = p * q := by linear_combination -h1
    rcases eq_of_mul_eq_mul_primes hp hq (by omega) e with h | h | h | h
    · exfalso
      apply hne
      subst h
      have : (p : ℤ) * q + 1 = 4 * c := by linear_combination h1
      rw [this]
      simp
    · exact ⟨1, 0, by simp [val, h]⟩
    · refine ⟨1, -2, ?_⟩
      subst h
      have : 4 * c - q = p := by
        exact mul_left_cancel₀ hq0 (by linear_combination e)
      simp only [val]
      linear_combination this
    · exfalso
      subst h
      have : 4 * c - p * q = 1 := mul_left_cancel₀ (show (p : ℤ) * q ≠ 0 by positivity)
        (by linear_combination e)
      omega
  · have hac : a = c := by omega
    subst hac
    have hblt : b < a := lt_of_le_of_ne h2 hba
    have e : (2 * a - b) * (2 * a + b) = p * q := by linear_combination -h1
    rcases eq_of_mul_eq_mul_primes hp hq (by omega) e with h | h | h | h
    · omega
    · exact ⟨1, -1, by simp only [val]; linear_combination h⟩
    · have : 2 * a + b = p := by
        rw [h] at e
        exact mul_left_cancel₀ hq0 (by linear_combination e)
      exact ⟨1, 1, by simp only [val]; linear_combination this⟩
    · exfalso
      rw [h] at e
      have : 2 * a + b = 1 := mul_left_cancel₀ (show (p : ℤ) * q ≠ 0 by positivity)
        (by linear_combination e)
      omega

/-- **Rédei's congruence**: for distinct primes `p, q` with `pq ≡ 3 (mod 4)`, the number of
reduced forms of discriminant `−pq` (the class number `h(−pq)`) is `≡ 2 (mod 4)` if
`(p/q) = −1`, and `≡ 0 (mod 4)` if `(p/q) = 1`. -/
theorem card_red_mul_mod_four {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (h4 : (p * q) % 4 = 3) :
    ((red (p * q)).card : ℤ) % 4 = if legendreSym q (p : ℤ) = -1 then 2 else 0 := by
  have hp : Fact p.Prime := ‹_›
  have hq : Fact q.Prime := ‹_›
  have hD : 0 < p * q := by omega
  have hsq : Squarefree (p * q) :=
    (Nat.squarefree_mul ((Nat.coprime_primes hp.out hq.out).2 hpq)).2
      ⟨Irreducible.squarefree hp.out, Irreducible.squarefree hq.out⟩
  have hpD : p ∣ p * q := dvd_mul_right p q
  have hqD : q ∣ p * q := dvd_mul_left q p
  have hq2 : q ≠ 2 := not_two_of_dvd h4 hqD
  have hqp : ¬ (q : ℤ) ∣ p := by
    rw [Int.natCast_dvd_natCast]
    exact fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).1 h).symm
  obtain ⟨ℓ, r, hG, -, hℓq, -⟩ := exists_good h4 hsq hpq hpD hqD
  have hPD : ∀ f ∈ red (p * q), PD (p * q) f := fun f hf ↦ ((mem_red hD f).1 hf).PD hD
  set G := (red (p * q)).filter (fun f ↦ chi q f = 1) with hGdef
  -- `#red = 2 #G`
  have htot : (red (p * q)).card = 2 * G.card := by
    have e1 := card_fib_eq hD hG (chi q) (fun _ ↦ (0 : ℤ)) (m₁ := -1) (m₂ := 1) (by norm_num)
      one_ne_zero (fun f hf ↦ by rw [chi_Ψ hD hq2 hqD hsq hG (hPD f hf), hℓq])
      (fun _ _ ↦ by simp) 1 0
    simp only [and_true, mul_one, mul_zero] at e1
    rw [card_split (chi q) (fun f hf ↦ chi_pm hqD hsq (hPD f hf).1), ← e1, two_mul]
  -- `#G ≡ #(G ∩ ambiguous) (mod 2)`
  obtain ⟨k, hk⟩ := card_nonamb_even h4 (chi q) (fun _ _ _ ↦ rfl) 1
  have hG2 : G.card =
      (((red (p * q)).filter Amb).filter (fun f ↦ chi q f = 1)).card + 2 * k := by
    rw [← hk, hGdef, ← card_filter_add_card_filter_not (s := (red (p * q)).filter _) Amb,
      filter_filter, filter_filter, filter_filter]
    congr 2
    · ext f; simp only [mem_filter]; tauto
  -- the two ambiguous forms
  set A₁ : Form := (1, 1, (((p * q : ℕ) : ℤ) + 1) / 4) with hA₁
  have hA₁m : A₁ ∈ (red (p * q)).filter Amb := by
    refine mem_filter.2 ⟨(mem_red' hD _ _ _).2 ⟨?_, by simp, ?_, fun _ ↦ by norm_num⟩, ?_⟩
    · have : ((p * q : ℕ) : ℤ) % 4 = 3 := by exact_mod_cast h4
      omega
    · have : ((p * q : ℕ) : ℤ) % 4 = 3 := by exact_mod_cast h4
      have : (3 : ℤ) ≤ ((p * q : ℕ) : ℤ) := by exact_mod_cast (by omega : 3 ≤ p * q)
      omega
    · left; simp [A₁]
  have hcard := (card_amb h4).trans (card_small_mul hp.out hq.out hpq)
  obtain ⟨B, hBne, hAB⟩ : ∃ B, B ≠ A₁ ∧ (red (p * q)).filter Amb = {A₁, B} := by
    obtain ⟨x, y, hxy, hA⟩ := card_eq_two.1 hcard
    rw [hA, mem_insert, mem_singleton] at hA₁m
    rcases hA₁m with h | h
    · exact ⟨y, by rw [h]; exact hxy.symm, by rw [hA, h]⟩
    · exact ⟨x, by rw [h]; exact hxy, by rw [hA, h, pair_comm]⟩
  have hBm : B ∈ (red (p * q)).filter Amb := by rw [hAB]; simp
  have hχ₁ : chi q A₁ = 1 := by
    rw [chi, ite_eq_right]
    · exact legendreSym.at_one q
    · intro h
      have := Int.eq_one_of_dvd_one (by positivity) h
      norm_cast at this
      exact hq.out.one_lt.ne' this
  have hχB : chi q B = legendreSym q p := by
    obtain ⟨x, y, hxy⟩ := amb_value hp.out hq.out h4 (mem_filter.1 hBm).1 (mem_filter.1 hBm).2
      hBne
    rw [← hxy]
    exact (chi_val hq2 hqD hsq (hPD B (mem_filter.1 hBm).1).1 (by rwa [hxy])).symm
  rw [htot, hG2, hAB, filter_insert, ite_eq_left hχ₁, filter_singleton, hχB]
  rcases leg_pm hqp with h | h
  · rw [h, ite_eq_left rfl, card_insert_of_notMem (by simpa using hBne.symm)]
    simp only [card_singleton]
    push_cast
    omega
  · rw [h, ite_eq_right (by norm_num), ite_eq_left rfl]
    simp only [insert_empty, card_singleton]
    push_cast
    omega

end QSeries.Arithmetic.BQF
