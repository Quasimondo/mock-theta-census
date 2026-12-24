module

public import MockTheta.N25T246
public import QSeries.Arithmetic.BinQuadForm
import Mathlib.Tactic

/-!
# v235 Theorem 246: `H(D)` modulo 4 from the recursion in `p²` and two class number results

Let `K(D) = #(reduced forms of discriminant −D)` (`n38_K`; for `D ≡ 3 (mod 4)`, `3 ∤ D` this is
the Hurwitz class number `H(D)`). This file derives the law used in the proof of v235
Theorem 246,

  `K(D) ≡ 2 (mod 4)` if `D₀ = pq` with `v_p(D) ≡ v_q(D) ≡ 1 (mod 4)` and `(p/q) = −1`
  (`n25_kHCase`), `K(D) ≡ 0 (mod 4)` otherwise, unless `D₀ = p` with `v_p(D) ≡ 1 (mod 4)`,

for all `D ≡ 3 (mod 4)` with `3 ∤ D` (`n38_law`), from three inputs given as hypotheses:

* `n38_HeckeHyp`: `K(Nℓ²) = (ℓ + 1 − χ)K(N) − ℓK(N/ℓ²)` for primes `ℓ ≠ 2, 3`, with
  `χ = (−N/ℓ)` (the second term only for `ℓ² ∣ N`);
* `n38_GenusHyp3`: `4 ∣ K(D)` for squarefree `D` with at least three prime factors (Gauss);
* `n38_GenusHyp2`: `K(pq) ≡ 2` or `0 (mod 4)` as `(p/q) = −1` or `+1` (Rédei).

The induction is on `D`: if `ℓ² ∣ D`, the law for `D` follows from the law for `D/ℓ²` and
`D/ℓ⁴`, since it depends only on the primes with odd exponent and their exponents modulo `4`
(`n38_class_eq`). The text uses Hurwitz's formula `H(D₀f²) = h(−D₀)∏F(q^a)` instead, which is
the same recursion solved.
-/

@[expose] public section

open Finset
open scoped NumberTheorySymbols

namespace MockTheta.N38

open MockTheta.N25 QSeries.Arithmetic

/-- `K(D)`: the number of reduced forms of discriminant `−D`. -/
def n38_K (D : ℕ) : ℤ := ((BQF.red D).card : ℤ)

/-- The recursion in `ℓ²` for `K` (proved in `QSeries.Arithmetic.BQF.card_red_mul_sq`). -/
def n38_HeckeHyp : Prop :=
  ∀ N l : ℕ, l.Prime → N % 4 = 3 → N % 3 ≠ 0 → l ≠ 2 → l ≠ 3 → ∃ χ : ℤ,
    (l ∣ N → χ = 0) ∧ (¬ l ∣ N → χ = 1 ∨ χ = -1) ∧
      n38_K (N * l ^ 2) = ((l : ℤ) + 1 - χ) * n38_K N -
        (if l ^ 2 ∣ N then (l : ℤ) * n38_K (N / l ^ 2) else 0)

/-- Gauss's genus theory, `4 ∣ h(−D)` for squarefree `D` with `ω(D) ≥ 3`. -/
def n38_GenusHyp3 : Prop :=
  ∀ D : ℕ, D % 4 = 3 → Squarefree D → 3 ≤ D.primeFactors.card → (4 : ℤ) ∣ n38_K D

/-- Rédei: `h(−pq) ≡ 2 (mod 4)` if `(p/q) = −1`, `≡ 0` if `(p/q) = +1` (`pq ≡ 3 (mod 4)`). -/
def n38_GenusHyp2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → (p * q) % 4 = 3 →
    n38_K (p * q) % 4 = if J((p : ℤ) | q) = -1 then 2 else 0

/-! ## The primes with odd exponent and the exponents modulo 4 -/

lemma n38_fact_div {D l : ℕ} (hl : l.Prime) (h : l ^ 2 ∣ D) (p : ℕ) :
    (D / l ^ 2).factorization p = D.factorization p - (if p = l then 2 else 0) := by
  rw [Nat.factorization_div h, Finsupp.tsub_apply, hl.factorization_pow, Finsupp.single_apply]
  by_cases hp : p = l
  · subst hp; simp
  · rw [ite_eq_right (Ne.symm hp), ite_eq_right hp]

lemma n38_two_le {D l : ℕ} (hl : l.Prime) (h : l ^ 2 ∣ D) (hD : D ≠ 0) :
    2 ≤ D.factorization l :=
  (hl.pow_dvd_iff_le_factorization hD).1 h

lemma n38_oddPrimes_div {D l : ℕ} (hl : l.Prime) (h : l ^ 2 ∣ D) (hD : D ≠ 0) :
    n25_kOddPrimes (D / l ^ 2) = n25_kOddPrimes D := by
  ext p
  rw [n25_k_mem_oddPrimes, n25_k_mem_oddPrimes, n38_fact_div hl h]
  by_cases hp : p = l
  · subst hp
    rw [ite_eq_left rfl]
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (n38_two_le hl h hD)
    rw [hw, show 2 + w - 2 = w by omega]
    simp only [Nat.odd_iff]
    constructor <;> (rintro ⟨a, b⟩; exact ⟨a, by omega⟩)
  · rw [ite_eq_right hp, Nat.sub_zero]

lemma n38_kTwo_iff {D p q : ℕ} (hD : D ≠ 0) :
    n25_kTwo D p q ↔ p.Prime ∧ q.Prime ∧ p ≠ q ∧ n25_kOddPrimes D = {p, q} ∧
      D.factorization p % 4 = 1 ∧ D.factorization q % 4 = 1 := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, n25_kTwo_oddPrimes h, h.2.2.2.2⟩
  · rintro ⟨hp, hq, hpq, hO, hvp, hvq⟩
    obtain ⟨f, d, e, hd⟩ := exists_sq_mul_squarefree D
    have hf : f ≠ 0 := by
      rintro rfl
      exact hD (by simpa using e.symm)
    have e2 : D = d * f ^ 2 := by rw [← e, mul_comm]
    have hdp : d.primeFactors = {p, q} := by rw [← n25_k_oddPrimes_sqmul hd hf, ← e2, hO]
    have hdpq : d = p * q := by
      rw [← Nat.prod_primeFactors_of_squarefree hd, hdp, prod_pair hpq]
    exact ⟨hp, hq, hpq, ⟨f, by rw [e2, hdpq]⟩, hvp, hvq⟩

/-- The two properties `n25_kOne`, `n25_kHCase` depend only on the primes with odd exponent and
their exponents modulo `4`. -/
lemma n38_class_eq {D D' : ℕ} (hD : D ≠ 0) (hD' : D' ≠ 0)
    (hO : n25_kOddPrimes D' = n25_kOddPrimes D)
    (hv : ∀ p ∈ n25_kOddPrimes D, D'.factorization p % 4 = D.factorization p % 4) :
    (n25_kOne D' ↔ n25_kOne D) ∧ (n25_kHCase D' ↔ n25_kHCase D) := by
  constructor
  · rw [n25_kOne_iff_oddPrimes, n25_kOne_iff_oddPrimes, hO]
    constructor
    · rintro ⟨p, h1, h2⟩
      exact ⟨p, h1, by rw [← hv p (by rw [h1]; simp)]; exact h2⟩
    · rintro ⟨p, h1, h2⟩
      exact ⟨p, h1, by rw [hv p (by rw [h1]; simp)]; exact h2⟩
  · unfold n25_kHCase
    simp only [n38_kTwo_iff hD, n38_kTwo_iff hD', hO]
    constructor
    · rintro ⟨p, q, ⟨hp, hq, hpq, h1, h2, h3⟩, hj⟩
      refine ⟨p, q, ⟨hp, hq, hpq, h1, ?_, ?_⟩, hj⟩
      · rw [← hv p (by rw [h1]; simp)]; exact h2
      · rw [← hv q (by rw [h1]; simp)]; exact h3
    · rintro ⟨p, q, ⟨hp, hq, hpq, h1, h2, h3⟩, hj⟩
      refine ⟨p, q, ⟨hp, hq, hpq, h1, ?_, ?_⟩, hj⟩
      · rw [hv p (by rw [h1]; simp)]; exact h2
      · rw [hv q (by rw [h1]; simp)]; exact h3

/-- A prime with odd exponent `≡ 3 (mod 4)` excludes `n25_kHCase`. -/
lemma n38_not_kHCase {D l : ℕ} (hl : l ∈ n25_kOddPrimes D) (h3 : D.factorization l % 4 = 3) :
    ¬ n25_kHCase D := by
  rintro ⟨p, q, h, -⟩
  have hO := n25_kTwo_oddPrimes h
  rw [hO, mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl
  · have := h.2.2.2.2.1; omega
  · have := h.2.2.2.2.2; omega

/-! ## Arithmetic modulo 4 -/

lemma n38_mod4_odd_mul {u x : ℤ} (hu : Odd u) (hx : Even x) : (u * x) % 4 = x % 4 := by
  obtain ⟨k, rfl⟩ := hu
  obtain ⟨m, rfl⟩ := hx
  have : (2 * k + 1) * (m + m) = (m + m) + 4 * (k * m) := by ring
  rw [this]
  omega

lemma n38_mod4_even_mul {u x : ℤ} (hu : Even u) (hx : Even x) : (u * x) % 4 = 0 := by
  obtain ⟨k, rfl⟩ := hu
  obtain ⟨m, rfl⟩ := hx
  have : (k + k) * (m + m) = 4 * (k * m) := by ring
  rw [this]
  omega

lemma n38_even_of_law {x : ℤ} {P : Prop} [Decidable P] (h : x % 4 = if P then 2 else 0) :
    Even x := by
  rw [Int.even_iff]
  split_ifs at h <;> omega

lemma n38_odd_sq_mod4 {l : ℕ} (hl : l % 2 = 1) : l ^ 2 % 4 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, l = 2 * k + 1 := ⟨l / 2, by omega⟩
  have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
  rw [this]
  omega

/-! ## The squarefree case -/

open Classical in
lemma n38_law_sqfree (hG2 : n38_GenusHyp2) (hG3 : n38_GenusHyp3) {D : ℕ} (h4 : D % 4 = 3)
    (hsq : Squarefree D) (h1 : ¬ n25_kOne D) :
    n38_K D % 4 = if n25_kHCase D then 2 else 0 := by
  have hD : D ≠ 0 := hsq.ne_zero
  have hO : n25_kOddPrimes D = D.primeFactors := by
    have := n25_k_oddPrimes_sqmul hsq one_ne_zero
    rwa [one_pow, mul_one] at this
  have hv1 : ∀ p ∈ D.primeFactors, D.factorization p = 1 := by
    intro p hp
    have h2 := hsq.natFactorization_le_one p
    have h3 := (Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization hD |>.mp
      (Nat.dvd_of_mem_primeFactors hp)
    omega
  rcases Nat.lt_or_ge D.primeFactors.card 3 with hc | hc
  · interval_cases hcard : D.primeFactors.card
    · rw [card_eq_zero, Nat.primeFactors_eq_empty] at hcard
      omega
    · exfalso
      obtain ⟨p, hp⟩ := card_eq_one.1 hcard
      apply h1
      rw [n25_kOne_iff_oddPrimes, hO]
      exact ⟨p, hp, by rw [hv1 p (by rw [hp]; simp)]⟩
    · obtain ⟨p, q, hpq, hpqs⟩ := card_eq_two.1 hcard
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hpqs]; simp)
      have hq : q.Prime := Nat.prime_of_mem_primeFactors (by rw [hpqs]; simp)
      have hDpq : D = p * q := by
        rw [← Nat.prod_primeFactors_of_squarefree hsq, hpqs, prod_pair hpq]
      have hT : n25_kTwo D p q := (n38_kTwo_iff hD).2 ⟨hp, hq, hpq, by rw [hO, hpqs],
        by rw [hv1 p (by rw [hpqs]; simp)], by rw [hv1 q (by rw [hpqs]; simp)]⟩
      have hs := n25_kTwo_jacobi_symm hT h4
      have e1 : n25_kHCase D ↔ J((p : ℤ) | q) = -1 :=
        n25_kTwo_exists_iff hT (fun a b ↦ J((a : ℤ) | b) = -1) fun hqp ↦ by rw [hs]; exact hqp
      have := hG2 p q hp hq hpq (by rw [← hDpq]; exact h4)
      rw [← hDpq] at this
      rw [this]
      by_cases hj : J((p : ℤ) | q) = -1
      · rw [ite_eq_left hj, ite_eq_left (e1.2 hj)]
      · rw [ite_eq_right hj, ite_eq_right (fun h ↦ hj (e1.1 h))]
  · have h4d := hG3 D h4 hsq hc
    have hH : ¬ n25_kHCase D := by
      rintro ⟨p, q, h, -⟩
      have := n25_kTwo_oddPrimes h
      rw [hO] at this
      have : D.primeFactors.card ≤ 2 := by rw [this]; exact card_le_two
      omega
    rw [ite_eq_right hH]
    omega

/-! ## The induction -/

open Classical in
/-- **`H(D)` modulo 4** from the recursion and the two class number results: for all
`D ≡ 3 (mod 4)` with `3 ∤ D` other than `D₀ = p`, `v_p(D) ≡ 1 (mod 4)`: `K(D) ≡ 2 (mod 4)` if
`n25_kHCase D`, `K(D) ≡ 0 (mod 4)` otherwise. -/
theorem n38_law (hH : n38_HeckeHyp) (hG2 : n38_GenusHyp2) (hG3 : n38_GenusHyp3) :
    ∀ D : ℕ, D % 4 = 3 → D % 3 ≠ 0 → ¬ n25_kOne D →
      n38_K D % 4 = if n25_kHCase D then 2 else 0 := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro h4 h3 h1
  by_cases hsq : Squarefree D
  · exact n38_law_sqfree hG2 hG3 h4 hsq h1
  obtain ⟨l, hl, hll⟩ : ∃ l, l.Prime ∧ l ^ 2 ∣ D := by
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨l, hl, h⟩ := hsq
    exact ⟨l, hl, by rw [sq]; exact h⟩
  have hD : D ≠ 0 := by omega
  set N := D / l ^ 2 with hN
  have hDN : D = N * l ^ 2 := (Nat.div_mul_cancel hll).symm
  have hl2 : l ≠ 2 := by
    rintro rfl
    have : 2 ∣ D := (dvd_pow_self 2 two_ne_zero).trans hll
    omega
  have hl3 : l ≠ 3 := by
    rintro rfl
    have : 3 ∣ D := (dvd_pow_self 3 two_ne_zero).trans hll
    omega
  have hlodd : l % 2 = 1 := by
    rcases hl.eq_two_or_odd with h | h
    · exact absurd h hl2
    · exact h
  have hl1 : 1 < l := hl.one_lt
  have hN0 : N ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hDN
    exact hD hDN
  have hNlt : N < D := by
    rw [hDN]
    have : 1 < l ^ 2 := by nlinarith
    exact lt_mul_right (Nat.pos_of_ne_zero hN0) this
  have hl4 := n38_odd_sq_mod4 hlodd
  have hN4 : N % 4 = 3 := by
    rw [hDN, Nat.mul_mod, hl4] at h4
    omega
  have hN3 : N % 3 ≠ 0 := by
    intro h0
    apply h3
    rw [hDN, Nat.mul_mod, h0, zero_mul, Nat.zero_mod]
  obtain ⟨χ, hχ0, hχ1, hrec⟩ := hH N l hl hN4 hN3 hl2 hl3
  rw [← hDN] at hrec
  have hON : n25_kOddPrimes N = n25_kOddPrimes D := n38_oddPrimes_div hl hll hD
  have hvN : ∀ p, p ≠ l → N.factorization p = D.factorization p := by
    intro p hp
    rw [hN, n38_fact_div hl hll, ite_eq_right hp, Nat.sub_zero]
  have hvNl : N.factorization l + 2 = D.factorization l := by
    rw [hN, n38_fact_div hl hll, ite_eq_left rfl]
    have := n38_two_le hl hll hD
    omega
  have hlodd' : Odd (l : ℤ) := by
    rw [Int.odd_iff]
    exact_mod_cast hlodd
  by_cases hlO : l ∈ n25_kOddPrimes D
  · -- `l` has odd exponent `≥ 3` in `D`
    have hvo : Odd (D.factorization l) := (n25_k_mem_oddPrimes.1 hlO).2
    have hlN : l ∣ N := by
      refine (hl.dvd_iff_one_le_factorization hN0).2 ?_
      have := n38_two_le hl hll hD
      rw [Nat.odd_iff] at hvo
      omega
    rw [hχ0 hlN, sub_zero] at hrec
    have hA : ((l : ℤ) + 1) * n38_K N % 4 = 0 := by
      by_cases hN1 : n25_kOne N
      · obtain ⟨p, f, hp, e, -⟩ := hN1
        have hpO : n25_kOddPrimes N = {p} := n25_k_oddPrimes_prime hp e hN0
        rw [hON] at hpO
        rw [hpO, mem_singleton] at hlO
        subst hlO
        have hf : f % 2 = 1 := by
          by_contra hf
          have : 2 ∣ N := by
            rw [e]
            exact Dvd.dvd.mul_left (dvd_pow (by omega) two_ne_zero) _
          omega
        have h4' := n38_odd_sq_mod4 hf
        rw [e, Nat.mul_mod, h4'] at hN4
        have : (4 : ℤ) ∣ (l : ℤ) + 1 := by
          have : (l + 1) % 4 = 0 := by omega
          exact_mod_cast Nat.dvd_of_mod_eq_zero this
        obtain ⟨k, hk⟩ := this
        rw [hk, mul_assoc]
        omega
      · have := n38_even_of_law (ih N hNlt hN4 hN3 hN1)
        exact n38_mod4_even_mul (by
          rw [Int.even_add_one, Int.not_even_iff_odd]; exact hlodd') this
    by_cases hll2 : l ^ 2 ∣ N
    · rw [ite_eq_left hll2] at hrec
      set M := N / l ^ 2 with hM
      have hNM : N = M * l ^ 2 := (Nat.div_mul_cancel hll2).symm
      have hM0 : M ≠ 0 := by
        rintro h0
        rw [h0, zero_mul] at hNM
        exact hN0 hNM
      have hMlt : M < D := lt_of_le_of_lt (Nat.div_le_self _ _) hNlt
      have hM4 : M % 4 = 3 := by
        rw [hNM, Nat.mul_mod, hl4] at hN4
        omega
      have hM3 : M % 3 ≠ 0 := by
        intro h0
        apply hN3
        rw [hNM, Nat.mul_mod, h0, zero_mul, Nat.zero_mod]
      have hOM : n25_kOddPrimes M = n25_kOddPrimes D := by
        rw [hM, n38_oddPrimes_div hl hll2 hN0, hON]
      have hcl := n38_class_eq hD hM0 hOM fun p _ ↦ by
        by_cases hp : p = l
        · subst hp
          have e1 : M.factorization p + 2 = N.factorization p := by
            rw [hM, n38_fact_div hl hll2, ite_eq_left rfl]
            have := n38_two_le hl hll2 hN0
            omega
          omega
        · rw [hM, n38_fact_div hl hll2, ite_eq_right hp, Nat.sub_zero, hvN p hp]
      have hlawM := ih M hMlt hM4 hM3 (fun h ↦ h1 (hcl.1.1 h))
      have hEM := n38_even_of_law hlawM
      rw [show (n25_kHCase M) = (n25_kHCase D) from propext hcl.2] at hlawM
      rw [hrec, ← hlawM]
      have := n38_mod4_odd_mul hlodd' hEM
      omega
    · rw [ite_eq_right hll2, sub_zero] at hrec
      have hv3 : D.factorization l % 4 = 3 := by
        have h1' : 1 ≤ N.factorization l := (hl.dvd_iff_one_le_factorization hN0).1 hlN
        have h2' : N.factorization l < 2 := by
          by_contra hc
          exact hll2 ((hl.pow_dvd_iff_le_factorization hN0).2 (by omega))
        omega
      rw [ite_eq_right (n38_not_kHCase hlO hv3), hrec, hA]
  · -- `l` has even exponent in `D`
    have hcl := n38_class_eq hD hN0 hON fun p hp ↦ by
      have : p ≠ l := fun e ↦ hlO (e ▸ hp)
      rw [hvN p this]
    have hlawN := ih N hNlt hN4 hN3 (fun h ↦ h1 (hcl.1.1 h))
    have hEN := n38_even_of_law hlawN
    rw [show (n25_kHCase N) = (n25_kHCase D) from propext hcl.2] at hlawN
    by_cases hlN : l ∣ N
    · rw [hχ0 hlN, sub_zero] at hrec
      have hll2 : l ^ 2 ∣ N := by
        refine (hl.pow_dvd_iff_le_factorization hN0).2 ?_
        have h1' : 1 ≤ N.factorization l := (hl.dvd_iff_one_le_factorization hN0).1 hlN
        have hev : ¬ Odd (D.factorization l) := fun ho ↦ hlO (n25_k_mem_oddPrimes.2 ⟨hl, ho⟩)
        rw [Nat.odd_iff] at hev
        omega
      rw [ite_eq_left hll2] at hrec
      set M := N / l ^ 2 with hM
      have hNM : N = M * l ^ 2 := (Nat.div_mul_cancel hll2).symm
      have hM0 : M ≠ 0 := by
        rintro h0
        rw [h0, zero_mul] at hNM
        exact hN0 hNM
      have hMlt : M < D := lt_of_le_of_lt (Nat.div_le_self _ _) hNlt
      have hM4 : M % 4 = 3 := by
        rw [hNM, Nat.mul_mod, hl4] at hN4
        omega
      have hM3 : M % 3 ≠ 0 := by
        intro h0
        apply hN3
        rw [hNM, Nat.mul_mod, h0, zero_mul, Nat.zero_mod]
      have hOM : n25_kOddPrimes M = n25_kOddPrimes D := by
        rw [hM, n38_oddPrimes_div hl hll2 hN0, hON]
      have hcl2 := n38_class_eq hD hM0 hOM fun p hp ↦ by
        have : p ≠ l := fun e ↦ hlO (e ▸ hp)
        rw [hM, n38_fact_div hl hll2, ite_eq_right this, Nat.sub_zero, hvN p this]
      have hlawM := ih M hMlt hM4 hM3 (fun h ↦ h1 (hcl2.1.1 h))
      have hEM := n38_even_of_law hlawM
      rw [show (n25_kHCase M) = (n25_kHCase D) from propext hcl2.2] at hlawM
      have hA : ((l : ℤ) + 1) * n38_K N % 4 = 0 :=
        n38_mod4_even_mul (by rw [Int.even_add_one, Int.not_even_iff_odd]; exact hlodd') hEN
      have := n38_mod4_odd_mul hlodd' hEM
      rw [hrec, ← hlawM]
      omega
    · have hll2 : ¬ l ^ 2 ∣ N := fun h ↦ hlN ((dvd_pow_self l two_ne_zero).trans h)
      rw [ite_eq_right hll2, sub_zero] at hrec
      have hu : Odd ((l : ℤ) + 1 - χ) := by
        rcases hχ1 hlN with h | h <;> rw [h]
        · simpa using hlodd'
        · rw [sub_neg_eq_add, add_assoc]
          exact hlodd'.add_even (by decide)
      rw [hrec, n38_mod4_odd_mul hu hEN, hlawN]

end MockTheta.N38
