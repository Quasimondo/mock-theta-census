module

public import MockTheta.N25LLocal
import Mathlib.Tactic

/-!
# The prime exponents of `D ≡ 11, 59 (mod 60)` and `P(D) = ∏ (v_p(D) + 1)` modulo `8`

The elementary part of the proof of v235 Lemma P313 (d) (`docs/addendum-v235.md` §4), in terms
of the set `O` of primes with odd exponent in `D` (`n25_kOddPrimes D`, the prime factors of the
squarefree part `D₀`) and `P(D) = ∏_{p ∈ O} (v_p(D) + 1)` (`n25_lPO D`):

* `n25_l_sqdec`: `D = (∏_{p ∈ O} p)·f²`;
* `n25_l_PO_four`: for `D ≡ 11, 59 (mod 60)` not of the form `p^{4a+1}m²` (`n25_kOne`),
  `4 ∣ P(D)` (`O ≠ ∅` as `D` is not a square; for `O = {p}` the exponent is `≡ 3 (mod 4)`);
* `n25_l_PO_eight`: if a prime `≡ ±7, ±17 (mod 60)` has odd exponent, then
  `P(D) ≡ 4 (mod 8)` iff `D₀ = pq` with `v_p(D) ≡ v_q(D) ≡ 1 (mod 4)` and
  `p, q ≡ ±7, ±17 (mod 60)` (`n25_kTCase D`; a single such prime `D₀ = p` is impossible since
  `D₀ ≡ 11, 59 (mod 60)`);
* `n25_l_TCase_O`: in the case `n25_kTCase D` the primes of `O` are split and one is
  `≡ ±7, ±17 (mod 60)`;
* `n25_l_isU_cases`: a fourth root of unity of `ℤ[i]` is `±1` or `±i`;
* `n25_l_arith_np`, `n25_l_arith_pr`: the two final congruences modulo `4`.
-/

@[expose] public section

noncomputable section

namespace MockTheta.N25

open QSeries.Arithmetic.SqrtFifteen Finset

/-- `D = (∏_{p ∈ O} p)·f²` for `D ≠ 0`, `O` the primes with odd exponent. -/
lemma n25_l_sqdec {D : ℕ} (hD : D ≠ 0) :
    ∃ f : ℕ, D = (∏ p ∈ n25_kOddPrimes D, p) * f ^ 2 := by
  obtain ⟨f, d, e, hd⟩ := exists_sq_mul_squarefree D
  have hf : f ≠ 0 := by
    rintro rfl
    exact hD (by simpa using e.symm)
  have e2 : D = d * f ^ 2 := by rw [← e, mul_comm]
  have hO : n25_kOddPrimes D = d.primeFactors := by rw [e2, n25_k_oddPrimes_sqmul hd hf]
  exact ⟨f, by rw [hO, Nat.prod_primeFactors_of_squarefree hd]; exact e2⟩

lemma n25_l_sq_mod4 (f : ℕ) : f ^ 2 % 4 = 0 ∨ f ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt f (show 0 < 4 by norm_num)
  generalize f % 4 = r at h ⊢
  interval_cases r <;> decide

/-- For `D ≡ 11, 59 (mod 60)` some prime has odd exponent. -/
lemma n25_l_O_nonempty {D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) : n25_kOddPrimes D ≠ ∅ := by
  intro h
  obtain ⟨f, hf⟩ := n25_l_sqdec (D := D) (by omega)
  rw [h, prod_empty, one_mul] at hf
  have := n25_l_sq_mod4 f
  omega

lemma n25_l_odd_succ {e : ℕ} (h : Odd e) : 2 ∣ e + 1 := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k + 1, by ring⟩

lemma n25_l_PO_pos (D : ℕ) : 0 < n25_lPO D :=
  prod_pos fun _ _ ↦ Nat.succ_pos _

/-- `4 ∣ P(D)` for `D ≡ 11, 59 (mod 60)` not of the form `p^{4a+1}m²`. -/
theorem n25_l_PO_four {D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) (h1 : ¬ n25_kOne D) :
    4 ∣ n25_lPO D := by
  set O := n25_kOddPrimes D with hO
  rcases Nat.lt_or_ge 1 O.card with hc | hc
  · obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 hc
    obtain ⟨i, hi⟩ := n25_l_odd_succ (n25_l_mem_odd hp).2
    obtain ⟨j, hj⟩ := n25_l_odd_succ (n25_l_mem_odd hq).2
    have hsub : ({p, q} : Finset ℕ) ⊆ O := insert_subset_iff.2 ⟨hp, singleton_subset_iff.2 hq⟩
    have hdvd := prod_dvd_prod_of_subset _ _ (fun r ↦ D.factorization r + 1) hsub
    rw [prod_pair hpq, hi, hj] at hdvd
    exact dvd_trans ⟨i * j, by ring⟩ hdvd
  · have hc' : O.card = 0 ∨ O.card = 1 := by omega
    rcases hc' with hc' | hc'
    · exact absurd (card_eq_zero.1 hc') (n25_l_O_nonempty hD)
    · obtain ⟨p, hp⟩ := card_eq_one.1 hc'
      have hpO : p ∈ O := by rw [hp]; exact mem_singleton_self p
      have ho := (n25_l_mem_odd hpO).2
      have h3 : D.factorization p % 4 ≠ 1 := fun h ↦ h1 (n25_kOne_iff_oddPrimes.2 ⟨p, hp, h⟩)
      rw [n25_lPO, ← hO, hp, prod_singleton]
      obtain ⟨k, hk⟩ := ho
      omega

lemma n25_l_mod8_pair {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    (a + 1) * (b + 1) % 8 = 4 ↔ a % 4 = 1 ∧ b % 4 = 1 := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  have e : (2 * i + 1 + 1) * (2 * j + 1 + 1) = 4 * ((i + 1) * (j + 1)) := by ring
  rw [e]
  have hm := Nat.odd_mul (m := i + 1) (n := j + 1)
  simp only [Nat.odd_iff] at hm
  generalize (i + 1) * (j + 1) = m at hm ⊢
  omega

/-- In the case `n25_kTCase D` the primes with odd exponent are split, and one of them is
`≡ ±7, ±17 (mod 60)`. -/
lemma n25_l_TCase_O {D : ℕ} (hT : n25_kTCase D) :
    (∀ p ∈ n25_kOddPrimes D, chi p ≠ -1) ∧ ∃ p ∈ n25_kOddPrimes D, n25_kNP p := by
  obtain ⟨p, q, hk, hp, hq⟩ := hT
  have hO := n25_kTwo_oddPrimes hk
  refine ⟨fun r hr ↦ ?_, p, by rw [hO]; exact mem_insert_self p {q}, hp⟩
  rw [hO, mem_insert, mem_singleton] at hr
  have hNP : n25_kNP r := by rcases hr with rfl | rfl <;> assumption
  unfold n25_kNP at hNP
  rw [(chi_eq_one_iff r).2 (by omega)]
  norm_num

/-- `P(D) ≡ 4 (mod 8)` iff `n25_kTCase D`, when a prime `≡ ±7, ±17 (mod 60)` has odd exponent
in `D ≡ 11, 59 (mod 60)`. -/
theorem n25_l_PO_eight {D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59)
    (hnp : ∃ p ∈ n25_kOddPrimes D, n25_kNP p) : n25_lPO D % 8 = 4 ↔ n25_kTCase D := by
  have hD0 : D ≠ 0 := by omega
  set O := n25_kOddPrimes D with hO
  constructor
  · intro h8
    have hc3 : O.card ≤ 2 := by
      by_contra hc
      obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := two_lt_card.1 (show 2 < O.card by omega)
      obtain ⟨i, hi⟩ := n25_l_odd_succ (n25_l_mem_odd ha).2
      obtain ⟨j, hj⟩ := n25_l_odd_succ (n25_l_mem_odd hb).2
      obtain ⟨k, hk⟩ := n25_l_odd_succ (n25_l_mem_odd hc').2
      have hsub : ({a, b, c} : Finset ℕ) ⊆ O :=
        insert_subset_iff.2 ⟨ha, insert_subset_iff.2 ⟨hb, singleton_subset_iff.2 hc'⟩⟩
      have hdvd := prod_dvd_prod_of_subset _ _ (fun r ↦ D.factorization r + 1) hsub
      rw [prod_insert (by simp [hab, hac]), prod_pair hbc, hi, hj, hk] at hdvd
      obtain ⟨t, ht⟩ := hdvd
      rw [n25_lPO, ← hO, ht] at h8
      have e : 2 * i * (2 * j * (2 * k)) * t = 8 * (i * j * k * t) := by ring
      rw [e] at h8
      omega
    have hc' : O.card = 0 ∨ O.card = 1 ∨ O.card = 2 := by omega
    rcases hc' with hc' | hc' | hc'
    · exact absurd (card_eq_zero.1 hc') (n25_l_O_nonempty hD)
    · exfalso
      obtain ⟨p, hp⟩ := card_eq_one.1 hc'
      obtain ⟨r, hr, hnr⟩ := hnp
      rw [hp, mem_singleton] at hr
      subst hr
      obtain ⟨f, hf⟩ := n25_l_sqdec hD0
      rw [← hO, hp, prod_singleton] at hf
      have := n25_k_part_mod60 hf hD
      unfold n25_kNP at hnr
      omega
    · obtain ⟨p, q, hpq, hpq'⟩ := card_eq_two.1 hc'
      have hpO : p ∈ O := by rw [hpq']; exact mem_insert_self p {q}
      have hqO : q ∈ O := by rw [hpq']; simp
      obtain ⟨hpD, hpo⟩ := n25_l_mem_odd hpO
      obtain ⟨hqD, hqo⟩ := n25_l_mem_odd hqO
      rw [n25_lPO, ← hO, hpq', prod_pair hpq] at h8
      obtain ⟨hp4, hq4⟩ := (n25_l_mod8_pair hpo hqo).1 h8
      obtain ⟨f, hf⟩ := n25_l_sqdec hD0
      rw [← hO, hpq', prod_pair hpq] at hf
      have hk : n25_kTwo D p q := ⟨Nat.prime_of_mem_primeFactors hpD,
        Nat.prime_of_mem_primeFactors hqD, hpq, ⟨f, hf⟩, hp4, hq4⟩
      have hNP := n25_kTwo_NP_iff hk hD
      obtain ⟨r, hr, hnr⟩ := hnp
      rw [hpq', mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact ⟨r, q, hk, hnr, hNP.1 hnr⟩
      · exact ⟨p, r, hk, hNP.2 hnr, hnr⟩
  · rintro ⟨p, q, hk, -, -⟩
    have hOpq := n25_kTwo_oddPrimes hk
    rw [n25_lPO, hOpq, prod_pair hk.2.2.1]
    have hpO : p ∈ n25_kOddPrimes D := by rw [hOpq]; exact mem_insert_self p {q}
    have hqO : q ∈ n25_kOddPrimes D := by rw [hOpq]; simp
    exact (n25_l_mod8_pair (n25_l_mem_odd hpO).2 (n25_l_mem_odd hqO).2).2
      ⟨hk.2.2.2.2.1, hk.2.2.2.2.2⟩

/-- A fourth root of unity of `ℤ[i]` is `±1` or `±i`. -/
lemma n25_l_isU_cases {u : ℂ} (hu : n25_lIsU u) :
    u = 1 ∨ u = -1 ∨ u = Complex.I ∨ u = -Complex.I := by
  obtain ⟨⟨x, y⟩, hg, rfl⟩ := hu
  have hn := congrArg Zsqrtd.norm hg
  rw [show (⟨x, y⟩ : GaussianInt) ^ 4 = ⟨x, y⟩ * ⟨x, y⟩ * ⟨x, y⟩ * ⟨x, y⟩ by ring,
    Zsqrtd.norm_mul, Zsqrtd.norm_mul, Zsqrtd.norm_mul, Zsqrtd.norm_one, Zsqrtd.norm_def] at hn
  simp only at hn
  have h0 : 0 ≤ x * x - -1 * y * y := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
  have h1 : x * x - -1 * y * y = 1 := by
    set n := x * x - -1 * y * y
    have hle : n ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ n * n := by nlinarith
      have h3 : 16 ≤ n * n * (n * n) := by nlinarith
      linarith [show n * n * n * n = n * n * (n * n) by ring]
    interval_cases n <;> simp_all
  have hx1 : x ≤ 1 := by nlinarith [mul_self_nonneg y]
  have hx2 : -1 ≤ x := by nlinarith [mul_self_nonneg y]
  have hy1 : y ≤ 1 := by nlinarith [mul_self_nonneg x]
  have hy2 : -1 ≤ y := by nlinarith [mul_self_nonneg x]
  rw [GaussianInt.toComplex_def']
  interval_cases x <;> interval_cases y <;> simp_all

/-- Case of a non-principal split prime with odd exponent: `4A = P·a`, `a` odd, `4 ∣ P`. -/
lemma n25_l_arith_np {A P a : ℕ} (h : 4 * A = P * a) (ha : Odd a) (h4 : 4 ∣ P) :
    (P % 8 = 4 → 2 * (A : ℤ) ≡ 2 [ZMOD 4]) ∧ (P % 8 ≠ 4 → 2 * (A : ℤ) ≡ 0 [ZMOD 4]) := by
  obtain ⟨k, rfl⟩ := h4
  have hA : A = k * a := by
    rw [mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h
  have hm := Nat.odd_mul (m := k) (n := a)
  simp only [Nat.odd_iff] at hm ha
  subst hA
  generalize k * a = m at hm ⊢
  unfold Int.ModEq
  push_cast
  constructor <;> intro hk <;> omega

/-- Case of principal primes only: `2(A + B) = P·a`, `2(A − B) = ±P·b`, `a`, `b` odd,
`4 ∣ P` give `2A ≡ 0 (mod 4)`. -/
lemma n25_l_arith_pr {A B P a b : ℕ} {s : ℤ} (hR : 2 * (A + B) = P * a)
    (hS : 2 * ((A : ℤ) - B) = ((P * b : ℕ) : ℤ) * s) (hs : s = 1 ∨ s = -1) (ha : Odd a)
    (hb : Odd b) (h4 : 4 ∣ P) : 2 * (A : ℤ) ≡ 0 [ZMOD 4] := by
  obtain ⟨k, rfl⟩ := h4
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  have hR' : 2 * ((A : ℤ) + B) = 4 * k * (2 * i + 1) := by exact_mod_cast hR
  push_cast at hS
  unfold Int.ModEq
  rcases hs with rfl | rfl
  · have h4A : 4 * (A : ℤ) = 4 * (2 * (k * (i + j + 1))) := by linear_combination hR' + hS
    have := mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h4A
    rw [this]
    generalize k * (i + j + 1) = m
    omega
  · have h4A : 4 * (A : ℤ) = 4 * (2 * (k * (i - j))) := by linear_combination hR' + hS
    have := mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h4A
    rw [this]
    generalize (k : ℤ) * (i - j) = m
    omega

end MockTheta.N25
