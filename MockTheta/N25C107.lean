module

public import MockTheta.N25T264
public import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic

/-!
# v245 Corollary 107: vanishing of the coefficients of `φ₁₀`, `ψ₁₀` modulo 4

`docs/addendum-v245.md` §2, for a coefficient sequence `c` with
`(θ₄ · Σ c(n)qⁿ)[n] = n25_cone5 (M n)`, `M(n) = 5n + 1` or `M(n) = 5n − 1` (as in
`MockTheta.N25T264`), given `n25_HypNeg5`:

* `n25_c107_core`: `c(n) ≡ 0 (mod 4)` if the odd part of `M(n)` has a prime with odd exponent
  and is not `q^{4e+1}k²` with `q ≡ 3 (mod 4)`, `q ∤ k`, in terms of the exponents;
* `n25_c107_count`: there are `p − 1` residues `r` modulo `p²` with `p ∥ M(r)` (`p ≠ 5` prime);
* `n25_c107`: v245 Corollary 107.
-/

@[expose] public section

open Finset

namespace MockTheta.N25

/-! ## The exponents of `q^{4e+1}k²` -/

lemma n25_c107_fact (q e k p : ℕ) (hq : q.Prime) (hk : ¬ q ∣ k) (hk0 : k ≠ 0) :
    (q ^ (4 * e + 1) * k ^ 2).factorization p =
      (if p = q then 4 * e + 1 else 0) + 2 * k.factorization p ∧ k.factorization q = 0 := by
  refine ⟨?_, Nat.factorization_eq_zero_of_not_dvd hk⟩
  rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hk0),
    Nat.factorization_pow, Nat.factorization_pow, hq.factorization]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · ring

/-- `c(n) ≡ 0 (mod 4)` if some prime has odd exponent in `M_odd`, and for every prime
`q ≡ 3 (mod 4)` with exponent `≡ 1 (mod 4)` there is another prime with odd exponent. -/
lemma n25_c107_core (hneg : n25_HypNeg5) (c : ℕ → ℤ) (M : ℕ → ℕ)
    (hM : (∀ n, M n = 5 * n + 1) ∨ (∀ n, M n = 5 * n - 1))
    (hconv : ∀ n, n25_conv n25_θ4c c n = n25_cone5 (M n)) (n : ℕ) (hn : 0 < M n)
    (p : ℕ) (hp : p.Prime) (hodd : Odd ((n25_oddPart (M n)).factorization p))
    (hne : ∀ q : ℕ, q.Prime → q % 4 = 3 → (n25_oddPart (M n)).factorization q % 4 = 1 →
      ∃ r : ℕ, r.Prime ∧ r ≠ q ∧ Odd ((n25_oddPart (M n)).factorization r)) :
    c n ≡ 0 [ZMOD 4] := by
  have hsq : ¬ IsSquare (M n) := fun h ↦ by
    have h1 := ((n25_b_sq_iff (M n)).1 h).2
    rw [Nat.isSquare_iff_even_factorization] at h1
    exact Nat.not_even_iff_odd.2 hodd (h1 p hp)
  refine ((n25_t264 hneg c M hM hconv n hn).2 hsq).2.2 ?_
  rintro ⟨q, e, k, hq, hq4, hk, hform⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := (n25_b_oddPart_spec (M n) hn).2
    rw [hform] at this
    simp at this
  have hfq := n25_c107_fact q e k q hq hk hk0
  obtain ⟨r, hr, hrq, hrodd⟩ := hne q hq hq4 (by
    rw [hform, hfq.1, hfq.2, ite_eq_left rfl]; omega)
  rw [hform, (n25_c107_fact q e k r hq hk hk0).1, ite_eq_right hrq, Nat.odd_iff] at hrodd
  omega

/-- The exponent of an odd prime in the odd part. -/
lemma n25_c107_fact_odd (N p : ℕ) (hp2 : p ≠ 2) :
    (n25_oddPart N).factorization p = N.factorization p := by
  rw [n25_oddPart, Nat.factorization_ordCompl, Finsupp.erase_ne hp2]

/-! ## The progressions -/

/-- For `d` prime to `5`, there are `t` numbers `r < dt` with `d ∣ 5r + b`. -/
lemma n25_c107_count_aux (d : ℕ) (hd0 : 0 < d) (hd : Nat.Coprime 5 d) (b : ℤ) (t : ℕ) :
    ((range (d * t)).filter fun r : ℕ ↦ (d : ℤ) ∣ 5 * (r : ℤ) + b).card = t := by
  have hco : IsCoprime (5 : ℤ) (d : ℤ) := by
    have := Nat.isCoprime_iff_coprime.2 hd
    exact_mod_cast this
  obtain ⟨u, v, huv⟩ := hco
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ, (d : ℤ) ∣ 5 * (r₀ : ℤ) + b := by
    refine ⟨((-b * u) % d).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    have h := Int.emod_add_mul_ediv (-b * u) d
    exact ⟨b * v - 5 * ((-b * u) / d), by linear_combination 5 * h - b * huv⟩
  have hiff : ∀ r : ℕ, (d : ℤ) ∣ 5 * (r : ℤ) + b ↔ r ≡ r₀ [MOD d] := by
    intro r
    rw [Nat.modEq_iff_dvd]
    constructor
    · intro h
      have h2 : (d : ℤ) ∣ 5 * ((r₀ : ℤ) - r) := by
        have := dvd_sub hr₀ h
        rwa [show 5 * (r₀ : ℤ) + b - (5 * (r : ℤ) + b) = 5 * ((r₀ : ℤ) - r) by ring] at this
      exact (IsCoprime.symm ⟨u, v, huv⟩).dvd_of_dvd_mul_left h2
    · intro h
      have := dvd_sub hr₀ (dvd_mul_of_dvd_right h 5)
      rwa [show 5 * (r₀ : ℤ) + b - 5 * ((r₀ : ℤ) - r) = 5 * (r : ℤ) + b by ring] at this
  simp only [hiff]
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hd0]
  simp [Nat.mul_div_cancel_left _ hd0]

/-- `p ∥ M(r)` in terms of `5r ± 1 ∈ ℤ`. -/
lemma n25_c107_int (M : ℕ → ℕ) (ε : ℤ)
    (hM : (ε = 1 ∧ ∀ n, M n = 5 * n + 1) ∨ (ε = -1 ∧ ∀ n, M n = 5 * n - 1)) (d r : ℕ)
    (hr : M r ≠ 0) : d ∣ M r ↔ (d : ℤ) ∣ 5 * (r : ℤ) + ε := by
  rw [← Int.natCast_dvd_natCast]
  rcases hM with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [h r]; push_cast; rfl
  · rw [h r] at hr ⊢
    rw [show ((5 * r - 1 : ℕ) : ℤ) = 5 * (r : ℤ) + -1 by omega]

/-- There are `p − 1` residues `r` modulo `p²` with `p ∥ M(r)`, for a prime `p ≠ 5`. -/
lemma n25_c107_count (M : ℕ → ℕ) (hM : (∀ n, M n = 5 * n + 1) ∨ (∀ n, M n = 5 * n - 1))
    (p : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) :
    ((range (p ^ 2)).filter fun r ↦ p ∣ M r ∧ ¬ p ^ 2 ∣ M r).card = p - 1 := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℤ, (ε = 1 ∧ ∀ n, M n = 5 * n + 1) ∨ (ε = -1 ∧ ∀ n, M n = 5 * n - 1) := by
    rcases hM with h | h
    · exact ⟨1, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨-1, Or.inr ⟨rfl, h⟩⟩
  have hco : Nat.Coprime 5 p := (Nat.coprime_primes (by norm_num) hp).2 (Ne.symm hp5)
  have hp1 := hp.one_lt
  have hunit : ¬ (p : ℤ) ∣ 5 * ((0 : ℕ) : ℤ) + ε := by
    intro h
    have h1 : (p : ℤ) ∣ 1 := by
      rcases hε with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · simpa using h
      · simpa using h
    have := Int.le_of_dvd one_pos h1
    omega
  have e : ((range (p ^ 2)).filter fun r ↦ p ∣ M r ∧ ¬ p ^ 2 ∣ M r) =
      (range (p * p)).filter fun r : ℕ ↦ (p : ℤ) ∣ 5 * (r : ℤ) + ε ∧
        ¬ ((p * p : ℕ) : ℤ) ∣ 5 * (r : ℤ) + ε := by
    rw [sq]
    refine filter_congr fun r _ ↦ ?_
    by_cases hr : M r = 0
    · have hr0 : r = 0 := by
        rcases hM with h | h <;> rw [h] at hr <;> omega
      rw [hr]
      subst hr0
      simp only [dvd_zero, not_true_eq_false, and_false, false_iff, not_and, not_not]
      exact fun h ↦ absurd h hunit
    · rw [n25_c107_int M ε hε p r hr, n25_c107_int M ε hε (p * p) r hr]
  have c1 := n25_c107_count_aux p hp.pos hco ε p
  have c2 := n25_c107_count_aux (p * p) (Nat.mul_pos hp.pos hp.pos)
    (Nat.Coprime.mul_right hco hco) ε 1
  rw [mul_one] at c2
  have c3 := card_filter_add_card_filter_not
    (s := (range (p * p)).filter fun r : ℕ ↦ (p : ℤ) ∣ 5 * (r : ℤ) + ε)
    (fun r : ℕ ↦ ((p * p : ℕ) : ℤ) ∣ 5 * (r : ℤ) + ε)
  rw [filter_filter, filter_filter, c1] at c3
  have e2 : ((range (p * p)).filter fun r : ℕ ↦ (p : ℤ) ∣ 5 * (r : ℤ) + ε ∧
      ((p * p : ℕ) : ℤ) ∣ 5 * (r : ℤ) + ε) =
      (range (p * p)).filter fun r : ℕ ↦ ((p * p : ℕ) : ℤ) ∣ 5 * (r : ℤ) + ε := by
    refine filter_congr fun r _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    exact dvd_trans ⟨(p : ℤ), by push_cast; ring⟩ h
  rw [e2, c2] at c3
  rw [e]
  omega

/-! ## Corollary 107 -/

/-- **v245 Corollary 107** for a coefficient sequence `c` with
`(θ₄ · Σ c(n)qⁿ)[n] = n25_cone5 (M n)`, `M(n) = 5n + 1` or `M(n) = 5n − 1`.

1. For a prime `p ≡ 1 (mod 4)` and `p ∥ M(n)`: `c(n) ≡ 0 (mod 4)`; if `p ∥ M(r)`, then
   `p ∥ M(p²k + r)` and `c(p²k + r) ≡ 0 (mod 4)` for all `k`, and for `p ≠ 5` there are `p − 1`
   such residues `r` modulo `p²`.
2. For a prime `p ≡ 3 (mod 4)` and `p³ ∥ M(n)`: `c(n) ≡ 0 (mod 4)`; and `c(n) ≡ 0 (mod 4)` if
   the odd part of `M(n)` has two distinct prime factors with odd exponent.

Scope: for an abstract sequence `c : ℕ → ℤ` and `M : ℕ → ℕ` with the convolution identity of
v245 Lemma P332 as hypothesis `hconv` (the text's cases are `(n25_cφ, 5n + 1)` and
`(n25_cψ, 5n − 1)`; `M 0 = 0` for the truncated `5n − 1` satisfies none of the divisibility
hypotheses). `p^j ∥ M` is `p^j ∣ M ∧ ¬ p^{j+1} ∣ M`; the exponents in the last clause are
`Nat.factorization`. The condition `p ≠ 5` of the text is not needed in the congruences (`5 ∤ M`)
and is used only in the count of the progressions. The count of the representations by
`s² + 5k²` is the hypothesis `n25_HypNeg5` (through `n25_t264`).

The tagged instance for `φ₁₀`, `ψ₁₀` without hypotheses is `n25_corollary107` (`N25Main`). -/
theorem n25_c107 (hneg : n25_HypNeg5) (c : ℕ → ℤ) (M : ℕ → ℕ)
    (hM : (∀ n, M n = 5 * n + 1) ∨ (∀ n, M n = 5 * n - 1))
    (hconv : ∀ n, n25_conv n25_θ4c c n = n25_cone5 (M n)) :
    (∀ p : ℕ, p.Prime → p % 4 = 1 →
      (∀ n, p ∣ M n → ¬ p ^ 2 ∣ M n → c n ≡ 0 [ZMOD 4]) ∧
      (∀ r, p ∣ M r → ¬ p ^ 2 ∣ M r → ∀ k, p ∣ M (p ^ 2 * k + r) ∧
        ¬ p ^ 2 ∣ M (p ^ 2 * k + r) ∧ c (p ^ 2 * k + r) ≡ 0 [ZMOD 4]) ∧
      (p ≠ 5 → ((range (p ^ 2)).filter fun r ↦ p ∣ M r ∧ ¬ p ^ 2 ∣ M r).card = p - 1)) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ∀ n, p ^ 3 ∣ M n → ¬ p ^ 4 ∣ M n → c n ≡ 0 [ZMOD 4]) ∧
    (∀ n, ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      Odd ((n25_oddPart (M n)).factorization p) → Odd ((n25_oddPart (M n)).factorization q) →
      c n ≡ 0 [ZMOD 4]) := by
  have h1 : ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ n, p ∣ M n → ¬ p ^ 2 ∣ M n → c n ≡ 0 [ZMOD 4] := by
    intro p hp hp4 n hd hnd
    have hn : M n ≠ 0 := by rintro h; rw [h] at hnd; simp at hnd
    have hf : (n25_oddPart (M n)).factorization p = 1 := by
      rw [n25_c107_fact_odd _ _ (by omega)]
      rw [← pow_one p, hp.pow_dvd_iff_le_factorization hn] at hd
      rw [hp.pow_dvd_iff_le_factorization hn] at hnd
      omega
    refine n25_c107_core hneg c M hM hconv n (Nat.pos_of_ne_zero hn) p hp (by rw [hf]; decide)
      fun q _ hq4 _ ↦ ⟨p, hp, by rintro rfl; omega, by rw [hf]; decide⟩
  refine ⟨fun p hp hp4 ↦ ⟨h1 p hp hp4, ?_, n25_c107_count M hM p hp⟩, ?_, ?_⟩
  · intro r hd hnd k
    have hr : M r ≠ 0 := by rintro h; rw [h] at hnd; simp at hnd
    have e : M (p ^ 2 * k + r) = p ^ 2 * (5 * k) + M r := by
      rcases hM with h | h <;> rw [h] at hr ⊢ <;> rw [h]
      · ring
      · have : 0 < r := by omega
        have h2 : 5 * (p ^ 2 * k + r) = p ^ 2 * (5 * k) + 5 * r := by ring
        omega
    have hd' : p ∣ M (p ^ 2 * k + r) := by
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self p two_ne_zero) _) hd
    have hnd' : ¬ p ^ 2 ∣ M (p ^ 2 * k + r) := by
      rw [e, Nat.dvd_add_right (dvd_mul_right _ _)]
      exact hnd
    exact ⟨hd', hnd', h1 p hp hp4 _ hd' hnd'⟩
  · intro p hp hp4 n hd hnd
    have hn : M n ≠ 0 := by rintro h; rw [h] at hnd; simp at hnd
    have hf : (n25_oddPart (M n)).factorization p = 3 := by
      rw [n25_c107_fact_odd _ _ (by omega)]
      rw [hp.pow_dvd_iff_le_factorization hn] at hd hnd
      omega
    refine n25_c107_core hneg c M hM hconv n (Nat.pos_of_ne_zero hn) p hp (by rw [hf]; decide)
      fun q _ _ hq1 ↦ ⟨p, hp, by rintro rfl; omega, by rw [hf]; decide⟩
  · intro n p q hp hq hpq hop hoq
    have hn : 0 < M n := by
      rcases Nat.eq_zero_or_pos (M n) with h | h
      · rw [h] at hop; simp [n25_oddPart] at hop
      · exact h
    refine n25_c107_core hneg c M hM hconv n hn p hp hop fun r _ _ _ ↦ ?_
    by_cases h : p = r
    · exact ⟨q, hq, fun h' ↦ hpq (h.trans h'.symm), hoq⟩
    · exact ⟨p, hp, h, hop⟩

end MockTheta.N25
