module

public import MockTheta.N25T263
public import MockTheta.N25P311
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-!
# v235 Theorem 246, part 2: the even coefficients of `ψ₀`, `ψ₁`, `f₀`, `f₁` modulo 4

`docs/addendum-v235.md` §5 (repeated in `docs/addendum-v244.md`, Corollary 106 (2)). Let
`D = 60n − 1` and `c(n) = c(ψ₀; n)` (`n ≥ 1`; also `c(f₀; n)` for odd `n`), or `D = 60n + 11`
and `c(n) = c(ψ₁; n)` (`n ≥ 0`; also `c(f₁; n)` for even `n`), and write `D = D₀f²` with `D₀`
squarefree. If `D` is not `D₀ = p` prime with `v_p(D) ≡ 1 (mod 4)`, then `c(n)` is even, and
`c(n) ≡ 2 (mod 4)` iff `D₀ = pq` with `v_p(D) ≡ v_q(D) ≡ 1 (mod 4)` and either
`p, q ≡ ±7, ±17 (mod 60)`, `(p/q) = +1`, or `p, q ≢ ±7, ±17 (mod 60)`, `(p/q) = −1`
(`n25_k_theorem246_2`).

This file is the arithmetic bookkeeping of the proof in the text; the three inputs are named:

* `n25_HypP330` (v244 Lemma P330), through v244 Theorem 263 (`n25_theorem263`):
  `c(n) ≡ H(D) + T(D) (mod 4)` with `T(D) = 2A₀(D)` resp. `2B₁(D)`;
* `n25_kHypT`: the statement of v235 Lemma P313 (d), `T(D)` modulo `4`;
* `n25_kHypH`: `H(D)` modulo `4` for `D ≡ 11, 59 (mod 60)` (Hurwitz–Dirichlet formula, genus
  theory and Rédei's theorem, as in the proof of Theorem 246).

Encodings (`D = D₀f²`, `D₀` squarefree; such a `D₀` is unique, `n25_k_sqfree_unique`):

* `n25_kOddPrimes D`: the primes with odd exponent in `D`, i.e. the prime factors of `D₀`
  (`n25_k_oddPrimes_sqmul`); `n25_kω D = ω(D₀)`;
* `n25_kOne D`: `D₀ = p` is prime and `v_p(D) ≡ 1 (mod 4)`; equivalently `D = p^{4a+1}m²` with
  `p ∤ m` (`n25_kOne_iff_pow`), or: `p` is the only prime with odd exponent, and this exponent
  is `≡ 1 (mod 4)` (`n25_kOne_iff_oddPrimes`);
* `n25_kTwo D p q`: `D₀ = pq` with primes `p ≠ q` and `v_p(D) ≡ v_q(D) ≡ 1 (mod 4)`;
  equivalently `D = p^{4a+1}q^{4b+1}m²` with `p, q ∤ m` (`n25_kTwo_iff_pow`); the pair is unique
  up to order (`n25_kTwo_unique`);
* `n25_kNP p`: `p ≡ ±7, ±17 (mod 60)`;
* `n25_kTCase D`, `n25_kHCase D`: the cases in which `T(D) ≡ 2`, resp. `H(D) ≡ 2 (mod 4)`;
  `n25_kCond D`: the condition of Theorem 246 (2) for `c(n) ≡ 2 (mod 4)`; for
  `D ≡ 11, 59 (mod 60)` it holds iff exactly one of the two cases does (`n25_kCond_iff`);
* `n25_kLaw246 c D`: the statement of Theorem 246 (2) for one coefficient `c` and one `D`.

`n25_k_t246_point`, `n25_k_t246_abstract`: the theorem for any `c` with
`c ≡ H(D) + T(D) (mod 4)`. Part 1 of Theorem 246 is not needed for part 2: that `c(n)` is even
follows from the congruence, since `H(D)` is even in all cases outside part 1.
-/

@[expose] public section

open Finset PowerSeries
open scoped NumberTheorySymbols

namespace MockTheta.N25

/-! ## The squarefree part: the primes with odd exponent -/

/-- The primes with odd exponent in `D`. For `D = D₀f² ≠ 0` with `D₀` squarefree these are the
prime factors of `D₀` (`n25_k_oddPrimes_sqmul`). -/
def n25_kOddPrimes (D : ℕ) : Finset ℕ := D.primeFactors.filter fun p ↦ Odd (D.factorization p)

/-- `ω(D₀)`: the number of primes with odd exponent in `D` (`n25_kω_sqmul`). -/
def n25_kω (D : ℕ) : ℕ := (n25_kOddPrimes D).card

lemma n25_k_mem_oddPrimes {D p : ℕ} :
    p ∈ n25_kOddPrimes D ↔ p.Prime ∧ Odd (D.factorization p) := by
  simp only [n25_kOddPrimes, mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, -, -⟩, ho⟩
    exact ⟨hp, ho⟩
  · rintro ⟨hp, ho⟩
    have h0 : D.factorization p ≠ 0 := by
      intro h
      rw [h] at ho
      exact absurd ho (by decide)
    have hD : D ≠ 0 := by
      rintro rfl
      simp at h0
    exact ⟨⟨hp, Nat.dvd_of_factorization_pos h0, hD⟩, ho⟩

lemma n25_k_fact_sqmul {d f : ℕ} (hd : d ≠ 0) (hf : f ≠ 0) (p : ℕ) :
    (d * f ^ 2).factorization p = d.factorization p + 2 * f.factorization p := by
  rw [Nat.factorization_mul hd (pow_ne_zero 2 hf), Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul]

/-- For squarefree `d` and `f ≠ 0`, the primes with odd exponent in `df²` are the prime
factors of `d`. -/
lemma n25_k_oddPrimes_sqmul {d f : ℕ} (hd : Squarefree d) (hf : f ≠ 0) :
    n25_kOddPrimes (d * f ^ 2) = d.primeFactors := by
  ext p
  rw [n25_k_mem_oddPrimes, n25_k_fact_sqmul hd.ne_zero hf, Nat.mem_primeFactors]
  have h1 := hd.natFactorization_le_one p
  constructor
  · rintro ⟨hp, ho⟩
    refine ⟨hp, ?_, hd.ne_zero⟩
    by_contra hnd
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, Nat.odd_iff] at ho
    omega
  · rintro ⟨hp, hpd, -⟩
    have h2 := (hp.dvd_iff_one_le_factorization hd.ne_zero).mp hpd
    exact ⟨hp, by rw [Nat.odd_iff]; omega⟩

/-- `ω(D₀)` for `D = D₀f²`. -/
lemma n25_kω_sqmul {d f : ℕ} (hd : Squarefree d) (hf : f ≠ 0) :
    n25_kω (d * f ^ 2) = d.primeFactors.card := by
  rw [n25_kω, n25_k_oddPrimes_sqmul hd hf]

/-- The squarefree part is unique: `df² = eg² ≠ 0` with `d`, `e` squarefree forces `d = e`. -/
lemma n25_k_sqfree_unique {d e f g : ℕ} (hd : Squarefree d) (he : Squarefree e) (hf : f ≠ 0)
    (hg : g ≠ 0) (h : d * f ^ 2 = e * g ^ 2) : d = e := by
  have key := n25_k_oddPrimes_sqmul hd hf
  rw [h, n25_k_oddPrimes_sqmul he hg] at key
  calc d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd).symm
    _ = ∏ p ∈ e.primeFactors, p := by rw [key]
    _ = e := Nat.prod_primeFactors_of_squarefree he

lemma n25_k_fact_one {D p : ℕ} (hp : p.Prime) (hpD : p ∣ D) (hp2 : ¬ p ^ 2 ∣ D) :
    D.factorization p = 1 := by
  have hD : D ≠ 0 := by
    rintro rfl
    exact hp2 (dvd_zero _)
  have h1 := (hp.dvd_iff_one_le_factorization hD).mp hpD
  have h2 := mt (hp.pow_dvd_iff_le_factorization hD).mpr hp2
  omega

lemma n25_k_fact_pq {p q i j m : ℕ} (hp : p.Prime) (hq : q.Prime) (hm : m ≠ 0) (r : ℕ) :
    (p ^ i * q ^ j * m ^ 2).factorization r =
      (if r = p then i else 0) + (if r = q then j else 0) + 2 * m.factorization r := by
  rw [n25_k_fact_sqmul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)) hm,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    hp.factorization_pow, hq.factorization_pow, Finsupp.add_apply, Finsupp.single_apply,
    Finsupp.single_apply]
  simp only [eq_comm]

/-! ## The two shapes of `D₀` -/

/-- `D = D₀f²` with `D₀ = p` prime and `v_p(D) ≡ 1 (mod 4)`. Equivalently `D = p^{4a+1}m²` with
`p` prime, `p ∤ m` (`n25_kOne_iff_pow`). -/
def n25_kOne (D : ℕ) : Prop :=
  ∃ p f : ℕ, p.Prime ∧ D = p * f ^ 2 ∧ D.factorization p % 4 = 1

/-- `D = D₀f²` with `D₀ = pq`, `p ≠ q` primes, and `v_p(D) ≡ v_q(D) ≡ 1 (mod 4)`. Equivalently
`D = p^{4a+1}q^{4b+1}m²` with `p, q ∤ m` (`n25_kTwo_iff_pow`). -/
def n25_kTwo (D p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ≠ q ∧ (∃ f : ℕ, D = p * q * f ^ 2) ∧
    D.factorization p % 4 = 1 ∧ D.factorization q % 4 = 1

/-- `p ≡ ±7, ±17 (mod 60)` (the primes that split in `ℚ(√15)` into non-principal ideals). -/
def n25_kNP (p : ℕ) : Prop := p % 60 = 7 ∨ p % 60 = 17 ∨ p % 60 = 43 ∨ p % 60 = 53

lemma n25_kOne_ne_zero {D : ℕ} (h : n25_kOne D) : D ≠ 0 := by
  obtain ⟨p, f, -, -, hv⟩ := h
  rintro rfl
  simp at hv

/-- For `D = pf² ≠ 0`, `p` is the only prime with odd exponent in `D`. -/
lemma n25_k_oddPrimes_prime {D p f : ℕ} (hp : p.Prime) (e : D = p * f ^ 2) (hD : D ≠ 0) :
    n25_kOddPrimes D = {p} := by
  have hf : f ≠ 0 := by
    rintro rfl
    exact hD (by simpa using e)
  rw [e, n25_k_oddPrimes_sqmul hp.prime.squarefree hf, hp.primeFactors]

lemma n25_kOne_oddPrimes {D : ℕ} (h : n25_kOne D) :
    ∃ p : ℕ, n25_kOddPrimes D = {p} ∧ D.factorization p % 4 = 1 := by
  have hD := n25_kOne_ne_zero h
  obtain ⟨p, f, hp, e, hv⟩ := h
  exact ⟨p, n25_k_oddPrimes_prime hp e hD, hv⟩

/-- `n25_kOne D` iff exactly one prime has odd exponent in `D`, and this exponent is
`≡ 1 (mod 4)`. -/
lemma n25_kOne_iff_oddPrimes {D : ℕ} :
    n25_kOne D ↔ ∃ p : ℕ, n25_kOddPrimes D = {p} ∧ D.factorization p % 4 = 1 := by
  refine ⟨n25_kOne_oddPrimes, ?_⟩
  rintro ⟨p, h, hv⟩
  obtain ⟨f, d, e, hd⟩ := exists_sq_mul_squarefree D
  have hD : D ≠ 0 := by
    rintro rfl
    simp at hv
  have hf : f ≠ 0 := by
    rintro rfl
    exact hD (by simpa using e.symm)
  have e2 : D = d * f ^ 2 := by rw [← e, mul_comm]
  have hp : p.Prime := (n25_k_mem_oddPrimes.mp (by rw [h]; exact mem_singleton_self p)).1
  have hdp : d.primeFactors = {p} := by rw [← n25_k_oddPrimes_sqmul hd hf, ← e2, h]
  have hdp2 : d = p := by rw [← Nat.prod_primeFactors_of_squarefree hd, hdp, prod_singleton]
  exact ⟨p, f, hp, by rw [e2, hdp2], hv⟩

/-- `n25_kOne D` iff `D = p^{4a+1}m²` with `p` prime and `p ∤ m` (the form of v235 Lemmas
P312 (c), P313 (d)). -/
lemma n25_kOne_iff_pow {D : ℕ} :
    n25_kOne D ↔ ∃ p a m : ℕ, p.Prime ∧ ¬ p ∣ m ∧ D = p ^ (4 * a + 1) * m ^ 2 := by
  constructor
  · intro h
    have hD := n25_kOne_ne_zero h
    obtain ⟨p, f, hp, e, hv⟩ := h
    have hf : f ≠ 0 := by
      rintro rfl
      exact hD (by simpa using e)
    obtain ⟨i, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hf p hp.ne_one
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hf
    have e2 : D = p ^ (2 * i + 1) * p ^ 0 * m ^ 2 := by rw [e]; ring
    rw [e2, n25_k_fact_pq hp hp hm0, Nat.factorization_eq_zero_of_not_dvd hm] at hv
    simp only [ite_true] at hv
    refine ⟨p, i / 2, m, hp, hm, ?_⟩
    rw [e2, show 4 * (i / 2) + 1 = 2 * i + 1 by omega]
    ring
  · rintro ⟨p, a, m, hp, hm, e⟩
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hm (dvd_zero _)
    refine ⟨p, p ^ (2 * a) * m, hp, by rw [e]; ring, ?_⟩
    have e2 : D = p ^ (4 * a + 1) * p ^ 0 * m ^ 2 := by rw [e]; ring
    rw [e2, n25_k_fact_pq hp hp hm0, Nat.factorization_eq_zero_of_not_dvd hm]
    simp only [ite_true]
    omega

lemma n25_kTwo_symm {D p q : ℕ} (h : n25_kTwo D p q) : n25_kTwo D q p := by
  obtain ⟨hp, hq, hne, ⟨f, e⟩, hvp, hvq⟩ := h
  exact ⟨hq, hp, hne.symm, ⟨f, by rw [e, mul_comm q p]⟩, hvq, hvp⟩

lemma n25_kTwo_ne_zero {D p q : ℕ} (h : n25_kTwo D p q) : D ≠ 0 := by
  obtain ⟨-, -, -, -, hv, -⟩ := h
  rintro rfl
  simp at hv

/-- For `D₀ = pq` the primes with odd exponent in `D` are `p` and `q`. -/
lemma n25_kTwo_oddPrimes {D p q : ℕ} (h : n25_kTwo D p q) : n25_kOddPrimes D = {p, q} := by
  have hD := n25_kTwo_ne_zero h
  obtain ⟨hp, hq, hne, ⟨f, e⟩, -, -⟩ := h
  have hf : f ≠ 0 := by
    rintro rfl
    exact hD (by simpa using e)
  have hsq : Squarefree (p * q) := Nat.squarefree_mul_iff.mpr
    ⟨(Nat.coprime_primes hp hq).mpr hne, hp.prime.squarefree, hq.prime.squarefree⟩
  rw [e, n25_k_oddPrimes_sqmul hsq hf, Nat.primeFactors_mul hp.ne_zero hq.ne_zero,
    hp.primeFactors, hq.primeFactors]
  exact (insert_eq p {q}).symm

lemma n25_kTwo_mem {D p q r : ℕ} (h : n25_kTwo D p q) (hr : r.Prime)
    (ho : Odd (D.factorization r)) : r = p ∨ r = q := by
  have hmem : r ∈ n25_kOddPrimes D := n25_k_mem_oddPrimes.mpr ⟨hr, ho⟩
  rw [n25_kTwo_oddPrimes h] at hmem
  simpa using hmem

/-- The pair `{p, q}` with `D₀ = pq` is unique. -/
lemma n25_kTwo_unique {D p q p' q' : ℕ} (h : n25_kTwo D p q) (h' : n25_kTwo D p' q') :
    p' = p ∧ q' = q ∨ p' = q ∧ q' = p := by
  have hne' := h'.2.2.1
  have h1 := n25_kTwo_mem h h'.1 (by rw [Nat.odd_iff]; have := h'.2.2.2.2.1; omega)
  have h2 := n25_kTwo_mem h h'.2.1 (by rw [Nat.odd_iff]; have := h'.2.2.2.2.2; omega)
  omega

/-- `n25_kTwo D p q` iff `D = p^{4a+1}q^{4b+1}m²` with primes `p ≠ q` and `p, q ∤ m`. -/
lemma n25_kTwo_iff_pow {D p q : ℕ} :
    n25_kTwo D p q ↔ p.Prime ∧ q.Prime ∧ p ≠ q ∧ ∃ a b m : ℕ, ¬ p ∣ m ∧ ¬ q ∣ m ∧
      D = p ^ (4 * a + 1) * q ^ (4 * b + 1) * m ^ 2 := by
  constructor
  · intro h
    have hD := n25_kTwo_ne_zero h
    obtain ⟨hp, hq, hne, ⟨f, e⟩, hvp, hvq⟩ := h
    have hf : f ≠ 0 := by
      rintro rfl
      exact hD (by simpa using e)
    obtain ⟨i, g, hg, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hf p hp.ne_one
    have hg0 : g ≠ 0 := by
      rintro rfl
      simp at hf
    obtain ⟨j, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hg0 q hq.ne_one
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hg0
    have hpm : ¬ p ∣ m := fun hd ↦ hg (hd.mul_left _)
    have e2 : D = p ^ (2 * i + 1) * q ^ (2 * j + 1) * m ^ 2 := by rw [e]; ring
    rw [e2, n25_k_fact_pq hp hq hm0, Nat.factorization_eq_zero_of_not_dvd hpm] at hvp
    rw [e2, n25_k_fact_pq hp hq hm0, Nat.factorization_eq_zero_of_not_dvd hm] at hvq
    simp only [ite_true, ite_eq_right hne, ite_eq_right hne.symm] at hvp hvq
    refine ⟨hp, hq, hne, i / 2, j / 2, m, hpm, hm, ?_⟩
    rw [e2, show 4 * (i / 2) + 1 = 2 * i + 1 by omega,
      show 4 * (j / 2) + 1 = 2 * j + 1 by omega]
  · rintro ⟨hp, hq, hne, a, b, m, hpm, hqm, e⟩
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hpm (dvd_zero _)
    refine ⟨hp, hq, hne, ⟨p ^ (2 * a) * q ^ (2 * b) * m, by rw [e]; ring⟩, ?_, ?_⟩
    · rw [e, n25_k_fact_pq hp hq hm0, Nat.factorization_eq_zero_of_not_dvd hpm]
      simp only [ite_true, ite_eq_right hne]
      omega
    · rw [e, n25_k_fact_pq hp hq hm0, Nat.factorization_eq_zero_of_not_dvd hqm]
      simp only [ite_true, ite_eq_right hne.symm]
      omega

/-- A statement about the pair `(p, q)` with `D₀ = pq` that does not depend on the order holds
for some such pair iff it holds for the given one. -/
lemma n25_kTwo_exists_iff {D p q : ℕ} (h : n25_kTwo D p q) (P : ℕ → ℕ → Prop)
    (hP : P q p → P p q) : (∃ p' q' : ℕ, n25_kTwo D p' q' ∧ P p' q') ↔ P p q := by
  constructor
  · rintro ⟨p', q', h', hP'⟩
    rcases n25_kTwo_unique h h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hP'
    · exact hP hP'
  · exact fun hpq ↦ ⟨p, q, h, hpq⟩

/-! ## Residues modulo 60 and modulo 4 -/

lemma n25_k_sq_mod60 (f : ℕ) :
    f ^ 2 % 60 ∈ ({0, 1, 4, 9, 16, 21, 24, 25, 36, 40, 45, 49} : Finset ℕ) := by
  rw [Nat.pow_mod]
  have hlt := Nat.mod_lt f (show 0 < 60 by norm_num)
  generalize f % 60 = r at hlt
  interval_cases r <;> decide

/-- If `D = df² ≡ 11, 59 (mod 60)`, then `d ≡ 11, 59 (mod 60)`. -/
lemma n25_k_part_mod60 {D d f : ℕ} (h : D = d * f ^ 2) (hD : D % 60 = 11 ∨ D % 60 = 59) :
    d % 60 = 11 ∨ d % 60 = 59 := by
  have hs := n25_k_sq_mod60 f
  simp only [mem_insert, mem_singleton] at hs
  have hm : D % 60 = d % 60 * (f ^ 2 % 60) % 60 := by rw [h, Nat.mul_mod]
  have hlt := Nat.mod_lt d (show 0 < 60 by norm_num)
  rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;>
    rw [hs] at hm <;> omega

/-- The classes `±7, ±17 (mod 60)` form a coset of `{1, 11, 49, 59}`. -/
lemma n25_kNP_of_mul {p q : ℕ} (h : p * q % 60 = 11 ∨ p * q % 60 = 59) (hp : n25_kNP p) :
    n25_kNP q := by
  have hm : p * q % 60 = p % 60 * (q % 60) % 60 := Nat.mul_mod p q 60
  have hlt := Nat.mod_lt q (show 0 < 60 by norm_num)
  unfold n25_kNP at hp ⊢
  rcases hp with hp | hp | hp | hp <;> rw [hp] at hm <;> omega

/-- For `D₀ = pq` and `D ≡ 11, 59 (mod 60)`: `p ≡ ±7, ±17` iff `q ≡ ±7, ±17 (mod 60)`. -/
lemma n25_kTwo_NP_iff {D p q : ℕ} (h : n25_kTwo D p q) (hD : D % 60 = 11 ∨ D % 60 = 59) :
    n25_kNP p ↔ n25_kNP q := by
  obtain ⟨f, e⟩ := h.2.2.2.1
  have hpq := n25_k_part_mod60 e hD
  exact ⟨n25_kNP_of_mul hpq, n25_kNP_of_mul (by rwa [mul_comm])⟩

/-- For `D₀ = pq` and `D ≡ 3 (mod 4)`: `(p/q) = (q/p)` (one of `p`, `q` is `≡ 1 (mod 4)`). -/
lemma n25_kTwo_jacobi_symm {D p q : ℕ} (h : n25_kTwo D p q) (hD : D % 4 = 3) :
    J((p : ℤ) | q) = J((q : ℤ) | p) := by
  obtain ⟨f, e⟩ := h.2.2.2.1
  have h2 : f ^ 2 % 4 = 0 ∨ f ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have hlt := Nat.mod_lt f (show 0 < 4 by norm_num)
    generalize f % 4 = r at hlt
    interval_cases r <;> decide
  have hm : D % 4 = p % 4 * (q % 4) % 4 * (f ^ 2 % 4) % 4 := by
    rw [e, Nat.mul_mod, Nat.mul_mod p q]
  have hp4 := Nat.mod_lt p (show 0 < 4 by norm_num)
  have hq4 := Nat.mod_lt q (show 0 < 4 by norm_num)
  have hpq : p % 4 * (q % 4) % 4 = 3 := by
    rcases h2 with h2 | h2 <;> rw [h2] at hm <;> omega
  have hcases : p % 4 = 1 ∧ q % 4 = 3 ∨ p % 4 = 3 ∧ q % 4 = 1 := by
    have hp4' : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    rcases hp4' with h4 | h4 | h4 | h4 <;> rw [h4] at hpq <;> omega
  rcases hcases with ⟨h1, h3⟩ | ⟨h3, h1⟩
  · exact jacobiSym.quadratic_reciprocity_one_mod_four h1 (Nat.odd_iff.mpr (by omega))
  · exact (jacobiSym.quadratic_reciprocity_one_mod_four h1 (Nat.odd_iff.mpr (by omega))).symm

lemma n25_kTwo_jacobi_cases {D p q : ℕ} (h : n25_kTwo D p q) :
    J((p : ℤ) | q) = 1 ∨ J((p : ℤ) | q) = -1 := by
  refine jacobiSym.eq_one_or_neg_one ?_
  rw [Int.gcd_natCast_natCast]
  exact (Nat.coprime_primes h.1 h.2.1).mpr h.2.2.1

/-! ## The cases of `T(D)`, `H(D)` and `c(n)` modulo 4, and the two named inputs -/

/-- The case `T(D) ≡ 2 (mod 4)` of v235 Lemma P313 (d): `D₀ = pq` with `p, q ≡ ±7, ±17 (mod 60)`
and `v_p(D) ≡ v_q(D) ≡ 1 (mod 4)`. -/
def n25_kTCase (D : ℕ) : Prop := ∃ p q : ℕ, n25_kTwo D p q ∧ n25_kNP p ∧ n25_kNP q

/-- The case `H(D) ≡ 2 (mod 4)`: `D₀ = pq` with `v_p(D) ≡ v_q(D) ≡ 1 (mod 4)` and
`(p/q) = −1` (the Legendre symbol, written as the Jacobi symbol `J(p | q)`). -/
def n25_kHCase (D : ℕ) : Prop := ∃ p q : ℕ, n25_kTwo D p q ∧ J((p : ℤ) | q) = -1

/-- The condition of Theorem 246 (2) for `c(n) ≡ 2 (mod 4)`: `D₀ = pq` (two distinct primes)
with `v_p(D) ≡ v_q(D) ≡ 1 (mod 4)`, and either `p, q ≡ ±7, ±17 (mod 60)` with `(p/q) = +1`, or
`p, q ≢ ±7, ±17 (mod 60)` with `(p/q) = −1`. -/
def n25_kCond (D : ℕ) : Prop :=
  ∃ p q : ℕ, n25_kTwo D p q ∧ ((n25_kNP p ∧ n25_kNP q ∧ J((p : ℤ) | q) = 1) ∨
    (¬ n25_kNP p ∧ ¬ n25_kNP q ∧ J((p : ℤ) | q) = -1))

/-- **The statement of v235 Lemma P313 (d)** as a hypothesis. Let `T(D) = 2A₀(D)` for
`D ≡ 59 (mod 60)` and `T(D) = 2B₁(D)` for `D ≡ 11 (mod 60)`. Whenever `D` is not of the form
`p^{4a+1}m²` (`p` prime, `p ∤ m`; `n25_kOne`): `T(D) ≡ 2 (mod 4)` if `D₀ = pq` with both
`p, q ≡ ±7, ±17 (mod 60)` and `v_p(D) ≡ v_q(D) ≡ 1 (mod 4)` (`n25_kTCase`), and
`T(D) ≡ 0 (mod 4)` in every other case. (Proved in `docs/addendum-v235.md` §4 with the quartic
ray class character `χ` of `ℤ[√15]` of Lemma P313 (a)–(c) and the ideal count of `ℤ[√15]`;
checked numerically for all `D < 300 000`.) -/
def n25_kHypT : Prop :=
  ∀ D : ℕ, ¬ n25_kOne D →
    (D % 60 = 59 →
      (n25_kTCase D → 2 * (n25_dA0 D : ℤ) ≡ 2 [ZMOD 4]) ∧
      (¬ n25_kTCase D → 2 * (n25_dA0 D : ℤ) ≡ 0 [ZMOD 4])) ∧
    (D % 60 = 11 →
      (n25_kTCase D → 2 * (n25_dB1 D : ℤ) ≡ 2 [ZMOD 4]) ∧
      (¬ n25_kTCase D → 2 * (n25_dB1 D : ℤ) ≡ 0 [ZMOD 4]))

/-- **The Hurwitz class number modulo 4** (classical) as a hypothesis, in the form that the
proof of Theorem 246 uses: for `D ≡ 11, 59 (mod 60)` not of the form `p^{4a+1}m²` (`p` prime,
`p ∤ m`), `H(D)` is an integer, `H(D) ≡ 2 (mod 4)` if `D₀ = pq` with
`v_p(D) ≡ v_q(D) ≡ 1 (mod 4)` and `(p/q) = −1` (`n25_kHCase`), and `H(D) ≡ 0 (mod 4)` in every
other case. (Proof in `docs/addendum-v235.md` §5: the Hurwitz–Dirichlet formula
`H(D₀f²) = h(−D₀)∏_{q^a ‖ f} F(q^a)`, `F(q^a) = 1 + Σ_{k=1}^{a} q^{k−1}(q − (−D₀/q))`; Gauss's
genus theory, `2^{ω(D₀)−1} ∣ h(−D₀)`; and Rédei's theorem (1934) on the 4-rank of the class
group: `h(−pq) ≡ 0` or `2 (mod 4)` according to `(p/q) = +1` or `−1`, for `pq ≡ 3 (mod 4)`.
Checked numerically for all `D < 300 000`.) -/
def n25_kHypH : Prop :=
  ∀ D : ℕ, (D % 60 = 11 ∨ D % 60 = 59) → ¬ n25_kOne D →
    ∃ h : ℤ, n25_H (D : ℤ) = h ∧ (n25_kHCase D → h ≡ 2 [ZMOD 4]) ∧
      (¬ n25_kHCase D → h ≡ 0 [ZMOD 4])

/-- For `D ≡ 11, 59 (mod 60)` the condition of Theorem 246 (2) holds iff exactly one of
`H(D) ≡ 2`, `T(D) ≡ 2 (mod 4)` is the case. -/
lemma n25_kCond_iff {D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) :
    n25_kCond D ↔ ¬ (n25_kHCase D ↔ n25_kTCase D) := by
  by_cases hex : ∃ p q : ℕ, n25_kTwo D p q
  · obtain ⟨p, q, h⟩ := hex
    have hs := n25_kTwo_jacobi_symm h (by omega)
    have hj := n25_kTwo_jacobi_cases h
    have hNP := n25_kTwo_NP_iff h hD
    have e1 : n25_kHCase D ↔ J((p : ℤ) | q) = -1 :=
      n25_kTwo_exists_iff h (fun a b ↦ J((a : ℤ) | b) = -1) fun hqp ↦ by rw [hs]; exact hqp
    have e2 : n25_kTCase D ↔ n25_kNP p ∧ n25_kNP q :=
      n25_kTwo_exists_iff h (fun a b ↦ n25_kNP a ∧ n25_kNP b) fun hqp ↦ hqp.symm
    have e3 : n25_kCond D ↔ (n25_kNP p ∧ n25_kNP q ∧ J((p : ℤ) | q) = 1) ∨
        (¬ n25_kNP p ∧ ¬ n25_kNP q ∧ J((p : ℤ) | q) = -1) :=
      n25_kTwo_exists_iff h (fun a b ↦ (n25_kNP a ∧ n25_kNP b ∧ J((a : ℤ) | b) = 1) ∨
        (¬ n25_kNP a ∧ ¬ n25_kNP b ∧ J((a : ℤ) | b) = -1)) fun hqp ↦ by rw [hs]; tauto
    rw [e1, e2, e3]
    have h1 : ¬ ((1 : ℤ) = -1) := by norm_num
    have h2 : ¬ ((-1 : ℤ) = 1) := by norm_num
    rcases hj with hj | hj <;> rw [hj] <;> tauto
  · have hH : ¬ n25_kHCase D := fun ⟨p, q, h, _⟩ ↦ hex ⟨p, q, h⟩
    have hT : ¬ n25_kTCase D := fun ⟨p, q, h, _⟩ ↦ hex ⟨p, q, h⟩
    have hC : ¬ n25_kCond D := fun ⟨p, q, h, _⟩ ↦ hex ⟨p, q, h⟩
    tauto

/-! ## Theorem 246 (2) -/

/-- **The statement of Theorem 246 (2)** for one coefficient `c = c(n)` and `D = D(n)`: if `D`
is not `D₀f²` with `D₀ = p` prime and `v_p(D) ≡ 1 (mod 4)` (the case of part 1), then `c` is
even, `c ≡ 2 (mod 4)` iff `D₀ = pq` with `v_p(D) ≡ v_q(D) ≡ 1 (mod 4)` and either
`p, q ≡ ±7, ±17 (mod 60)`, `(p/q) = +1`, or `p, q ≢ ±7, ±17 (mod 60)`, `(p/q) = −1`
(`n25_kCond`), and `c ≡ 0 (mod 4)` in all other cases. -/
def n25_kLaw246 (c : ℤ) (D : ℕ) : Prop :=
  ¬ n25_kOne D → Even c ∧ (c ≡ 2 [ZMOD 4] ↔ n25_kCond D) ∧ (c ≡ 0 [ZMOD 4] ↔ ¬ n25_kCond D)

lemma n25_k_law_aux {c : ℤ} {P : Prop} (h : P ∧ c % 4 = 2 ∨ ¬ P ∧ c % 4 = 0) :
    Even c ∧ (c ≡ 2 [ZMOD 4] ↔ P) ∧ (c ≡ 0 [ZMOD 4] ↔ ¬ P) := by
  unfold Int.ModEq
  rw [Int.even_iff]
  rcases h with ⟨hP, hc⟩ | ⟨hP, hc⟩
  · exact ⟨by omega, ⟨fun _ ↦ hP, fun _ ↦ by omega⟩, fun h0 ↦ by omega, fun hn ↦ absurd hP hn⟩
  · exact ⟨by omega, ⟨fun h2 ↦ by omega, fun hp ↦ absurd hp hP⟩, fun _ ↦ hP, fun _ ↦ by omega⟩

/-- Theorem 246 (2) for one coefficient: if `c ≡ H(D) + T(D) (mod 4)` with `T(D) = 2A₀(D)`
(`D ≡ 59 (mod 60)`) or `T(D) = 2B₁(D)` (`D ≡ 11 (mod 60)`), then the law of Theorem 246 (2)
holds for `c` and `D`, given the statement of Lemma P313 (d) and `H(D)` modulo `4`. -/
theorem n25_k_t246_point (hT : n25_kHypT) (hH : n25_kHypH) {D A : ℕ} {c : ℤ}
    (hDA : D % 60 = 59 ∧ A = n25_dA0 D ∨ D % 60 = 11 ∧ A = n25_dB1 D)
    (hM : ∃ h : ℤ, n25_H (D : ℤ) = h ∧ c ≡ h + 2 * (A : ℤ) [ZMOD 4]) : n25_kLaw246 c D := by
  intro h1
  have hD : D % 60 = 11 ∨ D % 60 = 59 := by omega
  obtain ⟨h, hh, hc⟩ := hM
  obtain ⟨h', hh', hH2, hH0⟩ := hH D hD h1
  obtain rfl : h = h' := by exact_mod_cast hh.symm.trans hh'
  have hTA : (n25_kTCase D → 2 * (A : ℤ) ≡ 2 [ZMOD 4]) ∧
      (¬ n25_kTCase D → 2 * (A : ℤ) ≡ 0 [ZMOD 4]) := by
    rcases hDA with ⟨h59, rfl⟩ | ⟨h11, rfl⟩
    · exact (hT D h1).1 h59
    · exact (hT D h1).2 h11
  have key := n25_kCond_iff hD
  apply n25_k_law_aux
  unfold Int.ModEq at hc hH2 hH0 hTA
  by_cases hHc : n25_kHCase D <;> by_cases hTc : n25_kTCase D
  · have a1 := hH2 hHc
    have a2 := hTA.1 hTc
    exact Or.inr ⟨fun hC ↦ key.mp hC (by tauto), by omega⟩
  · have a1 := hH2 hHc
    have a2 := hTA.2 hTc
    exact Or.inl ⟨key.mpr (by tauto), by omega⟩
  · have a1 := hH0 hHc
    have a2 := hTA.1 hTc
    exact Or.inl ⟨key.mpr (by tauto), by omega⟩
  · have a1 := hH0 hHc
    have a2 := hTA.2 hTc
    exact Or.inr ⟨fun hC ↦ key.mp hC (by tauto), by omega⟩

/-- Theorem 246 (2) for a sequence `c(n)` with `D(n) = 60n − 1`, `T = 2A₀`, or
`D(n) = 60n + 11`, `T = 2B₁`, and `c(n) ≡ H(D(n)) + T(D(n)) (mod 4)` whenever `D(n) > 0`. -/
theorem n25_k_t246_abstract (hT : n25_kHypT) (hH : n25_kHypH) (c : ℕ → ℤ) (D A : ℕ → ℕ)
    (hDA : (∀ n, D n = 60 * n - 1) ∧ A = n25_dA0 ∨ (∀ n, D n = 60 * n + 11) ∧ A = n25_dB1)
    (hM : ∀ n, 0 < D n →
      ∃ h : ℤ, n25_H (D n : ℤ) = h ∧ c n ≡ h + 2 * (A (D n) : ℤ) [ZMOD 4]) :
    ∀ n, 0 < D n → n25_kLaw246 (c n) (D n) := by
  intro n hn
  refine n25_k_t246_point hT hH ?_ (hM n hn)
  rcases hDA with ⟨hD, rfl⟩ | ⟨hD, rfl⟩
  · exact Or.inl ⟨by have := hD n; omega, rfl⟩
  · exact Or.inr ⟨by have := hD n; omega, rfl⟩

/-- **Theorem 246, part 2** (v235 §5; v244 Corollary 106 (2)): let `D = 60n − 1`,
`c(n) = c(ψ₀; n)` (`n ≥ 1`; also `c(f₀; n)` for odd `n`), or `D = 60n + 11`, `c(n) = c(ψ₁; n)`
(`n ≥ 0`; also `c(f₁; n)` for even `n`), and write `D = D₀f²` with `D₀` squarefree. In every
case other than `D₀ = p` prime with `v_p(D) ≡ 1 (mod 4)`, `c(n)` is even, and
`c(n) ≡ 2 (mod 4)` if and only if `D₀ = pq` (two distinct primes) with
`v_p(D) ≡ v_q(D) ≡ 1 (mod 4)` and either `p, q ≡ ±7, ±17 (mod 60)` with `(p/q) = +1`, or
`p, q ≢ ±7, ±17 (mod 60)` with `(p/q) = −1`; `c(n) ≡ 0 (mod 4)` in all other even cases.

Scope: part 2 only, for the four sequences `c(ψ₀; n)` (`n ≥ 1`), `c(ψ₁; n)`, `c(f₀; 2m + 1)`,
`c(f₁; 2m)`; the statement for one coefficient is `n25_kLaw246 c D`. `c(ψ₀; n) = n25_dcψ0 n`,
`c(ψ₁; n) = n25_dcψ1 n` (`MockTheta/N25DDefs.lean`), `c(f₀; n)`, `c(f₁; n)` are the coefficients
of the integer power series `n25_gf0`, `n25_gf1` (`MockTheta/N25GFifth.lean`); `60n − 1` is a
natural number. "`D₀ = p` prime with `v_p(D) ≡ 1 (mod 4)`" is `n25_kOne D`
(`∃ p f, p prime, D = pf², v_p(D) ≡ 1 (mod 4)`), "`D₀ = pq` with
`v_p(D) ≡ v_q(D) ≡ 1 (mod 4)`" is `n25_kTwo D p q` (`p ≠ q` primes, `∃ f, D = pqf²`, and the two
congruences), with `v_p(D) = D.factorization p`; the squarefree part of `D` is unique
(`n25_k_sqfree_unique`), and the equivalent forms `D = p^{4a+1}m²`, `D = p^{4a+1}q^{4b+1}m²` are
`n25_kOne_iff_pow`, `n25_kTwo_iff_pow`. The Legendre symbol `(p/q)` is the Jacobi symbol
`J(p | q)` of Mathlib at the prime `q`; the condition does not depend on the order of `p`, `q`
(`n25_kTwo_jacobi_symm`). "In all other even cases" is `¬ n25_kCond D`, under the assumption
`¬ n25_kOne D`. The statement rests on three named hypotheses: `hP : n25_HypP330` (v244
Lemma P330, through v244 Theorem 263 = Observation M98 of v235), `hT : n25_kHypT` (the
statement of v235 Lemma P313 (d)) and `hH : n25_kHypH` (`H(D)` modulo `4`: Hurwitz–Dirichlet
formula, genus theory, Rédei's theorem). Part 1 of the theorem (Lemma P312 (c)) is not used:
that `c(n)` is even outside the case of part 1 follows from `c(n) ≡ H(D) + T(D) (mod 4)`. The
coefficients of `f₀`, `f₁` are those of `ψ₀`, `ψ₁` by Lemma P311 (a) (`n25_lemmaP311_a`).
The tagged form, with Lemma P313 (d) proved, is `n25_theorem246_2` (`N25Main2`). -/
theorem n25_k_theorem246_2 (hP : n25_HypP330) (hT : n25_kHypT) (hH : n25_kHypH) :
    (∀ n : ℕ, 1 ≤ n → n25_kLaw246 (n25_dcψ0 n) (60 * n - 1)) ∧
    (∀ n : ℕ, n25_kLaw246 (n25_dcψ1 n) (60 * n + 11)) ∧
    (∀ m : ℕ, n25_kLaw246 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1)) ∧
    ∀ m : ℕ, n25_kLaw246 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) := by
  obtain ⟨hM0, hM1⟩ := n25_theorem263 hP
  obtain ⟨hf0, hf1, -, -⟩ := n25_lemmaP311_a
  have h0 : ∀ n : ℕ, 1 ≤ n → n25_kLaw246 (n25_dcψ0 n) (60 * n - 1) := by
    intro n hn
    obtain ⟨h, hh, hc, -⟩ := hM0 n hn
    refine n25_k_t246_point hT hH (Or.inl ⟨by omega, rfl⟩) ⟨h, ?_, hc⟩
    rw [← hh]
    congr 1
    omega
  have h1 : ∀ n : ℕ, n25_kLaw246 (n25_dcψ1 n) (60 * n + 11) := by
    intro n
    obtain ⟨h, hh, hc, -⟩ := hM1 n
    refine n25_k_t246_point hT hH (Or.inr ⟨by omega, rfl⟩) ⟨h, ?_, hc⟩
    rw [← hh]
    congr 1
  refine ⟨h0, h1, fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [hf0 m]
    exact h0 (2 * m + 1) (by omega)
  · rw [hf1 m]
    exact h1 (2 * m)

end MockTheta.N25
