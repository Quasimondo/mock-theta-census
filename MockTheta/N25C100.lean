module

public import MockTheta.N25T246
import Mathlib.Tactic

/-!
# v235 Corollary 100 and v244 Corollary 106: the congruence families modulo 4

`docs/addendum-v235.md` §5 and `docs/addendum-v244.md` §4. Let `D(n) = 60n − 1` (for `ψ₀`, and
`f₀` at odd `n`) or `D(n) = 60n + 11` (for `ψ₁`, and `f₁` at even `n`), `c(n)` the coefficient,
and `p ≥ 7` a prime. Corollary 100:

* (a) if `p ≡ ±7, ±17 (mod 60)`, `p ‖ D(n)` and `(D(n)/p | p) = −1`, then `c(n) ≡ 0 (mod 4)`;
* (b) if `p ≡ 1, 13, 19, 23, 29, 31, 37, 41, 47, 49 (mod 60)`, `p ‖ D(n)` and
  `(D(n)/p | p) = +1`, then `c(n) ≡ 0 (mod 4)`;
* (c) if `p ≡ 11, 59 (mod 60)`, `p ‖ D(n)`, `D(n)/p` is not a square and `(D(n)/p | p) = +1`,
  then `c(n) ≡ 0 (mod 4)`;
* (d) if `ω(D₀(n)) ≥ 3`, or `v_p(D(n)) ≡ 3 (mod 4)` for a prime `p`, then `c(n) ≡ 0 (mod 4)`.

`n25_kLaw100 c D` is this statement for one coefficient; `n25_k_c100_point` derives it from the
statement of Theorem 246 (2) (`n25_kLaw246 c D`) for `D ≡ 11, 59 (mod 60)`, as in the text:
for `p ‖ D` and `D₀ = pq`, `(D/p | p) = (q/p) = (p/q)` (`n25_k_c100_leg`,
`n25_kTwo_jacobi_symm`), and `D/p` is not a square in (a) and (b). `n25_k_corollary100` is the
corollary for the four sequences, `n25_k_corollary106` collects Theorem 246 (1), (2) and
Corollary 100 as in v244 Corollary 106.
-/

@[expose] public section

open Finset PowerSeries
open scoped NumberTheorySymbols

namespace MockTheta.N25

/-- **The statement of Corollary 100** (a)–(d) for one coefficient `c = c(n)` and `D = D(n)`;
`p ‖ D` is `p ∣ D ∧ ¬ p² ∣ D`, `(D/p | p)` is the Legendre symbol of the integer `D/p` at `p`,
`ω(D₀) = n25_kω D` is the number of primes with odd exponent in `D`, and
`v_p(D) = D.factorization p`. -/
def n25_kLaw100 (c : ℤ) (D : ℕ) : Prop :=
  (∀ (p : ℕ) [Fact p.Prime], n25_kNP p → p ∣ D → ¬ p ^ 2 ∣ D →
    legendreSym p ((D / p : ℕ) : ℤ) = -1 → c ≡ 0 [ZMOD 4]) ∧
  (∀ (p : ℕ) [Fact p.Prime], (p % 60 = 1 ∨ p % 60 = 13 ∨ p % 60 = 19 ∨ p % 60 = 23 ∨
      p % 60 = 29 ∨ p % 60 = 31 ∨ p % 60 = 37 ∨ p % 60 = 41 ∨ p % 60 = 47 ∨ p % 60 = 49) →
    p ∣ D → ¬ p ^ 2 ∣ D → legendreSym p ((D / p : ℕ) : ℤ) = 1 → c ≡ 0 [ZMOD 4]) ∧
  (∀ (p : ℕ) [Fact p.Prime], (p % 60 = 11 ∨ p % 60 = 59) → p ∣ D → ¬ p ^ 2 ∣ D →
    ¬ IsSquare (D / p) → legendreSym p ((D / p : ℕ) : ℤ) = 1 → c ≡ 0 [ZMOD 4]) ∧
  ((3 ≤ n25_kω D ∨ ∃ p : ℕ, p.Prime ∧ D.factorization p % 4 = 3) → c ≡ 0 [ZMOD 4])

/-! ## The Legendre symbol of `D/p` -/

/-- If `p ‖ D` and `D₀` is prime, then `D = pf²` with `p ∤ f`. -/
lemma n25_k_c100_one {D p : ℕ} (hp : p.Prime) (hpD : p ∣ D) (hp2 : ¬ p ^ 2 ∣ D)
    (h1 : n25_kOne D) : ∃ f : ℕ, D = p * f ^ 2 ∧ ¬ p ∣ f := by
  have hv := n25_k_fact_one hp hpD hp2
  have hD := n25_kOne_ne_zero h1
  obtain ⟨p', f, hp', e, -⟩ := h1
  have hmem : p ∈ n25_kOddPrimes D := n25_k_mem_oddPrimes.mpr ⟨hp, by rw [hv]; exact odd_one⟩
  rw [n25_k_oddPrimes_prime hp' e hD, mem_singleton] at hmem
  subst hmem
  refine ⟨f, e, fun hpf ↦ hp2 ?_⟩
  rw [e]
  exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hpf 2) p

lemma n25_k_c100_leg_sq (p f : ℕ) [Fact p.Prime] (hpf : ¬ p ∣ f) :
    legendreSym p ((f : ℤ) ^ 2) = 1 := by
  refine legendreSym.sq_one' p ?_
  rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
  exact hpf

/-- For `D₀ = pq` and `p ‖ D`: `(D/p | p) = (q/p)`. -/
lemma n25_k_c100_leg {D p q : ℕ} [Fact p.Prime] (h : n25_kTwo D p q) (hp2 : ¬ p ^ 2 ∣ D) :
    legendreSym p ((D / p : ℕ) : ℤ) = J((q : ℤ) | p) := by
  obtain ⟨f, e⟩ := h.2.2.2.1
  have hpf : ¬ p ∣ f := fun hpf ↦ hp2 (by
    rw [e]
    exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hpf 2) _)
  have hdiv : D / p = q * f ^ 2 := by
    rw [e, mul_assoc]
    exact Nat.mul_div_cancel_left _ h.1.pos
  rw [hdiv, Nat.cast_mul, Nat.cast_pow, legendreSym.mul, n25_k_c100_leg_sq p f hpf, mul_one,
    jacobiSym.legendreSym.to_jacobiSym]

/-- For `D ≡ 11, 59 (mod 60)` and `p ‖ D`: the condition of Theorem 246 (2) fails if
`p ≡ ±7, ±17 (mod 60)` and `(D/p | p) = −1`, or `p ≢ ±7, ±17 (mod 60)` and `(D/p | p) = +1`. -/
lemma n25_k_c100_notCond {D p : ℕ} [Fact p.Prime] (hD : D % 60 = 11 ∨ D % 60 = 59)
    (hpD : p ∣ D) (hp2 : ¬ p ^ 2 ∣ D)
    (hcase : n25_kNP p ∧ legendreSym p ((D / p : ℕ) : ℤ) = -1 ∨
      ¬ n25_kNP p ∧ legendreSym p ((D / p : ℕ) : ℤ) = 1) : ¬ n25_kCond D := by
  have hp : p.Prime := Fact.out
  have hv := n25_k_fact_one hp hpD hp2
  have key : ∀ q : ℕ, n25_kTwo D p q →
      ¬ ((n25_kNP p ∧ n25_kNP q ∧ J((p : ℤ) | q) = 1) ∨
        (¬ n25_kNP p ∧ ¬ n25_kNP q ∧ J((p : ℤ) | q) = -1)) := by
    intro q h2 hc2
    rw [n25_k_c100_leg h2 hp2, ← n25_kTwo_jacobi_symm h2 (by omega)] at hcase
    rcases hcase with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hc2 with ⟨c1, -, c3⟩ | ⟨c1, -, c3⟩
    · omega
    · exact c1 a
    · exact a c1
    · omega
  rintro ⟨p', q', h, hc⟩
  rcases n25_kTwo_mem h hp (by rw [hv]; exact odd_one) with rfl | rfl
  · exact key q' h hc
  · rw [n25_kTwo_jacobi_symm h (by omega)] at hc
    exact key p' (n25_kTwo_symm h) (by tauto)

/-! ## Corollary 100 -/

/-- Corollary 100 for one coefficient, from the statement of Theorem 246 (2). -/
theorem n25_k_c100_point {c : ℤ} {D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59)
    (h246 : n25_kLaw246 c D) : n25_kLaw100 c D := by
  refine ⟨fun p _ hNP hpD hp2 hl ↦ ?_, fun p _ hres hpD hp2 hl ↦ ?_,
    fun p _ hres hpD hp2 hsq hl ↦ ?_, fun hd ↦ ?_⟩
  · have hp : p.Prime := Fact.out
    have h1 : ¬ n25_kOne D := by
      intro h1
      obtain ⟨f, e, hpf⟩ := n25_k_c100_one hp hpD hp2 h1
      have hdiv : D / p = f ^ 2 := by
        rw [e]
        exact Nat.mul_div_cancel_left _ hp.pos
      rw [hdiv, Nat.cast_pow, n25_k_c100_leg_sq p f hpf] at hl
      norm_num at hl
    exact (h246 h1).2.2.mpr (n25_k_c100_notCond hD hpD hp2 (Or.inl ⟨hNP, hl⟩))
  · have hp : p.Prime := Fact.out
    have h1 : ¬ n25_kOne D := by
      intro h1
      obtain ⟨f, e, -⟩ := n25_k_c100_one hp hpD hp2 h1
      have := n25_k_part_mod60 e hD
      omega
    have hNP : ¬ n25_kNP p := by
      unfold n25_kNP
      omega
    exact (h246 h1).2.2.mpr (n25_k_c100_notCond hD hpD hp2 (Or.inr ⟨hNP, hl⟩))
  · have hp : p.Prime := Fact.out
    have h1 : ¬ n25_kOne D := by
      intro h1
      obtain ⟨f, e, -⟩ := n25_k_c100_one hp hpD hp2 h1
      refine hsq ⟨f, ?_⟩
      rw [e, Nat.mul_div_cancel_left _ hp.pos, sq]
    have hNP : ¬ n25_kNP p := by
      unfold n25_kNP
      omega
    exact (h246 h1).2.2.mpr (n25_k_c100_notCond hD hpD hp2 (Or.inr ⟨hNP, hl⟩))
  · have h1 : ¬ n25_kOne D := by
      intro h1
      obtain ⟨p', hS, hv'⟩ := n25_kOne_oddPrimes h1
      rcases hd with h3 | ⟨p, hp, hv⟩
      · rw [n25_kω, hS, card_singleton] at h3
        omega
      · have hmem : p ∈ n25_kOddPrimes D :=
          n25_k_mem_oddPrimes.mpr ⟨hp, Nat.odd_iff.mpr (by omega)⟩
        rw [hS, mem_singleton] at hmem
        subst hmem
        omega
    refine (h246 h1).2.2.mpr ?_
    rintro ⟨p', q', h, -⟩
    rcases hd with h3 | ⟨p, hp, hv⟩
    · rw [n25_kω, n25_kTwo_oddPrimes h] at h3
      have := card_le_two (a := p') (b := q')
      omega
    · have h4 := h.2.2.2.2
      rcases n25_kTwo_mem h hp (Nat.odd_iff.mpr (by omega)) with rfl | rfl <;> omega

/-- **Corollary 100** (v235 §5): let `D(n) = 60n − 1` (for `ψ₀`, and `f₀` at odd `n`) or
`60n + 11` (for `ψ₁`, and `f₁` at even `n`), and `p ≥ 7` prime. (a) If `p ≡ ±7, ±17 (mod 60)`,
`p ‖ D(n)` and `(D(n)/p | p) = −1`, then `c(n) ≡ 0 (mod 4)`. (b) If
`p ≡ 1, 13, 19, 23, 29, 31, 37, 41, 47, 49 (mod 60)`, `p ‖ D(n)` and `(D(n)/p | p) = +1`, then
`c(n) ≡ 0 (mod 4)`. (c) If `p ≡ 11, 59 (mod 60)`, `p ‖ D(n)`, `D(n)/p` is not a square and
`(D(n)/p | p) = +1`, then `c(n) ≡ 0 (mod 4)`. (d) If `ω(D₀(n)) ≥ 3`, or if
`v_p(D(n)) ≡ 3 (mod 4)` for any prime `p`, then `c(n) ≡ 0 (mod 4)`.

Scope: all four parts, for the four sequences `c(ψ₀; n)` (`n ≥ 1`), `c(ψ₁; n)`, `c(f₀; 2m + 1)`,
`c(f₁; 2m)` (`n25_dcψ0`, `n25_dcψ1`, the coefficients of `n25_gf0`, `n25_gf1`); the statement
for one coefficient is `n25_kLaw100 c D`. What is "given" is the hypothesis `h246`: the
statement of Theorem 246 (2) for the same four sequences, word for word the conclusion of
`n25_k_theorem246_2` (part 1 of Theorem 246 is not needed). Encodings: `p ‖ D` is
`p ∣ D ∧ ¬ p ^ 2 ∣ D`; `(D(n)/p | p)` is `legendreSym p (D / p)` with the quotient in `ℕ`;
"`D(n)/p` is not a square" is `¬ IsSquare (D / p)`; `ω(D₀(n)) ≥ 3` is `3 ≤ n25_kω D`, the number
of primes with odd exponent in `D` (equal to `ω(D₀)`: `n25_kω_sqmul`); `v_p(D)` is
`D.factorization p`. The condition `p ≥ 7` is not stated: it follows from the residue of `p`
modulo `60` in (a)–(c), and in (d) every prime factor of `D ≡ 11, 59 (mod 60)` is `≥ 7`.
[formalises: v235 Corollary 100 (given Theorem 246)] -/
theorem n25_k_corollary100
    (h246 : (∀ n : ℕ, 1 ≤ n → n25_kLaw246 (n25_dcψ0 n) (60 * n - 1)) ∧
      (∀ n : ℕ, n25_kLaw246 (n25_dcψ1 n) (60 * n + 11)) ∧
      (∀ m : ℕ, n25_kLaw246 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1)) ∧
      ∀ m : ℕ, n25_kLaw246 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11)) :
    (∀ n : ℕ, 1 ≤ n → n25_kLaw100 (n25_dcψ0 n) (60 * n - 1)) ∧
    (∀ n : ℕ, n25_kLaw100 (n25_dcψ1 n) (60 * n + 11)) ∧
    (∀ m : ℕ, n25_kLaw100 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1)) ∧
    ∀ m : ℕ, n25_kLaw100 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) := by
  obtain ⟨h0, h1, hf0, hf1⟩ := h246
  exact ⟨fun n hn ↦ n25_k_c100_point (by omega) (h0 n hn),
    fun n ↦ n25_k_c100_point (by omega) (h1 n),
    fun m ↦ n25_k_c100_point (by omega) (hf0 m),
    fun m ↦ n25_k_c100_point (by omega) (hf1 m)⟩

/-! ## Corollary 106 -/

/-- **Corollary 106** (v244 §4): Theorem 246 and Corollary 100 of v235 hold without the
numerical Observation M98. In particular, for `c(n) = c(ψ₀; n)` (`n ≥ 1`; also `c(f₀; n)` for
odd `n`) with `D = 60n − 1 = D₀f²`, or `c(n) = c(ψ₁; n)` (`n ≥ 0`; also `c(f₁; n)` for even
`n`) with `D = 60n + 11 = D₀f²` (`D₀` squarefree): (1) `c(n)` is odd if and only if `D₀ = p` is
prime and `v_p(D) ≡ 1 (mod 4)`; (2) whenever `c(n)` is even, `c(n) ≡ 2 (mod 4)` if and only if
`D₀ = pq` (two distinct primes) with `v_p(D) ≡ v_q(D) ≡ 1 (mod 4)` and either
`p, q ≡ ±7, ±17 (mod 60)` with `(p/q) = +1` or `p, q ≢ ±7, ±17 (mod 60)` with `(p/q) = −1`, and
`c(n) ≡ 0 (mod 4)` in every other even case.

Scope: for each of the four sequences `c(ψ₀; n)` (`n ≥ 1`), `c(ψ₁; n)`, `c(f₀; 2m + 1)`,
`c(f₁; 2m)` the three statements: item 1 (`Odd c ↔ n25_kOne D`), item 2 (`n25_kLaw246 c D`,
stated under `¬ n25_kOne D`, which by item 1 is "`c(n)` is even") and Corollary 100
(`n25_kLaw100 c D`); the encodings are those of `n25_k_theorem246_2` and `n25_k_corollary100`.
Item 1 for `ψ₀`, `ψ₁` (Theorem 246 (1) = v235 Lemma P312 (c)) is NOT proved here: it is the
pair of hypotheses `hodd0`, `hodd1`, and the theorem transfers it to `f₀`, `f₁` by Lemma P311
(a). The other hypotheses are `hP : n25_HypP330` (v244 Lemma P330, which gives Theorem 263 =
Observation M98), `hT : n25_kHypT` (the statement of v235 Lemma P313 (d)) and
`hH : n25_kHypH` (`H(D)` modulo `4`: Hurwitz–Dirichlet formula, genus theory, Rédei's theorem).
The remark that Corollary 9 of v105 is no longer needed concerns the proof of Lemma P312 (a)
and has no counterpart in the statement.
The tagged form, with part 1 and Lemma P313 (d) proved, is `n25_corollary106` (`N25Main2`). -/
theorem n25_k_corollary106 (hP : n25_HypP330) (hT : n25_kHypT) (hH : n25_kHypH)
    (hodd0 : ∀ n : ℕ, 1 ≤ n → (Odd (n25_dcψ0 n) ↔ n25_kOne (60 * n - 1)))
    (hodd1 : ∀ n : ℕ, Odd (n25_dcψ1 n) ↔ n25_kOne (60 * n + 11)) :
    (∀ n : ℕ, 1 ≤ n → (Odd (n25_dcψ0 n) ↔ n25_kOne (60 * n - 1)) ∧
      n25_kLaw246 (n25_dcψ0 n) (60 * n - 1) ∧ n25_kLaw100 (n25_dcψ0 n) (60 * n - 1)) ∧
    (∀ n : ℕ, (Odd (n25_dcψ1 n) ↔ n25_kOne (60 * n + 11)) ∧
      n25_kLaw246 (n25_dcψ1 n) (60 * n + 11) ∧ n25_kLaw100 (n25_dcψ1 n) (60 * n + 11)) ∧
    (∀ m : ℕ, (Odd (coeff (2 * m + 1) n25_gf0) ↔ n25_kOne (60 * (2 * m + 1) - 1)) ∧
      n25_kLaw246 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1) ∧
      n25_kLaw100 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1)) ∧
    ∀ m : ℕ, (Odd (coeff (2 * m) n25_gf1) ↔ n25_kOne (60 * (2 * m) + 11)) ∧
      n25_kLaw246 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) ∧
      n25_kLaw100 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) := by
  have h246 := n25_k_theorem246_2 hP hT hH
  obtain ⟨b0, b1, bf0, bf1⟩ := n25_k_corollary100 h246
  obtain ⟨a0, a1, af0, af1⟩ := h246
  obtain ⟨hf0, hf1, -, -⟩ := n25_lemmaP311_a
  refine ⟨fun n hn ↦ ⟨hodd0 n hn, a0 n hn, b0 n hn⟩, fun n ↦ ⟨hodd1 n, a1 n, b1 n⟩,
    fun m ↦ ⟨?_, af0 m, bf0 m⟩, fun m ↦ ⟨?_, af1 m, bf1 m⟩⟩
  · rw [hf0 m]
    exact hodd0 (2 * m + 1) (by omega)
  · rw [hf1 m]
    exact hodd1 (2 * m)

end MockTheta.N25
