module

public import QSeries.Arithmetic.GoldenInt
public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# The ring `ℤ[√−5]`, its ideals of norm `M`, and the representations by `s² + 5k²`

`ℤ[√−5] = QuadraticAlgebra ℤ (-5) 0` (`ω = √−5`, `ω² = −5`), the ring of integers of `ℚ(√−5)`
(its discriminant `−20` is fundamental; Mathlib's `QuadraticAlgebra.Int.isIntegrallyClosed_iff`).
It is not a principal ideal domain (class number `2`), so, unlike `GoldenInt.lean` for `ℤ[φ]`,
the arithmetic is done with ideals. Here:

* `ℤ[√−5]` is a Dedekind domain (`instIsDedekindDomain`); `N(s + k√−5) = s² + 5k²` (`norm_eq`),
  the units are `±1` (`isUnit_iff`), `Ideal.absNorm (span {γ}) = N(γ)` (`absNorm_span`);
* the primes above `p`: for a root `b` of `−5` modulo `p`, `primeAbove b` is the kernel of
  `√−5 ↦ b`, `ℤ[√−5] → ℤ/p`, a prime ideal of norm `p`, and every prime ideal containing `p` is
  `primeAbove (±b)` (`eq_primeAbove`); if `−5` is not a square modulo `p`, then `p` is prime
  (`prime_natCast`); an ideal whose norm is divisible by `p` lies in a prime ideal containing `p`
  (`exists_isPrime_le`);
* the number `rI M` of ideals of norm `M ≥ 1` is `rD M = Σ_{d∣M} χ₋₄(d)χ₅(d) = Σ_{d∣M} χ₋₂₀(d)`
  (`rI_eq_rD`), the classical identity `ζ_{ℚ(√−5)}(s) = ζ(s)L(s, χ₋₂₀)`: `2` and `5` ramify, and a
  prime `p ≠ 2, 5` splits or is inert as `χ₋₄(p)χ₅(p) = (−5/p)` is `1` or `−1`
  (`legendreSym_neg_five`, by quadratic reciprocity), so
  `r(pM) = (1 + χ(p))r(M) − χ(p)r(M/p)` (`rI_ramified`, `rI_split`, `rI_inert`), the recursion
  of the divisor sum (`rD_mul_prime`);
* every ideal of norm `≡ ±1 (mod 5)` is principal (`exists_eq_span`): by the pigeonhole
  principle an ideal `I ≠ 0` contains `α ≠ 0` with `N(α) ≤ 6N(I)` (`exists_mem_norm_le`), so
  `(α) = IJ` with `N(J) ≤ 6` and `N(J) ≡ 0, ±1 (mod 5)`, and the ideals of norm `1, 4, 5, 6` are
  `(1)`, `(2)`, `(√−5)`, `(1 ± √−5)` (`eq_span_two`, `eq_span_omega`, `eq_span_of_absNorm_six`);
* hence, for `M ≡ ±1 (mod 5)`, `#{(s, k) ∈ ℤ² : s² + 5k² = M} = 2Σ_{d∣M} χ₋₄(d)χ₅(d)`
  (`card_sq_add_five_sq`: a principal ideal of norm `M` has exactly the two generators `±γ`);
  for all `M ≥ 1`, written as `5^a M` with `5 ∤ M`, the number is
  `(1 + χ₅(M))Σ_{d∣5^a M} χ₋₄(d)χ₅(d)` (`card_rep_pow_mul`; it is `0` for `M ≡ ±2 (mod 5)`).

Not covered: the class group as a group (only "norm `≡ ±1 (mod 5)` implies principal"); the
second form `2x² + 2xy + 3y²` of discriminant `−20` (it counts the non-principal ideals); the
identification of `ℤ[√−5]` with the integral closure is Mathlib's and is not restated.
-/

@[expose] public section

noncomputable section

namespace QSeries.Arithmetic.SqrtNegFive

open QuadraticAlgebra

/-- `ℤ[√−5]`, `ω² = −5`. -/
abbrev ZSqrtNeg5 : Type := QuadraticAlgebra ℤ (-5) 0

instance fact_not_square : Fact (¬ IsSquare (discr (-5 : ℤ) 0)) := ⟨by
  rw [discr_def]
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]⟩

instance fact_fundamental : Fact (Int.IsFundamentalDiscr (discr (-5 : ℤ) 0)) := ⟨by
  rw [discr_def, Int.isFundamentalDiscr_iff_forall_prime]
  refine ⟨by norm_num, ?_⟩
  rintro p hp ⟨e, he, he'⟩
  have h1 : (p : ℤ) ^ 2 ∣ 20 := ⟨-e, by linarith⟩
  have h2 : p ^ 2 ∣ 20 := by exact_mod_cast h1
  have h3 : p ≤ 4 := by
    have := Nat.le_of_dvd (by norm_num) h2
    nlinarith
  interval_cases p <;> first | omega | exact absurd hp (by norm_num)⟩

instance : Ring.HasFiniteQuotients ZSqrtNeg5 := .of_module_finite ℤ _

instance : Infinite ZSqrtNeg5 :=
  Infinite.of_injective (fun n : ℕ ↦ (n : ZSqrtNeg5)) fun a b h ↦ by
    simpa using congrArg QuadraticAlgebra.re h

/-- **`ℤ[√−5]` is a Dedekind domain** (it is integrally closed, as `−20` is a fundamental
discriminant, and of finite rank over `ℤ`). -/
instance instIsDedekindDomain : IsDedekindDomain ZSqrtNeg5 where

/-! ## Norms and units -/

/-- The norm `N(s + k√−5) = s² + 5k²`. -/
lemma norm_eq (z : ZSqrtNeg5) : z.norm = z.re ^ 2 + 5 * z.im ^ 2 := by
  rw [norm_def]; ring

lemma norm_nonneg (z : ZSqrtNeg5) : 0 ≤ z.norm := by
  rw [norm_eq]; positivity

lemma norm_eq_zero {z : ZSqrtNeg5} : z.norm = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, norm_eq]; simp⟩
  rw [norm_eq] at h
  have h1 : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have h2 : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  ext <;> simp [h1, h2]

/-- The units of `ℤ[√−5]` are `±1`. -/
lemma isUnit_iff (z : ZSqrtNeg5) : IsUnit z ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    rw [isUnit_iff_norm_isUnit, Int.isUnit_iff, norm_eq] at h
    have h2 : z.im = 0 := by
      by_contra hne
      have := Int.one_le_abs hne
      rcases h with h | h <;> nlinarith [sq_abs z.im, sq_nonneg z.re]
    have h1 : z.re = 1 ∨ z.re = -1 := by
      rcases h with h | h
      · rw [h2] at h
        have : (z.re - 1) * (z.re + 1) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h' | h'
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      · nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    rcases h1 with h1 | h1
    · exact Or.inl (by ext <;> simp [h1, h2])
    · exact Or.inr (by ext <;> simp [h1, h2])
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

lemma int_dvd_iff (n : ℤ) (z : ZSqrtNeg5) : (n : ZSqrtNeg5) ∣ z ↔ n ∣ z.re ∧ n ∣ z.im := by
  rw [← eq_intCast (algebraMap ℤ ZSqrtNeg5) n, algebraMap_dvd_iff]

/-! ## Ideals -/

open Ideal

lemma absNorm_span (z : ZSqrtNeg5) : absNorm (span {z}) = z.norm.natAbs := by
  rw [absNorm_span_singleton, Algebra.norm_apply, ← det_toLinearMap_eq_norm]; rfl

lemma absNorm_span_natCast (n : ℕ) : absNorm (span {(n : ZSqrtNeg5)}) = n ^ 2 := by
  rw [absNorm_span, QuadraticAlgebra.norm_natCast, Int.natAbs_pow, Int.natAbs_natCast]

lemma finite_absNorm (M : ℕ) : {I : Ideal ZSqrtNeg5 | absNorm I = M}.Finite :=
  Ring.HasFiniteQuotients.finite_absNorm_eq M

/-- The number of ideals of `ℤ[√−5]` of norm `M`. -/
def rI (M : ℕ) : ℕ := {I : Ideal ZSqrtNeg5 | absNorm I = M}.ncard

/-- The ideals of norm `K` inside `Q ≠ 0` are `QJ`, `N(J) = K/N(Q)`. -/
lemma ncard_le {Q : Ideal ZSqrtNeg5} (hQ : Q ≠ ⊥) (K : ℕ) :
    {I : Ideal ZSqrtNeg5 | absNorm I = K ∧ I ≤ Q}.ncard =
      if absNorm Q ∣ K then rI (K / absNorm Q) else 0 := by
  have hq : 0 < absNorm Q := Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.2 hQ)
  have key : ∀ I : Ideal ZSqrtNeg5, I ≤ Q → ∃ J, I = Q * J := fun I h ↦
    Ideal.dvd_iff_le.2 h
  split_ifs with h
  · obtain ⟨L, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hq]
    have e : {I : Ideal ZSqrtNeg5 | absNorm I = absNorm Q * L ∧ I ≤ Q} =
        (fun J ↦ Q * J) '' {J | absNorm J = L} := by
      ext I
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hK, hle⟩
        obtain ⟨J, rfl⟩ := key I hle
        rw [map_mul] at hK
        exact ⟨J, Nat.eq_of_mul_eq_mul_left hq hK, rfl⟩
      · rintro ⟨J, hJ, rfl⟩
        exact ⟨by rw [map_mul, hJ], Ideal.mul_le_left⟩
    rw [e, Set.ncard_image_of_injective _ (mul_right_injective₀ hQ)]
    rfl
  · have e : {I : Ideal ZSqrtNeg5 | absNorm I = K ∧ I ≤ Q} = ∅ := by
      ext I
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hK hle
      obtain ⟨J, rfl⟩ := key I hle
      rw [map_mul] at hK
      exact h ⟨_, hK.symm⟩
    rw [e, Set.ncard_empty]

/-! ## The prime ideals above a rational prime -/

/-- The ring homomorphism `ℤ[√−5] → ℤ/p`, `√−5 ↦ b`, for a root `b` of `−5` modulo `p`. -/
def evalHom {p : ℕ} (b : ZMod p) (hb : b * b = -5) : ZSqrtNeg5 →+* ZMod p where
  toFun z := z.re + z.im * b
  map_one' := by simp
  map_mul' x y := by
    simp only [re_mul, im_mul]
    push_cast
    linear_combination (-(x.im : ZMod p) * y.im) * hb
  map_zero' := by simp
  map_add' x y := by
    simp only [re_add, im_add]
    push_cast
    ring

/-- The ideal `𝔭_b = (p, √−5 − b)` above `p`, for `b² ≡ −5 (mod p)`: the kernel of
`√−5 ↦ b`. -/
def primeAbove {p : ℕ} (b : ZMod p) (hb : b * b = -5) : Ideal ZSqrtNeg5 :=
  RingHom.ker (evalHom b hb)

section primeAbove

variable {p : ℕ} (b : ZMod p) (hb : b * b = -5)

lemma mem_primeAbove (z : ZSqrtNeg5) :
    z ∈ primeAbove b hb ↔ (z.re : ZMod p) + z.im * b = 0 := Iff.rfl

lemma primeAbove_congr {c : ZMod p} (h : b = c) (hc : c * c = -5) :
    primeAbove b hb = primeAbove c hc := by
  subst h; rfl

lemma natCast_mem_primeAbove : (p : ZSqrtNeg5) ∈ primeAbove b hb := by
  rw [mem_primeAbove]; simp

lemma evalHom_surjective : Function.Surjective (evalHom b hb) := fun x ↦ by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨(n : ZSqrtNeg5), by simp [evalHom]⟩

lemma absNorm_primeAbove : absNorm (primeAbove b hb) = p := by
  rw [absNorm_eq_natCard, primeAbove,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (evalHom_surjective b hb)).toEquiv,
    Nat.card_zmod]

lemma primeAbove_ne_bot (hp : p ≠ 0) : primeAbove b hb ≠ ⊥ := fun h ↦ by
  have := absNorm_primeAbove b hb
  rw [h, absNorm_bot] at this
  exact hp this.symm

lemma primeAbove_isPrime (hp : p.Prime) : (primeAbove b hb).IsPrime := by
  have := Fact.mk hp
  exact RingHom.ker_isPrime _

lemma primeAbove_isMaximal (hp : p.Prime) : (primeAbove b hb).IsMaximal :=
  (primeAbove_isPrime b hb hp).isMaximal (primeAbove_ne_bot b hb hp.ne_zero)

/-- `𝔭_b ⊆ 𝔮` as soon as `p, √−5 − t ∈ 𝔮` for a lift `t` of `b`. -/
lemma primeAbove_le {Q : Ideal ZSqrtNeg5} (hpQ : (p : ZSqrtNeg5) ∈ Q) (t : ℤ)
    (ht : (t : ZMod p) = b) (hQ : (ω - (t : ZSqrtNeg5)) ∈ Q) : primeAbove b hb ≤ Q := by
  intro z hz
  rw [mem_primeAbove, ← ht] at hz
  have h1 : ((z.re + z.im * t : ℤ) : ZMod p) = 0 := by push_cast; exact hz
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  have e : z = (k : ZSqrtNeg5) * (p : ZSqrtNeg5) + (z.im : ZSqrtNeg5) * (ω - (t : ZSqrtNeg5)) := by
    ext
    · simp; linarith
    · simp
  rw [e]
  exact Q.add_mem (Q.mul_mem_left _ hpQ) (Q.mul_mem_left _ hQ)

/-- **The primes above `p`**: a prime ideal containing `p` is `𝔭_b` or `𝔭_{−b}`. -/
lemma eq_primeAbove (hp : p.Prime) {Q : Ideal ZSqrtNeg5} (hQ : Q.IsPrime)
    (hpQ : (p : ZSqrtNeg5) ∈ Q) :
    Q = primeAbove b hb ∨ Q = primeAbove (-b) ((neg_mul_neg b b).trans hb) := by
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective b
  have h1 : ((t * t + 5 : ℤ) : ZMod p) = 0 := by
    push_cast; rw [ht, hb]; ring
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  have e : (ω - (t : ZSqrtNeg5)) * (ω - ((-t : ℤ) : ZSqrtNeg5)) =
      (-k : ZSqrtNeg5) * (p : ZSqrtNeg5) := by
    ext
    · simp; linarith
    · simp
  have hmem : (ω - (t : ZSqrtNeg5)) * (ω - ((-t : ℤ) : ZSqrtNeg5)) ∈ Q := by
    rw [e]; exact Q.mul_mem_left _ hpQ
  rcases hQ.mem_or_mem hmem with h | h
  · exact Or.inl ((primeAbove_isMaximal b hb hp).eq_of_le hQ.ne_top
      (primeAbove_le b hb hpQ t ht h)).symm
  · exact Or.inr ((primeAbove_isMaximal (-b) _ hp).eq_of_le hQ.ne_top
      (primeAbove_le (-b) _ hpQ (-t) (by rw [Int.cast_neg, ht]) h)).symm

end primeAbove

/-- A prime ideal containing `n ≠ 0` contains a prime factor of `n`. -/
lemma exists_prime_mem {Q : Ideal ZSqrtNeg5} (hQ : Q.IsPrime) {n : ℕ} (hn : n ≠ 0)
    (h : (n : ZSqrtNeg5) ∈ Q) : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ (q : ZSqrtNeg5) ∈ Q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases h1 : n = 1
  · subst h1
    exact absurd (Q.eq_top_of_isUnit_mem h (by simp)) hQ.ne_top
  have hq : n.minFac.Prime := Nat.minFac_prime h1
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; exact hn hm
  have hmem : (n.minFac : ZSqrtNeg5) * (m : ZSqrtNeg5) ∈ Q := by
    rw [← Nat.cast_mul, ← hm]; exact h
  rcases hQ.mem_or_mem hmem with h2 | h2
  · exact ⟨_, hq, Nat.minFac_dvd n, h2⟩
  · have hlt : m < n := by
      conv_rhs => rw [hm]
      exact lt_mul_left (Nat.pos_of_ne_zero hm0) hq.one_lt
    obtain ⟨q, hq', hqm, hqQ⟩ := ih m hlt hm0 h2
    exact ⟨q, hq', hqm.trans (Dvd.intro_left _ hm.symm), hqQ⟩

/-- A nonzero prime ideal whose norm is divisible by `p` contains `p`. -/
lemma natCast_mem_of_dvd_absNorm {p : ℕ} (hp : p.Prime) {Q : Ideal ZSqrtNeg5} (hQ : Q.IsPrime)
    (hQ0 : Q ≠ ⊥) (h : p ∣ absNorm Q) : (p : ZSqrtNeg5) ∈ Q := by
  obtain ⟨q, hq, -, hqQ⟩ := exists_prime_mem hQ (absNorm_eq_zero_iff.not.2 hQ0) (absNorm_mem Q)
  have h1 : absNorm Q ∣ q ^ 2 := by
    rw [← absNorm_span_natCast]
    exact absNorm_dvd_absNorm_of_le ((span_singleton_le_iff_mem Q).2 hqQ)
  have h2 : p ∣ q := hp.dvd_of_dvd_pow (h.trans h1)
  rwa [(Nat.prime_dvd_prime_iff_eq hp hq).1 h2]

/-- An ideal whose norm is divisible by `p` lies in a prime ideal containing `p`. -/
lemma exists_isPrime_le {p : ℕ} (hp : p.Prime) (I : Ideal ZSqrtNeg5) (hI : I ≠ ⊥)
    (h : p ∣ absNorm I) : ∃ Q : Ideal ZSqrtNeg5, Q.IsPrime ∧ (p : ZSqrtNeg5) ∈ Q ∧ I ≤ Q := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ I hu =>
    rw [Ideal.isUnit_iff] at hu
    rw [hu, absNorm_top] at h
    exact absurd (Nat.dvd_one.1 h) hp.ne_one
  | h₃ I Q hI0 hQ ih =>
    rw [map_mul] at h
    rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
    · have hQ' : Q.IsPrime := (Ideal.prime_iff_isPrime hQ.ne_zero).1 hQ
      exact ⟨Q, hQ', natCast_mem_of_dvd_absNorm hp hQ' hQ.ne_zero h1, Ideal.mul_le_left⟩
    · obtain ⟨Q', h2, h3, h4⟩ := ih hI0 h1
      exact ⟨Q', h2, h3, Ideal.mul_le_right.trans h4⟩

/-- An ideal whose norm is divisible by `p` lies in `𝔭_b` or in `𝔭_{−b}`. -/
lemma le_primeAbove {p : ℕ} (hp : p.Prime) (b : ZMod p) (hb : b * b = -5)
    (I : Ideal ZSqrtNeg5) (h : p ∣ absNorm I) :
    I ≤ primeAbove b hb ∨ I ≤ primeAbove (-b) ((neg_mul_neg b b).trans hb) := by
  by_cases hI : I = ⊥
  · rw [hI]; exact Or.inl bot_le
  obtain ⟨Q, hQ, hpQ, hle⟩ := exists_isPrime_le hp I hI h
  rcases eq_primeAbove b hb hp hQ hpQ with rfl | rfl
  · exact Or.inl hle
  · exact Or.inr hle

/-! ## The recursion for the number of ideals of norm `pM` -/

/-- If `−5` is not a square modulo `p`, an element whose norm is divisible by `p` is divisible
by `p`. -/
lemma natCast_dvd_of_dvd_norm {p : ℕ} (hp : p.Prime) (h : ∀ b : ZMod p, b * b ≠ -5)
    {z : ZSqrtNeg5} (hz : (p : ℤ) ∣ z.norm) : (p : ZSqrtNeg5) ∣ z := by
  have := Fact.mk hp
  rw [norm_eq] at hz
  have h1 : (z.re : ZMod p) ^ 2 + 5 * (z.im : ZMod p) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hz
    push_cast at this
    exact this
  have h2 : (z.im : ZMod p) = 0 := by
    by_contra hne
    refine h ((z.re : ZMod p) / z.im) ?_
    field_simp
    linear_combination h1
  have h3 : (z.re : ZMod p) = 0 := by
    rw [h2] at h1
    simpa using h1
  rw [← Int.cast_natCast, int_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h3,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2⟩

/-- **Inert primes**: if `−5` is not a square modulo `p`, then `p` is prime in `ℤ[√−5]`. -/
lemma prime_natCast {p : ℕ} (hp : p.Prime) (h : ∀ b : ZMod p, b * b ≠ -5) :
    Prime (p : ZSqrtNeg5) := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have := congrArg QuadraticAlgebra.re h0
    simp only [re_natCast, re_zero] at this
    exact hp.ne_zero (by exact_mod_cast this)
  · rw [isUnit_iff] at hu
    have h2 := hp.two_le
    rcases hu with hu | hu
    · have := congrArg QuadraticAlgebra.re hu
      simp only [re_natCast, re_one] at this
      omega
    · have := congrArg QuadraticAlgebra.re hu
      simp only [re_natCast, re_neg, re_one] at this
      omega
  · have h1 : (p : ℤ) ∣ a.norm * b.norm := by
      rw [← map_mul]
      have := map_dvd QuadraticAlgebra.norm hab
      rw [QuadraticAlgebra.norm_natCast] at this
      exact (dvd_pow_self _ two_ne_zero).trans this
    rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h1 with h2 | h2
    · exact Or.inl (natCast_dvd_of_dvd_norm hp h h2)
    · exact Or.inr (natCast_dvd_of_dvd_norm hp h h2)

/-- Inert: `r(pM) = r(M/p)` if `p ∣ M`, else `0`. -/
lemma rI_inert {p : ℕ} (hp : p.Prime) (h : ∀ b : ZMod p, b * b ≠ -5) (M : ℕ) :
    rI (p * M) = if p ∣ M then rI (M / p) else 0 := by
  have hP := prime_natCast hp h
  have hPI : (span {(p : ZSqrtNeg5)}).IsPrime := (span_singleton_prime hP.ne_zero).2 hP
  have hbot : span {(p : ZSqrtNeg5)} ≠ ⊥ := by
    rw [Ne, span_singleton_eq_bot]; exact hP.ne_zero
  have e : {I : Ideal ZSqrtNeg5 | absNorm I = p * M} =
      {I : Ideal ZSqrtNeg5 | absNorm I = p * M ∧ I ≤ span {(p : ZSqrtNeg5)}} := by
    ext I
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
    by_cases hI : I = ⊥
    · rw [hI]; exact bot_le
    obtain ⟨Q, hQ, hpQ, hle⟩ := exists_isPrime_le hp I hI (h ▸ dvd_mul_right p M)
    have : span {(p : ZSqrtNeg5)} = Q :=
      (hPI.isMaximal hbot).eq_of_le hQ.ne_top ((span_singleton_le_iff_mem Q).2 hpQ)
    rw [this]; exact hle
  rw [rI, e, ncard_le hbot, absNorm_span_natCast]
  have hp0 := hp.pos
  by_cases hd : p ∣ M
  · obtain ⟨L, rfl⟩ := hd
    rw [ite_eq_left (by rw [sq, ← mul_assoc]; exact dvd_mul_right _ _),
      ite_eq_left (dvd_mul_right _ _), sq, Nat.mul_div_mul_left _ _ hp0,
      Nat.mul_div_cancel_left _ hp0]
  · rw [ite_eq_right hd, ite_eq_right (fun h ↦ hd ?_)]
    rw [sq] at h
    exact (Nat.mul_dvd_mul_iff_left hp0).1 h

/-- Ramified (`−5` has the single root `b = −b` modulo `p`): `r(pM) = r(M)`. -/
lemma rI_ramified {p : ℕ} (hp : p.Prime) (b : ZMod p) (hb : b * b = -5) (hbb : -b = b)
    (M : ℕ) : rI (p * M) = rI M := by
  have e : {I : Ideal ZSqrtNeg5 | absNorm I = p * M} =
      {I : Ideal ZSqrtNeg5 | absNorm I = p * M ∧ I ≤ primeAbove b hb} := by
    ext I
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
    rcases le_primeAbove hp b hb I (h ▸ dvd_mul_right p M) with h1 | h1
    · exact h1
    · rwa [primeAbove_congr (-b) _ hbb hb] at h1
  rw [rI, e, ncard_le (primeAbove_ne_bot b hb hp.ne_zero), absNorm_primeAbove,
    ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos]

/-- `𝔭_b ∩ 𝔭_{−b} = (p)` for `b ≠ −b`. -/
lemma primeAbove_inf {p : ℕ} (hp : p.Prime) (b : ZMod p) (hb : b * b = -5) (hbb : -b ≠ b) :
    primeAbove b hb ⊓ primeAbove (-b) ((neg_mul_neg b b).trans hb) =
      span {(p : ZSqrtNeg5)} := by
  have := Fact.mk hp
  refine le_antisymm (fun z hz ↦ ?_) (le_inf ?_ ?_)
  · obtain ⟨h1, h2⟩ := hz
    rw [SetLike.mem_coe, mem_primeAbove] at h1 h2
    have h3 : (z.im : ZMod p) * (b - -b) = 0 := by linear_combination h1 - h2
    have h4 : (z.im : ZMod p) = 0 :=
      (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 (Ne.symm hbb))
    have h5 : (z.re : ZMod p) = 0 := by
      rw [h4] at h1
      simpa using h1
    rw [mem_span_singleton, ← Int.cast_natCast, int_dvd_iff]
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h5,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h4⟩
  · exact (span_singleton_le_iff_mem _).2 (natCast_mem_primeAbove b hb)
  · exact (span_singleton_le_iff_mem _).2 (natCast_mem_primeAbove (-b) _)

/-- Split (`−5` has two roots `±b` modulo `p`): `r(pM) = 2r(M) − r(M/p)` (the last term only
if `p ∣ M`). -/
lemma rI_split {p : ℕ} (hp : p.Prime) (b : ZMod p) (hb : b * b = -5) (hbb : -b ≠ b) (M : ℕ) :
    (rI (p * M) : ℤ) = 2 * rI M - if p ∣ M then (rI (M / p) : ℤ) else 0 := by
  have hb' : -b * -b = -5 := (neg_mul_neg b b).trans hb
  set S := {I : Ideal ZSqrtNeg5 | absNorm I = p * M}
  set A := {I : Ideal ZSqrtNeg5 | absNorm I = p * M ∧ I ≤ primeAbove b hb}
  set B := {I : Ideal ZSqrtNeg5 | absNorm I = p * M ∧ I ≤ primeAbove (-b) hb'}
  have hU : S = A ∪ B := by
    ext I
    simp only [S, A, B, Set.mem_ofPred_eq, Set.mem_union]
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim (·.1) (·.1)⟩
    rcases le_primeAbove hp b hb I (h ▸ dvd_mul_right p M) with h1 | h1
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr ⟨h, h1⟩
  have hI : A ∩ B =
      {I : Ideal ZSqrtNeg5 | absNorm I = p * M ∧ I ≤ span {(p : ZSqrtNeg5)}} := by
    ext I
    simp only [A, B, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [← primeAbove_inf hp b hb hbb, le_inf_iff]
    tauto
  have hfA : A.Finite := (finite_absNorm (p * M)).subset fun _ h ↦ h.1
  have hfB : B.Finite := (finite_absNorm (p * M)).subset fun _ h ↦ h.1
  have hbot : span {(p : ZSqrtNeg5)} ≠ ⊥ := by
    rw [Ne, span_singleton_eq_bot]
    intro h0
    have := congrArg QuadraticAlgebra.re h0
    simp only [re_natCast, re_zero] at this
    exact hp.ne_zero (by exact_mod_cast this)
  have hc := Set.ncard_union_add_ncard_inter A B hfA hfB
  rw [← hU, hI, ncard_le (primeAbove_ne_bot b hb hp.ne_zero),
    ncard_le (primeAbove_ne_bot (-b) hb' hp.ne_zero) (p * M), ncard_le hbot,
    absNorm_primeAbove, absNorm_primeAbove, absNorm_span_natCast,
    ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos] at hc
  have hp0 := hp.pos
  have hS : S.ncard = rI (p * M) := rfl
  rw [hS] at hc
  by_cases hd : p ∣ M
  · obtain ⟨L, rfl⟩ := hd
    rw [ite_eq_left (by rw [sq, ← mul_assoc]; exact dvd_mul_right _ _), sq,
      Nat.mul_div_mul_left _ _ hp0, Nat.mul_div_cancel_left _ hp0] at hc
    rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp0]
    omega
  · rw [ite_eq_right (fun h ↦ hd ((Nat.mul_dvd_mul_iff_left hp0).1 (by rwa [sq] at h)))] at hc
    rw [ite_eq_right hd]; omega

/-! ## The character `χ₋₂₀ = χ₋₄χ₅` and `r(M) = Σ_{d∣M} χ₋₂₀(d)` -/

open GoldenInt (chi5 chi5_mul chi5_of_mod)

/-- The quadratic character modulo `4`: `χ₋₄(d) = 1, −1` for `d ≡ 1, 3 (mod 4)`, `0` for even
`d`. -/
def chi4 (d : ℕ) : ℤ := if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0

lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  rw [Nat.mul_mod]
  have ha := Nat.mod_lt a (by norm_num : 4 > 0)
  have hb := Nat.mod_lt b (by norm_num : 4 > 0)
  generalize a % 4 = x at *
  generalize b % 4 = y at *
  interval_cases x <;> interval_cases y <;> simp

/-- `Σ_{d∣M} χ₋₄(d)χ₅(d)` (`0` for `M = 0`). -/
def rD (M : ℕ) : ℤ := ∑ d ∈ M.divisors, chi4 d * chi5 d

lemma sum_divisors_filter_dvd {f : ℕ → ℤ} (hf : ∀ a b, f (a * b) = f a * f b) {p : ℕ}
    (hp : p.Prime) {N : ℕ} (hN : N ≠ 0) :
    ∑ d ∈ N.divisors with p ∣ d, f d =
      if p ∣ N then f p * ∑ d ∈ (N / p).divisors, f d else 0 := by
  split_ifs with h
  · obtain ⟨L, rfl⟩ := h
    have hL : L ≠ 0 := by rintro rfl; simp at hN
    have e : {d ∈ (p * L).divisors | p ∣ d} = L.divisors.image (p * ·) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      constructor
      · rintro ⟨⟨hd, -⟩, ⟨e, rfl⟩⟩
        exact ⟨e, ⟨(Nat.mul_dvd_mul_iff_left hp.pos).1 hd, hL⟩, rfl⟩
      · rintro ⟨e, ⟨he, -⟩, rfl⟩
        exact ⟨⟨Nat.mul_dvd_mul_left p he, hN⟩, dvd_mul_right _ _⟩
    rw [e, Finset.sum_image (fun x _ y _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h),
      Nat.mul_div_cancel_left _ hp.pos, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ hf p d
  · rw [Finset.sum_eq_zero]
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact absurd (hd.2.trans hd.1.1) h

/-- The recursion of `Σ_{d∣M} f(d)` at a prime `p`, for a completely multiplicative `f`. -/
lemma sum_divisors_mul_prime {f : ℕ → ℤ} (hf : ∀ a b, f (a * b) = f a * f b) {p : ℕ}
    (hp : p.Prime) {M : ℕ} (hM : M ≠ 0) :
    ∑ d ∈ (p * M).divisors, f d = (1 + f p) * ∑ d ∈ M.divisors, f d -
      f p * (if p ∣ M then ∑ d ∈ (M / p).divisors, f d else 0) := by
  have hpM : p * M ≠ 0 := mul_ne_zero hp.ne_zero hM
  have s1 := Finset.sum_filter_add_sum_filter_not (p * M).divisors (p ∣ ·) f
  have s2 := Finset.sum_filter_add_sum_filter_not M.divisors (p ∣ ·) f
  rw [sum_divisors_filter_dvd hf hp hpM, ite_eq_left (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ hp.pos] at s1
  rw [sum_divisors_filter_dvd hf hp hM] at s2
  have e : {d ∈ (p * M).divisors | ¬ p ∣ d} = {d ∈ M.divisors | ¬ p ∣ d} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, -⟩, hnd⟩
      exact ⟨⟨((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).symm.dvd_of_dvd_mul_left hd, hM⟩, hnd⟩
    · rintro ⟨⟨hd, -⟩, hnd⟩
      exact ⟨⟨hd.mul_left p, hpM⟩, hnd⟩
  rw [e] at s1
  rw [← s1]
  split_ifs at s2 ⊢ <;> linear_combination s2

lemma rD_mul_prime {p : ℕ} (hp : p.Prime) {M : ℕ} (hM : M ≠ 0) :
    rD (p * M) = (1 + chi4 p * chi5 p) * rD M -
      chi4 p * chi5 p * (if p ∣ M then rD (M / p) else 0) :=
  sum_divisors_mul_prime (f := fun d ↦ chi4 d * chi5 d)
    (fun a b ↦ by rw [chi4_mul, chi5_mul]; ring) hp hM

lemma isSquare_zmod_five {r : ℕ} (hr : r < 5) (h0 : r ≠ 0) :
    IsSquare ((r : ℕ) : ZMod 5) ↔ (r = 1 ∨ r = 4) := by
  interval_cases r
  · exact absurd rfl h0
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨1, by decide⟩⟩
  · refine ⟨fun ⟨x, hx⟩ ↦ absurd hx ?_, by omega⟩
    revert x; decide
  · refine ⟨fun ⟨x, hx⟩ ↦ absurd hx ?_, by omega⟩
    revert x; decide
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨2, by decide⟩⟩

section legendre

variable {p : ℕ} [Fact p.Prime]

lemma legendreSym_neg_one (h2 : p ≠ 2) : legendreSym p (-1) = chi4 p := by
  rw [legendreSym.at_neg_one h2, ZMod.χ₄_nat_eq_if_mod_four, chi4]
  have := (Fact.out : p.Prime).eq_two_or_odd
  split_ifs <;> omega

lemma legendreSym_five (h2 : p ≠ 2) (h5 : p ≠ 5) : legendreSym p 5 = chi5 p := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hp : p.Prime := Fact.out
  have h50 : ((5 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have h' : p ∣ 5 := by exact_mod_cast h
    exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h')
  have hmod : p % 5 ≠ 0 := fun h ↦
    h5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 (Nat.dvd_of_mod_eq_zero h)).symm
  have key : IsSquare ((5 : ℤ) : ZMod p) ↔ (p % 5 = 1 ∨ p % 5 = 4) := by
    have h := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) h2
    rw [show ((5 : ℤ) : ZMod p) = ((5 : ℕ) : ZMod p) by norm_cast, ← h, ← ZMod.natCast_mod p 5]
    exact isSquare_zmod_five (Nat.mod_lt p (by norm_num)) hmod
  by_cases hc : p % 5 = 1 ∨ p % 5 = 4
  · rw [chi5_of_mod.1 hc, legendreSym.eq_one_iff p h50]
    exact key.2 hc
  · rw [chi5_of_mod.2.1 (by omega)]
    refine (legendreSym.eq_one_or_neg_one p h50).resolve_left fun h ↦ hc (key.1 ?_)
    exact (legendreSym.eq_one_iff p h50).1 h

lemma intCast_neg_five_ne_zero (h5 : p ≠ 5) : ((-5 : ℤ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg]
  intro h
  have h' : p ∣ 5 := by exact_mod_cast h
  exact h5 ((Nat.prime_dvd_prime_iff_eq Fact.out (by norm_num)).1 h')

/-- `(−5/p) = χ₋₄(p)χ₅(p)` for a prime `p ≠ 2, 5` (quadratic reciprocity). -/
lemma legendreSym_neg_five (h2 : p ≠ 2) (h5 : p ≠ 5) :
    legendreSym p (-5) = chi4 p * chi5 p := by
  rw [show (-5 : ℤ) = -1 * 5 by norm_num, legendreSym.mul, legendreSym_neg_one h2,
    legendreSym_five h2 h5]

/-- `−5` is a square modulo the prime `p ≠ 2, 5` iff `χ₋₄(p)χ₅(p) = 1`. -/
lemma exists_sq_eq_neg_five_iff (h2 : p ≠ 2) (h5 : p ≠ 5) :
    (∃ b : ZMod p, b * b = -5) ↔ chi4 p * chi5 p = 1 := by
  rw [← legendreSym_neg_five h2 h5, legendreSym.eq_one_iff p (intCast_neg_five_ne_zero h5)]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, by push_cast; exact hb.symm⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, by rw [← hb]; push_cast; rfl⟩

lemma chi_eq_one_or (h2 : p ≠ 2) (h5 : p ≠ 5) :
    chi4 p * chi5 p = 1 ∨ chi4 p * chi5 p = -1 := by
  rw [← legendreSym_neg_five h2 h5]
  exact legendreSym.eq_one_or_neg_one p (intCast_neg_five_ne_zero h5)

end legendre

lemma rI_one : rI 1 = 1 := by
  rw [rI, show {I : Ideal ZSqrtNeg5 | absNorm I = 1} = {⊤} by ext; simp [absNorm_eq_one_iff],
    Set.ncard_singleton]

/-- `2` is ramified: `r(2M) = r(M)`. -/
lemma rI_two (M : ℕ) : rI (2 * M) = rI M :=
  rI_ramified Nat.prime_two (1 : ZMod 2) (by decide) (by decide) M

/-- `5` is ramified: `r(5M) = r(M)`. -/
lemma rI_five (M : ℕ) : rI (5 * M) = rI M :=
  rI_ramified (by norm_num) (0 : ZMod 5) (by decide) (by decide) M

/-- **The number of ideals of `ℤ[√−5]` of norm `M ≥ 1` is `Σ_{d∣M} χ₋₄(d)χ₅(d)`**
(`ζ_{ℚ(√−5)} = ζ · L(·, χ₋₂₀)`). -/
theorem rI_eq_rD {M : ℕ} (hM : M ≠ 0) : (rI M : ℤ) = rD M := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  by_cases h1 : M = 1
  · subst h1; rw [rI_one]; simp [rD, chi4, chi5]
  set p := M.minFac
  have hp : p.Prime := Nat.minFac_prime h1
  obtain ⟨L, hL⟩ : p ∣ M := Nat.minFac_dvd M
  have hL0 : L ≠ 0 := by rintro rfl; rw [mul_zero] at hL; exact hM hL
  have hLM : L < M := by
    rw [hL]; exact lt_mul_left (Nat.pos_of_ne_zero hL0) hp.one_lt
  have hdiv : ∀ (h : p ∣ L), (rI (L / p) : ℤ) = rD (L / p) := fun h ↦
    ih _ ((Nat.div_le_self _ _).trans_lt hLM)
      (by obtain ⟨k, rfl⟩ := h; rw [Nat.mul_div_cancel_left _ hp.pos]; rintro rfl; simp at hL0)
  rw [hL, rD_mul_prime hp hL0]
  by_cases h2 : p = 2
  · rw [h2, rI_two, ← ih L hLM hL0, show chi4 2 = 0 by simp [chi4]]
    ring
  by_cases h5 : p = 5
  · rw [h5, rI_five, ← ih L hLM hL0, show chi5 5 = 0 by simp [chi5]]
    ring
  have := Fact.mk hp
  by_cases hex : ∃ b : ZMod p, b * b = -5
  · have hchi := (exists_sq_eq_neg_five_iff h2 h5).1 hex
    obtain ⟨b, hb⟩ := hex
    have hbb : -b ≠ b := fun h ↦ by
      have h2b : (2 : ZMod p) * b = 0 := by linear_combination -h
      have h20 : (2 : ZMod p) ≠ 0 := by
        intro h'
        have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h'
        rw [ZMod.natCast_eq_zero_iff] at this
        exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
      have hb0 : b = 0 := (mul_eq_zero.1 h2b).resolve_left h20
      rw [hb0, mul_zero] at hb
      refine intCast_neg_five_ne_zero h5 ?_
      push_cast
      exact hb.symm
    rw [rI_split hp b hb hbb, hchi, ← ih L hLM hL0]
    split_ifs with h
    · rw [hdiv h]; ring
    · ring
  · have hchi : chi4 p * chi5 p = -1 :=
      (chi_eq_one_or h2 h5).resolve_left fun h ↦ hex ((exists_sq_eq_neg_five_iff h2 h5).2 h)
    rw [rI_inert hp (fun b hb ↦ hex ⟨b, hb⟩), hchi]
    split_ifs with h
    · rw [hdiv h]; ring
    · simp

/-! ## Ideals of norm `≡ ±1 (mod 5)` are principal -/

/-- Norms are `≡ 0, ±1 (mod 5)`. -/
lemma norm_emod_five (z : ZSqrtNeg5) : z.norm % 5 = 0 ∨ z.norm % 5 = 1 ∨ z.norm % 5 = 4 := by
  rw [norm_eq]
  obtain ⟨q, r, h1, h2, e⟩ : ∃ q r, 0 ≤ r ∧ r < 5 ∧ z.re = 5 * q + r :=
    ⟨z.re / 5, z.re % 5, by omega, by omega, by omega⟩
  have e' : z.re ^ 2 + 5 * z.im ^ 2 = 5 * (5 * q ^ 2 + 2 * q * r + z.im ^ 2) + r ^ 2 := by
    rw [e]; ring
  rw [e']
  interval_cases r <;> omega

/-- A nonzero ideal `I` contains some `α ≠ 0` with `N(α) ≤ 6N(I)` (pigeonhole on the
`(⌊√n⌋ + 1)² > n = N(I)` elements `a + b√−5`, `0 ≤ a, b ≤ ⌊√n⌋`). -/
lemma exists_mem_norm_le {I : Ideal ZSqrtNeg5} (hI : I ≠ ⊥) :
    ∃ α ∈ I, α ≠ 0 ∧ α.norm ≤ 6 * absNorm I := by
  classical
  have hn0 : absNorm I ≠ 0 := absNorm_eq_zero_iff.not.2 hI
  have : Finite (ZSqrtNeg5 ⧸ I) := (absNorm_ne_zero_iff I).1 hn0
  have := Fintype.ofFinite (ZSqrtNeg5 ⧸ I)
  have hcard : Fintype.card (ZSqrtNeg5 ⧸ I) = absNorm I := by
    rw [← Nat.card_eq_fintype_card, ← absNorm_eq_natCard]
  set n := absNorm I
  set s := Nat.sqrt n
  set box : Finset (ℕ × ℕ) := Finset.range (s + 1) ×ˢ Finset.range (s + 1)
  set f : ℕ × ℕ → ZSqrtNeg5 ⧸ I := fun a ↦ Ideal.Quotient.mk I ⟨a.1, a.2⟩
  have hlt : (Finset.univ : Finset (ZSqrtNeg5 ⧸ I)).card < box.card := by
    rw [Finset.card_univ, hcard, Finset.card_product, Finset.card_range]
    exact Nat.lt_succ_sqrt n
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (f := f)
    (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _))
  simp only [box, Finset.mem_product, Finset.mem_range] at hx hy
  refine ⟨⟨(x.1 : ℤ) - y.1, (x.2 : ℤ) - y.2⟩, ?_, ?_, ?_⟩
  · have h1 := Ideal.Quotient.eq.1 hf
    have e : (⟨(x.1 : ℤ) - y.1, (x.2 : ℤ) - y.2⟩ : ZSqrtNeg5) =
        (⟨(x.1 : ℤ), (x.2 : ℤ)⟩ : ZSqrtNeg5) - ⟨(y.1 : ℤ), (y.2 : ℤ)⟩ := by
      ext <;> simp
    rw [e]; exact h1
  · intro h0
    apply hxy
    have h1 := congrArg QuadraticAlgebra.re h0
    have h2 := congrArg QuadraticAlgebra.im h0
    simp only [re_zero, im_zero] at h1 h2
    ext <;> omega
  · rw [norm_eq]
    have hs : (s : ℤ) * s ≤ n := by exact_mod_cast Nat.sqrt_le n
    have b1 : ((x.1 : ℤ) - y.1) ^ 2 ≤ (s : ℤ) ^ 2 := sq_le_sq' (by omega) (by omega)
    have b2 : ((x.2 : ℤ) - y.2) ^ 2 ≤ (s : ℤ) ^ 2 := sq_le_sq' (by omega) (by omega)
    change ((x.1 : ℤ) - y.1) ^ 2 + 5 * ((x.2 : ℤ) - y.2) ^ 2 ≤ 6 * (n : ℤ)
    nlinarith

/-- If `I·(γ)` is principal with `γ ≠ 0`, then `I` is principal. -/
lemma exists_eq_span_of_mul {I : Ideal ZSqrtNeg5} {γ α : ZSqrtNeg5} (hγ : γ ≠ 0)
    (h : span {α} = I * span {γ}) : ∃ β : ZSqrtNeg5, I = span {β} := by
  have h1 : α ∈ span {γ} := by
    have : α ∈ I * span {γ} := h ▸ mem_span_singleton_self α
    exact Ideal.mul_le_right this
  obtain ⟨β, rfl⟩ := mem_span_singleton.1 h1
  refine ⟨β, ?_⟩
  have hγ' : span {γ} ≠ ⊥ := by rwa [Ne, span_singleton_eq_bot]
  apply mul_left_injective₀ hγ'
  simp only
  rw [← h, mul_comm, span_singleton_mul_span_singleton]

/-- An ideal of norm `pm` is `𝔭_b J` or `𝔭_{−b} J` with `N(J) = m`. -/
lemma exists_eq_primeAbove_mul {p : ℕ} (hp : p.Prime) (b : ZMod p) (hb : b * b = -5)
    {J : Ideal ZSqrtNeg5} {m : ℕ} (h : absNorm J = p * m) :
    ∃ J' : Ideal ZSqrtNeg5, absNorm J' = m ∧
      (J = primeAbove b hb * J' ∨ J = primeAbove (-b) ((neg_mul_neg b b).trans hb) * J') := by
  rcases le_primeAbove hp b hb J (h ▸ dvd_mul_right p m) with h1 | h1
  · obtain ⟨J', rfl⟩ := Ideal.dvd_iff_le.2 h1
    rw [map_mul, absNorm_primeAbove] at h
    exact ⟨J', Nat.eq_of_mul_eq_mul_left hp.pos h, Or.inl rfl⟩
  · obtain ⟨J', rfl⟩ := Ideal.dvd_iff_le.2 h1
    rw [map_mul, absNorm_primeAbove] at h
    exact ⟨J', Nat.eq_of_mul_eq_mul_left hp.pos h, Or.inr rfl⟩

/-- `𝔭₂ = (2, 1 + √−5)`, the prime above `2`. -/
def primeTwo : Ideal ZSqrtNeg5 := primeAbove (1 : ZMod 2) (by decide)

/-- An ideal of norm `2m` is `𝔭₂ J` with `N(J) = m`. -/
lemma exists_eq_primeTwo_mul {J : Ideal ZSqrtNeg5} {m : ℕ} (h : absNorm J = 2 * m) :
    ∃ J' : Ideal ZSqrtNeg5, absNorm J' = m ∧ J = primeTwo * J' := by
  obtain ⟨J', h1, h2 | h2⟩ := exists_eq_primeAbove_mul Nat.prime_two 1 (by decide) h
  · exact ⟨J', h1, h2⟩
  · exact ⟨J', h1, h2⟩

/-- The only ideal of norm `4` is `(2) = 𝔭₂²`. -/
lemma eq_span_two {J : Ideal ZSqrtNeg5} (h : absNorm J = 4) : J = span {(2 : ZSqrtNeg5)} := by
  have key : ∀ K : Ideal ZSqrtNeg5, absNorm K = 4 → K = primeTwo * primeTwo := fun K hK ↦ by
    obtain ⟨K1, h1, rfl⟩ := exists_eq_primeTwo_mul (m := 2) hK
    obtain ⟨K2, h2, rfl⟩ := exists_eq_primeTwo_mul (m := 1) h1
    rw [absNorm_eq_one_iff.1 h2, Ideal.mul_top]
  rw [key J h, key (span {(2 : ZSqrtNeg5)}) (by
    have := absNorm_span_natCast 2
    simpa using this)]

/-- The only ideal of norm `5` is `(√−5)`. -/
lemma eq_span_omega {J : Ideal ZSqrtNeg5} (h : absNorm J = 5) :
    J = span {(ω : ZSqrtNeg5)} := by
  have key : ∀ K : Ideal ZSqrtNeg5, absNorm K = 5 →
      K = primeAbove (0 : ZMod 5) (by decide) := fun K hK ↦ by
    obtain ⟨K1, h1, h2 | h2⟩ := exists_eq_primeAbove_mul (p := 5) (by norm_num) 0 (by decide)
      (J := K) (m := 1) hK
    · rw [h2, absNorm_eq_one_iff.1 h1, Ideal.mul_top]
    · rw [h2, absNorm_eq_one_iff.1 h1, Ideal.mul_top]
      exact primeAbove_congr _ _ neg_zero _
  rw [key J h, key (span {(ω : ZSqrtNeg5)}) (by rw [absNorm_span, norm_eq]; simp)]

/-- The ideals of norm `6` are `(1 + √−5)` and `(1 − √−5)`. -/
lemma eq_span_of_absNorm_six {J : Ideal ZSqrtNeg5} (h : absNorm J = 6) :
    J = span {(⟨1, 1⟩ : ZSqrtNeg5)} ∨ J = span {(⟨1, -1⟩ : ZSqrtNeg5)} := by
  have h3 : Nat.Prime 3 := by norm_num
  have hb : (1 : ZMod 3) * 1 = -5 := by decide
  have key : ∀ K : Ideal ZSqrtNeg5, absNorm K = 6 →
      K = primeTwo * primeAbove (1 : ZMod 3) hb ∨
      K = primeTwo * primeAbove (-1 : ZMod 3) ((neg_mul_neg _ _).trans hb) := fun K hK ↦ by
    obtain ⟨K1, h1, rfl⟩ := exists_eq_primeTwo_mul (m := 3) hK
    obtain ⟨K2, h2, h | h⟩ := exists_eq_primeAbove_mul h3 1 hb (J := K1) (m := 1) h1
    · rw [h, absNorm_eq_one_iff.1 h2, Ideal.mul_top]; exact Or.inl rfl
    · rw [h, absNorm_eq_one_iff.1 h2, Ideal.mul_top]; exact Or.inr rfl
  have e1 : span {(⟨1, 1⟩ : ZSqrtNeg5)} =
      primeTwo * primeAbove (-1 : ZMod 3) ((neg_mul_neg _ _).trans hb) := by
    rcases key (span {(⟨1, 1⟩ : ZSqrtNeg5)}) (by rw [absNorm_span, norm_eq]; rfl) with h | h
    · exfalso
      have hm : (⟨1, 1⟩ : ZSqrtNeg5) ∈ primeAbove (1 : ZMod 3) hb :=
        Ideal.mul_le_right (h ▸ mem_span_singleton_self _)
      rw [mem_primeAbove] at hm
      have h' : (1 : ZMod 3) + 1 * 1 = 0 := by simpa using hm
      exact absurd h' (by decide)
    · exact h
  have e2 : span {(⟨1, -1⟩ : ZSqrtNeg5)} = primeTwo * primeAbove (1 : ZMod 3) hb := by
    rcases key (span {(⟨1, -1⟩ : ZSqrtNeg5)}) (by rw [absNorm_span, norm_eq]; rfl) with h | h
    · exact h
    · exfalso
      have hm : (⟨1, -1⟩ : ZSqrtNeg5) ∈ primeAbove (-1 : ZMod 3) ((neg_mul_neg _ _).trans hb) :=
        Ideal.mul_le_right (h ▸ mem_span_singleton_self _)
      rw [mem_primeAbove] at hm
      have h' : (1 : ZMod 3) + -1 * -1 = 0 := by simpa using hm
      exact absurd h' (by decide)
  rw [e1, e2]
  exact (key J h).symm

/-- **Ideals of norm `≡ ±1 (mod 5)` are principal** (the class group of `ℤ[√−5]` has order
`2`, and the non-principal class has norms `≡ ±2 (mod 5)`): by the pigeonhole principle `I`
contains `α ≠ 0` with `(α) = IJ`, `N(J) ≤ 6`; as `N(α) ≡ 0, ±1 (mod 5)`, `N(J) ∈ {1, 4, 5, 6}`,
and all ideals of these norms are principal. -/
theorem exists_eq_span {I : Ideal ZSqrtNeg5} (h : absNorm I % 5 = 1 ∨ absNorm I % 5 = 4) :
    ∃ β : ZSqrtNeg5, I = span {β} := by
  have hI : I ≠ ⊥ := by
    rintro rfl
    simp at h
  obtain ⟨α, hαI, hα0, hle⟩ := exists_mem_norm_le hI
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 ((span_singleton_le_iff_mem I).2 hαI)
  have hN : α.norm.natAbs = absNorm I * absNorm J := by rw [← absNorm_span, hJ, map_mul]
  have hn0 : absNorm I ≠ 0 := absNorm_eq_zero_iff.not.2 hI
  have hmod := norm_emod_five α
  have hnn := norm_nonneg α
  have hne : α.norm ≠ 0 := norm_eq_zero.not.2 hα0
  set n := absNorm I
  set j := absNorm J
  have hj6 : j ≤ 6 := by
    have h1 : n * j ≤ 6 * n := by omega
    nlinarith [Nat.pos_of_ne_zero hn0]
  have hj : j = 1 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
    have h1 : (n * j) % 5 = 0 ∨ (n * j) % 5 = 1 ∨ (n * j) % 5 = 4 := by omega
    have hj0 : j ≠ 0 := by
      rintro h0
      rw [h0, mul_zero] at hN
      omega
    rw [Nat.mul_mod] at h1
    have h5 := Nat.mod_lt n (by norm_num : 5 > 0)
    generalize n % 5 = r at *
    interval_cases j <;> omega
  obtain ⟨γ, hγ0, hγ⟩ : ∃ γ : ZSqrtNeg5, γ ≠ 0 ∧ J = span {γ} := by
    rcases hj with h1 | h4 | h5 | h6
    · exact ⟨1, one_ne_zero, by rw [absNorm_eq_one_iff.1 h1, Ideal.span_singleton_one]⟩
    · refine ⟨2, fun h0 ↦ ?_, eq_span_two h4⟩
      have := congrArg QuadraticAlgebra.re h0
      simp at this
    · refine ⟨ω, fun h0 ↦ ?_, eq_span_omega h5⟩
      have := congrArg QuadraticAlgebra.im h0
      simp at this
    · rcases eq_span_of_absNorm_six h6 with h | h
      · refine ⟨_, fun h0 ↦ ?_, h⟩
        have := congrArg QuadraticAlgebra.re h0
        simp at this
      · refine ⟨_, fun h0 ↦ ?_, h⟩
        have := congrArg QuadraticAlgebra.re h0
        simp at this
  exact exists_eq_span_of_mul hγ0 (hγ ▸ hJ)

/-! ## The representations by `s² + 5k²` -/

/-- Two elements generate the same ideal iff they differ by a sign. -/
lemma span_eq_span_iff {z γ : ZSqrtNeg5} : span {z} = span {γ} ↔ z = γ ∨ z = -γ := by
  rw [span_singleton_eq_span_singleton]
  constructor
  · rintro ⟨u, rfl⟩
    rcases (isUnit_iff (u : ZSqrtNeg5)).1 u.isUnit with h | h <;> rw [h]
    · exact Or.inl (by ring)
    · exact Or.inr (by ring)
  · rintro (rfl | rfl)
    · exact Associated.refl _
    · exact ⟨-1, by simp⟩

lemma abs_le_of_sq_add_five_sq {s k M : ℤ} (h : s ^ 2 + 5 * k ^ 2 = M) :
    (-M ≤ s ∧ s ≤ M) ∧ -M ≤ k ∧ k ≤ M := by
  have h1 := Int.le_self_sq s
  have h2 := Int.le_self_sq (-s)
  have h3 := Int.le_self_sq k
  have h4 := Int.le_self_sq (-k)
  rw [neg_sq] at h2 h4
  have h5 := sq_nonneg s
  have h6 := sq_nonneg k
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **The number of representations by `s² + 5k²`** (classical): for `M ≡ ±1 (mod 5)`,
`#{(s, k) ∈ ℤ² : s² + 5k² = M} = 2Σ_{d∣M} χ₋₄(d)χ₅(d) = 2Σ_{d∣M} χ₋₂₀(d)`. -/
theorem card_sq_add_five_sq {M : ℕ} (hM : M % 5 = 1 ∨ M % 5 = 4) :
    ((((Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)).filter
      fun p : ℤ × ℤ ↦ p.1 ^ 2 + 5 * p.2 ^ 2 = (M : ℤ)).card : ℤ) =
    2 * ∑ d ∈ M.divisors, chi4 d * chi5 d := by
  classical
  have hM0 : M ≠ 0 := by
    rintro rfl
    simp at hM
  set T := ((Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)).filter
    fun p : ℤ × ℤ ↦ p.1 ^ 2 + 5 * p.2 ^ 2 = (M : ℤ) with hT
  have hmemT : ∀ a : ℤ × ℤ, a ∈ T ↔ a.1 ^ 2 + 5 * a.2 ^ 2 = (M : ℤ) := fun a ↦ by
    rw [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨abs_le_of_sq_add_five_sq h, h⟩⟩
  set S := (finite_absNorm M).toFinset with hS
  set g : ℤ × ℤ → Ideal ZSqrtNeg5 := fun a ↦ span {(⟨a.1, a.2⟩ : ZSqrtNeg5)} with hg
  have hmap : Set.MapsTo g T S := by
    intro a ha
    rw [Finset.mem_coe, hmemT] at ha
    rw [Finset.mem_coe, hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hg, absNorm_span, norm_eq]
    simp only
    rw [ha, Int.natAbs_natCast]
  have hfib : ∀ I ∈ S, (T.filter fun a ↦ g a = I).card = 2 := by
    intro I hI
    have hIM : absNorm I = M := by
      rw [hS, Set.Finite.mem_toFinset] at hI
      exact hI
    obtain ⟨γ, rfl⟩ := exists_eq_span (I := I) (by rw [hIM]; exact hM)
    have hγ : γ.re ^ 2 + 5 * γ.im ^ 2 = (M : ℤ) := by
      rw [absNorm_span] at hIM
      rw [← hIM, ← norm_eq, Int.natAbs_of_nonneg (norm_nonneg γ)]
    have e : (T.filter fun a ↦ g a = span {γ}) = {(γ.re, γ.im), (-γ.re, -γ.im)} := by
      ext a
      rw [Finset.mem_filter, hmemT, Finset.mem_insert, Finset.mem_singleton, hg]
      simp only
      rw [span_eq_span_iff]
      constructor
      · rintro ⟨-, h | h⟩
        · left; rw [← h]
        · right; rw [← neg_eq_iff_eq_neg] at h; rw [← h]; simp
      · rintro (h | h)
        · rw [h]; exact ⟨hγ, Or.inl rfl⟩
        · rw [h]
          refine ⟨by simpa using hγ, Or.inr ?_⟩
          ext <;> simp
    rw [e, Finset.card_pair]
    intro h
    rw [Prod.mk.injEq] at h
    have h1 : γ.re = 0 := by omega
    have h2 : γ.im = 0 := by omega
    rw [h1, h2] at hγ
    have h0 : (M : ℤ) = 0 := by rw [← hγ]; norm_num
    exact hM0 (by exact_mod_cast h0)
  rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.sum_congr rfl hfib, Finset.sum_const,
    smul_eq_mul, ← rD, ← rI_eq_rD hM0, rI, Set.ncard_eq_toFinset_card _ (finite_absNorm M)]
  push_cast
  ring

/-! ## All `M ≥ 1` -/

/-- The integer points `(s, k)` with `s² + 5k² = M` (they lie in the box `|s|, |k| ≤ M`). -/
def rep (M : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)).filter
    fun p : ℤ × ℤ ↦ p.1 ^ 2 + 5 * p.2 ^ 2 = (M : ℤ)

lemma mem_rep {M : ℕ} {a : ℤ × ℤ} : a ∈ rep M ↔ a.1 ^ 2 + 5 * a.2 ^ 2 = (M : ℤ) := by
  rw [rep, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨abs_le_of_sq_add_five_sq h, h⟩⟩

/-- `card_sq_add_five_sq` in terms of `rep` and `rD`. -/
lemma card_rep {M : ℕ} (hM : M % 5 = 1 ∨ M % 5 = 4) : ((rep M).card : ℤ) = 2 * rD M :=
  card_sq_add_five_sq hM

/-- No representation of `M ≡ ±2 (mod 5)`. -/
lemma card_rep_eq_zero {M : ℕ} (hM : M % 5 = 2 ∨ M % 5 = 3) : (rep M).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rw [mem_rep] at ha
  have h := norm_emod_five ⟨a.1, a.2⟩
  rw [norm_eq] at h
  simp only at h
  omega

/-- `s² + 5k² = 5M` iff `s = 5k'` and `k² + 5k'² = M`. -/
lemma card_rep_five_mul (M : ℕ) : (rep (5 * M)).card = (rep M).card := by
  symm
  refine Finset.card_bij (fun a _ ↦ (5 * a.2, a.1)) (fun a ha ↦ ?_) (fun a _ b _ h ↦ ?_)
    (fun b hb ↦ ?_)
  · rw [mem_rep] at ha ⊢
    push_cast
    linear_combination 5 * ha
  · rw [Prod.mk.injEq] at h
    ext <;> omega
  · rw [mem_rep] at hb
    push_cast at hb
    have h5 : (5 : ℤ) ∣ b.1 ^ 2 := ⟨M - b.2 ^ 2, by linarith⟩
    obtain ⟨c, hc⟩ := (Int.prime_iff_natAbs_prime.2 (by norm_num)).dvd_of_dvd_pow h5
    refine ⟨(b.2, c), ?_, ?_⟩
    · rw [mem_rep]
      rw [hc] at hb
      simp only
      linarith
    · ext
      · exact hc.symm
      · rfl

lemma rD_five_mul {M : ℕ} (hM : M ≠ 0) : rD (5 * M) = rD M := by
  rw [rD_mul_prime (by norm_num) hM, show chi5 5 = 0 by simp [chi5]]
  ring

/-- **The number of representations of any `5^a M`, `5 ∤ M`, by `s² + 5k²`** is
`(1 + χ₅(M))Σ_{d∣5^a M} χ₋₄(d)χ₅(d)`: twice the divisor sum for `M ≡ ±1 (mod 5)`, and `0` for
`M ≡ ±2 (mod 5)`. -/
theorem card_rep_pow_mul (a : ℕ) {M : ℕ} (hM : M % 5 ≠ 0) :
    ((rep (5 ^ a * M)).card : ℤ) = (1 + chi5 M) * rD (5 ^ a * M) := by
  induction a with
  | zero =>
    rw [pow_zero, one_mul]
    by_cases h : M % 5 = 1 ∨ M % 5 = 4
    · rw [card_rep h, chi5_of_mod.1 h]; ring
    · have h' : M % 5 = 2 ∨ M % 5 = 3 := by omega
      rw [card_rep_eq_zero h', chi5_of_mod.2.1 h']; simp
  | succ a ih =>
    have h0 : 5 ^ a * M ≠ 0 := mul_ne_zero (by positivity) (by rintro rfl; simp at hM)
    rw [pow_succ', mul_assoc, card_rep_five_mul, rD_five_mul h0, ih]

end QSeries.Arithmetic.SqrtNegFive
