module

public import MockTheta.N25P312B
public import MockTheta.N25P311
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-!
# v235 Theorem 246, part 1: the odd coefficients of `ψ₀`, `ψ₁`, `f₀`, `f₁`

`docs/addendum-v235.md` §5 (repeated in `docs/addendum-v244.md`, Corollary 106 (1)). Let
`D = 60n − 1` and `c(n) = c(ψ₀; n)` (`n ≥ 1`; also `c(f₀; n)` for odd `n`), or `D = 60n + 11`
and `c(n) = c(ψ₁; n)` (`n ≥ 0`; also `c(f₁; n)` for even `n`), and write `D = D₀f²` with `D₀`
squarefree. Then `c(n)` is odd iff `D₀ = p` is prime and `v_p(D) ≡ 1 (mod 4)`; and a prime `D₀`
is `≡ 11, 59 (mod 60)` (`n25_theorem246_1`).

* `n25_i_sqfree_exists`, `n25_i_sqfree_unique`: the decomposition `D = D₀f²`, `D₀` squarefree,
  exists and is unique for `D > 0`;
* `n25_i_form_sqfree`: `D = p^{4a+1}m²` with `p` prime, `p ∤ m` iff `D₀` is prime and
  `v_{D₀}(D) ≡ 1 (mod 4)`;
* `n25_i_form_iff`: the same condition as `∃ p f, p prime, D = pf², v_p(D) ≡ 1 (mod 4)`;
* `n25_i_T246_1_exists`: part 1 in this existential form.

The proof is the one of the text: part 1 is Lemma P312 (c) (`n25_lemmaP312_c`), and the
coefficients of `f₀` at odd `n`, of `f₁` at even `n` are those of `ψ₀`, `ψ₁` by Lemma P311 (a)
(`n25_lemmaP311_a`).
-/

@[expose] public section

open Finset PowerSeries

namespace MockTheta.N25

/-! ## The squarefree part -/

/-- Every `D` is `D₀f²` with `D₀` squarefree. -/
lemma n25_i_sqfree_exists (D : ℕ) : ∃ D₀ f : ℕ, Squarefree D₀ ∧ D = D₀ * f ^ 2 := by
  obtain ⟨b, a, h, ha⟩ := exists_sq_mul_squarefree D
  exact ⟨a, b, ha, by rw [← h, mul_comm]⟩

/-- The decomposition `D = D₀f²` with `D₀` squarefree is unique (for `D ≠ 0`). -/
lemma n25_i_sqfree_unique {a b f g : ℕ} (ha : Squarefree a) (hb : Squarefree b) (hf : f ≠ 0)
    (h : a * f ^ 2 = b * g ^ 2) : a = b ∧ f = g := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := hb.ne_zero
  have hg : g ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, mul_zero] at h
    exact mul_ne_zero ha0 (pow_ne_zero 2 hf) h
  have hab : a = b := by
    refine Nat.eq_of_factorization_eq ha0 hb0 fun q ↦ ?_
    have e := congrArg (fun N : ℕ ↦ N.factorization q) h
    simp only [Nat.factorization_mul ha0 (pow_ne_zero 2 hf),
      Nat.factorization_mul hb0 (pow_ne_zero 2 hg), Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul] at e
    have h1 := ha.natFactorization_le_one q
    have h2 := hb.natFactorization_le_one q
    omega
  refine ⟨hab, ?_⟩
  rw [hab] at h
  exact Nat.pow_left_injective two_ne_zero (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hb0) h)

/-- For `D = D₀f² > 0` with `D₀` squarefree: `D = p^{4a+1}m²` with `p` prime and `p ∤ m` iff
`D₀` is prime and `v_{D₀}(D) ≡ 1 (mod 4)`. -/
lemma n25_i_form_sqfree {D D₀ f : ℕ} (hD : 0 < D) (h0 : Squarefree D₀) (h : D = D₀ * f ^ 2) :
    (∃ p a m : ℕ, p.Prime ∧ ¬ p ∣ m ∧ D = p ^ (4 * a + 1) * m ^ 2) ↔
      D₀.Prime ∧ D.factorization D₀ % 4 = 1 := by
  have hf : f ≠ 0 := by rintro rfl; simp at h; omega
  constructor
  · rintro ⟨p, a, m, hp, hm, e⟩
    have hm0 : m ≠ 0 := by rintro rfl; simp at e; omega
    have e2 : D₀ * f ^ 2 = p * (p ^ (2 * a) * m) ^ 2 := by rw [← h, e]; ring
    obtain ⟨rfl, -⟩ := n25_i_sqfree_unique h0 hp.squarefree hf e2
    refine ⟨hp, ?_⟩
    rw [e, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero 2 hm0),
      Nat.factorization_pow, Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hm]
    simp only [smul_eq_mul]
    omega
  · rintro ⟨hp, hv⟩
    obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hf D₀ hp.ne_one
    have hm0 : m ≠ 0 := by rintro rfl; simp at hf
    have e2 : D = D₀ ^ (2 * e + 1) * m ^ 2 := by rw [h]; ring
    rw [e2, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero 2 hm0),
      Nat.factorization_pow, Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hm] at hv
    simp only [smul_eq_mul] at hv
    refine ⟨D₀, e / 2, m, hp, hm, ?_⟩
    rw [e2, show 4 * (e / 2) + 1 = 2 * e + 1 by omega]

/-- `D = p^{4a+1}m²` with `p` prime, `p ∤ m` iff `D = pf²` with `p` prime and
`v_p(D) ≡ 1 (mod 4)` (`D > 0`). -/
lemma n25_i_form_iff {D : ℕ} (hD : 0 < D) :
    (∃ p a m : ℕ, p.Prime ∧ ¬ p ∣ m ∧ D = p ^ (4 * a + 1) * m ^ 2) ↔
      ∃ p f : ℕ, p.Prime ∧ D = p * f ^ 2 ∧ D.factorization p % 4 = 1 := by
  constructor
  · rintro ⟨p, a, m, hp, hm, e⟩
    have e2 : D = p * (p ^ (2 * a) * m) ^ 2 := by rw [e]; ring
    exact ⟨p, _, hp, e2, ((n25_i_form_sqfree hD hp.squarefree e2).1 ⟨p, a, m, hp, hm, e⟩).2⟩
  · rintro ⟨p, f, hp, e, hv⟩
    exact (n25_i_form_sqfree hD hp.squarefree e).2 ⟨hp, hv⟩

/-! ## Theorem 246, part 1 -/

/-- Part 1 for one coefficient: if `c` is odd iff `D = p^{4a+1}m²` (`p ≡ 11, 59 (mod 60)` prime,
`p ∤ m`), with `D ≡ 11, 59 (mod 60)`, then the rule in terms of the squarefree part holds. -/
lemma n25_i_rule {D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) {c : ℤ}
    (hc : Odd c ↔ ∃ p a m : ℕ, p.Prime ∧ (p % 60 = 11 ∨ p % 60 = 59) ∧ ¬ p ∣ m ∧
      D = p ^ (4 * a + 1) * m ^ 2) {D₀ f : ℕ} (h0 : Squarefree D₀) (h : D = D₀ * f ^ 2) :
    (Odd c ↔ D₀.Prime ∧ D.factorization D₀ % 4 = 1) ∧
      (D₀.Prime → D₀ % 60 = 11 ∨ D₀ % 60 = 59) := by
  refine ⟨?_, fun hp ↦ ?_⟩
  · rw [hc, ← n25_i_form_sqfree (by omega) h0 h]
    constructor
    · rintro ⟨p, a, m, hp, -, hm, e⟩
      exact ⟨p, a, m, hp, hm, e⟩
    · rintro ⟨p, a, m, hp, hm, e⟩
      exact ⟨p, a, m, hp, n25_i_form_mod hD e, hm, e⟩
  · exact n25_i_form_mod (a := 0) (m := f) hD (by rw [h]; ring)

/-- **Theorem 246, part 1** (v235 §5; v244 Corollary 106 (1)): let `D = 60n − 1`,
`c(n) = c(ψ₀; n)` (`n ≥ 1`; also `c(f₀; n)` for odd `n`), or `D = 60n + 11`, `c(n) = c(ψ₁; n)`
(`n ≥ 0`; also `c(f₁; n)` for even `n`), and write `D = D₀f²` with `D₀` squarefree. Then `c(n)` is
odd if and only if `D₀ = p` is prime (necessarily `p ≡ 11, 59 (mod 60)`) and
`v_p(D) ≡ 1 (mod 4)`.

Scope: part 1 only (part 2, the residues modulo `4` of the even coefficients, is not
formalised here). `c(ψ₀; n) = n25_dcψ0 n`, `c(ψ₁; n) = n25_dcψ1 n` (`MockTheta/N25DDefs.lean`),
`c(f₀; n)`, `c(f₁; n)` are the coefficients of the integer power series `n25_gf0`, `n25_gf1`
(`MockTheta/N25GFifth.lean`); the coefficient `c` ranges over the two possibilities of the text.
"Write `D = D₀f²` with `D₀` squarefree" is the quantification over all `D₀ f : ℕ` with
`Squarefree D₀` and `D = D₀ * f ^ 2` (such a pair exists and is unique:
`n25_i_sqfree_exists`, `n25_i_sqfree_unique`); `v_p(D)` is `D.factorization D₀`, and `60n − 1`
is a natural number. The clause "necessarily `p ≡ 11, 59 (mod 60)`" is proved for every prime
`D₀`, also when `v_p(D) ≢ 1 (mod 4)`. An equivalent form without `D₀` is
`n25_i_T246_1_exists`. The equality of the coefficients of `f₀`, `f₁` with those of `ψ₀`, `ψ₁`
is Lemma P311 (a) (`n25_lemmaP311_a`), and the rest is Lemma P312 (c), as in the text.
No hypothesis.
[formalises: v235 Theorem 246 (1)] -/
theorem n25_theorem246_1 :
    (∀ n : ℕ, 1 ≤ n → ∀ c : ℤ, c = n25_dcψ0 n ∨ (n % 2 = 1 ∧ c = coeff n n25_gf0) →
      ∀ D₀ f : ℕ, Squarefree D₀ → 60 * n - 1 = D₀ * f ^ 2 →
        (Odd c ↔ D₀.Prime ∧ (60 * n - 1).factorization D₀ % 4 = 1) ∧
          (D₀.Prime → D₀ % 60 = 11 ∨ D₀ % 60 = 59)) ∧
    ∀ n : ℕ, ∀ c : ℤ, c = n25_dcψ1 n ∨ (n % 2 = 0 ∧ c = coeff n n25_gf1) →
      ∀ D₀ f : ℕ, Squarefree D₀ → 60 * n + 11 = D₀ * f ^ 2 →
        (Odd c ↔ D₀.Prime ∧ (60 * n + 11).factorization D₀ % 4 = 1) ∧
          (D₀.Prime → D₀ % 60 = 11 ∨ D₀ % 60 = 59) := by
  obtain ⟨hc0, hc1⟩ := n25_lemmaP312_c
  obtain ⟨hf0, hf1, -, -⟩ := n25_lemmaP311_a
  refine ⟨fun n hn c hc D₀ f h0 h ↦ ?_, fun n c hc D₀ f h0 h ↦ ?_⟩
  · have e : c = n25_dcψ0 n := by
      rcases hc with rfl | ⟨hodd, rfl⟩
      · rfl
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
        exact hf0 m
    rw [e]
    exact n25_i_rule (by omega) (hc0 n hn).2 h0 h
  · have e : c = n25_dcψ1 n := by
      rcases hc with rfl | ⟨heven, rfl⟩
      · rfl
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
        exact hf1 m
    rw [e]
    exact n25_i_rule (by omega) (hc1 n).2 h0 h

/-- Theorem 246, part 1, without naming the squarefree part: `c(n)` is odd iff `D = pf²` with
`p` prime and `v_p(D) ≡ 1 (mod 4)`; here `p` is the squarefree part of `D`
(`n25_i_sqfree_unique`) and `p ≡ 11, 59 (mod 60)`. -/
theorem n25_i_T246_1_exists :
    (∀ n : ℕ, 1 ≤ n → ∀ c : ℤ, c = n25_dcψ0 n ∨ (n % 2 = 1 ∧ c = coeff n n25_gf0) →
      (Odd c ↔ ∃ p f : ℕ, p.Prime ∧ 60 * n - 1 = p * f ^ 2 ∧
        (60 * n - 1).factorization p % 4 = 1) ∧
      ∀ p f : ℕ, p.Prime → 60 * n - 1 = p * f ^ 2 → p % 60 = 11 ∨ p % 60 = 59) ∧
    ∀ n : ℕ, ∀ c : ℤ, c = n25_dcψ1 n ∨ (n % 2 = 0 ∧ c = coeff n n25_gf1) →
      (Odd c ↔ ∃ p f : ℕ, p.Prime ∧ 60 * n + 11 = p * f ^ 2 ∧
        (60 * n + 11).factorization p % 4 = 1) ∧
      ∀ p f : ℕ, p.Prime → 60 * n + 11 = p * f ^ 2 → p % 60 = 11 ∨ p % 60 = 59 := by
  obtain ⟨h0, h1⟩ := n25_theorem246_1
  refine ⟨fun n hn c hc ↦ ⟨⟨fun hodd ↦ ?_, ?_⟩, fun p f hp e ↦ ?_⟩,
    fun n c hc ↦ ⟨⟨fun hodd ↦ ?_, ?_⟩, fun p f hp e ↦ ?_⟩⟩
  · obtain ⟨D₀, f, hsq, e⟩ := n25_i_sqfree_exists (60 * n - 1)
    obtain ⟨hp, hv⟩ := ((h0 n hn c hc D₀ f hsq e).1).1 hodd
    exact ⟨D₀, f, hp, e, hv⟩
  · rintro ⟨p, f, hp, e, hv⟩
    exact ((h0 n hn c hc p f hp.squarefree e).1).2 ⟨hp, hv⟩
  · exact (h0 n hn _ (Or.inl rfl) p f hp.squarefree e).2 hp
  · obtain ⟨D₀, f, hsq, e⟩ := n25_i_sqfree_exists (60 * n + 11)
    obtain ⟨hp, hv⟩ := ((h1 n c hc D₀ f hsq e).1).1 hodd
    exact ⟨D₀, f, hp, e, hv⟩
  · rintro ⟨p, f, hp, e, hv⟩
    exact ((h1 n c hc p f hp.squarefree e).1).2 ⟨hp, hv⟩
  · exact (h1 n _ (Or.inl rfl) p f hp.squarefree e).2 hp

end MockTheta.N25
