module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic

/-!
# Homomorphisms of `SL₂(ℤ)` that factor through `SL₂(𝔽₅)`: a normal form

Let `P` be a group with elements `s, t, e` such that

  `s² = e² = t⁵ = (st)³ = 1`, `es = se`, `tet = e`, `st²s = t²set²`

(`IcoRel s t e`). Then for every homomorphism `φ : SL₂(ℤ) → P` with `φ(S) = s`, `φ(T) = t` and
every `γ = (a b; c d)`:

  `φ(γ) = t^{ab} e^{ε(d)}` if `5 ∣ c`,  `φ(γ) = t^{a/c} s e^{ε(c)} t^{d/c}` if `5 ∤ c`,

with the exponents read modulo `5` and `ε(x) = 1` for `x ≡ ±2`, `0` for `x ≡ ±1 (mod 5)`
(`IcoRel.map_eq_eval`; the right-hand sides are `IcoCode.eval` of `IcoCode.ofEntries`). In
particular `φ(γ)` depends on `γ` modulo `5` only. This is the Bruhat decomposition of
`SL₂(𝔽₅)`, with `e` in the place of `diag(2, 3)`; no presentation of `SL₂(𝔽₅)` is used: the
normal form is carried along a word in `S`, `T` (`SpecialLinearGroup.SL2Z_generators`).
-/

@[expose] public section

open ModularGroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace QSeries.Modular

/-- The normal forms `t^i e^ε` (`B i ε`) and `t^i s e^ε t^j` (`C i ε j`). -/
inductive IcoCode
  | B (i : ZMod 5) (ε : Bool)
  | C (i : ZMod 5) (ε : Bool) (j : ZMod 5)
  deriving DecidableEq

namespace IcoCode

/-- `x ≡ ±2 (mod 5)`. -/
def two (x : ZMod 5) : Bool := decide (x = 2 ∨ x = 3)

/-- The normal form of a matrix `(a b; c d)` over `𝔽₅` (`1/c = c³`). -/
def ofEntries (a b c d : ZMod 5) : IcoCode :=
  if c = 0 then B (a * b) (two d) else C (a * c ^ 3) (two c) (d * c ^ 3)

/-- Multiplication by `t` on the right. -/
def stepT : IcoCode → IcoCode
  | B i ε => B (if ε then i - 1 else i + 1) ε
  | C i ε j => C i ε (j + 1)

/-- Multiplication by `s` on the right. -/
def stepS : IcoCode → IcoCode
  | B i ε => C i ε 0
  | C i ε j => if j = 0 then B i ε else
      if ε then C (i + j ^ 3) (!two (-j)) (-j ^ 3) else C (i - j ^ 3) (two j) (-j ^ 3)

lemma ofEntries_T : ∀ a b c d : ZMod 5, a * d - b * c = 1 →
    ofEntries a (a + b) c (c + d) = stepT (ofEntries a b c d) := by decide +kernel

lemma ofEntries_S : ∀ a b c d : ZMod 5, a * d - b * c = 1 →
    ofEntries b (-a) d (-c) = stepS (ofEntries a b c d) := by decide +kernel

lemma ofEntries_neg : ∀ a b c d : ZMod 5,
    ofEntries (-a) (-b) (-c) (-d) = ofEntries a b c d := by decide +kernel

variable {P : Type*} [Group P]

/-- The element of the group that belongs to a normal form. -/
def eval (s t e : P) : IcoCode → P
  | B i ε => t ^ i.val * (if ε then e else 1)
  | C i ε j => t ^ i.val * s * (if ε then e else 1) * t ^ j.val

lemma map_eval {Q : Type*} [Group Q] (f : P →* Q) (s t e : P) (x : IcoCode) :
    f (eval s t e x) = eval (f s) (f t) (f e) x := by
  cases x with
  | B i ε => cases ε <;> simp [eval]
  | C i ε j => cases ε <;> simp [eval]

end IcoCode

/-- The relations `s² = e² = t⁵ = (st)³ = 1`, `es = se`, `tet = e`, `st²s = t²set²`. -/
structure IcoRel {P : Type*} [Group P] (s t e : P) : Prop where
  ss : s * s = 1
  ee : e * e = 1
  t5 : t ^ 5 = 1
  st3 : (s * t) ^ 3 = 1
  es : e * s = s * e
  tet : t * e * t = e
  r4 : s * t ^ 2 * s = t ^ 2 * s * e * t ^ 2

namespace IcoRel

open IcoCode

variable {P : Type*} [Group P] {s t e : P}

lemma s_inv (h : IcoRel s t e) : s⁻¹ = s := inv_eq_of_mul_eq_one_left h.ss

lemma e_inv (h : IcoRel s t e) : e⁻¹ = e := inv_eq_of_mul_eq_one_left h.ee

lemma pow_mod (h : IcoRel s t e) (n : ℕ) : t ^ (n % 5) = t ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 5, pow_add, pow_mul, h.t5, one_pow, mul_one]

lemma pow_val_add (h : IcoRel s t e) (i j : ZMod 5) :
    t ^ (i + j).val = t ^ i.val * t ^ j.val := by
  rw [ZMod.val_add, h.pow_mod, pow_add]

lemma pow_val_neg (h : IcoRel s t e) (i : ZMod 5) : t ^ (-i).val = (t ^ i.val)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.pow_val_add, neg_add_cancel, ZMod.val_zero, pow_zero])

lemma e_mul_t (h : IcoRel s t e) : e * t = t⁻¹ * e := by
  rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, h.tet]

lemma e_mul_pow (h : IcoRel s t e) (n : ℕ) : e * t ^ n = (t ^ n)⁻¹ * e := by
  have h1 : SemiconjBy e t t⁻¹ := h.e_mul_t
  have := h1.pow_right n
  rw [inv_pow] at this
  exact this

lemma e_mul_pow_val (h : IcoRel s t e) (i : ZMod 5) :
    e * t ^ i.val = t ^ (-i).val * e := by
  rw [h.pow_val_neg, h.e_mul_pow]

lemma pow_val_mul_e (h : IcoRel s t e) (i : ZMod 5) :
    t ^ i.val * e = e * t ^ (-i).val := by
  rw [h.e_mul_pow_val, neg_neg]

lemma sts (h : IcoRel s t e) : s * t * s = t⁻¹ * s * t⁻¹ := by
  have h3 : s * t * s * (t * s * t) = 1 := by
    have := h.st3
    simpa [pow_succ, mul_assoc] using this
  rw [eq_inv_of_mul_eq_one_left h3, mul_inv_rev, mul_inv_rev, h.s_inv, mul_assoc]

lemma sTs (h : IcoRel s t e) : s * t⁻¹ * s = t * s * t := by
  have := congrArg Inv.inv h.sts
  simp only [mul_inv_rev, inv_inv, h.s_inv] at this
  simpa [mul_assoc] using this

lemma r4_inv (h : IcoRel s t e) :
    s * (t ^ 2)⁻¹ * s = (t ^ 2)⁻¹ * s * e * (t ^ 2)⁻¹ := by
  have := congrArg Inv.inv h.r4
  simp only [mul_inv_rev, h.s_inv, h.e_inv] at this
  rw [mul_assoc, this, ← mul_assoc e s, h.es]
  simp only [mul_assoc]

lemma t_pow_four (h : IcoRel s t e) : t ^ 4 = t⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h.t5)

lemma t_pow_three (h : IcoRel s t e) : t ^ 3 = (t ^ 2)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact h.t5)

/-- `s t^j s = t^{−1/j} s e^{ε(j)} t^{−1/j}` for `j ≢ 0 (mod 5)`. -/
lemma base (h : IcoRel s t e) {j : ZMod 5} (hj : j ≠ 0) :
    s * t ^ j.val * s =
      t ^ (-j ^ 3).val * s * (if two j then e else 1) * t ^ (-j ^ 3).val := by
  have hc : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by revert j; decide
  rcases hc with rfl | rfl | rfl | rfl
  · rw [show (1 : ZMod 5).val = 1 from rfl, show (-(1 : ZMod 5) ^ 3).val = 4 by decide,
      show two (1 : ZMod 5) = false by decide, h.t_pow_four, pow_one]
    simpa using h.sts
  · rw [show (2 : ZMod 5).val = 2 from rfl, show (-(2 : ZMod 5) ^ 3).val = 2 by decide,
      show two (2 : ZMod 5) = true by decide]
    simpa using h.r4
  · rw [show (3 : ZMod 5).val = 3 from rfl, show (-(3 : ZMod 5) ^ 3).val = 3 by decide,
      show two (3 : ZMod 5) = true by decide, h.t_pow_three]
    simpa using h.r4_inv
  · rw [show (4 : ZMod 5).val = 4 from rfl, show (-(4 : ZMod 5) ^ 3).val = 1 by decide,
      show two (4 : ZMod 5) = false by decide, h.t_pow_four, pow_one]
    simpa using h.sTs

theorem eval_stepT (h : IcoRel s t e) (x : IcoCode) :
    eval s t e (stepT x) = eval s t e x * t := by
  have h1 : (1 : ZMod 5).val = 1 := rfl
  cases x with
  | B i ε =>
    cases ε
    · simp [eval, stepT, h.pow_val_add, h1]
    · simp only [eval, stepT, ↓reduceIte]
      rw [sub_eq_add_neg, h.pow_val_add, h.pow_val_neg, h1, pow_one, mul_assoc, mul_assoc,
        h.e_mul_t]
  | C i ε j => simp [eval, stepT, h.pow_val_add, h1, mul_assoc]

theorem eval_stepS (h : IcoRel s t e) (x : IcoCode) :
    eval s t e (stepS x) = eval s t e x * s := by
  cases x with
  | B i ε =>
    cases ε
    · simp [eval, stepS]
    · simp only [eval, stepS, ↓reduceIte, ZMod.val_zero, pow_zero, mul_one]
      rw [mul_assoc, mul_assoc, h.es]
  | C i ε j =>
    by_cases hj : j = 0
    · subst hj
      cases ε
      · simp [eval, stepS, mul_assoc, h.ss]
      · simp only [eval, stepS, ↓reduceIte, ZMod.val_zero, pow_zero, mul_one]
        rw [mul_assoc (t ^ i.val * s), h.es, mul_assoc (t ^ i.val), ← mul_assoc s, h.ss,
          one_mul]
    · cases ε
      · simp only [eval, stepS, hj, ↓reduceIte, Bool.false_eq_true, mul_one]
        rw [sub_eq_add_neg, h.pow_val_add, mul_assoc (t ^ i.val) s,
          mul_assoc (t ^ i.val) (s * t ^ j.val), h.base hj]
        simp only [mul_assoc]
      · simp only [eval, stepS, hj, ↓reduceIte]
        have hb := h.base (j := -j) (neg_ne_zero.2 hj)
        rw [show (-(-j) ^ 3 : ZMod 5) = j ^ 3 by ring] at hb
        have he : (if two (-j) then e else 1) * e = if (!two (-j)) = true then e else 1 := by
          cases two (-j) <;> simp [h.ee]
        calc t ^ (i + j ^ 3).val * s * (if (!two (-j)) = true then e else 1) *
              t ^ (-j ^ 3).val
            = t ^ i.val * (t ^ (j ^ 3).val * s * (if two (-j) then e else 1) *
              (t ^ (j ^ 3).val * e)) := by
              rw [h.pow_val_mul_e, h.pow_val_add, ← he]; simp only [mul_assoc]
          _ = t ^ i.val * (s * t ^ (-j).val * s * e) := by rw [hb]; simp only [mul_assoc]
          _ = t ^ i.val * s * e * t ^ j.val * s := by
              rw [mul_assoc (s * t ^ (-j).val), ← h.es, ← mul_assoc (s * t ^ (-j).val),
                mul_assoc s (t ^ (-j).val), ← h.e_mul_pow_val]
              simp only [mul_assoc]

/-- The normal form of the entries of `γ` modulo `5`. -/
def _root_.QSeries.Modular.IcoCode.ofSL (g : SL(2, ℤ)) : IcoCode :=
  ofEntries (g 0 0 : ZMod 5) (g 0 1 : ZMod 5) (g 1 0 : ZMod 5) (g 1 1 : ZMod 5)

lemma det_zmod (g : SL(2, ℤ)) :
    ((g 0 0 : ℤ) : ZMod 5) * (g 1 1 : ℤ) - ((g 0 1 : ℤ) : ZMod 5) * (g 1 0 : ℤ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  have := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at this
  exact this

lemma ofSL_mul_T (g : SL(2, ℤ)) : ofSL (g * T) = stepT (ofSL g) := by
  rw [ofSL, ofSL, ← ofEntries_T _ _ _ _ (det_zmod g)]
  simp [coe_T, Matrix.mul_apply, Fin.sum_univ_two]

lemma ofSL_mul_S (g : SL(2, ℤ)) : ofSL (g * S) = stepS (ofSL g) := by
  rw [ofSL, ofSL, ← ofEntries_S _ _ _ _ (det_zmod g)]
  simp [coe_S, Matrix.mul_apply, Fin.sum_univ_two]

lemma ofSL_neg (g : SL(2, ℤ)) : ofSL (-g) = ofSL g := by
  rw [ofSL, ofSL, ← ofEntries_neg]
  simp

/-- **The normal form of `φ(γ)`**: a homomorphism `φ : SL₂(ℤ) → P` whose values `s = φ(S)`,
`t = φ(T)` satisfy `IcoRel s t e` is given by the normal form of `γ` modulo `5`. -/
theorem map_eq_eval (h : IcoRel s t e) (φ : SL(2, ℤ) →* P) (hS : φ S = s) (hT : φ T = t)
    (g : SL(2, ℤ)) : φ g = eval s t e (ofSL g) := by
  have hg : g ∈ Subgroup.closure {S, T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction_right with
  | one => simp [ofSL, ofEntries, eval, show two (1 : ZMod 5) = false by decide]
  | mul_right x _ y hy ih =>
    rcases hy with rfl | rfl
    · rw [map_mul, ih, hS, ofSL_mul_S, h.eval_stepS]
    · rw [map_mul, ih, hT, ofSL_mul_T, h.eval_stepT]
  | mul_inv_cancel x _ y hy ih =>
    rcases hy with rfl | rfl
    · have := h.eval_stepS (ofSL (x * S⁻¹))
      rw [← ofSL_mul_S, inv_mul_cancel_right] at this
      rw [map_mul, map_inv, ih, hS, this, mul_inv_cancel_right]
    · have := h.eval_stepT (ofSL (x * T⁻¹))
      rw [← ofSL_mul_T, inv_mul_cancel_right] at this
      rw [map_mul, map_inv, ih, hT, this, mul_inv_cancel_right]

/-- `φ(γ)` depends on `±γ` modulo `5` only. -/
theorem map_eq_of_ofSL_eq (h : IcoRel s t e) (φ : SL(2, ℤ) →* P) (hS : φ S = s)
    (hT : φ T = t) {g g' : SL(2, ℤ)} (hg : ofSL g = ofSL g') : φ g = φ g' := by
  rw [h.map_eq_eval φ hS hT, h.map_eq_eval φ hS hT, hg]

end IcoRel

end QSeries.Modular
