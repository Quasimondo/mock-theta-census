module

public import MockTheta.N77OP374B
public import MockTheta.N77OP374R
public import MockTheta.N58YT29
public import QSeries.Analytic.LocMerReflect
import Mathlib.Tactic

/-!
# v275 Lemma P374 (i): reflection for `C < 0`

For `g = (A B; C D)` with `C < 0`, `g* = (A −B; −C D)` has `−C > 0`; with its word `(l, n₀)`
(Theorem 29 of v37) the reflected word acts by `ĝ·P = ρ₀(ĝ*·ρ₀P)`, and
`Ω_ĝ(P) := conj Ω_{ĝ*}(ρ₀P)`, `Λ_ĝ(P) := Π·conj Λ_{ĝ*}(ρ₀P)·Π`. This file proves the frame
identity on `ℍ⁺` and the meromorphy of `Ω_ĝ`, `Ω_ĝ⁻¹` on `D_g`, then combines the four parts of
Lemma P374.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54 MockTheta.N58
  QSeries.Analytic QSeries.Modular

/-- `ρ₀(x, a, c₀) = (−x̄, 1 − ā, −c̄₀)`, written as `(0, 1, 0) − star P`. -/
def n77_oo_rho0 (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ := ((0 : ℂ), (1 : ℂ), (0 : ℂ)) - star p

lemma n77_oo_rho0_eq (x a c : ℂ) : n77_oo_rho0 (x, a, c) = (-conj x, 1 - conj a, -conj c) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [n77_oo_rho0, Complex.star_def]

lemma n77_oo_rho0_rho0 (p : ℂ × ℂ × ℂ) : n77_oo_rho0 (n77_oo_rho0 p) = p := by
  obtain ⟨x, a, c⟩ := p
  simp [n77_oo_rho0_eq]

/-- The reflected action `ĝ·P = ρ₀(ĝ*·ρ₀P)` for the word `(l, n₀)` of `g*`. -/
def n77_oo_rgact (l : List ℤ) (n₀ : ℤ) (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  n77_oo_rho0 (n54_y_steps l (n54_y_T n₀ (n77_oo_rho0 p)))

/-- `Ω_ĝ(P) = conj Ω_{ĝ*}(ρ₀P)`. -/
def n77_oo_rOm (l : List ℤ) (n₀ : ℤ) (p : ℂ × ℂ × ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (n54_y_Om l (n54_y_T n₀ (n77_oo_rho0 p))).map conj

/-- `Ω_ĝ⁻¹(P) = conj Ω_{ĝ*}⁻¹(ρ₀P)`, with `Ω_{ĝ*}⁻¹ = W(P_k) ⋯ W(P₁)`. -/
def n77_oo_rOmi (l : List ℤ) (n₀ : ℤ) (p : ℂ × ℂ × ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (n58_y_Wp l (n54_y_T n₀ (n77_oo_rho0 p))).map conj

/-- `Λ_ĝ(P) = Π·conj Λ_{ĝ*}(ρ₀P)·Π`, with `Λ_{ĝ*} = Λ_l·C_T^{n₀}`. -/
def n77_oo_rLam (l : List ℤ) (n₀ : ℤ) (p : ℂ × ℂ × ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  n77_oo_Pi * (n54_y_Lam l (n54_y_T n₀ (n77_oo_rho0 p)) * n37_CT ^ n₀).map conj * n77_oo_Pi

/-- `conj 𝐉(ρ₀Q) = Π·𝐉(Q)`. -/
lemma n77_oo_fr_rho0 (q : ℂ × ℂ × ℂ) :
    (n54_y_fr (n77_oo_rho0 q)).map conj = n77_oo_Pi * n54_y_fr q := by
  obtain ⟨x, a, c⟩ := q
  simp only [n54_y_fr, n77_oo_rho0_eq]
  rw [n54_y_frame_conj]
  have h := n77_oo_frame_s1 x (a - 1) c
  rw [sub_add_cancel] at h
  rw [h, ← Matrix.mul_assoc, n77_oo_Pi_sq, Matrix.one_mul]
  congr 1 <;> simp

lemma n77_oo_Dg_rho0 (C D : ℤ) : n77_oo_rho0 ⁻¹' n58_y_Dg (-C) D = n58_y_Dg C D := by
  ext ⟨x, a, c⟩
  simp only [mem_preimage, n58_y_Dg, mem_setOf_eq, n77_oo_rho0_eq, mem_slitPlane_iff]
  have e : ((-C : ℤ) : ℂ) * -conj x + D = conj ((C : ℂ) * x + D) := by simp
  rw [e]
  simp [Complex.conj_re, Complex.conj_im]

/-- **v275 Lemma P374 (i)** (reflection for `C < 0`). Let `g = (A B; C D) ∈ SL₂(ℤ)` with `C < 0`,
`g* = (A −B; −C D)` and `(l, n₀)` the word of `g*` (Lemma W2 of v37, `n_k = ⌈A/(−C)⌉`). With
`ĝ·P = ρ₀(ĝ*·ρ₀P)`, `Ω_ĝ(P) = conj Ω_{ĝ*}(ρ₀P)`, `Ω_ĝ⁻¹(P) = conj Ω_{ĝ*}⁻¹(ρ₀P)` and
`Λ_ĝ(P) = Π·conj Λ_{ĝ*}(ρ₀P)·Π`: for `Im x > 0`, `ĝ·x = g·x` and
`𝐉(ĝ·P) = Λ_ĝ(P)·𝐉(P)·Ω_ĝ(P)`; `Ω_ĝ` and `Ω_ĝ⁻¹` are meromorphic on `D_g = {Cx + D ∉ (−∞, 0]}`
(poles at most on the reflections of the pole sets of Theorem 29 (ii)), and `Ω_ĝ·Ω_ĝ⁻¹ = 1` off
those sets.

Scope: Lean coordinates `P = (x, a, c₀)`, `ρ₀(x, a, c₀) = (−x̄, 1 − ā, −c̄₀)`. The reflected word
is represented by its action `ρ₀ ∘ ĝ* ∘ ρ₀` (the text's word in `S⁻¹`, `T⁻¹`). The frame identity
is stated, as in Theorem 29 (i) (`n54_y_thm29_i`), at every point where `ĝ*` is given by its
formulas at `ρ₀P` (`n54_y_good`). Meromorphy is `QSeries.Analytic.LocMer` as in Theorem 29 (ii)
(`n58_y_thm29_ii`), pulled back by `ρ₀` (`LocMer.reflect`).
[formalises: v275 Lemma P374 (i)] -/
theorem n77_oo_P374_i (A B C D : ℤ) (hdet : A * D - B * C = 1) (hC : C < 0) :
    ∃ (l : List ℤ) (n₀ : ℤ), l.head? = some ⌈(A : ℚ) / (-C : ℤ)⌉ ∧
      !![A, -B; -C, D] = wordS (l ++ [n₀]) ∧
      (∀ p : ℂ × ℂ × ℂ, 0 < p.1.im →
        (n77_oo_rgact l n₀ p).1 = n54_y_mob !![A, B; C, D] p.1 ∧
        (n54_y_good l (n54_y_T n₀ (n77_oo_rho0 p)) →
          n54_y_fr (n77_oo_rgact l n₀ p) =
            n77_oo_rLam l n₀ p * n54_y_fr p * n77_oo_rOm l n₀ p)) ∧
      (∀ i j : Fin 3, LocMer (n58_y_Dg C D) (n77_oo_rho0 ⁻¹' n58_y_Zw n58_y_Zn l n₀)
        (n77_oo_rho0 ⁻¹' n58_y_Zw n58_y_Zp l n₀) fun p ↦ n77_oo_rOm l n₀ p i j) ∧
      (∀ i j : Fin 3, LocMer (n58_y_Dg C D) (n77_oo_rho0 ⁻¹' n58_y_Zw n58_y_Zp l n₀) ∅
        fun p ↦ n77_oo_rOmi l n₀ p i j) ∧
      (∀ p ∈ n58_y_Dg C D, p ∉ n77_oo_rho0 ⁻¹' n58_y_Zw n58_y_Zp l n₀ →
        p ∉ n77_oo_rho0 ⁻¹' n58_y_Zw n58_y_Zn l n₀ →
          n77_oo_rOm l n₀ p * n77_oo_rOmi l n₀ p = 1) := by
  obtain ⟨l, n₀, hh, hw, hi, hii⟩ := n58_y_thm29 A (-B) (-C) D (by linarith) (by omega)
  refine ⟨l, n₀, hh, hw, fun p hp ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun p hp hP hN ↦ ?_⟩
  · obtain ⟨x, a, c⟩ := p
    have hq : 0 < (n77_oo_rho0 (x, a, c)).1.im := by simpa [n77_oo_rho0_eq] using hp
    obtain ⟨hm, hJ⟩ := hi _ hq
    refine ⟨?_, fun hg ↦ ?_⟩
    · have e : (n77_oo_rgact l n₀ (x, a, c)).1 =
          -conj (n54_y_steps l (n54_y_T n₀ (n77_oo_rho0 (x, a, c)))).1 := by
        simp [n77_oo_rgact, n77_oo_rho0, Complex.star_def]
      rw [e, hm]
      simp only [n54_y_mob, n77_oo_rho0_eq, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.head_cons, Matrix.head_fin_const]
      simp only [map_div₀, map_add, map_mul, map_neg, map_intCast, conj_conj,
        Int.cast_neg]
      ring
    · have h := congrArg (fun M ↦ M.map conj) (hJ hg)
      simp only [Matrix.map_mul] at h
      rw [n77_oo_fr_rho0] at h
      have h2 : (n54_y_fr (n54_y_steps l (n54_y_T n₀ (n77_oo_rho0 (x, a, c))))).map conj =
          n77_oo_Pi * n54_y_fr (n77_oo_rgact l n₀ (x, a, c)) := by
        rw [n77_oo_rgact, ← n77_oo_fr_rho0, n77_oo_rho0_rho0]
      rw [h2] at h
      have h3 := congrArg (n77_oo_Pi * ·) h
      simp only [← Matrix.mul_assoc, n77_oo_Pi_sq, Matrix.one_mul] at h3
      rw [h3]
      simp only [n77_oo_rLam, n77_oo_rOm, Matrix.map_mul, Matrix.mul_assoc]
  · have := (hii.2.2.2.1 i j).reflect ((0 : ℂ), (1 : ℂ), (0 : ℂ))
    rw [← n77_oo_Dg_rho0]
    exact this
  · have := (hii.2.2.1 i j).reflect ((0 : ℂ), (1 : ℂ), (0 : ℂ))
    rw [← n77_oo_Dg_rho0, ← preimage_empty]
    exact this
  · have hq : n77_oo_rho0 p ∈ n58_y_Dg (-C) D := by rwa [← n77_oo_Dg_rho0] at hp
    have h := (hii.2.2.2.2.1 _ hq hP hN).1
    have h2 := congrArg (fun M ↦ M.map conj) h
    simp only [Matrix.map_mul, Matrix.map_one, map_zero, map_one] at h2
    exact h2

/-- **v275 Lemma P374**: parts (i)–(iv) (`n77_oo_P374_i`, `n77_oo_P374_ii`, `n77_oo_P374_iii`,
`n77_oo_P374_iv`, with their scopes).
[formalises: v275 Lemma P374] -/
theorem n77_oo_P374 :
    type_of% @n77_oo_P374_i ∧ type_of% @n77_oo_P374_ii ∧ type_of% @n77_oo_P374_iii ∧
      type_of% @n77_oo_P374_iv :=
  ⟨n77_oo_P374_i, n77_oo_P374_ii, n77_oo_P374_iii, n77_oo_P374_iv⟩

end MockTheta.N77
