module

public import MockTheta.N54YT27
public import MockTheta.Words
import Mathlib.LinearAlgebra.Matrix.ZPow
import Mathlib.Tactic

/-!
# v37 Theorem 29 (i): the cocycle of a word in `T` and `S` with two Jacobi variables

Notation of v34, v35, v37. A point is `P = (x, a, c₀)` (`ℂ × ℂ × ℂ`, the modulus first); the maps
are `T·P = (x + 1, a, c₀)` (in `(a₀, κ, x)`: `(a₀, κ + ½, x + 1)`) and
`S·P = (−1/x, (a − ½)/x + ½, (c₀ + ½)/x + ½)` (in `(a₀, κ, x)`: `(a₀/x, κ/x, −1/x)`). The frame
laws are `𝐉(T·P) = C_T·𝐉(P)` (Theorem 26 (T)) and `𝐉(S·P) = Λ_S(P)·𝐉(P)·W(P)⁻¹` with
`Λ_S = K⁻¹·Δ_y` and `W = R·𝐒_y` (Theorem 26 (S), for all `(a, κ)` by Proposition M (ii)).

A word `T^{n_k}·S·T^{n_{k−1}}·S ⋯ S·T^{n₀}` is given by `n₀` and the list `l = [n_k, …, n_1]`.

* `n54_y_steps l P`: `T^{n_k}·S ⋯ T^{n_1}·S·P`; `n54_y_Lam`, `n54_y_Om`: `Λ` and
  `Ω = W(P₁)⁻¹·W(P₂)⁻¹ ⋯ W(P_k)⁻¹` along the word;
* `n54_y_frame_T`: `𝐉(Tⁿ·P) = C_Tⁿ·𝐉(P)`, `n ∈ ℤ`;
* `n54_y_frame_S`: `𝐉(S·P) = Λ_S(P)·𝐉(P)·W(P)⁻¹` where `κ ∉ P` and `ν ≠ 0`;
* `n54_y_word`: the induction along the word;
* `n54_y_mob_word`: the modulus of `ĝ·P` is `g·x = (Ax + B)/(Cx + D)` for `g` the word's matrix;
* `n54_y_thm29_i`: **Theorem 29 (i)** of v37.
-/

@[expose] public section

open Complex Filter Topology Matrix
open scoped Real QTheory ComplexConjugate

noncomputable section

namespace MockTheta.N54

open MockTheta.Z9 MockTheta.N21 MockTheta.N34 MockTheta.N37 MockTheta.N39 QSeries.Modular

/-- `Tⁿ·P = (x + n, a, c₀)`. -/
def n54_y_T (n : ℤ) (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ := (p.1 + n, p.2.1, p.2.2)

/-- `S·P = (−1/x, (a − ½)/x + ½, (c₀ + ½)/x + ½)`. -/
def n54_y_S (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ := (-1 / p.1, n37_Sa p.1 p.2.1, n37_Sc p.1 p.2.2)

/-- The frame at a point. -/
def n54_y_fr (p : ℂ × ℂ × ℂ) : Matrix (Fin 3) (Fin 3) ℂ := n37_frame p.1 p.2.1 p.2.2

/-- `Λ_S(P) = K(P)⁻¹·Δ_y(P)`. -/
def n54_y_LS (p : ℂ × ℂ × ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (n37_K p.1 p.2.1 p.2.2)⁻¹ * n37_Del p.1 p.2.1 p.2.2

/-- The point where an `S` may be applied: `Im x > 0`, `κ ∉ P` (no pole of `ν`), `ν(a) ≠ 0`. -/
def n54_y_SGood (p : ℂ × ℂ × ℂ) : Prop :=
  0 < p.1.im ∧ p.2.2 + p.1 / 2 ∉ n34_mc_P p.1 ∧ n34_l_nu p.1 p.2.1 p.2.2 ≠ 0

/-- `T^{n_k}·S ⋯ T^{n_1}·S·P` for `l = [n_k, …, n_1]`. -/
def n54_y_steps : List ℤ → ℂ × ℂ × ℂ → ℂ × ℂ × ℂ
  | [], p => p
  | n :: l, p => n54_y_T n (n54_y_S (n54_y_steps l p))

/-- `Λ` along the word: `C_T^{n_k}·Λ_S(P_k) ⋯ C_T^{n_1}·Λ_S(P_1)`. -/
def n54_y_Lam : List ℤ → ℂ × ℂ × ℂ → Matrix (Fin 3) (Fin 3) ℂ
  | [], _ => 1
  | n :: l, p => n37_CT ^ n * n54_y_LS (n54_y_steps l p) * n54_y_Lam l p

/-- `Ω = W(P₁)⁻¹·W(P₂)⁻¹ ⋯ W(P_k)⁻¹` along the word. -/
def n54_y_Om : List ℤ → ℂ × ℂ × ℂ → Matrix (Fin 3) (Fin 3) ℂ
  | [], _ => 1
  | n :: l, p =>
    n54_y_Om l p * (n54_y_W (n54_y_steps l p).1 (n54_y_steps l p).2.1 (n54_y_steps l p).2.2)⁻¹

/-- Every `S` of the word is applied at a point `n54_y_SGood`. -/
def n54_y_good : List ℤ → ℂ × ℂ × ℂ → Prop
  | [], _ => True
  | _ :: l, p => n54_y_SGood (n54_y_steps l p) ∧ n54_y_good l p

lemma n54_y_det_CT : n37_CT.det = I := by
  simp [n37_CT, Matrix.det_fin_three] <;> ring_nf <;> simp [I_sq] <;> ring

lemma n54_y_CT_unit : IsUnit n37_CT.det := by
  rw [n54_y_det_CT]; exact isUnit_iff_ne_zero.2 I_ne_zero

/-- **`𝐉(Tⁿ·P) = C_Tⁿ·𝐉(P)`** for `n ∈ ℤ`, `Im x > 0`. -/
theorem n54_y_frame_T {p : ℂ × ℂ × ℂ} (hp : 0 < p.1.im) (n : ℤ) :
    n54_y_fr (n54_y_T n p) = n37_CT ^ n * n54_y_fr p := by
  induction n using Int.induction_on with
  | zero => simp [n54_y_fr, n54_y_T]
  | succ n ih =>
    have h := n37_TLaw (x := p.1 + (n : ℂ)) (by simpa using hp) p.2.1 p.2.2
    simp only [n54_y_fr, n54_y_T] at ih ⊢
    push_cast at ih ⊢
    rw [← add_assoc, h, ih, add_comm (n : ℤ) 1, Matrix.zpow_one_add n54_y_CT_unit,
      Matrix.mul_assoc]
  | pred n ih =>
    have h := n37_TLaw (x := p.1 + (-(n : ℂ) - 1)) (by simpa using hp) p.2.1 p.2.2
    simp only [n54_y_fr, n54_y_T] at ih ⊢
    push_cast at ih ⊢
    rw [show p.1 + (-(n : ℂ) - 1) + 1 = p.1 + -(n : ℂ) by ring, ih] at h
    rw [show (-(n : ℤ) - 1) = -1 + -(n : ℤ) by ring, Matrix.zpow_add n54_y_CT_unit,
      Matrix.zpow_neg_one, Matrix.mul_assoc, h, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ n54_y_CT_unit, Matrix.one_mul]

lemma n54_y_dely_ne {x : ℂ} (hx : 0 < x.im) {a c₀ : ℂ} (hν : n34_l_nu x a c₀ ≠ 0) :
    n37_dely x a c₀ ≠ 0 := by
  unfold n37_dely n21_c
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  refine mul_ne_zero (mul_ne_zero hν ?_) (Complex.exp_ne_zero _)
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (Complex.exp_ne_zero _) h2) (qOf_ne_zero _))
    (qOf_ne_zero _)

/-- `det W(P) ≠ 0` where `κ ∉ P` and `ν ≠ 0` (from the S-law, `det Δ_y = δ_y²`). -/
theorem n54_y_W_unit {p : ℂ × ℂ × ℂ} (hp : n54_y_SGood p) :
    IsUnit (n54_y_W p.1 p.2.1 p.2.2).det := by
  obtain ⟨hx, hP, hν⟩ := hp
  have hS := congrArg Matrix.det (n54_y_SLaw hx p.2.1 p.2.2 hP)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, n37_det_K, n54_y_frame_det hx] at hS
  have hD : (n37_Del p.1 p.2.1 p.2.2).det = n37_dely p.1 p.2.1 p.2.2 ^ 2 := by
    simp [n37_Del, Matrix.det_fin_three]; ring
  rw [hD] at hS
  refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
  rw [h0, mul_zero] at hS
  exact mul_ne_zero (pow_ne_zero 2 (n54_y_dely_ne hx hν))
    (mul_ne_zero (by norm_num) (n54_y_mu_ne _ _ _)) hS.symm

/-- **`𝐉(S·P) = Λ_S(P)·𝐉(P)·W(P)⁻¹`** where `Im x > 0`, `κ ∉ P` and `ν ≠ 0`. -/
theorem n54_y_frame_S {p : ℂ × ℂ × ℂ} (hp : n54_y_SGood p) :
    n54_y_fr (n54_y_S p) = n54_y_LS p * n54_y_fr p * (n54_y_W p.1 p.2.1 p.2.2)⁻¹ := by
  have hS := n54_y_SLaw hp.1 p.2.1 p.2.2 hp.2.1
  have hW := n54_y_W_unit hp
  have hKu : IsUnit (n37_K p.1 p.2.1 p.2.2).det := by
    rw [n37_det_K]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero two_ne_zero (pow_ne_zero 2 (n54_y_k_ne _ _ _)))
  simp only [n54_y_fr, n54_y_S, n54_y_LS]
  rw [Matrix.mul_assoc _ (n37_Del _ _ _), ← hS]
  simp only [Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hKu, Matrix.mul_nonsing_inv _ hW, Matrix.mul_one]

lemma n54_y_im_T {p : ℂ × ℂ × ℂ} (hp : 0 < p.1.im) (n : ℤ) : 0 < (n54_y_T n p).1.im := by
  simpa [n54_y_T] using hp

lemma n54_y_im_S {p : ℂ × ℂ × ℂ} (hp : 0 < p.1.im) : 0 < (n54_y_S p).1.im :=
  z9_im_neg_inv hp

lemma n54_y_im_steps {p : ℂ × ℂ × ℂ} (hp : 0 < p.1.im) (l : List ℤ) :
    0 < (n54_y_steps l p).1.im := by
  induction l with
  | nil => exact hp
  | cons n l ih => exact n54_y_im_T (n54_y_im_S ih) n

/-- **The induction along the word**: `𝐉(steps l P) = Λ_l(P)·𝐉(P)·Ω_l(P)`. -/
theorem n54_y_word {p : ℂ × ℂ × ℂ} (hp : 0 < p.1.im) (l : List ℤ) (hg : n54_y_good l p) :
    n54_y_fr (n54_y_steps l p) = n54_y_Lam l p * n54_y_fr p * n54_y_Om l p := by
  induction l with
  | nil => simp [n54_y_steps, n54_y_Lam, n54_y_Om]
  | cons n l ih =>
    obtain ⟨hS, hl⟩ := hg
    simp only [n54_y_steps, n54_y_Lam, n54_y_Om]
    rw [n54_y_frame_T (n54_y_im_S (n54_y_im_steps hp l)), n54_y_frame_S hS, ih hl]
    simp only [Matrix.mul_assoc]

/-! ### The modulus of `ĝ·P` -/

/-- The Möbius action `g·x = (Ax + B)/(Cx + D)`. -/
def n54_y_mob (g : Matrix (Fin 2) (Fin 2) ℤ) (x : ℂ) : ℂ :=
  ((g 0 0 : ℂ) * x + g 0 1) / ((g 1 0 : ℂ) * x + g 1 1)

lemma n54_y_det_wordS : ∀ l : List ℤ, (wordS l).det = 1
  | [] => by simp [wordS]
  | [n] => by simp [wordS, Tpow, Matrix.det_fin_two]
  | n :: m :: l => by
    rw [wordS_cons_cons, Matrix.det_mul, Matrix.det_mul, n54_y_det_wordS (m :: l)]
    simp [Tpow, Smat, Matrix.det_fin_two]

/-- A row `(u, v) ≠ 0` of integers gives `u·x + v ≠ 0` for `Im x > 0`. -/
lemma n54_y_row_ne {x : ℂ} (hx : 0 < x.im) {u v : ℤ} (h : u ≠ 0 ∨ v ≠ 0) :
    (u : ℂ) * x + v ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp at him hre
  rcases him with hu | hx0
  · rw [hu] at hre; simp at hre
    rcases h with h | h
    · exact h (by exact_mod_cast hu)
    · exact h (by exact_mod_cast hre)
  · linarith

/-- **The modulus of `ĝ·P`** is `g·x` for `g = T^{n_k}·S ⋯ S·T^{n₀}` (the word's matrix). -/
theorem n54_y_mob_word {p : ℂ × ℂ × ℂ} (hp : 0 < p.1.im) (n₀ : ℤ) (l : List ℤ) :
    (n54_y_steps l (n54_y_T n₀ p)).1 = n54_y_mob (wordS (l ++ [n₀])) p.1 := by
  induction l with
  | nil => simp [n54_y_steps, n54_y_T, n54_y_mob, wordS, Tpow]
  | cons n l ih =>
    have hne : l ++ [n₀] ≠ [] := by simp
    obtain ⟨m, l', hml⟩ := List.exists_cons_of_ne_nil hne
    rw [List.cons_append, hml, wordS_cons_cons, ← hml]
    simp only [n54_y_steps]
    rw [show (n54_y_T n (n54_y_S (n54_y_steps l (n54_y_T n₀ p)))).1 =
      -1 / (n54_y_steps l (n54_y_T n₀ p)).1 + n from rfl, ih]
    have hdet := n54_y_det_wordS (l ++ [n₀])
    rw [Matrix.det_fin_two] at hdet
    generalize wordS (l ++ [n₀]) = N at hdet ⊢
    have h1 : (N 0 0 : ℂ) * p.1 + N 0 1 ≠ 0 := n54_y_row_ne hp (by
      by_contra h; push Not at h; rw [h.1, h.2] at hdet; simp at hdet)
    have h2 : (N 1 0 : ℂ) * p.1 + N 1 1 ≠ 0 := n54_y_row_ne hp (by
      by_contra h; push Not at h; rw [h.1, h.2] at hdet; simp at hdet)
    simp only [n54_y_mob, Tpow, Smat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
    push_cast
    have h1' : p.1 * (N 0 0 : ℂ) + N 0 1 ≠ 0 := by rwa [mul_comm]
    simp only [mul_one, mul_zero, zero_add, add_zero, one_mul, zero_mul]
    rw [div_div_eq_mul_div, div_add' _ _ _ h1]
    congr 1
    ring

/-- **Theorem 29 (i)** of v37. Let `g = (A B; C D) ∈ SL₂(ℤ)` with `C > 0`. There is the word
`g = T^{n_k}·S·T^{n_{k−1}}·S ⋯ S·T^{n₀}` of Lemma W2 (`n_k = ⌈A/C⌉`), `l = [n_k, …, n_1]`, and for
every `P = (x, a, c₀)` with `Im x > 0` the point `ĝ·P = T^{n_k}·S ⋯ S·T^{n₀}·P` has modulus `g·x`
and `𝐉(ĝ·P) = Λ_ĝ(P)·𝐉(P)·Ω_ĝ(P)` with `Ω_ĝ = W(P₁)⁻¹ ⋯ W(P_k)⁻¹`,
`Λ_ĝ = C_T^{n_k}·Λ_S(P_k) ⋯ Λ_S(P₁)·C_T^{n₀}`, `Λ_S = K⁻¹·Δ_y`, `W = R·𝐒_y`.

Scope: a point is `(x, a, c₀)` (`κ = c₀ + x/2`; `T` and `S` as in Theorem 26); `W = R·𝐒_y` with
`𝐒_y` the continued matrix of Proposition M (`n39_Sy`). The text says "for all `(a, κ)`", an
identity of meromorphic functions; here it is proved at every point where it is given by the
formulas: each `P_j` at which an `S` acts is off the poles of `ν(P_j)` (`κ_j ∉ P`) and has `ν(P_j) ≠
0` (where `W(P_j)` is invertible, `n54_y_W_unit`). Part (ii) (the continuation in `x` to `D_g`) is
not formalised.
[formalises: v37 Theorem 29 (i)] -/
theorem n54_y_thm29_i (A B C D : ℤ) (hdet : A * D - B * C = 1) (hC : 0 < C) :
    ∃ (l : List ℤ) (n₀ : ℤ), l.head? = some ⌈(A : ℚ) / C⌉ ∧ !![A, B; C, D] = wordS (l ++ [n₀]) ∧
      ∀ p : ℂ × ℂ × ℂ, 0 < p.1.im →
        (n54_y_steps l (n54_y_T n₀ p)).1 = n54_y_mob !![A, B; C, D] p.1 ∧
        (n54_y_good l (n54_y_T n₀ p) →
          n54_y_fr (n54_y_steps l (n54_y_T n₀ p)) =
            n54_y_Lam l (n54_y_T n₀ p) * n37_CT ^ n₀ * n54_y_fr p * n54_y_Om l (n54_y_T n₀ p)) := by
  obtain ⟨ns, hlen, hhead, hw, -, -⟩ := lemmaW2_word A B C D hdet hC
  have hne : ns ≠ [] := by rintro rfl; simp at hlen
  have hsplit := List.dropLast_append_getLast hne
  refine ⟨ns.dropLast, ns.getLast hne, ?_, by rw [hsplit]; exact hw, fun p hp ↦ ⟨?_, fun hg ↦ ?_⟩⟩
  · obtain ⟨a, b, l, rfl⟩ : ∃ a b l, ns = a :: b :: l := by
      match ns, hlen with
      | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
    simpa using hhead
  · rw [n54_y_mob_word hp, hsplit, ← hw]
  · rw [n54_y_word (n54_y_im_T hp _) _ hg, n54_y_frame_T hp]
    simp only [Matrix.mul_assoc]

end MockTheta.N54
