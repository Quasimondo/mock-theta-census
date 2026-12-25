module

public import MockTheta.N37Y
import Mathlib.Tactic

/-!
# v34 Theorem 26 (S): the algebra

Notation of `MockTheta.N37Defs`, `MockTheta.N37Y`. For `P = (a, c₀, x)`, `Im x > 0`, the point
`S·P = ((a − ½)/x + ½, (c₀ + ½)/x + ½, −1/x)` has `z = −T`, `y = w̃p`, `q = p²`, and the Nahm
variable `ζ̃₁p` (`n37_dualPt`). Then

* `n37_KJR`: `K·𝐉(S·P)·R = 𝐉̃_y = [1, w̃pT·𝔉₂, −w̃·𝔉₁; 0, M̃; 0, M̃]`, with the lower block `M̃`
  that of the dual frame `𝐉̃(a₁)` of v30 (`n27_d_Jt`) and `𝔉₁ = 𝔉(−T, w̃p; p²)`,
  `𝔉₂ = 𝔉(−p²T, w̃p; p²)`;
* `n37_lower`: the lower rows of `𝐒_y` are `λ·𝐒(a₁)·diag(1, e^{−2πic₀})` with `𝐒` of v30 and
  `λ = ν(a)/(iPe^{−πia₁})`, and `λ·δ(a₁) = δ_y`;
* `n37_S_of_Y`: if Theorem Y holds at `a` and `a + x` with `Jf` in the place of `𝒥`, then
  `K·𝐉(S·P)·R·𝐒_y = Δ_y·𝐉(P)` (Theorem 20 of v30 at `a₁` for the lower rows).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N37

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N33 MockTheta.N34
  QSeries.Analytic QSeries.Modular

variable {x : ℂ} {δ : ℝ}

lemma n37_exp_eq {A B : ℂ} (n : ℤ) (h : A = B + n * (2 * π * I)) : cexp A = cexp B := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### The point `S·P` -/

lemma n37_dualPt (hx : 0 < x.im) (a c₀ : ℂ) :
    cexp (2 * π * I * n37_Sa x a) = -n37_T x a ∧
    z9_Q (-1 / x) = n21_p x ^ 2 ∧
    n34_l_yv (-1 / x) (n37_Sc x c₀) = n37_wt x c₀ * n21_p x ∧
    n37_z1 (n37_Sa x a) (n37_Sc x c₀) = cexp (π * I * (a - c₀) / x) * n21_p x ∧
    qOf (-1 / x / 2) = n21_p x ∧
    n37_mu (-1 / x) (n37_Sa x a) (n37_Sc x c₀) * n21_p x * n37_T x a =
      -(qOf (1 / 2 * (-1 / x) / 2) * cexp (π * I * (a - c₀) / x)) := by
  have hx0 := z9_ne_zero hx
  have hp : n21_p x = cexp (-(π * I / x)) := n21_p_eq x
  have hneg : ∀ z : ℂ, -z = cexp (π * I) * z := fun z ↦ by rw [Complex.exp_pi_mul_I]; ring
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩
  · rw [hneg, n37_T, ← Complex.exp_add]
    congr 1
    unfold n37_Sa; field_simp; ring
  · rw [hp, ← Complex.exp_nat_mul, z9_Q]; congr 1; push_cast; field_simp
  · unfold n34_l_yv n37_wt
    rw [neg_mul, hneg, hp, z9_Q, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    refine n37_exp_eq 1 ?_
    unfold n37_Sc; field_simp; push_cast; ring
  · unfold n37_z1; rw [hp, ← Complex.exp_add]; congr 1; unfold n37_Sa n37_Sc; field_simp; ring
  · rw [hneg (qOf (1 / 2 * (-1 / x) / 2) * cexp (π * I * (a - c₀) / x))]
    unfold n37_mu n37_z1 n37_T
    rw [hp, qOf, qOf]
    simp only [← Complex.exp_neg, ← Complex.exp_add]
    refine n37_exp_eq (-1) ?_
    unfold n37_Sa n37_Sc; field_simp; push_cast; ring

/-- The frame at `S·P`. -/
lemma n37_frame_SP (hx : 0 < x.im) (a c₀ : ℂ) :
    n37_frame (-1 / x) (n37_Sa x a) (n37_Sc x c₀) =
      !![1, n37_F (-n37_T x a) (n37_wt x c₀ * n21_p x) (n21_p x ^ 2),
          n37_F (-(n21_p x ^ 2 * n37_T x a)) (n37_wt x c₀ * n21_p x) (n21_p x ^ 2);
        0, n21_H (-1 / x) (cexp (π * I * (a - c₀) / x) * n21_p x),
          n37_mu (-1 / x) (n37_Sa x a) (n37_Sc x c₀) *
            n21_H (-1 / x) (cexp (π * I * (a - c₀) / x) * n21_p x ^ 2);
        0, n21_H (-1 / x) (-(cexp (π * I * (a - c₀) / x) * n21_p x)),
          -(n37_mu (-1 / x) (n37_Sa x a) (n37_Sc x c₀) *
            n21_H (-1 / x) (-(cexp (π * I * (a - c₀) / x) * n21_p x ^ 2)))] := by
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := n37_dualPt hx a c₀
  have e6 : cexp (π * I * (a - c₀) / x) * n21_p x * n21_p x =
      cexp (π * I * (a - c₀) / x) * n21_p x ^ 2 := by ring
  unfold n37_frame
  rw [e1, e2, e3, e4, e5, e6, show -n37_T x a * n21_p x ^ 2 = -(n21_p x ^ 2 * n37_T x a) by ring]

/-- **`K·𝐉(S·P)·R = 𝐉̃_y`.** -/
theorem n37_KJR (hx : 0 < x.im) (a c₀ : ℂ) :
    n37_K x a c₀ * n37_frame (-1 / x) (n37_Sa x a) (n37_Sc x c₀) * n37_R x a c₀ =
      !![1, n37_wt x c₀ * n21_p x * n37_T x a *
          n37_F (-(n21_p x ^ 2 * n37_T x a)) (n37_wt x c₀ * n21_p x) (n21_p x ^ 2),
          -(n37_wt x c₀ * n37_F (-n37_T x a) (n37_wt x c₀ * n21_p x) (n21_p x ^ 2));
        0, n27_d_Jt x (a - c₀) 1 1, n27_d_Jt x (a - c₀) 1 2;
        0, n27_d_Jt x (a - c₀) 2 1, n27_d_Jt x (a - c₀) 2 2] := by
  obtain ⟨-, -, -, -, -, e6⟩ := n37_dualPt hx a c₀
  rw [n37_frame_SP hx]
  have hp0 : n21_p x ≠ 0 := n21_p_ne x
  have hT0 : n37_T x a ≠ 0 := Complex.exp_ne_zero _
  have hm : n37_mu (-1 / x) (n37_Sa x a) (n37_Sc x c₀) =
      -(qOf (1 / 2 * (-1 / x) / 2) * cexp (π * I * (a - c₀) / x)) / (n21_p x * n37_T x a) := by
    rw [← e6]; field_simp
  have hζ : cexp (π * I * (a - c₀) / x) ≠ 0 := Complex.exp_ne_zero _
  have hph : qOf (1 / 2 * (-1 / x) / 2) ≠ 0 := qOf_ne_zero _
  have hw : n37_wt x c₀ ≠ 0 := Complex.exp_ne_zero _
  have hq4 : qOf (x⁻¹ * (-1 / 4)) ≠ 0 := qOf_ne_zero _
  rw [hm]
  simp only [n37_K, n37_R, n37_k, n27_d_Jt, Matrix.mul_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [n21_He, n21_Ho] <;> simp <;> field_simp <;> try ring
  all_goals
    rw [mul_comm (qOf _) (n21_H _ _), mul_inv_cancel_right₀ hq4, mul_comm (qOf _) (n21_H _ _),
      mul_inv_cancel_right₀ hq4]

/-! ### The lower rows -/

/-- `λ = ν(a)/(iPe^{−πia₁})`. -/
def n37_lam (x a c₀ : ℂ) : ℂ := n34_l_nu x a c₀ / n27_d_pre x (a - c₀)

lemma n37_pre_ne (hx : 0 < x.im) (a : ℂ) : n27_d_pre x a ≠ 0 :=
  mul_ne_zero (mul_ne_zero I_ne_zero (n21_P_ne hx)) (Complex.exp_ne_zero _)

/-- The lower rows of `𝐒_y` are `λ·𝐒(a₁)·diag(1, e^{−2πic₀})`, and `λ·δ(a₁) = δ_y`. -/
theorem n37_lower (hx : 0 < x.im) (δ : ℝ) (a c₀ : ℂ) :
    n37_i0 x δ a c₀ = n37_lam x a c₀ * n27_d_i0 x δ (a - c₀) ∧
    n37_i1 x δ a c₀ = n37_lam x a c₀ * n27_d_i1 x δ (a - c₀) ∧
    n37_i0 x δ (a + x) c₀ =
      n37_lam x a c₀ * cexp (-(2 * π * I * c₀)) * n27_d_i0 x δ (a - c₀ + x) ∧
    n37_i1 x δ (a + x) c₀ =
      n37_lam x a c₀ * cexp (-(2 * π * I * c₀)) * n27_d_i1 x δ (a - c₀ + x) ∧
    n37_lam x a c₀ * n27_d_del x (a - c₀) = n37_dely x a c₀ ∧
    n37_mu x a c₀ = cexp (-(2 * π * I * c₀)) * n27_d_mu x (a - c₀) := by
  have hx0 := z9_ne_zero hx
  have hpre := n37_pre_ne hx
  have hlam : n37_lam x (a + x) c₀ = n37_lam x a c₀ * cexp (-(2 * π * I * c₀)) := by
    have hν : n34_l_nu x (a + x) c₀ =
        n34_l_nu x a c₀ * cexp (-(π * I * x)) * cexp (-(2 * π * I * c₀)) := by
      unfold n34_l_nu
      have e1 : cexp (-(π * I * (a + x))) = cexp (-(π * I * a)) * cexp (-(π * I * x)) := by
        rw [← Complex.exp_add]; ring_nf
      have e2 : cexp (π * I * c₀ ^ 2 / x - 2 * π * I * (a + x) * c₀ / x) =
          cexp (π * I * c₀ ^ 2 / x - 2 * π * I * a * c₀ / x) * cexp (-(2 * π * I * c₀)) := by
        rw [← Complex.exp_add]; congr 1; field_simp; ring
      rw [e1, e2]; ring
    have hp : n27_d_pre x (a + x - c₀) = n27_d_pre x (a - c₀) * cexp (-(π * I * x)) := by
      unfold n27_d_pre
      rw [mul_assoc, mul_assoc, mul_assoc, ← Complex.exp_add]; ring_nf
    unfold n37_lam
    rw [hν, hp]
    field_simp [hpre (a - c₀), Complex.exp_ne_zero]
  have hi0 : ∀ a, n37_i0 x δ a c₀ = n37_lam x a c₀ * n27_d_i0 x δ (a - c₀) := fun a ↦ by
    unfold n37_i0 n37_lam n27_d_i0; field_simp [hpre (a - c₀)]
  have hi1 : ∀ a, n37_i1 x δ a c₀ = n37_lam x a c₀ * n27_d_i1 x δ (a - c₀) := fun a ↦ by
    unfold n37_i1 n37_lam n27_d_i1; rw [sub_sub]; field_simp [hpre (a - c₀)]
  have hax : a + x - c₀ = a - c₀ + x := by ring
  refine ⟨hi0 a, hi1 a, ?_, ?_, ?_, ?_⟩
  · rw [hi0, hlam, hax]
  · rw [hi1, hlam, hax]
  · unfold n37_lam n27_d_del n37_dely n27_d_pre
    rw [sub_eq_add_neg (-(π * I * (a - c₀))), Complex.exp_add]
    field_simp [n21_P_ne hx, Complex.exp_ne_zero]
  · unfold n37_mu n27_d_mu n37_z1; ring

lemma n37_T_add (hx : 0 < x.im) (a : ℂ) : n37_T x (a + x) = n37_T x a := by
  have hx0 := z9_ne_zero hx
  unfold n37_T
  refine n37_exp_eq 1 ?_
  field_simp; push_cast; ring

/-! ### The law (S) -/

/-- **(S) from Theorem Y.** If Theorem Y holds at `a` and at `a + x` with `Jf` in the place of
`𝒥`, then `K·𝐉(S·P)·R·𝐒_y = Δ_y·𝐉(P)`, where `𝐒_y` has first row `[1, Jf(a), Jf(a + x)]`. -/
theorem n37_S_of_Y (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x))
    (Jf : ℂ → ℂ) (a c₀ : ℂ)
    (hY0 : n37_F (cexp (2 * π * I * a)) (n34_l_yv x c₀) (z9_Q x) = n37_Yrhs Jf x δ a c₀)
    (hY1 : n37_F (cexp (2 * π * I * (a + x))) (n34_l_yv x c₀) (z9_Q x) =
      n37_Yrhs Jf x δ (a + x) c₀) :
    n37_K x a c₀ * n37_frame (-1 / x) (n37_Sa x a) (n37_Sc x c₀) * n37_R x a c₀ *
        n37_SyG Jf x δ a c₀ = n37_Del x a c₀ * n37_frame x a c₀ := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := n37_lower hx δ a c₀
  have h20 := (n27_theorem20 hx hδ hδ' (a - c₀)).1
  have E : ∀ i j : Fin 3, (n27_d_Jt x (a - c₀) * n27_d_S x δ (a - c₀)) i j =
      (n27_d_Del x (a - c₀) * n27_d_Jq x (a - c₀)) i j := fun i j ↦ by rw [h20]
  have j10 : n27_d_Jt x (a - c₀) 1 0 = 0 := by simp [n27_d_Jt]
  have j20 : n27_d_Jt x (a - c₀) 2 0 = 0 := by simp [n27_d_Jt]
  have E11 := E 1 1
  have E12 := E 1 2
  have E21 := E 2 1
  have E22 := E 2 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, j10, j20, n27_d_S, n27_d_Del, n27_d_Jq,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const] at E11 E12 E21 E22
  have hz : n37_z1 a c₀ = cexp (π * I * (a - c₀)) := rfl
  have hQ : cexp (2 * π * I * (a + x)) = cexp (2 * π * I * a) * z9_Q x := by
    rw [z9_Q, ← Complex.exp_add]; ring_nf
  rw [hQ] at hY1
  rw [n37_KJR hx]
  unfold n37_Yrhs at hY0 hY1
  rw [n37_T_add hx, l3, l4] at hY1
  rw [l1, l2] at hY0
  simp only [n37_SyG, n37_Del, n37_frame, Matrix.mul_fin_three, hz, l1, l2, l3, l4, ← l5, l6]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  all_goals first
    | ring1
    | (rw [hY0]; ring1)
    | (rw [hY1]; ring1)
    | linear_combination (n37_lam x a c₀) * E11
    | linear_combination (n37_lam x a c₀ * cexp (-(2 * π * I * c₀))) * E12
    | linear_combination (n37_lam x a c₀) * E21
    | linear_combination (n37_lam x a c₀ * cexp (-(2 * π * I * c₀))) * E22

end MockTheta.N37
