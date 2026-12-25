module

public import MockTheta.N73CTheorem57
public import MockTheta.N65ATheorem55D
public import QSeries.Analytic.DiscTaylorBound
import Mathlib.Tactic

/-!
# v69 Lemma P30: the generators `u`, `ũ` at the cusp `1`

For `τ = 1 − 1/w`, `s = e^{πiw}`, `q_w = s²`: `g̃(τ) = 𝒰·g̃(w)` and `(Dg̃)(τ) = w²·𝒰·(Dg̃)(w)`
with `𝒰 = −diag(e^{22πi/60}, e^{−2πi/60})·𝒮`; `α(τ) = 4κ̂·a(s)`, `β(τ)w² = −2κ̂·b(s)` with
`κ̂ = e^{−3πi/8}(−iw)^{1/2}√2` and explicit products `a`, `b` (`a(0) = b(0) = 1`). From this the
expansions of `u`, `ũ`, the bounds for `v⁽⁰⁾`, `v⁽¹⁾` and the lower bound for the determinant.
-/

@[expose] public section

open Complex QSeries.Modular Set Metric Filter Topology MockTheta.N65
open scoped Real

noncomputable section

namespace MockTheta.N73

/-! ### (RR) at the cusp `1` -/

/-- `e^{22πi/60}`. -/
def n73c_t1 : ℂ := cexp (2 * π * I * 11 / 60)

/-- `e^{−2πi/60}`. -/
def n73c_t2 : ℂ := cexp (-(2 * π * I / 60))

/-- `𝒰 = −diag(e^{22πi/60}, e^{−2πi/60})·𝒮`. -/
def n73c_UMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(n73c_t1 * rrCosA), -(n73c_t1 * rrCosB); -(n73c_t2 * rrCosB), n73c_t2 * rrCosA]

lemma n73c_U_eq : n73c_UMat = -(rrTMat * rrSMat) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [n73c_UMat, rrSMat, rrTMat, n73c_t1, n73c_t2]

/-- `𝒰` is unitary. -/
lemma n73c_U_mem : n73c_UMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [n73c_U_eq, ← neg_one_mul]
  refine Submonoid.mul_mem _ ?_ (Submonoid.mul_mem _ rrTMat_mem rrSMat_mem)
  rw [Matrix.mem_unitaryGroup_iff]; simp

lemma n73c_cusp_eq (w : ℂ) : 1 - 1 / w = -1 / w + 1 := by ring

lemma n73c_H_cusp {w : ℂ} (hw : 0 < w.im) :
    rrH (1 - 1 / w) = n73c_t1 * (rrCosB * rrG w - rrCosA * rrH w) := by
  rw [n73c_cusp_eq, rrH_add_one, rrH_S_cos hw, n73c_t1]

lemma n73c_G_cusp {w : ℂ} (hw : 0 < w.im) :
    rrG (1 - 1 / w) = n73c_t2 * (rrCosA * rrG w + rrCosB * rrH w) := by
  rw [n73c_cusp_eq, rrG_add_one, rrG_S_cos hw, n73c_t2]

lemma n73c_deriv_add_one {F : ℂ → ℂ} {c : ℂ} (hF : ∀ y, F (y + 1) = c * F y) (x : ℂ) :
    deriv F (x + 1) = c * deriv F x := by
  rw [← deriv_comp_add_const, show (fun y ↦ F (y + 1)) = fun y ↦ c * F y from funext hF,
    deriv_const_mul_field']

lemma n73c_DH_cusp {w : ℂ} (hw : 0 < w.im) :
    n73c_D rrH (1 - 1 / w) = w ^ 2 * n73c_t1 * (rrCosB * n73c_D rrG w - rrCosA * n73c_D rrH w) := by
  rw [n73c_cusp_eq]
  simp only [n73c_D]
  rw [n73c_deriv_add_one rrH_add_one, deriv_neg_inv_of_law differentiableOn_rrG
    differentiableOn_rrH differentiableOn_rrH (α := rrCosB) (β := -rrCosA)
    (fun x hx ↦ (rrH_S_cos hx).trans (by ring)) hw, n73c_t1]
  ring

lemma n73c_DG_cusp {w : ℂ} (hw : 0 < w.im) :
    n73c_D rrG (1 - 1 / w) = w ^ 2 * n73c_t2 * (rrCosA * n73c_D rrG w + rrCosB * n73c_D rrH w) := by
  rw [n73c_cusp_eq]
  simp only [n73c_D]
  rw [n73c_deriv_add_one rrG_add_one, deriv_neg_inv_of_law differentiableOn_rrG
    differentiableOn_rrH differentiableOn_rrG (fun x hx ↦ rrG_S_cos hx) hw, n73c_t2]
  ring

/-! ### `α`, `β` at the cusp `1` -/

/-- `(q; q)_∞` with `q = s²`. -/
def n73c_Qq (s : ℂ) : ℂ := qPochhammerInf (s ^ 2) (s ^ 2)

/-- `(−q; q)_∞` with `q = s²`. -/
def n73c_Pp (s : ℂ) : ℂ := qPochhammerInf (-s ^ 2) (s ^ 2)

/-- `(−s; s²)⁸_∞ + (s; s²)⁸_∞`. -/
def n73c_F8 (s : ℂ) : ℂ := qPochhammerInf (-s) (s ^ 2) ^ 8 + qPochhammerInf s (s ^ 2) ^ 8

/-- `a(s) = (q; q)_∞(−q; q)³_∞·[(−s; s²)⁸_∞ + (s; s²)⁸_∞]/2`. -/
def n73c_aC (s : ℂ) : ℂ := n73c_Qq s * n73c_Pp s ^ 3 * n73c_F8 s / 2

/-- `b(s) = (−q; q)³_∞/(q; q)³_∞`. -/
def n73c_bC (s : ℂ) : ℂ := n73c_Pp s ^ 3 / n73c_Qq s ^ 3

/-- `κ̂ = e^{−3πi/8}(−iw)^{1/2}√2`. -/
def n73c_kap (w : ℂ) : ℂ := cexp (-(3 * π * I / 8)) * (-I * w) ^ (1 / 2 : ℂ) * (√2 : ℝ)

lemma n73c_qOf48 (w : ℂ) : qOf (-w / 48) = (cexp (2 * π * I * w / 48))⁻¹ := by
  rw [qOf, ← Complex.exp_neg]; congr 1; ring

lemma n73c_qOf24 (w : ℂ) : qOf (w / 24) = cexp (2 * π * I * w / 48) ^ 2 := by
  rw [qOf, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n73c_eta24 (w : ℂ) : cexp (2 * π * I * w / 24) = cexp (2 * π * I * w / 48) ^ 2 := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n73c_weberF_w (w : ℂ) : weberF w =
    (cexp (2 * π * I * w / 48))⁻¹ * qPochhammerInf (-cexp (π * I * w)) (cexp (π * I * w) ^ 2) := by
  rw [weberF, n73c_qOf48, n65a_qOf_half, n65a_qOf_eq_sq]

lemma n73c_weberF1_w (w : ℂ) : weberF1 w =
    (cexp (2 * π * I * w / 48))⁻¹ * qPochhammerInf (cexp (π * I * w)) (cexp (π * I * w) ^ 2) := by
  rw [weberF1, n73c_qOf48, n65a_qOf_half, n65a_qOf_eq_sq]

lemma n73c_weberF2_w (w : ℂ) : weberF2 w =
    (√2 : ℝ) * cexp (2 * π * I * w / 48) ^ 2 * n73c_Pp (cexp (π * I * w)) := by
  rw [weberF2, n73c_qOf24, n65a_qOf_eq_sq, n73c_Pp]

lemma n73c_eta_w {w : ℂ} (hw : 0 < w.im) : ModularForm.eta w =
    cexp (2 * π * I * w / 48) ^ 2 * n73c_Qq (cexp (π * I * w)) := by
  rw [eta_eq_qPochhammerInf hw, n73c_eta24, n65a_qOf_eq_sq, n73c_Qq]

lemma n73c_phase12 : cexp (π * I / 12) = (cexp (-(π * I / 24)) ^ 2)⁻¹ := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring

lemma n73c_phase38 : cexp (-(3 * π * I / 8)) = cexp (-(π * I / 24)) ^ 9 := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n73c_theta_cusp {w : ℂ} (hw : 0 < w.im) :
    jacobiTheta (1 - 1 / w) = (-I * w) ^ (1 / 2 : ℂ) * ModularForm.eta w * weberF2 w ^ 2 := by
  rw [jacobiTheta_eq_eta_mul_weberF_sq (n65a_im_cusp_pos hw), eta_cusp_one hw,
    weberF_cusp_one hw, n73c_phase12]
  have : cexp (-(π * I / 24)) ≠ 0 := Complex.exp_ne_zero _
  field_simp

/-- `α(1 − 1/w) = 4κ̂·a(s)`. -/
lemma n73c_alpha_cusp {w : ℂ} (hw : 0 < w.im) :
    n73c_alpha (1 - 1 / w) = 4 * n73c_kap w * n73c_aC (cexp (π * I * w)) := by
  have hF2 := weberF2_ne_zero hw
  rw [n73c_alpha, n73c_theta_cusp hw, n65a_chi0_cusp hw, weberF_cusp_one hw]
  rw [n73c_weberF2_w] at hF2 ⊢
  rw [n73c_eta_w hw, n73c_weberF_w, n73c_weberF1_w, n73c_kap, n73c_aC, n73c_F8, n73c_phase38]
  have hx : cexp (2 * π * I * w / 48) ≠ 0 := Complex.exp_ne_zero _
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := sqrt_two_sq
  field_simp
  rw [h2]
  ring

/-- `β(1 − 1/w)·w² = −2κ̂·b(s)`. -/
lemma n73c_beta_cusp {w : ℂ} (hw : 0 < w.im) :
    n73c_beta (1 - 1 / w) * w ^ 2 = -2 * n73c_kap w * n73c_bC (cexp (π * I * w)) := by
  have hF2 := weberF2_ne_zero hw
  have hη := ModularForm.eta_ne_zero hw
  have hS := n73c_sqrt_ne_zero hw
  have hS2 := n73c_sqrt_sq (τ := w)
  have hw2 : w ^ 2 = -(((-I * w) ^ (1 / 2 : ℂ)) ^ 2) ^ 2 := by
    rw [hS2]; ring_nf; rw [I_sq]; ring
  rw [n73c_beta, n73c_theta_cusp hw, weberF_cusp_one hw, hw2]
  rw [n73c_weberF2_w] at hF2 ⊢
  rw [n73c_eta_w hw] at hη ⊢
  rw [n73c_kap, n73c_bC, n73c_phase38]
  have hx : cexp (2 * π * I * w / 48) ≠ 0 := Complex.exp_ne_zero _
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := sqrt_two_sq
  have hP : n73c_Pp (cexp (π * I * w)) ≠ 0 := fun h ↦ hF2 (by rw [h, mul_zero])
  have hQ : n73c_Qq (cexp (π * I * w)) ≠ 0 := fun h ↦ hη (by rw [h, mul_zero])
  generalize (-I * w) ^ (1 / 2 : ℂ) = S at hS ⊢
  field_simp
  rw [h2]

/-! ### `v⁽⁰⁾`, `v⁽¹⁾`, `u`, `ũ` at the cusp `1` -/

lemma n73c_v0_cusp {w : ℂ} (hw : 0 < w.im) :
    n73c_v0 (1 - 1 / w) = n73c_alpha (1 - 1 / w) • (Matrix.mulVec n73c_UMat ![rrH w, -rrG w]) := by
  rw [n73c_v0, n73c_H_cusp hw, n73c_G_cusp hw]
  ext i; fin_cases i <;>
    simp [n73c_UMat, -mul_eq_mul_left_iff] <;> ring

lemma n73c_v1_cusp {w : ℂ} (hw : 0 < w.im) :
    n73c_v1 (1 - 1 / w) = (n73c_beta (1 - 1 / w) * w ^ 2) •
      (Matrix.mulVec n73c_UMat ![n73c_D rrH w, -n73c_D rrG w]) := by
  rw [n73c_v1, n73c_DH_cusp hw, n73c_DG_cusp hw]
  ext i; fin_cases i <;>
    simp [n73c_UMat, -mul_eq_mul_left_iff] <;> ring

lemma n73c_comb_cusp {w : ℂ} (hw : 0 < w.im) (c₀ c₁ : ℂ) :
    c₀ • n73c_v0 (1 - 1 / w) + c₁ • n73c_v1 (1 - 1 / w) = Matrix.mulVec n73c_UMat
      ((c₀ * n73c_alpha (1 - 1 / w)) • ![rrH w, -rrG w] +
        (c₁ * (n73c_beta (1 - 1 / w) * w ^ 2)) • ![n73c_D rrH w, -n73c_D rrG w]) := by
  rw [n73c_v0_cusp hw, n73c_v1_cusp hw, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, smul_smul, smul_smul]

/-- `𝔥(w)`, `𝔤(w)` and their derivatives through `s = e^{πiw}`. -/
abbrev n73c_H1 (s : ℂ) : ℂ := rrSer 1 (s ^ 2)
abbrev n73c_G0 (s : ℂ) : ℂ := rrSer 0 (s ^ 2)
abbrev n73c_H1d (s : ℂ) : ℂ := deriv (rrSer 1) (s ^ 2)
abbrev n73c_G0d (s : ℂ) : ℂ := deriv (rrSer 0) (s ^ 2)

/-- The error term of the first coordinate of `u`. -/
def n73c_er1 (s : ℂ) : ℂ := (4 * n73c_aC s * n73c_H1 s - 22 * n73c_bC s * n73c_H1 s -
  120 * n73c_bC s * s ^ 2 * n73c_H1d s) / (-18) - 1

/-- The error term of the second coordinate of `u`. -/
def n73c_er2 (s : ℂ) : ℂ := (-4 * n73c_aC s * n73c_G0 s - 2 * n73c_bC s * n73c_G0 s +
  120 * n73c_bC s * s ^ 2 * n73c_G0d s) / (-6) - 1

/-- The error term of the first coordinate of `ũ`. -/
def n73c_er3 (s : ℂ) : ℂ := (-2 * n73c_aC s * n73c_H1 s - 22 * n73c_bC s * n73c_H1 s -
  120 * n73c_bC s * s ^ 2 * n73c_H1d s) / (-24) - 1

/-- The second coordinate of `ũ` divided by `κ̂·q_w^{−1/60}`. -/
def n73c_nu (s : ℂ) : ℂ := 2 * n73c_aC s * n73c_G0 s - 2 * n73c_bC s * n73c_G0 s +
  120 * n73c_bC s * s ^ 2 * n73c_G0d s

/-- `q_w^{11/60} = e^{πi(11/30)w}`. -/
abbrev n73c_eH (w : ℂ) : ℂ := cexp (π * I * (11 / 30 : ℝ) * w)

/-- `q_w^{−1/60} = e^{πi(−1/30)w}`. -/
abbrev n73c_eG (w : ℂ) : ℂ := cexp (π * I * (-1 / 30 : ℝ) * w)

lemma n73c_u_cusp {w : ℂ} (hw : 0 < w.im) :
    n73c_u (1 - 1 / w) = n73c_kap w • (Matrix.mulVec n73c_UMat
      ![-18 * n73c_eH w * (1 + n73c_er1 (cexp (π * I * w))),
        -6 * n73c_eG w * (1 + n73c_er2 (cexp (π * I * w)))]) := by
  have ha := n73c_alpha_cusp hw
  have hb := n73c_beta_cusp hw
  rw [n73c_u, ← one_smul ℂ (n73c_v0 _), n73c_comb_cusp hw, ← Matrix.mulVec_smul, ha, hb,
    n73c_DH_eq hw, n73c_DG_eq hw, n73c_rrH_eq, n73c_rrG_eq]
  congr 1
  ext i; fin_cases i
  · simp [n73c_er1, n73c_eH, n73c_eG]; ring
  · simp [n73c_er2, n73c_eH, n73c_eG]; ring

lemma n73c_ut_cusp {w : ℂ} (hw : 0 < w.im) :
    n73c_ut (1 - 1 / w) = n73c_kap w • (Matrix.mulVec n73c_UMat
      ![-24 * n73c_eH w * (1 + n73c_er3 (cexp (π * I * w))),
        n73c_eG w * n73c_nu (cexp (π * I * w))]) := by
  have ha := n73c_alpha_cusp hw
  have hb := n73c_beta_cusp hw
  rw [n73c_ut, n73c_comb_cusp hw, ← Matrix.mulVec_smul, ha, hb,
    n73c_DH_eq hw, n73c_DG_eq hw, n73c_rrH_eq, n73c_rrG_eq]
  congr 1
  ext i; fin_cases i
  · simp [n73c_er3, n73c_eH, n73c_eG]; ring
  · simp [n73c_nu, n73c_eH, n73c_eG]; ring

/-- `det(v⁽⁰⁾, v⁽¹⁾)(1 − 1/w) = −α·βw²·t₁t₂·(𝔤D𝔥 − 𝔥D𝔤)(w)`. -/
lemma n73c_det_cusp {w : ℂ} (hw : 0 < w.im) :
    n73c_det (n73c_v0 (1 - 1 / w)) (n73c_v1 (1 - 1 / w)) =
      -(n73c_alpha (1 - 1 / w) * (n73c_beta (1 - 1 / w) * w ^ 2)) * n73c_t1 * n73c_t2 *
        (ModularForm.eta w ^ 4 / 5) := by
  have hW := rr_wronskian hw
  have hA := rrCos_sq_complex
  have h2 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have hW' : rrG w * n73c_D rrH w - rrH w * n73c_D rrG w = ModularForm.eta w ^ 4 / 5 := by
    simp only [n73c_D]
    rw [show rrG w * (deriv rrH w / (2 * π * I)) - rrH w * (deriv rrG w / (2 * π * I)) =
      (rrG w * deriv rrH w - rrH w * deriv rrG w) / (2 * π * I) by ring, hW]
    field_simp
  rw [n73c_v0_cusp hw, n73c_v1_cusp hw, ← hW']
  simp only [n73c_det, n73c_UMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val',
    Matrix.empty_val', Matrix.cons_val_fin_one]
  linear_combination (-(n73c_alpha (1 - 1 / w) * (n73c_beta (1 - 1 / w) * w ^ 2) * n73c_t1 *
    n73c_t2 * (rrG w * n73c_D rrH w - rrH w * n73c_D rrG w))) * hA

/-! ### Analytic facts about the functions of `s` -/

lemma n73c_differentiableOn_Qq : DifferentiableOn ℂ n73c_Qq (ball 0 1) := fun r hr ↦
  (n65a_differentiableAt_poch (a := fun r ↦ r ^ 2) (q := fun r ↦ r ^ 2) (by fun_prop)
    (by fun_prop) (n73c_norm_sq_lt hr)).differentiableWithinAt

lemma n73c_differentiableOn_Pp : DifferentiableOn ℂ n73c_Pp (ball 0 1) := fun r hr ↦
  (n65a_differentiableAt_poch (a := fun r ↦ -r ^ 2) (q := fun r ↦ r ^ 2) (by fun_prop)
    (by fun_prop) (n73c_norm_sq_lt hr)).differentiableWithinAt

lemma n73c_differentiableOn_F8 : DifferentiableOn ℂ n73c_F8 (ball 0 1) := fun r hr ↦
  (((n65a_differentiableAt_poch (a := fun r ↦ -r) (q := fun r ↦ r ^ 2) (by fun_prop)
    (by fun_prop) (n73c_norm_sq_lt hr)).pow 8).add
    ((n65a_differentiableAt_poch (a := fun r ↦ r) (q := fun r ↦ r ^ 2) (by fun_prop)
    (by fun_prop) (n73c_norm_sq_lt hr)).pow 8)).differentiableWithinAt

lemma n73c_Qq_ne_zero {r : ℂ} (hr : r ∈ ball (0 : ℂ) 1) : n73c_Qq r ≠ 0 := by
  have h2 := n73c_norm_sq_lt hr
  refine QSeries.Analytic.qPochhammerInf_ne_zero _ h2 fun i h ↦ ?_
  have : ‖r ^ 2 * (r ^ 2) ^ i‖ < 1 := by
    rw [← pow_succ', norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h2 (by omega)
  rw [h, norm_one] at this; exact lt_irrefl _ this

lemma n73c_Pp_ne_zero {r : ℂ} (hr : r ∈ ball (0 : ℂ) 1) : n73c_Pp r ≠ 0 :=
  n65a_P2_ne_zero (mem_ball_zero_iff.2 (n73c_norm_sq_lt hr))

lemma n73c_differentiableOn_aC : DifferentiableOn ℂ n73c_aC (ball 0 1) :=
  ((n73c_differentiableOn_Qq.mul (n73c_differentiableOn_Pp.pow 3)).mul
    n73c_differentiableOn_F8).div_const 2

lemma n73c_differentiableOn_bC : DifferentiableOn ℂ n73c_bC (ball 0 1) :=
  (n73c_differentiableOn_Pp.pow 3).div (n73c_differentiableOn_Qq.pow 3)
    fun _ hr ↦ pow_ne_zero _ (n73c_Qq_ne_zero hr)

/-- Differentiability of the four error terms, pointwise. -/
lemma n73c_dAt {r : ℂ} (hr : r ∈ ball (0 : ℂ) 1) :
    DifferentiableAt ℂ n73c_aC r ∧ DifferentiableAt ℂ n73c_bC r ∧
    DifferentiableAt ℂ (fun s ↦ rrSer 1 (s ^ 2)) r ∧
    DifferentiableAt ℂ (fun s ↦ rrSer 0 (s ^ 2)) r ∧
    DifferentiableAt ℂ (fun s ↦ deriv (rrSer 1) (s ^ 2)) r ∧
    DifferentiableAt ℂ (fun s ↦ deriv (rrSer 0) (s ^ 2)) r := by
  have hU : ball (0 : ℂ) 1 ∈ 𝓝 r := isOpen_ball.mem_nhds hr
  exact ⟨n73c_differentiableOn_aC.differentiableAt hU,
    n73c_differentiableOn_bC.differentiableAt hU,
    (n73c_differentiableOn_rrSer_sq 1).differentiableAt hU,
    (n73c_differentiableOn_rrSer_sq 0).differentiableAt hU,
    (n73c_differentiableOn_drrSer_sq 1).differentiableAt hU,
    (n73c_differentiableOn_drrSer_sq 0).differentiableAt hU⟩

lemma n73c_differentiableOn_er1 : DifferentiableOn ℂ n73c_er1 (ball 0 1) := fun r hr ↦ by
  obtain ⟨ha, hb, hH, -, hHd, -⟩ := n73c_dAt hr
  unfold n73c_er1
  exact (by fun_prop : DifferentiableAt ℂ _ r).differentiableWithinAt

lemma n73c_differentiableOn_er2 : DifferentiableOn ℂ n73c_er2 (ball 0 1) := fun r hr ↦ by
  obtain ⟨ha, hb, -, hG, -, hGd⟩ := n73c_dAt hr
  unfold n73c_er2
  exact (by fun_prop : DifferentiableAt ℂ _ r).differentiableWithinAt

lemma n73c_differentiableOn_er3 : DifferentiableOn ℂ n73c_er3 (ball 0 1) := fun r hr ↦ by
  obtain ⟨ha, hb, hH, -, hHd, -⟩ := n73c_dAt hr
  unfold n73c_er3
  exact (by fun_prop : DifferentiableAt ℂ _ r).differentiableWithinAt

lemma n73c_differentiableOn_nu : DifferentiableOn ℂ n73c_nu (ball 0 1) := fun r hr ↦ by
  obtain ⟨ha, hb, -, hG, -, hGd⟩ := n73c_dAt hr
  unfold n73c_nu
  exact (by fun_prop : DifferentiableAt ℂ _ r).differentiableWithinAt

lemma n73c_aC_neg (s : ℂ) : n73c_aC (-s) = n73c_aC s := by
  simp only [n73c_aC, n73c_F8, n73c_Qq, n73c_Pp, neg_sq, neg_neg]; ring

lemma n73c_bC_neg (s : ℂ) : n73c_bC (-s) = n73c_bC s := by
  simp only [n73c_bC, n73c_Qq, n73c_Pp, neg_sq]

lemma n73c_er1_neg (s : ℂ) : n73c_er1 (-s) = n73c_er1 s := by
  simp only [n73c_er1, n73c_aC_neg, n73c_bC_neg, n73c_H1, n73c_H1d, neg_sq]

lemma n73c_er2_neg (s : ℂ) : n73c_er2 (-s) = n73c_er2 s := by
  simp only [n73c_er2, n73c_aC_neg, n73c_bC_neg, n73c_G0, n73c_G0d, neg_sq]

lemma n73c_er3_neg (s : ℂ) : n73c_er3 (-s) = n73c_er3 s := by
  simp only [n73c_er3, n73c_aC_neg, n73c_bC_neg, n73c_H1, n73c_H1d, neg_sq]

lemma n73c_nu_neg (s : ℂ) : n73c_nu (-s) = n73c_nu s := by
  simp only [n73c_nu, n73c_aC_neg, n73c_bC_neg, n73c_G0, n73c_G0d, neg_sq]

lemma n73c_Qq_zero : n73c_Qq 0 = 1 := by
  rw [n73c_Qq]; norm_num; exact QSeries.Analytic.qPochhammerInf_zero_eq_one (by simp)

lemma n73c_Pp_zero : n73c_Pp 0 = 1 := by
  have := n65a_P2_zero; rw [n65a_P2] at this; rw [n73c_Pp]; simpa using this

lemma n73c_F8_zero : n73c_F8 0 = 2 := by
  have h1 := n73c_Pm_zero
  rw [n73c_Pm] at h1
  have h2 : qPochhammerInf (0 : ℂ) (0 ^ 2) = 1 := by
    simpa using h1
  rw [n73c_F8, h2]; simp only [neg_zero] at h1 ⊢; rw [h2]; norm_num

lemma n73c_aC_zero : n73c_aC 0 = 1 := by
  rw [n73c_aC, n73c_Qq_zero, n73c_Pp_zero, n73c_F8_zero]; norm_num

lemma n73c_bC_zero : n73c_bC 0 = 1 := by
  rw [n73c_bC, n73c_Qq_zero, n73c_Pp_zero]; norm_num

lemma n73c_er1_zero : n73c_er1 0 = 0 := by
  simp only [n73c_er1, n73c_aC_zero, n73c_bC_zero, n73c_H1, n73c_G0, n73c_H1d, n73c_G0d]
  norm_num [rrSer_zero]

lemma n73c_er2_zero : n73c_er2 0 = 0 := by
  simp only [n73c_er2, n73c_aC_zero, n73c_bC_zero, n73c_H1, n73c_G0, n73c_H1d, n73c_G0d]
  norm_num [rrSer_zero]

lemma n73c_er3_zero : n73c_er3 0 = 0 := by
  simp only [n73c_er3, n73c_aC_zero, n73c_bC_zero, n73c_H1, n73c_G0, n73c_H1d, n73c_G0d]
  norm_num [rrSer_zero]

lemma n73c_nu_zero : n73c_nu 0 = 0 := by
  simp only [n73c_nu, n73c_aC_zero, n73c_bC_zero, n73c_H1, n73c_G0, n73c_H1d, n73c_G0d]
  norm_num [rrSer_zero]

/-! ### Bounds on `Im w ≥ 1` -/

lemma n73c_norm_s (w : ℂ) : ‖cexp (π * I * w)‖ = Real.exp (-(π * w.im)) := by
  rw [Complex.norm_exp]; congr 1; simp

lemma n73c_s_le {w : ℂ} (hw : 1 ≤ w.im) : ‖cexp (π * I * w)‖ ≤ Real.exp (-π) := by
  rw [n73c_norm_s]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

lemma n73c_exp_neg_pi_lt : Real.exp (-π) < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])

lemma n73c_s_sq (w : ℂ) : ‖cexp (π * I * w)‖ ^ 2 = ‖qOf w‖ := by
  rw [n65a_qOf_eq_sq, norm_pow]

lemma n73c_s_mem_ball {w : ℂ} (hw : 0 < w.im) : cexp (π * I * w) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, n73c_norm_s]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])

lemma n73c_err_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (he : ∀ s, f (-s) = f s)
    (h0 : f 0 = 0) : ∃ B : ℝ, ∀ w : ℂ, 1 ≤ w.im → ‖f (cexp (π * I * w))‖ ≤ B * ‖qOf w‖ := by
  obtain ⟨B, hB⟩ := QSeries.Analytic.exists_norm_sub_le_mul_norm_sq hf
    (QSeries.Analytic.deriv_zero_of_even he) n73c_exp_neg_pi_lt
  refine ⟨B, fun w hw ↦ ?_⟩
  have := hB _ (n73c_s_le hw)
  rwa [h0, sub_zero, n73c_s_sq] at this

lemma n73c_upper {f : ℂ → ℂ} (hf : ContinuousOn f (ball 0 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 1 ≤ w.im → ‖f (cexp (π * I * w))‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (Real.exp (-π))).exists_bound_of_continuousOn
    (hf.mono (closedBall_subset_ball n73c_exp_neg_pi_lt))
  refine ⟨max M 0, le_max_right _ _, fun w hw ↦ ?_⟩
  exact (hM _ (mem_closedBall_zero_iff.2 (n73c_s_le hw))).trans (le_max_left _ _)

lemma n73c_lower {f : ℂ → ℂ} (hf : ContinuousOn f (ball 0 1))
    (h0 : ∀ s : ℂ, ‖s‖ ≤ Real.exp (-π) → f s ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℂ, 1 ≤ w.im → c ≤ ‖f (cexp (π * I * w))‖ := by
  obtain ⟨c, hc, hcK⟩ := QSeries.Analytic.exists_pos_le_norm
    (isCompact_closedBall (0 : ℂ) (Real.exp (-π)))
    (hf.mono (closedBall_subset_ball n73c_exp_neg_pi_lt))
    (fun s hs ↦ h0 s (mem_closedBall_zero_iff.1 hs))
  exact ⟨c, hc, fun w hw ↦ hcK _ (mem_closedBall_zero_iff.2 (n73c_s_le hw))⟩

lemma n73c_exp_neg_pi_le : Real.exp (-π) ≤ 1 / 20 := by
  have h3 : (20 : ℝ) ≤ Real.exp 3 := by
    have he := Real.exp_one_gt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [sq_nonneg (Real.exp 1)]
  have hπ : Real.exp 3 ≤ Real.exp π := Real.exp_le_exp.2 Real.pi_gt_three.le
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (h3.trans hπ)

lemma n73c_poch_pow_le {s a : ℂ} (hs : ‖s‖ ≤ 1 / 20) (ha : ‖a‖ = ‖s‖) :
    ‖qPochhammerInf a (s ^ 2) ^ 8 - 1‖ < 1 := by
  have hs0 := norm_nonneg s
  have hq : ‖s ^ 2‖ < 1 := by rw [norm_pow]; nlinarith
  have h1 := QSeries.Analytic.norm_qPochhammerInf_sub_one_le a hq
  have h2 := QSeries.Analytic.norm_pow_sub_one_le (qPochhammerInf a (s ^ 2)) 8
  rw [ha, norm_pow] at h1
  have hd : 0 < 1 - ‖s‖ ^ 2 := by nlinarith
  have hx : ‖s‖ / (1 - ‖s‖ ^ 2) ≤ 1 / 16 := by
    rw [div_le_iff₀ hd]; nlinarith
  have h3 : (1 + ‖qPochhammerInf a (s ^ 2) - 1‖) ^ 8 ≤ Real.exp (‖s‖ / (1 - ‖s‖ ^ 2)) ^ 8 := by
    gcongr; linarith
  have h4 : Real.exp (‖s‖ / (1 - ‖s‖ ^ 2)) ^ 8 ≤ Real.exp (1 / 2) := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  have h5 : Real.exp (1 / 2) < 2 := by
    have he := Real.exp_one_lt_d9
    have : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  linarith

lemma n73c_F8_ne_zero {s : ℂ} (hs : ‖s‖ ≤ Real.exp (-π)) : n73c_F8 s ≠ 0 := by
  have hs' := hs.trans n73c_exp_neg_pi_le
  have h1 := n73c_poch_pow_le hs' (a := -s) (norm_neg s)
  have h2 := n73c_poch_pow_le hs' (a := s) rfl
  intro h
  have e : (2 : ℂ) =
      -(qPochhammerInf (-s) (s ^ 2) ^ 8 - 1) - (qPochhammerInf s (s ^ 2) ^ 8 - 1) := by
    rw [n73c_F8] at h; linear_combination h
  have : ‖(2 : ℂ)‖ < 2 := by
    rw [e]
    calc _ ≤ ‖-(qPochhammerInf (-s) (s ^ 2) ^ 8 - 1)‖ + ‖qPochhammerInf s (s ^ 2) ^ 8 - 1‖ :=
          norm_sub_le _ _
      _ < 2 := by rw [norm_neg]; linarith
  norm_num at this

lemma n73c_norm_kap (w : ℂ) : ‖n73c_kap w‖ = √2 * ‖w‖ ^ (1 / 2 : ℝ) := by
  rw [n73c_kap, norm_mul, norm_mul, n65a_norm_cpow_half, Complex.norm_exp]
  have h4 : ‖-I * w‖ = ‖w‖ := by rw [norm_mul, norm_neg, norm_I, one_mul]
  rw [h4]; simp [abs_of_nonneg (Real.sqrt_nonneg 2)]; ring

lemma n73c_norm_eH (w : ℂ) : ‖n73c_eH w‖ = Real.exp (-(11 / 30 * π * w.im)) := by
  rw [n73c_eH, Complex.norm_exp]; congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

lemma n73c_norm_eG (w : ℂ) : ‖n73c_eG w‖ = Real.exp (π * w.im / 30) := by
  rw [n73c_eG, Complex.norm_exp]; congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

lemma n73c_norm_t1 : ‖n73c_t1‖ = 1 := by
  rw [n73c_t1, Complex.norm_exp]; simp

lemma n73c_norm_t2 : ‖n73c_t2‖ = 1 := by
  rw [n73c_t2, Complex.norm_exp]; simp

lemma n73c_abs_cosA : ‖(rrCosA : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [rrCos_sq, sq_nonneg rrCosB, sq_nonneg (rrCosA - 1),
    sq_nonneg (rrCosA + 1)]

lemma n73c_abs_cosB : ‖(rrCosB : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [rrCos_sq, sq_nonneg rrCosA, sq_nonneg (rrCosB - 1),
    sq_nonneg (rrCosB + 1)]

lemma n73c_norm_U_le (x : Fin 2 → ℂ) (i : Fin 2) :
    ‖Matrix.mulVec n73c_UMat x i‖ ≤ ‖x 0‖ + ‖x 1‖ := by
  have hA := n73c_abs_cosA
  have hB := n73c_abs_cosB
  have key : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a * x 0 + b * x 1‖ ≤ ‖x 0‖ + ‖x 1‖ := by
    intro a b ha hb
    calc ‖a * x 0 + b * x 1‖ ≤ ‖a‖ * ‖x 0‖ + ‖b‖ * ‖x 1‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ 1 * ‖x 0‖ + 1 * ‖x 1‖ := by gcongr
      _ = _ := by ring
  fin_cases i
  · simpa [n73c_UMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      key (-(n73c_t1 * rrCosA)) (-(n73c_t1 * rrCosB))
        (by rw [norm_neg, norm_mul, n73c_norm_t1, one_mul]; exact hA)
        (by rw [norm_neg, norm_mul, n73c_norm_t1, one_mul]; exact hB)
  · simpa [n73c_UMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      key (-(n73c_t2 * rrCosB)) (n73c_t2 * rrCosA)
        (by rw [norm_neg, norm_mul, n73c_norm_t2, one_mul]; exact hB)
        (by rw [norm_mul, n73c_norm_t2, one_mul]; exact hA)

lemma n73c_norm_eHc (w : ℂ) :
    ‖cexp (π * I * (11 / 30 : ℝ) * w)‖ = Real.exp (-(11 / 30 * π * w.im)) :=
  n73c_norm_eH w

lemma n73c_norm_eGc (w : ℂ) : ‖cexp (π * I * (-1 / 30 : ℝ) * w)‖ = Real.exp (π * w.im / 30) :=
  n73c_norm_eG w

lemma n73c_eH_le {w : ℂ} (hw : 0 ≤ w.im) :
    Real.exp (-(11 / 30 * π * w.im)) ≤ Real.exp (π * w.im / 30) :=
  Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

lemma n73c_rpow_sq (w : ℂ) : ‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ (1 / 2 : ℝ) = ‖w‖ := by
  rw [← Real.rpow_add' (norm_nonneg _) (by norm_num)]; norm_num

lemma n73c_norm_alpha_cusp {w : ℂ} (hw : 0 < w.im) :
    ‖n73c_alpha (1 - 1 / w)‖ = 4 * √2 * ‖w‖ ^ (1 / 2 : ℝ) * ‖n73c_aC (cexp (π * I * w))‖ := by
  rw [n73c_alpha_cusp hw, norm_mul, norm_mul, n73c_norm_kap, show ‖(4 : ℂ)‖ = 4 by norm_num]
  ring

lemma n73c_norm_beta_cusp {w : ℂ} (hw : 0 < w.im) :
    ‖n73c_beta (1 - 1 / w) * w ^ 2‖ = 2 * √2 * ‖w‖ ^ (1 / 2 : ℝ) *
      ‖n73c_bC (cexp (π * I * w))‖ := by
  rw [n73c_beta_cusp hw, norm_mul, norm_mul, n73c_norm_kap, show ‖(-2 : ℂ)‖ = 2 by norm_num]
  ring

/-- A vector `c • 𝒰x` with `‖c‖ ≤ K` and `‖xᵢ‖ ≤ L` has norm at most `2KL`. -/
lemma n73c_norm_smul_U_le {c : ℂ} {x : Fin 2 → ℂ} {K L : ℝ} (hc : ‖c‖ ≤ K) (hx0 : ‖x 0‖ ≤ L)
    (hx1 : ‖x 1‖ ≤ L) : ‖c • Matrix.mulVec n73c_UMat x‖ ≤ K * (2 * L) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hc
  have hL : 0 ≤ L := (norm_nonneg _).trans hx0
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  have := n73c_norm_U_le x i
  gcongr
  linarith

lemma n73c_v0_bound : ∃ C : ℝ, ∀ w : ℂ, 1 ≤ w.im →
    ‖n73c_v0 (1 - 1 / w)‖ ≤ C * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (π * w.im / 30) := by
  obtain ⟨Ma, hMa0, hMa⟩ := n73c_upper n73c_differentiableOn_aC.continuousOn
  obtain ⟨MH, hMH0, hMH⟩ := n73c_upper (n73c_differentiableOn_rrSer_sq 1).continuousOn
  obtain ⟨MG, hMG0, hMG⟩ := n73c_upper (n73c_differentiableOn_rrSer_sq 0).continuousOn
  refine ⟨4 * √2 * Ma * (2 * (MH + MG)), fun w hw ↦ ?_⟩
  have hw0 : 0 < w.im := by linarith
  have he := Real.exp_pos (π * w.im / 30)
  rw [n73c_v0_cusp hw0]
  have h := n73c_norm_smul_U_le (L := (MH + MG) * Real.exp (π * w.im / 30))
    (x := ![rrH w, -rrG w]) (K := 4 * √2 * ‖w‖ ^ (1 / 2 : ℝ) * Ma)
    (by rw [n73c_norm_alpha_cusp hw0]; gcongr; exact hMa w hw)
    (by
      simp only [Matrix.cons_val_zero]
      rw [n73c_rrH_eq, norm_mul, n73c_norm_eHc]
      have := hMH w hw
      have := n73c_eH_le hw0.le
      calc _ ≤ Real.exp (π * w.im / 30) * MH := by gcongr
        _ ≤ _ := by nlinarith)
    (by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, norm_neg]
      rw [n73c_rrG_eq, norm_mul, n73c_norm_eGc]
      have := hMG w hw
      calc _ ≤ Real.exp (π * w.im / 30) * MG := by gcongr
        _ ≤ _ := by nlinarith)
  refine h.trans (le_of_eq ?_); ring

lemma n73c_v1_bound : ∃ C : ℝ, ∀ w : ℂ, 1 ≤ w.im →
    ‖n73c_v1 (1 - 1 / w)‖ ≤ C * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (π * w.im / 30) := by
  obtain ⟨Mb, hMb0, hMb⟩ := n73c_upper n73c_differentiableOn_bC.continuousOn
  obtain ⟨MH, hMH0, hMH⟩ := n73c_upper (f := fun s ↦ 11 / 60 * rrSer 1 (s ^ 2) +
    s ^ 2 * deriv (rrSer 1) (s ^ 2))
    (((n73c_differentiableOn_rrSer_sq 1).const_mul _).add
      ((differentiable_pow 2).differentiableOn.mul
        (n73c_differentiableOn_drrSer_sq 1))).continuousOn
  obtain ⟨MG, hMG0, hMG⟩ := n73c_upper (f := fun s ↦ -(1 / 60) * rrSer 0 (s ^ 2) +
    s ^ 2 * deriv (rrSer 0) (s ^ 2))
    (((n73c_differentiableOn_rrSer_sq 0).const_mul _).add
      ((differentiable_pow 2).differentiableOn.mul
        (n73c_differentiableOn_drrSer_sq 0))).continuousOn
  refine ⟨2 * √2 * Mb * (2 * (MH + MG)), fun w hw ↦ ?_⟩
  have hw0 : 0 < w.im := by linarith
  have he := Real.exp_pos (π * w.im / 30)
  rw [n73c_v1_cusp hw0]
  have h := n73c_norm_smul_U_le (L := (MH + MG) * Real.exp (π * w.im / 30))
    (x := ![n73c_D rrH w, -n73c_D rrG w]) (K := 2 * √2 * ‖w‖ ^ (1 / 2 : ℝ) * Mb)
    (by rw [n73c_norm_beta_cusp hw0]; gcongr; exact hMb w hw)
    (by
      simp only [Matrix.cons_val_zero]
      rw [n73c_DH_eq hw0, norm_mul, n73c_norm_eHc]
      have := hMH w hw
      have := n73c_eH_le hw0.le
      calc _ ≤ Real.exp (π * w.im / 30) * MH := by gcongr
        _ ≤ _ := by nlinarith)
    (by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, norm_neg]
      rw [n73c_DG_eq hw0, norm_mul, n73c_norm_eGc]
      have := hMG w hw
      calc _ ≤ Real.exp (π * w.im / 30) * MG := by gcongr
        _ ≤ _ := by nlinarith)
  refine h.trans (le_of_eq ?_); ring

lemma n73c_aC_ne_zero {s : ℂ} (hs : ‖s‖ ≤ Real.exp (-π)) : n73c_aC s ≠ 0 := by
  have hs1 : s ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hs.trans_lt n73c_exp_neg_pi_lt)
  rw [n73c_aC]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (n73c_Qq_ne_zero hs1)
    (pow_ne_zero _ (n73c_Pp_ne_zero hs1))) (n73c_F8_ne_zero hs)) two_ne_zero

lemma n73c_bC_ne_zero {s : ℂ} (hs : ‖s‖ ≤ Real.exp (-π)) : n73c_bC s ≠ 0 := by
  have hs1 : s ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hs.trans_lt n73c_exp_neg_pi_lt)
  rw [n73c_bC]
  exact div_ne_zero (pow_ne_zero _ (n73c_Pp_ne_zero hs1)) (pow_ne_zero _ (n73c_Qq_ne_zero hs1))

lemma n73c_norm_eta_pow (w : ℂ) (hw : 0 < w.im) :
    ‖ModularForm.eta w‖ ^ 4 = Real.exp (-(π * w.im / 3)) * ‖n73c_Qq (cexp (π * I * w))‖ ^ 4 := by
  rw [n73c_eta_w hw, norm_mul, norm_pow, Complex.norm_exp, mul_pow, ← pow_mul,
    ← Real.exp_nat_mul]
  congr 2
  simp only [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  norm_num; ring

lemma n73c_det_lower : ∃ c : ℝ, 0 < c ∧ ∀ w : ℂ, 1 ≤ w.im →
    c * ‖w‖ * Real.exp (-(π * w.im / 3)) ≤
      ‖n73c_det (n73c_v0 (1 - 1 / w)) (n73c_v1 (1 - 1 / w))‖ := by
  obtain ⟨ca, hca, hA⟩ := n73c_lower n73c_differentiableOn_aC.continuousOn
    fun s hs ↦ n73c_aC_ne_zero hs
  obtain ⟨cb, hcb, hB⟩ := n73c_lower n73c_differentiableOn_bC.continuousOn
    fun s hs ↦ n73c_bC_ne_zero hs
  obtain ⟨cq, hcq, hQ⟩ := n73c_lower n73c_differentiableOn_Qq.continuousOn
    fun s hs ↦ n73c_Qq_ne_zero (mem_ball_zero_iff.2 (hs.trans_lt n73c_exp_neg_pi_lt))
  refine ⟨16 / 5 * ca * cb * cq ^ 4, by positivity, fun w hw ↦ ?_⟩
  have hw0 : 0 < w.im := by linarith
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr := n73c_rpow_sq w
  rw [n73c_det_cusp hw0, norm_mul, norm_mul, norm_mul, norm_neg, norm_mul,
    n73c_norm_alpha_cusp hw0, n73c_norm_beta_cusp hw0, n73c_norm_t1, n73c_norm_t2, norm_div,
    norm_pow, n73c_norm_eta_pow w hw0]
  have ha := hA w hw
  have hb := hB w hw
  have hq := hQ w hw
  have hq4 : cq ^ 4 ≤ ‖n73c_Qq (cexp (π * I * w))‖ ^ 4 := by gcongr
  have he := Real.exp_pos (-(π * w.im / 3))
  have hn5 : ‖(5 : ℂ)‖ = 5 := by norm_num
  rw [hn5]
  have hw1 : 0 ≤ ‖w‖ := norm_nonneg _
  calc 16 / 5 * ca * cb * cq ^ 4 * ‖w‖ * Real.exp (-(π * w.im / 3))
      ≤ 16 / 5 * ‖n73c_aC (cexp (π * I * w))‖ * ‖n73c_bC (cexp (π * I * w))‖ *
          ‖n73c_Qq (cexp (π * I * w))‖ ^ 4 * ‖w‖ * Real.exp (-(π * w.im / 3)) := by gcongr
    _ = _ := by
      linear_combination (-(8 / 5) * ‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ (1 / 2 : ℝ) *
        ‖n73c_aC (cexp (π * I * w))‖ * ‖n73c_bC (cexp (π * I * w))‖ *
        Real.exp (-(π * w.im / 3)) * ‖n73c_Qq (cexp (π * I * w))‖ ^ 4) * h2 +
        (-(16 / 5) * ‖n73c_aC (cexp (π * I * w))‖ * ‖n73c_bC (cexp (π * I * w))‖ *
        Real.exp (-(π * w.im / 3)) * ‖n73c_Qq (cexp (π * I * w))‖ ^ 4) * hr

/-- **Lemma P30** of v69 (proved, given (RR), (W)). Let `τ = 1 − 1/w`, `Im w = Y ≥ 1`,
`q_w = e^{2πiw}`, `κ̂ = e^{−3πi/8}(−iw)^{1/2}√2`, `𝒰 = −diag(e^{22πi/60}, e^{−2πi/60})·𝒮`
(unitary). Then `u = κ̂·𝒰·(−18q_w^{11/60}(1 + O(q_w)), −6q_w^{−1/60}(1 + O(q_w)))ᵀ`,
`ũ = κ̂·𝒰·(−24q_w^{11/60}(1 + O(q_w)), O(q_w^{59/60}))ᵀ`, `|v⁽⁰⁾|, |v⁽¹⁾| ≤ C|w|^{1/2}e^{πY/30}`
and `|det(v⁽⁰⁾, v⁽¹⁾)| ≥ c|w|e^{−πY/3}`.

Scope: `q_w^{11/60} = e^{πi(11/30)w}`, `q_w^{−1/60} = e^{πi(−1/30)w}`; each `O(q_w)` is an
explicit `ε` with `|ε| ≤ C|q_w|` for all `Y ≥ 1` (it is an even holomorphic function of
`e^{πiw}` vanishing at `0`), and `O(q_w^{59/60})` is `ν` with `|ν| ≤ C·e^{−2π(59/60)Y}`;
`|·|` on vectors is the sup norm. (RR) and (W) are proved in the library, not assumed.
[formalises: v69 Lemma P30] -/
theorem n73c_lemmaP30 : n73c_UMat ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ∃ C c : ℝ, 0 < c ∧ ∀ w : ℂ, 1 ≤ w.im →
    (∃ ε₁ ε₂ : ℂ, ‖ε₁‖ ≤ C * ‖qOf w‖ ∧ ‖ε₂‖ ≤ C * ‖qOf w‖ ∧
      n73c_u (1 - 1 / w) = n73c_kap w • Matrix.mulVec n73c_UMat
        ![-18 * cexp (π * I * (11 / 30 : ℝ) * w) * (1 + ε₁),
          -6 * cexp (π * I * (-1 / 30 : ℝ) * w) * (1 + ε₂)]) ∧
    (∃ ε₁ ν : ℂ, ‖ε₁‖ ≤ C * ‖qOf w‖ ∧ ‖ν‖ ≤ C * Real.exp (-(2 * π * (59 / 60) * w.im)) ∧
      n73c_ut (1 - 1 / w) = n73c_kap w • Matrix.mulVec n73c_UMat
        ![-24 * cexp (π * I * (11 / 30 : ℝ) * w) * (1 + ε₁), ν]) ∧
    ‖n73c_v0 (1 - 1 / w)‖ ≤ C * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (π * w.im / 30) ∧
    ‖n73c_v1 (1 - 1 / w)‖ ≤ C * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (π * w.im / 30) ∧
    c * ‖w‖ * Real.exp (-(π * w.im / 3)) ≤
      ‖n73c_det (n73c_v0 (1 - 1 / w)) (n73c_v1 (1 - 1 / w))‖ := by
  obtain ⟨B1, hB1⟩ := n73c_err_bound n73c_differentiableOn_er1 n73c_er1_neg n73c_er1_zero
  obtain ⟨B2, hB2⟩ := n73c_err_bound n73c_differentiableOn_er2 n73c_er2_neg n73c_er2_zero
  obtain ⟨B3, hB3⟩ := n73c_err_bound n73c_differentiableOn_er3 n73c_er3_neg n73c_er3_zero
  obtain ⟨B4, hB4⟩ := n73c_err_bound n73c_differentiableOn_nu n73c_nu_neg n73c_nu_zero
  obtain ⟨C0, hC0⟩ := n73c_v0_bound
  obtain ⟨C1, hC1⟩ := n73c_v1_bound
  obtain ⟨c, hc, hdet⟩ := n73c_det_lower
  set C := max (max (max B1 B2) (max B3 B4)) (max C0 C1)
  refine ⟨n73c_U_mem, C, c, hc, fun w hw ↦ ?_⟩
  have hw0 : 0 < w.im := by linarith
  have hq := norm_nonneg (qOf w)
  have hr : 0 ≤ ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (π * w.im / 30) := by positivity
  have hle : ∀ {X Y : ℝ}, X ≤ C → 0 ≤ Y → X * Y ≤ C * Y := fun h hY ↦
    mul_le_mul_of_nonneg_right h hY
  refine ⟨⟨_, _, (hB1 w hw).trans (hle (by simp [C]) hq), (hB2 w hw).trans
    (hle (by simp [C]) hq), n73c_u_cusp hw0⟩, ⟨_, _, (hB3 w hw).trans (hle (by simp [C]) hq),
    ?_, n73c_ut_cusp hw0⟩, ?_, ?_, hdet w hw⟩
  · rw [norm_mul, n73c_norm_eG]
    have h4 := hB4 w hw
    rw [norm_qOf] at h4
    have e : Real.exp (-(2 * π * (59 / 60) * w.im)) =
        Real.exp (π * w.im / 30) * Real.exp (-2 * π * w.im) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    have hB4C : B4 ≤ C := by simp [C]
    have := Real.exp_pos (π * w.im / 30)
    have := Real.exp_pos (-2 * π * w.im)
    calc _ ≤ Real.exp (π * w.im / 30) * (B4 * Real.exp (-2 * π * w.im)) := by gcongr
      _ ≤ Real.exp (π * w.im / 30) * (C * Real.exp (-2 * π * w.im)) := by gcongr
      _ = _ := by ring
  · refine (hC0 w hw).trans ?_
    rw [mul_assoc, mul_assoc]; exact hle (by simp [C]) hr
  · refine (hC1 w hw).trans ?_
    rw [mul_assoc, mul_assoc]; exact hle (by simp [C]) hr

end MockTheta.N73
