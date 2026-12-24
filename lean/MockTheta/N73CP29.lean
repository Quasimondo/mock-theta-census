module

public import MockTheta.N65ATheorem55
public import QSeries.Modular.RogersRamanujanWronskian
import Mathlib.Tactic

/-!
# v69 Lemma P29: the two generators `v⁽⁰⁾`, `v⁽¹⁾` of the law (H)

Notation of v69: `r = e^{πiτ}`, `θ₃ = jacobiTheta`, `χ₀ = (𝔣₁⁸ − 𝔣₂⁸)/𝔣⁸` (`N65.n65a_chi0`),
`𝔣 = weberF`, `𝔤 = rrG`, `𝔥 = rrH`, `g̃ = (𝔥, −𝔤)` (`rrVec`), `D = (2πi)⁻¹·d/dτ`,
`𝒮 = (2/√5)·[s₂, s₁; s₁, −s₂] = rrSMat` (`s₂ = sin(2π/5) = cos(π/10)`, `s₁ = cos(3π/10)`), and

  `v⁽⁰⁾ = θ₃χ₀𝔣⁹·g̃`, `v⁽¹⁾ = θ₃⁻³𝔣⁹·Dg̃`, `u = v⁽⁰⁾ + 60v⁽¹⁾`, `ũ = −½v⁽⁰⁾ + 60v⁽¹⁾`.

(H) is `v(τ) = (−iτ)^{−1/2}·𝒮·v(−1/τ)` (`n73c_HLaw`).

* (a) `v⁽⁰⁾`, `v⁽¹⁾` satisfy (H) (`n73c_v0_HLaw`, `n73c_v1_HLaw`);
* (b) `v⁽⁰⁾ = (r^{−1/120}a₁, r^{−49/120}a₂)`, `v⁽¹⁾ = (r^{−1/120}b₁, r^{−49/120}b₂)` with `a_j`,
  `b_j` holomorphic on the unit disc, `a₁(0) = 1`, `a₂(0) = −1`, `b₁(0) = 11/60`, `b₂(0) = 1/60`;
* (c) `det(v⁽⁰⁾, v⁽¹⁾) = θ₃⁻²χ₀𝔣¹⁸η⁴/5`, zero exactly on `Γ_θ·i`, to first order.
-/

@[expose] public section

open Complex QSeries.Modular Set Metric Filter Topology MockTheta.N65
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

/-! ### Definitions -/

/-- `D f = (2πi)⁻¹·f′`. -/
def n73c_D (f : ℂ → ℂ) (τ : ℂ) : ℂ := deriv f τ / (2 * π * I)

/-- `α = θ₃χ₀𝔣⁹` (weight ½, sign −). -/
def n73c_alpha (τ : ℂ) : ℂ := jacobiTheta τ * n65a_chi0 τ * weberF τ ^ 9

/-- `β = θ₃⁻³𝔣⁹` (weight −3/2). -/
def n73c_beta (τ : ℂ) : ℂ := (jacobiTheta τ ^ 3)⁻¹ * weberF τ ^ 9

/-- `v⁽⁰⁾ = θ₃χ₀𝔣⁹·(𝔥, −𝔤)`. -/
def n73c_v0 (τ : ℂ) : Fin 2 → ℂ := ![n73c_alpha τ * rrH τ, -(n73c_alpha τ * rrG τ)]

/-- `v⁽¹⁾ = θ₃⁻³𝔣⁹·(D𝔥, −D𝔤)`. -/
def n73c_v1 (τ : ℂ) : Fin 2 → ℂ :=
  ![n73c_beta τ * n73c_D rrH τ, -(n73c_beta τ * n73c_D rrG τ)]

/-- `u = v⁽⁰⁾ + 60v⁽¹⁾`. -/
def n73c_u (τ : ℂ) : Fin 2 → ℂ := n73c_v0 τ + (60 : ℂ) • n73c_v1 τ

/-- `ũ = −½v⁽⁰⁾ + 60v⁽¹⁾`. -/
def n73c_ut (τ : ℂ) : Fin 2 → ℂ := (-(1 / 2) : ℂ) • n73c_v0 τ + (60 : ℂ) • n73c_v1 τ

/-- The homogeneous law (H) of v69: `v(τ) = (−iτ)^{−1/2}·𝒮·v(−1/τ)` on `Im τ > 0`. -/
def n73c_HLaw (v : ℂ → Fin 2 → ℂ) : Prop :=
  ∀ τ : ℂ, 0 < τ.im → v τ = (-I * τ) ^ (-(1 / 2) : ℂ) • Matrix.mulVec rrSMat (v (-1 / τ))

/-- `det(x, y) = x₁y₂ − x₂y₁`. -/
def n73c_det (x y : Fin 2 → ℂ) : ℂ := x 0 * y 1 - x 1 * y 0

lemma n73c_HLaw_iff (v : ℂ → Fin 2 → ℂ) : n73c_HLaw v ↔ ∀ τ : ℂ, 0 < τ.im →
    v τ 0 = (-I * τ) ^ (-(1 / 2) : ℂ) * (rrCosA * v (-1 / τ) 0 + rrCosB * v (-1 / τ) 1) ∧
    v τ 1 = (-I * τ) ^ (-(1 / 2) : ℂ) * (rrCosB * v (-1 / τ) 0 - rrCosA * v (-1 / τ) 1) := by
  refine forall_congr' fun τ ↦ imp_congr_right fun _ ↦ ?_
  generalize (-I * τ) ^ (-(1 / 2) : ℂ) = c
  rw [funext_iff, Fin.forall_fin_two]
  simp only [rrSMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.empty_val']
  constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by rw [h0], by rw [h1]; ring⟩

/-! ### Basic facts -/

lemma n73c_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : τ ≠ 0 := fun h ↦ by
  rw [h, zero_im] at hτ; exact lt_irrefl _ hτ

lemma n73c_sqrt_sq {τ : ℂ} : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 2 = -I * τ := by
  rw [one_div, Complex.cpow_ofNat_inv_pow]

lemma n73c_sqrt_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 :=
  n65a_cpow_half_ne_zero hτ

lemma n73c_neg_half {τ : ℂ} (hτ : 0 < τ.im) :
    (-I * τ) ^ (-(1 / 2) : ℂ) = ((-I * τ) ^ (1 / 2 : ℂ))⁻¹ := by
  rw [cpow_neg]

lemma n73c_alpha_neg_inv {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_alpha (-1 / τ) = -((-I * τ) ^ (1 / 2 : ℂ) * n73c_alpha τ) := by
  rw [n73c_alpha, n73c_alpha, jacobiTheta_neg_inv hτ, n65a_chi0_neg_inv hτ, weberF_neg_inv hτ]
  ring

lemma n73c_beta_neg_inv {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_beta (-1 / τ) = (((-I * τ) ^ (1 / 2 : ℂ)) ^ 3)⁻¹ * n73c_beta τ := by
  rw [n73c_beta, n73c_beta, jacobiTheta_neg_inv hτ, weberF_neg_inv hτ, mul_pow, mul_inv]
  ring

/-- `D𝔤(−1/τ) = τ²·(A·D𝔤 + B·D𝔥)(τ)`. -/
lemma n73c_DG_neg_inv {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_D rrG (-1 / τ) = τ ^ 2 * (rrCosA * n73c_D rrG τ + rrCosB * n73c_D rrH τ) := by
  simp only [n73c_D]
  rw [deriv_neg_inv_of_law differentiableOn_rrG differentiableOn_rrH differentiableOn_rrG
    (fun x hx ↦ rrG_S_cos hx) hτ]
  ring

/-- `D𝔥(−1/τ) = τ²·(B·D𝔤 − A·D𝔥)(τ)`. -/
lemma n73c_DH_neg_inv {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_D rrH (-1 / τ) = τ ^ 2 * (rrCosB * n73c_D rrG τ - rrCosA * n73c_D rrH τ) := by
  simp only [n73c_D]
  rw [deriv_neg_inv_of_law differentiableOn_rrG differentiableOn_rrH differentiableOn_rrH
    (α := rrCosB) (β := -rrCosA) (fun x hx ↦ (rrH_S_cos hx).trans (by ring)) hτ]
  ring

/-! ### (a) the law (H) -/

/-- **Lemma P29 (a)** for `v⁽⁰⁾`. -/
theorem n73c_v0_HLaw : n73c_HLaw n73c_v0 := by
  rw [n73c_HLaw_iff]
  intro τ hτ
  have hs := n73c_sqrt_ne_zero hτ
  have hA := rrCos_sq_complex
  simp only [n73c_v0, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [n73c_alpha_neg_inv hτ, rrG_S_cos hτ, rrH_S_cos hτ, n73c_neg_half hτ]
  generalize (-I * τ) ^ (1 / 2 : ℂ) = s at hs ⊢
  constructor
  · field_simp
    linear_combination (-(n73c_alpha τ * rrH τ)) * hA
  · field_simp
    linear_combination (n73c_alpha τ * rrG τ) * hA

/-- **Lemma P29 (a)** for `v⁽¹⁾`. -/
theorem n73c_v1_HLaw : n73c_HLaw n73c_v1 := by
  rw [n73c_HLaw_iff]
  intro τ hτ
  have hs := n73c_sqrt_ne_zero hτ
  have hA := rrCos_sq_complex
  have h4 : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 4 = -τ ^ 2 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, n73c_sqrt_sq]; ring_nf; rw [I_sq]; ring
  simp only [n73c_v1, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [n73c_beta_neg_inv hτ, n73c_DG_neg_inv hτ, n73c_DH_neg_inv hτ, n73c_neg_half hτ]
  generalize (-I * τ) ^ (1 / 2 : ℂ) = s at hs h4 ⊢
  constructor
  · field_simp
    linear_combination (n73c_beta τ * n73c_D rrH τ * τ ^ 2) * hA +
      (n73c_beta τ * n73c_D rrH τ) * h4
  · field_simp
    linear_combination (-(n73c_beta τ * n73c_D rrG τ * τ ^ 2)) * hA -
      (n73c_beta τ * n73c_D rrG τ) * h4

/-! ### (c) the determinant -/

/-- `det(v⁽⁰⁾, v⁽¹⁾) = αβ·η⁴/5`. -/
lemma n73c_det_v0_v1 {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_det (n73c_v0 τ) (n73c_v1 τ) =
      (jacobiTheta τ ^ 2)⁻¹ * n65a_chi0 τ * weberF τ ^ 18 * ModularForm.eta τ ^ 4 / 5 := by
  have hW := rr_wronskian hτ
  have h2 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have hθ : jacobiTheta τ ≠ 0 := jacobiTheta_ne_zero ⟨τ, hτ⟩
  have key : rrG τ * (deriv rrH τ / (2 * π * I)) - rrH τ * (deriv rrG τ / (2 * π * I)) =
      ModularForm.eta τ ^ 4 / 5 := by
    field_simp; linear_combination 5 * hW
  simp only [n73c_det, n73c_v0, n73c_v1, n73c_D, n73c_alpha, n73c_beta, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [show (jacobiTheta τ ^ 2)⁻¹ = jacobiTheta τ * (jacobiTheta τ ^ 3)⁻¹ by field_simp]
  linear_combination (jacobiTheta τ * n65a_chi0 τ * weberF τ ^ 9 * ((jacobiTheta τ ^ 3)⁻¹ *
    weberF τ ^ 9)) * key

lemma n73c_chi0_eq (τ : ℂ) : n65a_chi0 τ = (weberF1 τ ^ 8 - weberF2 τ ^ 8) / weberF τ ^ 8 := rfl

/-- The prefactor `θ₃⁻²𝔣¹⁰η⁴/5` with `det = prefactor·(𝔣₁⁸ − 𝔣₂⁸)`. -/
def n73c_detP (τ : ℂ) : ℂ := (jacobiTheta τ ^ 2)⁻¹ * weberF τ ^ 10 * ModularForm.eta τ ^ 4 / 5

lemma n73c_det_split {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_det (n73c_v0 τ) (n73c_v1 τ) = n73c_detP τ * (weberF1 τ ^ 8 - weberF2 τ ^ 8) := by
  rw [n73c_det_v0_v1 hτ, n73c_detP, n73c_chi0_eq]
  have hF := weberF_ne_zero hτ
  field_simp

lemma n73c_detP_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : n73c_detP τ ≠ 0 := by
  unfold n73c_detP
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _
    (jacobiTheta_ne_zero ⟨τ, hτ⟩))) (pow_ne_zero _ (weberF_ne_zero hτ)))
    (pow_ne_zero _ (ModularForm.eta_ne_zero hτ))) (by norm_num)

lemma n73c_differentiableAt_detP {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ n73c_detP τ := by
  unfold n73c_detP
  refine ((((differentiableAt_jacobiTheta hτ).pow 2).inv (pow_ne_zero _
    (jacobiTheta_ne_zero ⟨τ, hτ⟩))).mul ((differentiableAt_weberF hτ).pow 10)).mul
    ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hτ).pow 4) |>.div_const _

/-- The function `det(v⁽⁰⁾, v⁽¹⁾)` written as `prefactor·(𝔣₁⁸ − 𝔣₂⁸)`. -/
def n73c_detF (τ : ℂ) : ℂ := n73c_detP τ * (weberF1 τ ^ 8 - weberF2 τ ^ 8)

lemma n73c_differentiableAt_detF {τ : ℂ} (hτ : 0 < τ.im) : DifferentiableAt ℂ n73c_detF τ :=
  (n73c_differentiableAt_detP hτ).mul (((differentiableAt_weberF1 hτ).pow 8).sub
    ((differentiableAt_weberF2 hτ).pow 8))

/-- The zeros of `det(v⁽⁰⁾, v⁽¹⁾)`: exactly `Γ_θ·i`, each simple. -/
lemma n73c_detF_zero (u : UpperHalfPlane) :
    (n73c_detF u = 0 ↔ ∃ γ ∈ thetaGroup, γ • UpperHalfPlane.I = u) ∧
      (n73c_detF u = 0 → deriv n73c_detF u ≠ 0) := by
  have hP := n73c_detP_ne_zero u.2
  have hiff : n73c_detF u = 0 ↔ weberF1 u ^ 8 - weberF2 u ^ 8 = 0 := by
    rw [n73c_detF]; exact ⟨fun h ↦ (mul_eq_zero.1 h).resolve_left hP, fun h ↦ by rw [h, mul_zero]⟩
  refine ⟨hiff.trans (weberF1_sub_weberF2_eq_zero_iff u), fun h0 ↦ ?_⟩
  have hY := hiff.1 h0
  have hYdf : DifferentiableAt ℂ (fun u : ℂ ↦ weberF1 u ^ 8 - weberF2 u ^ 8) u :=
    ((differentiableAt_weberF1 u.2).pow 8).sub ((differentiableAt_weberF2 u.2).pow 8)
  have hfun : n73c_detF = fun u : ℂ ↦ n73c_detP u * (weberF1 u ^ 8 - weberF2 u ^ 8) := rfl
  rw [hfun, deriv_fun_mul (n73c_differentiableAt_detP u.2) hYdf]
  simp only [hY, mul_zero, zero_add]
  exact mul_ne_zero hP (deriv_weberF1_sub_weberF2_ne_zero hY)

/-! ### (b) the expansions in `r` -/

/-- `(−r; r²)_∞`. -/
def n73c_Pm (r : ℂ) : ℂ := qPochhammerInf (-r) (r ^ 2)

/-- `a₁(r) = φ(r)χ₀(r)(−r; r²)⁹_∞H(r²)`. -/
def n73c_a1 (r : ℂ) : ℂ := n65a_phiR r * n65a_chi0R r * n73c_Pm r ^ 9 * rrSer 1 (r ^ 2)

/-- `a₂(r) = −φ(r)χ₀(r)(−r; r²)⁹_∞G(r²)`. -/
def n73c_a2 (r : ℂ) : ℂ := -(n65a_phiR r * n65a_chi0R r * n73c_Pm r ^ 9 * rrSer 0 (r ^ 2))

/-- `b₁(r) = φ(r)⁻³(−r; r²)⁹_∞(11H(r²)/60 + r²H′(r²))`. -/
def n73c_b1 (r : ℂ) : ℂ := (n65a_phiR r ^ 3)⁻¹ * n73c_Pm r ^ 9 *
  (11 / 60 * rrSer 1 (r ^ 2) + r ^ 2 * deriv (rrSer 1) (r ^ 2))

/-- `b₂(r) = −φ(r)⁻³(−r; r²)⁹_∞(−G(r²)/60 + r²G′(r²))`. -/
def n73c_b2 (r : ℂ) : ℂ := -((n65a_phiR r ^ 3)⁻¹ * n73c_Pm r ^ 9 *
  (-(1 / 60) * rrSer 0 (r ^ 2) + r ^ 2 * deriv (rrSer 0) (r ^ 2)))

lemma n73c_norm_sq_lt {r : ℂ} (hr : r ∈ ball (0 : ℂ) 1) : ‖r ^ 2‖ < 1 := n65a_norm_sq_lt hr

lemma n73c_Pm_ne_zero {r : ℂ} (hr : r ∈ ball (0 : ℂ) 1) : n73c_Pm r ≠ 0 :=
  QSeries.AppellLerch.qPochhammerInf_neg_sq_ne_zero (by simpa using hr)

lemma n73c_phiR_ne_zero {r : ℂ} (hr : r ∈ ball (0 : ℂ) 1) : n65a_phiR r ≠ 0 := by
  have h2 := n73c_norm_sq_lt hr
  refine mul_ne_zero (QSeries.Analytic.qPochhammerInf_ne_zero _ h2 fun i h ↦ ?_)
    (pow_ne_zero _ (n73c_Pm_ne_zero hr))
  have : ‖r ^ 2 * (r ^ 2) ^ i‖ < 1 := by
    rw [← pow_succ', norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h2 (by omega)
  rw [h, norm_one] at this; exact lt_irrefl _ this

lemma n73c_differentiableOn_Pm : DifferentiableOn ℂ n73c_Pm (ball 0 1) := fun r hr ↦
  (n65a_differentiableAt_poch (a := fun r ↦ -r) (q := fun r ↦ r ^ 2) (by fun_prop)
    (by fun_prop) (n73c_norm_sq_lt hr)).differentiableWithinAt

lemma n73c_differentiableOn_phiR : DifferentiableOn ℂ n65a_phiR (ball 0 1) := fun r hr ↦ by
  have h2 := n73c_norm_sq_lt hr
  unfold n65a_phiR
  exact ((n65a_differentiableAt_poch (a := fun r ↦ r ^ 2) (q := fun r ↦ r ^ 2) (by fun_prop)
    (by fun_prop) h2).mul
    ((n65a_differentiableAt_poch (a := fun r ↦ -r) (q := fun r ↦ r ^ 2) (by fun_prop)
      (by fun_prop) h2).pow 2))
    |>.differentiableWithinAt

lemma n73c_differentiableOn_chi0R : DifferentiableOn ℂ n65a_chi0R (ball 0 1) := fun r hr ↦ by
  have h2 := n73c_norm_sq_lt hr
  unfold n65a_chi0R
  refine DifferentiableAt.differentiableWithinAt ?_
  exact ((((n65a_differentiableAt_poch (a := fun r ↦ r) (q := fun r ↦ r ^ 2) (by fun_prop)
    (by fun_prop) h2).pow 8).sub
    (((differentiableAt_const _).mul differentiableAt_id).mul
      ((n65a_differentiableAt_poch (a := fun r ↦ -r ^ 2) (q := fun r ↦ r ^ 2) (by fun_prop)
        (by fun_prop) h2).pow 8))).div
    ((n65a_differentiableAt_poch (a := fun r ↦ -r) (q := fun r ↦ r ^ 2) (by fun_prop)
      (by fun_prop) h2).pow 8)
    (pow_ne_zero _ (n73c_Pm_ne_zero hr)))

lemma n73c_differentiableOn_rrSer_sq (a : ℕ) :
    DifferentiableOn ℂ (fun r : ℂ ↦ rrSer a (r ^ 2)) (ball 0 1) := fun r hr ↦
  ((differentiableOn_rrSer a).differentiableAt (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.2 (n73c_norm_sq_lt hr)))).comp (f := fun r : ℂ ↦ r ^ 2) r
    (differentiableAt_pow 2)
    |>.differentiableWithinAt

lemma n73c_differentiableOn_drrSer_sq (a : ℕ) :
    DifferentiableOn ℂ (fun r : ℂ ↦ deriv (rrSer a) (r ^ 2)) (ball 0 1) := fun r hr ↦
  (((differentiableOn_rrSer a).deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.2 (n73c_norm_sq_lt hr)))).comp (f := fun r : ℂ ↦ r ^ 2) r
    (differentiableAt_pow 2)
    |>.differentiableWithinAt

lemma n73c_differentiableOn_invphi3 :
    DifferentiableOn ℂ (fun r ↦ (n65a_phiR r ^ 3)⁻¹) (ball 0 1) :=
  (n73c_differentiableOn_phiR.pow 3).inv fun r hr ↦ pow_ne_zero _ (n73c_phiR_ne_zero hr)

lemma n73c_differentiableOn_a1 : DifferentiableOn ℂ n73c_a1 (ball 0 1) :=
  ((n73c_differentiableOn_phiR.mul n73c_differentiableOn_chi0R).mul
    (n73c_differentiableOn_Pm.pow 9)).mul (n73c_differentiableOn_rrSer_sq 1)

lemma n73c_differentiableOn_a2 : DifferentiableOn ℂ n73c_a2 (ball 0 1) :=
  (((n73c_differentiableOn_phiR.mul n73c_differentiableOn_chi0R).mul
    (n73c_differentiableOn_Pm.pow 9)).mul (n73c_differentiableOn_rrSer_sq 0)).neg

lemma n73c_differentiableOn_b1 : DifferentiableOn ℂ n73c_b1 (ball 0 1) :=
  (n73c_differentiableOn_invphi3.mul (n73c_differentiableOn_Pm.pow 9)).mul
    (((n73c_differentiableOn_rrSer_sq 1).const_mul _).add
      ((differentiableOn_id.pow 2).mul (n73c_differentiableOn_drrSer_sq 1)))

lemma n73c_differentiableOn_b2 : DifferentiableOn ℂ n73c_b2 (ball 0 1) :=
  ((n73c_differentiableOn_invphi3.mul (n73c_differentiableOn_Pm.pow 9)).mul
    (((n73c_differentiableOn_rrSer_sq 0).const_mul _).add
      ((differentiableOn_id.pow 2).mul (n73c_differentiableOn_drrSer_sq 0)))).neg

lemma n73c_Pm_zero : n73c_Pm 0 = 1 := by
  simp [n73c_Pm, qPochhammerInf_zero_zero]

lemma n73c_phiR_zero : n65a_phiR 0 = 1 := by
  simp [n65a_phiR, qPochhammerInf_zero_zero]

lemma n73c_chi0R_zero : n65a_chi0R 0 = 1 := by
  simp [n65a_chi0R, qPochhammerInf_zero_zero]

lemma n73c_a1_zero : n73c_a1 0 = 1 := by
  simp [n73c_a1, n73c_Pm_zero, n73c_phiR_zero, n73c_chi0R_zero, rrSer_zero]

lemma n73c_a2_zero : n73c_a2 0 = -1 := by
  simp [n73c_a2, n73c_Pm_zero, n73c_phiR_zero, n73c_chi0R_zero, rrSer_zero]

lemma n73c_b1_zero : n73c_b1 0 = 11 / 60 := by
  simp [n73c_b1, n73c_Pm_zero, n73c_phiR_zero, rrSer_zero]

lemma n73c_b2_zero : n73c_b2 0 = 1 / 60 := by
  simp [n73c_b2, n73c_Pm_zero, n73c_phiR_zero, rrSer_zero]

/-! The functions at `τ` in terms of `r = e^{πiτ}`. -/

lemma n73c_qOf_eq (τ : ℂ) : qOf τ = cexp (π * I * τ) ^ 2 := n65a_qOf_eq_sq τ

lemma n73c_weberF_eq (τ : ℂ) :
    weberF τ = cexp (π * I * (-1 / 24 : ℝ) * τ) * n73c_Pm (cexp (π * I * τ)) := by
  have h1 : qOf (-τ / 48) = cexp (π * I * (-1 / 24 : ℝ) * τ) := by
    rw [qOf]; congr 1; push_cast; ring
  rw [weberF, n73c_Pm, h1, n65a_qOf_half, n73c_qOf_eq]

lemma n73c_rrH_eq (τ : ℂ) :
    rrH τ = cexp (π * I * (11 / 30 : ℝ) * τ) * rrSer 1 (cexp (π * I * τ) ^ 2) := by
  rw [rrH_eq_rrSer, n73c_qOf_eq]; congr 2; push_cast; ring

lemma n73c_rrG_eq (τ : ℂ) :
    rrG τ = cexp (π * I * (-1 / 30 : ℝ) * τ) * rrSer 0 (cexp (π * I * τ) ^ 2) := by
  rw [rrG_eq_rrSer, n73c_qOf_eq]; congr 2; push_cast; ring

lemma n73c_DH_eq {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_D rrH τ = cexp (π * I * (11 / 30 : ℝ) * τ) * (11 / 60 * rrSer 1 (cexp (π * I * τ) ^ 2) +
      cexp (π * I * τ) ^ 2 * deriv (rrSer 1) (cexp (π * I * τ) ^ 2)) := by
  rw [n73c_D, (hasDerivAt_rrH hτ).deriv, n73c_qOf_eq]
  have h2 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have e : cexp (2 * π * I * (11 * τ) / 60) = cexp (π * I * (11 / 30 : ℝ) * τ) := by
    congr 1; push_cast; ring
  rw [e]; field_simp

lemma n73c_DG_eq {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_D rrG τ = cexp (π * I * (-1 / 30 : ℝ) * τ) * (-(1 / 60) * rrSer 0 (cexp (π * I * τ) ^ 2) +
      cexp (π * I * τ) ^ 2 * deriv (rrSer 0) (cexp (π * I * τ) ^ 2)) := by
  rw [n73c_D, (hasDerivAt_rrG hτ).deriv, n73c_qOf_eq]
  have h2 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have e : cexp (-(2 * π * I * τ / 60)) = cexp (π * I * (-1 / 30 : ℝ) * τ) := by
    congr 1; push_cast; ring
  rw [e]; field_simp

lemma n73c_cexp_pow (a : ℝ) (n : ℕ) (τ : ℂ) :
    cexp (π * I * a * τ) ^ n = cexp (π * I * ((n * a : ℝ)) * τ) := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n73c_cexp_mul (a b : ℝ) (τ : ℂ) :
    cexp (π * I * a * τ) * cexp (π * I * b * τ) = cexp (π * I * ((a + b : ℝ)) * τ) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- **Lemma P29 (b)**, the four expansions. -/
theorem n73c_v_expansions {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_v0 τ 0 = cexp (π * I * (-1 / 120 : ℝ) * τ) * n73c_a1 (cexp (π * I * τ)) ∧
    n73c_v0 τ 1 = cexp (π * I * (-49 / 120 : ℝ) * τ) * n73c_a2 (cexp (π * I * τ)) ∧
    n73c_v1 τ 0 = cexp (π * I * (-1 / 120 : ℝ) * τ) * n73c_b1 (cexp (π * I * τ)) ∧
    n73c_v1 τ 1 = cexp (π * I * (-49 / 120 : ℝ) * τ) * n73c_b2 (cexp (π * I * τ)) := by
  have hθ := n65a_jacobiTheta_eq hτ
  have hχ := n65a_chi0_eq τ
  have hF9 : weberF τ ^ 9 = cexp (π * I * (-3 / 8 : ℝ) * τ) * n73c_Pm (cexp (π * I * τ)) ^ 9 := by
    rw [n73c_weberF_eq, mul_pow, n73c_cexp_pow]; norm_num
  have e1 : cexp (π * I * (-3 / 8 : ℝ) * τ) * cexp (π * I * (11 / 30 : ℝ) * τ) =
      cexp (π * I * (-1 / 120 : ℝ) * τ) := by rw [n73c_cexp_mul]; norm_num
  have e2 : cexp (π * I * (-3 / 8 : ℝ) * τ) * cexp (π * I * (-1 / 30 : ℝ) * τ) =
      cexp (π * I * (-49 / 120 : ℝ) * τ) := by rw [n73c_cexp_mul]; norm_num
  simp only [n73c_v0, n73c_v1, n73c_alpha, n73c_beta, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, n73c_a1, n73c_a2, n73c_b1, n73c_b2]
  rw [hθ, hχ, hF9, n73c_rrH_eq, n73c_rrG_eq, n73c_DH_eq hτ, n73c_DG_eq hτ, ← e1, ← e2]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Lemma P29** of v69 (proved, given (RR), (W)). With `r = e^{πiτ}`, on `Im τ > 0`:
(a) `v⁽⁰⁾ = θ₃χ₀𝔣⁹·g̃` and `v⁽¹⁾ = θ₃⁻³𝔣⁹·Dg̃` satisfy (H): `v(τ) = (−iτ)^{−1/2}·𝒮·v(−1/τ)`;
(b) `v⁽⁰⁾ = (r^{−1/120}a₁, r^{−49/120}a₂)`, `v⁽¹⁾ = (r^{−1/120}b₁, r^{−49/120}b₂)` with `a_j`, `b_j`
holomorphic on `|r| < 1`, `a₁(0) = 1`, `a₂(0) = −1`, `b₁(0) = 11/60`, `b₂(0) = 1/60`;
(c) `det(v⁽⁰⁾, v⁽¹⁾) = θ₃⁻²·χ₀·𝔣¹⁸·η⁴/5`; it vanishes exactly at the points of `Γ_θ·i`, to
first order.

Scope: `g̃ = (𝔥, −𝔤) = (rrH, −rrG)`, `D = (2πi)⁻¹d/dτ` (`n73c_D`), `𝒮 = rrSMat`
(`= (2/√5)[cos(π/10), cos(3π/10); cos(3π/10), −cos(π/10)]`, the matrix of the text since
`sin(2π/5) = cos(π/10)`, `sin(π/5) = cos(3π/10)`); `r^a = e^{πiaτ}`. (RR), including
`𝔤D𝔥 − 𝔥D𝔤 = η⁴/5` (`QSeries.Modular.rr_wronskian`), and (W) are proved, not assumed.
[formalises: v69 Lemma P29] -/
theorem n73c_lemmaP29 :
    n73c_HLaw n73c_v0 ∧ n73c_HLaw n73c_v1 ∧
    (DifferentiableOn ℂ n73c_a1 (ball 0 1) ∧ DifferentiableOn ℂ n73c_a2 (ball 0 1) ∧
      DifferentiableOn ℂ n73c_b1 (ball 0 1) ∧ DifferentiableOn ℂ n73c_b2 (ball 0 1) ∧
      n73c_a1 0 = 1 ∧ n73c_a2 0 = -1 ∧ n73c_b1 0 = 11 / 60 ∧ n73c_b2 0 = 1 / 60 ∧
      ∀ τ : ℂ, 0 < τ.im →
        n73c_v0 τ 0 = cexp (π * I * (-1 / 120 : ℝ) * τ) * n73c_a1 (cexp (π * I * τ)) ∧
        n73c_v0 τ 1 = cexp (π * I * (-49 / 120 : ℝ) * τ) * n73c_a2 (cexp (π * I * τ)) ∧
        n73c_v1 τ 0 = cexp (π * I * (-1 / 120 : ℝ) * τ) * n73c_b1 (cexp (π * I * τ)) ∧
        n73c_v1 τ 1 = cexp (π * I * (-49 / 120 : ℝ) * τ) * n73c_b2 (cexp (π * I * τ))) ∧
    (∀ τ : ℂ, 0 < τ.im → n73c_det (n73c_v0 τ) (n73c_v1 τ) =
      (jacobiTheta τ ^ 2)⁻¹ * n65a_chi0 τ * weberF τ ^ 18 * ModularForm.eta τ ^ 4 / 5) ∧
    (∀ u : UpperHalfPlane, (n73c_det (n73c_v0 u) (n73c_v1 u) = 0 ↔
      ∃ γ ∈ thetaGroup, γ • UpperHalfPlane.I = u) ∧
      (n73c_det (n73c_v0 u) (n73c_v1 u) = 0 →
        deriv (fun τ ↦ n73c_det (n73c_v0 τ) (n73c_v1 τ)) u ≠ 0)) := by
  refine ⟨n73c_v0_HLaw, n73c_v1_HLaw, ⟨n73c_differentiableOn_a1, n73c_differentiableOn_a2,
    n73c_differentiableOn_b1, n73c_differentiableOn_b2, n73c_a1_zero, n73c_a2_zero, n73c_b1_zero,
    n73c_b2_zero, fun τ hτ ↦ n73c_v_expansions hτ⟩, fun τ hτ ↦ n73c_det_v0_v1 hτ,
    fun u ↦ ?_⟩
  have hev : (fun τ ↦ n73c_det (n73c_v0 τ) (n73c_v1 τ)) =ᶠ[𝓝 (u : ℂ)] n73c_detF := by
    filter_upwards [upper_isOpen.mem_nhds u.2] with τ hτ using n73c_det_split hτ
  have hu : n73c_det (n73c_v0 u) (n73c_v1 u) = n73c_detF u := n73c_det_split u.2
  rw [hu, hev.deriv_eq]
  exact n73c_detF_zero u

end MockTheta.N73
