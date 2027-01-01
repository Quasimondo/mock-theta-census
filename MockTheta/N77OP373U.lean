module

public import MockTheta.N77OP373M
public import MockTheta.N54YScal
public import MockTheta.N54YT27
import Mathlib.Tactic

/-!
# v275 Lemma P373 (ii) on the upper half plane: the four shift laws of `W`

For `Im x > 0` and `κ ∉ P`, Theorem 26 (S) (`n54_y_SLaw`) gives
`W(P) = 𝐉(S·P)⁻¹·Λ_S(P)·𝐉(P)` with `Λ_S = K⁻¹Δ_y = 1 ⊕ (d/2)[1, 1; −1, 1]`, `d = δ_y/k`.

* `n77_oo_W_upper`: this formula;
* `n77_oo_d_sx`, `n77_oo_d_s1`, `n77_oo_d_tx`, `n77_oo_d_t1`: `d` under the four shifts
  (`d(σ_xP) = −μ d`, `d(σ₁P) = μ(σ_x⁻¹S·P) d`, `(1 − y) d(τ_xP) = yμ d`,
  `(1 − y′) d(τ₁P) = −y′μ′ d` with `(y′, μ′)` at `τ_x⁻¹S·P`), from `δ_y/k = Φ_b(iκ/b)·c(x)·e^{πiG}`
  (`n54_y_dk`) and `(y; q)_∞ = (1 − y)(yq; q)_∞`;
* `n77_oo_W_sx_up`, `n77_oo_W_s1_up`, `n77_oo_W_tx_up`, `n77_oo_W_t1_up`: the four laws
  `W(σ_xP) = W(P)𝐀_y(P)`, `W(σ₁P) = 𝐀_y(σ_x⁻¹S·P)W(P)`, `W(τ_xP) = W(P)𝐁_y(P)`,
  `W(τ₁P) = 𝐁_y(τ_x⁻¹S·P)W(P)` for `Im x > 0`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54
  QSeries.Analytic QSeries.Modular

/-- `d = δ_y/k`. -/
def n77_oo_d (x a c₀ : ℂ) : ℂ := n37_dely x a c₀ / n37_k x a c₀

/-- `Λ_S = 1 ⊕ (d/2)[1, 1; −1, 1]`. -/
def n77_oo_LSd (d : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, d / 2, d / 2; 0, -(d / 2), d / 2]

lemma n77_oo_KD (x a c₀ : ℂ) :
    (n37_K x a c₀)⁻¹ * n37_Del x a c₀ = n77_oo_LSd (n77_oo_d x a c₀) := by
  have hk := n54_y_k_ne x a c₀
  rw [n54_y_Kinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n37_Del, n77_oo_LSd, n77_oo_d, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> ring

lemma n77_oo_im_S {x : ℂ} (hx : 0 < x.im) : 0 < (-1 / x).im := by
  rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
  exact div_pos hx (normSq_pos.2 (z9_ne_zero hx))

lemma n77_oo_frame_unit {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) : IsUnit (n37_frame x a c₀).det := by
  rw [n54_y_frame_det hx]
  exact isUnit_iff_ne_zero.2 (mul_ne_zero (by norm_num) (n54_y_mu_ne x a c₀))

lemma n77_oo_K_unit (x a c₀ : ℂ) : IsUnit (n37_K x a c₀).det := by
  have hk := n54_y_k_ne x a c₀
  refine isUnit_iff_ne_zero.2 ?_
  rw [Matrix.det_fin_three]
  simp [n37_K]
  first | exact hk | (ring_nf; simp [hk])

/-- **`W(P) = 𝐉(S·P)⁻¹·Λ_S(P)·𝐉(P)`** for `Im x > 0`, `κ ∉ P` (Theorem 26 (S)). -/
theorem n77_oo_W_upper {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) (hP : c₀ + x / 2 ∉ n34_mc_P x) :
    n54_y_W x a c₀ = (n37_frame (-1 / x) (n37_Sa x a) (n37_Sc x c₀))⁻¹ *
      (n77_oo_LSd (n77_oo_d x a c₀) * n37_frame x a c₀) := by
  have h := n54_y_SLaw hx a c₀ hP
  have hJ := n77_oo_frame_unit (n77_oo_im_S hx) (n37_Sa x a) (n37_Sc x c₀)
  rw [← n77_oo_KD, Matrix.mul_assoc, ← h, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ (n77_oo_K_unit x a c₀),
    Matrix.nonsing_inv_mul_cancel_left _ _ hJ]

/-! ### Exponentials -/

lemma n77_oo_mu_eq (x a c₀ : ℂ) :
    n37_mu x a c₀ = cexp (π * I * (-2 * c₀ - 3 * x / 2 - (a - c₀))) := by
  rw [n37_mu, n37_z1, qOf, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

lemma n77_oo_yv_eq (x c₀ : ℂ) : n34_l_yv x c₀ = cexp (π * I * (1 + 2 * x + 2 * c₀)) := by
  rw [n34_l_yv, z9_Q, neg_mul, ← Complex.exp_add, n54_y_neg_cexp]
  congr 1; ring

/-- The exponential factor of `δ_y/k`. -/
lemma n77_oo_d_eq {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) :
    n77_oo_d x a c₀ = n34_l_Phi x (n34_l_s x c₀ 0) *
      (-2 * I * cexp (-(π * I / 4)) / ((√2 : ℝ) * z9_b x)) * cexp (π * I * n54_y_G x a c₀) :=
  n54_y_dk hx a c₀

/-- **`d(σ_xP) = −μ(P)·d(P)`.** -/
theorem n77_oo_d_sx {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) :
    n77_oo_d x (a + x) c₀ = -n37_mu x a c₀ * n77_oo_d x a c₀ := by
  have hx0 := z9_ne_zero hx
  have e : cexp (π * I * n54_y_G x (a + x) c₀) =
      -n37_mu x a c₀ * cexp (π * I * n54_y_G x a c₀) := by
    rw [n77_oo_mu_eq, n54_y_neg_cexp, ← Complex.exp_add]
    congr 1; unfold n54_y_G; field_simp; ring
  rw [n77_oo_d_eq hx, n77_oo_d_eq hx, e]; ring

/-- **`d(σ₁P) = μ(σ_x⁻¹S·P)·d(P)`**, `σ_x⁻¹S·P = (−1/x, (a − ½)/x + ½ + 1/x, (c₀ + ½)/x + ½)`. -/
theorem n77_oo_d_s1 {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) :
    n77_oo_d x (a + 1) c₀ =
      n37_mu (-1 / x) (n37_Sa x a + 1 / x) (n37_Sc x c₀) * n77_oo_d x a c₀ := by
  have hx0 := z9_ne_zero hx
  have e : cexp (π * I * n54_y_G x (a + 1) c₀) =
      n37_mu (-1 / x) (n37_Sa x a + 1 / x) (n37_Sc x c₀) * cexp (π * I * n54_y_G x a c₀) := by
    rw [n77_oo_mu_eq, ← Complex.exp_add]
    congr 1; unfold n54_y_G n37_Sa n37_Sc; field_simp; ring
  rw [n77_oo_d_eq hx, n77_oo_d_eq hx, e]; ring

/-- `Φ_b(iκ/b)` under `c₀ ↦ c₀ + x`: `(1 − y)·Φ_b(s₀(c₀ + x)) = Φ_b(s₀(c₀))` where `D(s₀) ≠ 0`. -/
lemma n77_oo_Phi_tx {x : ℂ} (hx : 0 < x.im) (c₀ : ℂ) (hD : z9_D x (n34_l_s x c₀ 0) ≠ 0) :
    (1 - n34_l_yv x c₀) * n34_l_Phi x (n34_l_s x (c₀ + x) 0) = n34_l_Phi x (n34_l_s x c₀ 0) := by
  have hx0 := z9_ne_zero hx
  have hw : cexp (2 * π * I * (c₀ + x) / x) = cexp (2 * π * I * c₀ / x) := by
    rw [show 2 * π * I * (c₀ + x) / x = 2 * π * I * c₀ / x + 2 * π * I by field_simp,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hD' : z9_D x (n34_l_s x (c₀ + x) 0) ≠ 0 := by
    rwa [n34_l_D_s0 hx, hw, ← n34_l_D_s0 hx]
  have hy : n34_l_yv x (c₀ + x) = n34_l_yv x c₀ * z9_Q x := by
    have := n77_oo_yv_add_zmul x c₀ 1
    simpa using this
  rw [n54_y_Phi_eq hx _ hD', n54_y_Phi_eq hx _ hD, hw, hy,
    qPochhammerInf_eq_one_sub_mul (n34_l_yv x c₀) (z9_norm_Q_lt_one hx)]
  ring

/-- **`(1 − y)·d(τ_xP) = yμ·d(P)`** where `D(s₀) ≠ 0`. -/
theorem n77_oo_d_tx {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) (hD : z9_D x (n34_l_s x c₀ 0) ≠ 0) :
    (1 - n34_l_yv x c₀) * n77_oo_d x a (c₀ + x) =
      n34_l_yv x c₀ * n37_mu x a c₀ * n77_oo_d x a c₀ := by
  have hx0 := z9_ne_zero hx
  have e : cexp (π * I * n54_y_G x a (c₀ + x)) =
      n34_l_yv x c₀ * n37_mu x a c₀ * cexp (π * I * n54_y_G x a c₀) := by
    rw [n77_oo_mu_eq, n77_oo_yv_eq, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; unfold n54_y_G; field_simp; ring
  rw [n77_oo_d_eq hx, n77_oo_d_eq hx, e, ← n77_oo_Phi_tx hx c₀ hD]; ring

/-- `y′ = y(τ_x⁻¹S·P) = e((c₀ + ½)/x)`. -/
lemma n77_oo_yS (x c₀ : ℂ) (hx0 : x ≠ 0) :
    n34_l_yv (-1 / x) (n37_Sc x c₀ + 1 / x) =
      cexp (-(π * I / x)) * cexp (2 * π * I * (c₀ + 1) / x) := by
  rw [n77_oo_yv_eq, ← Complex.exp_add]
  apply n54_y_cexp_eq 1
  unfold n37_Sc; field_simp; ring

/-- `Φ_b(iκ/b)` under `c₀ ↦ c₀ + 1`: `(1 − y′)·Φ_b(s₀(c₀ + 1)) = Φ_b(s₀(c₀))`. -/
lemma n77_oo_Phi_t1 {x : ℂ} (hx : 0 < x.im) (c₀ : ℂ) (hD : z9_D x (n34_l_s x c₀ 0) ≠ 0)
    (hy1 : n34_l_yv (-1 / x) (n37_Sc x c₀ + 1 / x) ≠ 1) :
    (1 - n34_l_yv (-1 / x) (n37_Sc x c₀ + 1 / x)) * n34_l_Phi x (n34_l_s x (c₀ + 1) 0) =
      n34_l_Phi x (n34_l_s x c₀ 0) := by
  have hx0 := z9_ne_zero hx
  have hQt := z9_norm_Qt_lt_one hx
  rw [n77_oo_yS x c₀ hx0] at hy1 ⊢
  set w := cexp (-(π * I / x)) * cexp (2 * π * I * c₀ / x) with hw
  have hw1 : cexp (-(π * I / x)) * cexp (2 * π * I * (c₀ + 1) / x) * z9_Qt x = w := by
    rw [hw, z9_Qt, mul_assoc, ← Complex.exp_add]; congr 2; field_simp; ring
  have hsplit := qPochhammerInf_eq_one_sub_mul
    (cexp (-(π * I / x)) * cexp (2 * π * I * (c₀ + 1) / x)) hQt
  rw [hw1] at hsplit
  have hD0 : qPochhammerInf w (z9_Qt x) ≠ 0 := by rwa [n34_l_D_s0 hx] at hD
  have hD' : z9_D x (n34_l_s x (c₀ + 1) 0) ≠ 0 := by
    rw [n34_l_D_s0 hx, hsplit]
    exact mul_ne_zero (sub_ne_zero.2 (Ne.symm hy1)) hD0
  have hy : n34_l_yv x (c₀ + 1) = n34_l_yv x c₀ := by
    rw [n34_l_yv, n34_l_yv, mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h1 : 1 - cexp (-(π * I / x)) * cexp (2 * π * I * (c₀ + 1) / x) ≠ 0 :=
    sub_ne_zero.2 (Ne.symm hy1)
  rw [n54_y_Phi_eq hx _ hD', n54_y_Phi_eq hx _ hD, hy, hsplit, ← hw]
  generalize cexp (-(π * I / x)) * cexp (2 * π * I * (c₀ + 1) / x) = u at h1 ⊢
  field_simp

/-- **`(1 − y′)·d(τ₁P) = −y′μ′·d(P)`**, `(y′, μ′)` at `τ_x⁻¹S·P = (−1/x, Sa, Sc + 1/x)`. -/
theorem n77_oo_d_t1 {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) (hD : z9_D x (n34_l_s x c₀ 0) ≠ 0)
    (hy1 : n34_l_yv (-1 / x) (n37_Sc x c₀ + 1 / x) ≠ 1) :
    (1 - n34_l_yv (-1 / x) (n37_Sc x c₀ + 1 / x)) * n77_oo_d x a (c₀ + 1) =
      -(n34_l_yv (-1 / x) (n37_Sc x c₀ + 1 / x) *
        n37_mu (-1 / x) (n37_Sa x a) (n37_Sc x c₀ + 1 / x)) * n77_oo_d x a c₀ := by
  have hx0 := z9_ne_zero hx
  have e : cexp (π * I * n54_y_G x a (c₀ + 1)) =
      -(n34_l_yv (-1 / x) (n37_Sc x c₀ + 1 / x) *
        n37_mu (-1 / x) (n37_Sa x a) (n37_Sc x c₀ + 1 / x)) * cexp (π * I * n54_y_G x a c₀) := by
    rw [n77_oo_mu_eq, n77_oo_yv_eq, ← Complex.exp_add, n54_y_neg_cexp, ← Complex.exp_add]
    apply n54_y_cexp_eq (-1)
    unfold n54_y_G n37_Sa n37_Sc; field_simp; ring
  rw [n77_oo_d_eq hx, n77_oo_d_eq hx, e, ← n77_oo_Phi_t1 hx c₀ hD hy1]; ring

/-! ### Block identities -/

lemma n77_oo_Pi_inv : n77_oo_Pi⁻¹ = n77_oo_Pi := Matrix.inv_eq_right_inv n77_oo_Pi_sq

lemma n77_oo_blk_sx {μ d : ℂ} (hμ : μ ≠ 0) :
    n77_oo_Pi * n77_oo_LSd (-μ * d) * n77_oo_Ls μ = n77_oo_LSd d := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [n77_oo_Pi, n77_oo_LSd, n77_oo_Ls, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> ring

lemma n77_oo_blk_s1 {μ d : ℂ} (hμ : μ ≠ 0) :
    n77_oo_Ls μ * n77_oo_LSd (μ * d) * n77_oo_Pi = n77_oo_LSd d := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [n77_oo_Pi, n77_oo_LSd, n77_oo_Ls, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> ring

lemma n77_oo_blk_tx {y μ d d' : ℂ} (hy : y ≠ 0) (hμ : μ ≠ 0) (h : (1 - y) * d' = y * μ * d) :
    n77_oo_Pi * n77_oo_LSd d' * n77_oo_Lt y μ = n77_oo_LSd d := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [n77_oo_Pi, n77_oo_LSd, n77_oo_Lt, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> first | ring1 | linear_combination h | linear_combination -h

lemma n77_oo_blk_t1 {y μ d d' : ℂ} (hy : y ≠ 0) (hμ : μ ≠ 0) (h : (1 - y) * d' = -(y * μ) * d) :
    n77_oo_Lt y μ * n77_oo_LSd d' * n77_oo_Pi = n77_oo_LSd d := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [n77_oo_Pi, n77_oo_LSd, n77_oo_Lt, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> first | ring1 | linear_combination h | linear_combination -h

/-- If `J = L·J′·M` with `L`, `M` invertible, then `J′⁻¹ = M·J⁻¹·L`. -/
lemma n77_oo_inv3 {J J' L M : Matrix (Fin 3) (Fin 3) ℂ} (hL : IsUnit L.det) (hM : IsUnit M.det)
    (h : J = L * J' * M) : J'⁻¹ = M * J⁻¹ * L := by
  rw [h, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul _ hL, Matrix.mul_one]
  exact (Matrix.mul_nonsing_inv_cancel_left M J'⁻¹ hM).symm

lemma n77_oo_Ls_unit {μ : ℂ} (hμ : μ ≠ 0) : IsUnit (n77_oo_Ls μ).det := by
  refine isUnit_iff_ne_zero.2 ?_
  rw [Matrix.det_fin_three]; simp [n77_oo_Ls, hμ]

lemma n77_oo_Lt_unit {y μ : ℂ} (hy : y ≠ 0) (hy1 : y ≠ 1) (hμ : μ ≠ 0) :
    IsUnit (n77_oo_Lt y μ).det := by
  have h1 : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
  refine isUnit_iff_ne_zero.2 ?_
  rw [Matrix.det_fin_three]; simp [n77_oo_Lt, hμ, hy, h1]

lemma n77_oo_Sa_add (x a : ℂ) (hx0 : x ≠ 0) : n37_Sa x (a + x) = n37_Sa x a + 1 := by
  unfold n37_Sa; field_simp; ring

lemma n77_oo_Sc_add (x c₀ : ℂ) (hx0 : x ≠ 0) : n37_Sc x (c₀ + x) = n37_Sc x c₀ + 1 := by
  unfold n37_Sc; field_simp; ring

lemma n77_oo_Sa_one (x a : ℂ) : n37_Sa x (a + 1) = n37_Sa x a + 1 / x := by
  unfold n37_Sa; ring

lemma n77_oo_Sc_one (x c₀ : ℂ) : n37_Sc x (c₀ + 1) = n37_Sc x c₀ + 1 / x := by
  unfold n37_Sc; ring

/-! ### The four laws for `Im x > 0` -/

/-- **`W(σ_xP) = W(P)·𝐀_y(P)`** for `Im x > 0`, `κ ∉ P`. -/
theorem n77_oo_W_sx_up {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) (hP : c₀ + x / 2 ∉ n34_mc_P x) :
    n54_y_W x (a + x) c₀ = n54_y_W x a c₀ * n77_oo_AP x a c₀ := by
  have hx0 := z9_ne_zero hx
  rw [n77_oo_W_upper hx _ _ hP, n77_oo_W_upper hx _ _ hP, n77_oo_Sa_add x a hx0,
    n77_oo_frame_s1, n77_oo_frame_sx hx, n77_oo_d_sx hx, Matrix.mul_inv_rev, n77_oo_Pi_inv,
    n77_oo_LsP]
  simp only [Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    n77_oo_blk_sx (n54_y_mu_ne x a c₀), Matrix.mul_assoc]

/-- **`W(σ₁P) = 𝐀_y(σ_x⁻¹S·P)·W(P)`** for `Im x > 0`, `κ ∉ P`;
`σ_x⁻¹S·P = (−1/x, (a − ½)/x + ½ + 1/x, (c₀ + ½)/x + ½)`. -/
theorem n77_oo_W_s1_up {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) (hP : c₀ + x / 2 ∉ n34_mc_P x) :
    n54_y_W x (a + 1) c₀ =
      n77_oo_AP (-1 / x) (n37_Sa x a + 1 / x) (n37_Sc x c₀) * n54_y_W x a c₀ := by
  have hx0 := z9_ne_zero hx
  have hS := n77_oo_im_S hx
  have hJ := n77_oo_frame_sx hS (n37_Sa x a + 1 / x) (n37_Sc x c₀)
  rw [show n37_Sa x a + 1 / x + -1 / x = n37_Sa x a by ring, n77_oo_LsP] at hJ
  have hA : IsUnit (n77_oo_AP (-1 / x) (n37_Sa x a + 1 / x) (n37_Sc x c₀)).det :=
    isUnit_iff_ne_zero.2 (n77_oo_A_det_ne (Complex.exp_ne_zero _) (n54_y_yv_ne _ _)
      (Complex.exp_ne_zero _))
  have hJi := n77_oo_inv3 (n77_oo_Ls_unit (n54_y_mu_ne _ _ _)) hA hJ
  rw [n77_oo_W_upper hx _ _ hP, n77_oo_W_upper hx _ _ hP, n77_oo_Sa_one, hJi,
    n77_oo_frame_s1, n77_oo_d_s1 hx]
  simp only [Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, n77_oo_blk_s1 (n54_y_mu_ne _ _ _)]

/-- **`W(τ_xP) = W(P)·𝐁_y(P)`** for `Im x > 0`, `κ, κ + x ∉ P`, `y ≠ 1` and `D(s₀) ≠ 0`. -/
theorem n77_oo_W_tx_up {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) (hP : c₀ + x / 2 ∉ n34_mc_P x)
    (hP' : c₀ + x + x / 2 ∉ n34_mc_P x) (hy1 : n34_l_yv x c₀ ≠ 1)
    (hD : z9_D x (n34_l_s x c₀ 0) ≠ 0) :
    n54_y_W x a (c₀ + x) = n54_y_W x a c₀ * n77_oo_BP x a c₀ := by
  have hx0 := z9_ne_zero hx
  rw [n77_oo_W_upper hx _ _ hP', n77_oo_W_upper hx _ _ hP, n77_oo_Sc_add x c₀ hx0,
    n77_oo_frame_t1, n77_oo_frame_tx hx a c₀ hy1, Matrix.mul_inv_rev, n77_oo_Pi_inv,
    n77_oo_LtP]
  simp only [Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    n77_oo_blk_tx (n54_y_yv_ne x c₀) (n54_y_mu_ne x a c₀) (n77_oo_d_tx hx a c₀ hD),
    Matrix.mul_assoc]

/-- **`W(τ₁P) = 𝐁_y(τ_x⁻¹S·P)·W(P)`** for `Im x > 0`, `κ, κ + 1 ∉ P`, `D(s₀) ≠ 0` and
`y(τ_x⁻¹S·P) ≠ 1`; `τ_x⁻¹S·P = (−1/x, (a − ½)/x + ½, (c₀ + ½)/x + ½ + 1/x)`. -/
theorem n77_oo_W_t1_up {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) (hP : c₀ + x / 2 ∉ n34_mc_P x)
    (hP' : c₀ + 1 + x / 2 ∉ n34_mc_P x) (hD : z9_D x (n34_l_s x c₀ 0) ≠ 0)
    (hy1 : n34_l_yv (-1 / x) (n37_Sc x c₀ + 1 / x) ≠ 1) :
    n54_y_W x a (c₀ + 1) =
      n77_oo_BP (-1 / x) (n37_Sa x a) (n37_Sc x c₀ + 1 / x) * n54_y_W x a c₀ := by
  have hx0 := z9_ne_zero hx
  have hS := n77_oo_im_S hx
  have hJ := n77_oo_frame_tx hS (n37_Sa x a) (n37_Sc x c₀ + 1 / x) hy1
  rw [show n37_Sc x c₀ + 1 / x + -1 / x = n37_Sc x c₀ by ring, n77_oo_LtP] at hJ
  have hB : IsUnit (n77_oo_BP (-1 / x) (n37_Sa x a) (n37_Sc x c₀ + 1 / x)).det :=
    isUnit_iff_ne_zero.2 (n77_oo_B_det_ne (Complex.exp_ne_zero _) (n54_y_yv_ne _ _) hy1
      (Complex.exp_ne_zero _))
  have hJi := n77_oo_inv3 (n77_oo_Lt_unit (n54_y_yv_ne _ _) hy1 (n54_y_mu_ne _ _ _)) hB hJ
  rw [n77_oo_W_upper hx _ _ hP', n77_oo_W_upper hx _ _ hP, n77_oo_Sc_one, hJi,
    n77_oo_frame_t1]
  simp only [Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
    n77_oo_blk_t1 (n54_y_yv_ne _ _) (n54_y_mu_ne _ _ _) (n77_oo_d_t1 hx a c₀ hD hy1)]

end MockTheta.N77
