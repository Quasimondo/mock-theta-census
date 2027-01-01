module

public import MockTheta.N58GLaw
public import MockTheta.N21Thm17
public import QSeries.Modular.EtaTransform
public import QSeries.Modular.ThetaSign
public import QSeries.LinearAlgebra.Fin2Reflection
import Mathlib.Tactic

/-!
# v39 Proposition S: the doubled law at the fixed point is a reflection

Notation of v39 §1 and §3 above the axis (as in `MockTheta.N54DGp`, `MockTheta.N58GLaw`):
`Im τ > 0`, `r = e^{πiτ}`, a prime means "at `−1/τ`", `M = n54_d_M τ`, `E = M·M′ = n54_d_E τ`,
`w = (u, v) = n58_gp_w r`, `N = n58_gp_N τ`, with the law `w = N + M·w′` (`n58_gp_law`), and

  `g = r^{−1/12}(r²;r²)∞`,  `D₊ = g·D̂₊ = g·(A₁, −A₂/r)`,  `w_c = ¾N + ¼E·N + ½M·N′`.

* `n61_g_law`: `g = λ₊·g′` (the `S`-law of `η`; `λ₊` as in v41);
* `n61_s_i`: (i) trace `0`, determinant `−1`, `E² = 1`, `E·D̂₊ = D̂₊`, `E·D̂₋ = −D̂₋`;
* `n61_s_ii`: (ii) `D₊ = M·D₊′`, `D₊ ≠ 0`, and `D₊` spans the `(+1)`-eigenspace of `E`;
* `n61_s_iii`: (iii) `(1 − E)·w = N + M·N′`, which lies in the `(−1)`-eigenspace, and
  `w − ½(N + M·N′)` lies in the `(+1)`-eigenspace;
* `n61_s_iv`: (iv) `w = w_c + f·D₊` with `f(−1/τ) = f(τ)`;
* `n61_s_whole`: Proposition S.
-/

@[expose] public section

open Complex Matrix
open scoped QTheory Real

noncomputable section

namespace MockTheta.N61

open MockTheta.Z9 MockTheta.N21 MockTheta.N54 MockTheta.N58 QSeries.Modular QSeries.Analytic

variable {τ : ℂ}

/-! ### Definitions -/

/-- `g(τ) = r^{−1/12}(r²; r²)∞`, `r = e^{πiτ}`. -/
def n61_g (τ : ℂ) : ℂ :=
  cexp (-(π * I * τ / 12)) * qPochhammerInf (n54_d_r τ ^ 2) (n54_d_r τ ^ 2)

/-- `D₊ = g·(A₁, −A₂/r)` (v39 §3). -/
def n61_Dp (τ : ℂ) : Fin 2 → ℂ := n61_g τ • n54_d_Dhp (n54_d_r τ)

/-- `N + M·N′`. -/
def n61_K (τ : ℂ) : Fin 2 → ℂ := n58_gp_N τ + n54_d_M τ *ᵥ n58_gp_N (-1 / τ)

/-- `w_c = ¾N + ¼E·N + ½M·N′` (Proposition H (ii) of v39). -/
def n61_wc (τ : ℂ) : Fin 2 → ℂ :=
  (3 / 4 : ℂ) • n58_gp_N τ + (1 / 4 : ℂ) • (n54_d_E τ *ᵥ n58_gp_N τ) +
    (1 / 2 : ℂ) • (n54_d_M τ *ᵥ n58_gp_N (-1 / τ))

/-! ### The multiplier of `g` -/

lemma n61_r_sq (τ : ℂ) : n54_d_r τ ^ 2 = qOf τ := by
  rw [n54_d_r, qOf, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n61_g_eta (hτ : 0 < τ.im) : n61_g τ = cexp (-(π * I * τ / 6)) * ModularForm.eta τ := by
  rw [n61_g, n61_r_sq, eta_eq_qPochhammerInf hτ, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

lemma n61_g_ne (hτ : 0 < τ.im) : n61_g τ ≠ 0 := by
  rw [n61_g, n61_r_sq]
  refine mul_ne_zero (Complex.exp_ne_zero _) (qPochhammerInf_self_ne_zero ?_)
  rw [← n61_r_sq, norm_pow]
  have := n54_d_norm_r hτ
  rw [n54_d_r]
  nlinarith [norm_nonneg (cexp (π * I * τ))]

/-- `g(τ) = λ₊(τ)·g(−1/τ)`: `λ₊ = e^{πi/4}τ^{−1/2}(r̃/r)^{1/6}` is the multiplier of
`g = q^{−1/12}η`. -/
theorem n61_g_law (hτ : 0 < τ.im) : n61_g τ = n54_d_lamP τ * n61_g (-1 / τ) := by
  have hτ' := z9_im_neg_inv hτ
  have hb := z9_b_ne_zero hτ
  have hτ0 := z9_ne_zero hτ
  rw [n61_g_eta hτ, n61_g_eta hτ', eta_neg_inv hτ, n21_root hτ, n54_d_lamP, n54_d_cpow]
  have e1 : cexp (π * I / 4) * cexp (-(π * I / 4)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have e2 : cexp (-(π * I * (τ + 1 / τ)) / 6) * cexp (-(π * I * (-1 / τ) / 6)) =
      cexp (-(π * I * τ / 6)) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  calc cexp (-(π * I * τ / 6)) * ModularForm.eta τ
      = (cexp (π * I / 4) * cexp (-(π * I / 4))) * (z9_b τ)⁻¹ * z9_b τ *
          (cexp (-(π * I * (τ + 1 / τ)) / 6) * cexp (-(π * I * (-1 / τ) / 6))) *
          ModularForm.eta τ := by rw [e1, e2]; field_simp
    _ = _ := by ring

/-! ### Helpers -/

lemma n61_dot_p (hτ : 0 < τ.im) :
    n54_d_mp (n54_d_r τ) ⬝ᵥ n54_d_Dhp (n54_d_r τ) = 2 := by
  have hr0 := n54_d_r_ne τ
  have hc := n54_d_casoratian (n54_d_norm_rr hτ)
  rw [n54_d_dot]
  simp only [n54_d_mp, n54_d_Dhp, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  linear_combination hc

lemma n61_det (hτ : 0 < τ.im) :
    n54_d_Dhp (n54_d_r τ) 0 * n54_d_Dhm (n54_d_r τ) 1 -
      n54_d_Dhp (n54_d_r τ) 1 * n54_d_Dhm (n54_d_r τ) 0 ≠ 0 := by
  have hr0 := n54_d_r_ne τ
  have hc := n54_d_casoratian (n54_d_norm_rr hτ)
  simp only [n54_d_Dhp, n54_d_Dhm, Matrix.cons_val_zero, Matrix.cons_val_one]
  intro h
  have : (2 : ℂ) / n54_d_r τ = 0 := by rw [← hc, ← h]; field_simp; ring
  exact div_ne_zero two_ne_zero hr0 this

lemma n61_refl (hτ : 0 < τ.im) :
    (n54_d_E τ).trace = 0 ∧ (n54_d_E τ).det = -1 ∧ n54_d_E τ * n54_d_E τ = 1 ∧
      (∀ u, n54_d_E τ *ᵥ u = u → ∃ c : ℂ, u = c • n54_d_Dhp (n54_d_r τ)) ∧
      ∀ u, n54_d_E τ *ᵥ u = -u → ∃ c : ℂ, u = c • n54_d_Dhm (n54_d_r τ) :=
  QSeries.LinearAlgebra.fin2_reflection two_ne_zero (n61_det hτ) (n54_d_E_col hτ).1
    (n54_d_E_col hτ).2

lemma n61_EE (hτ : 0 < τ.im) (v : Fin 2 → ℂ) : n54_d_E τ *ᵥ (n54_d_E τ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, (n61_refl hτ).2.2.1, Matrix.one_mulVec]

lemma n61_Dp_ne (hτ : 0 < τ.im) : n61_Dp τ ≠ 0 := by
  intro h
  have h2 := n61_dot_p hτ
  have : n54_d_mp (n54_d_r τ) ⬝ᵥ n61_Dp τ = 0 := by rw [h, dotProduct_zero]
  rw [n61_Dp, dotProduct_smul, h2, smul_eq_mul] at this
  exact mul_ne_zero (n61_g_ne hτ) two_ne_zero this

/-! ### Proposition S -/

/-- **Proposition S (i)** of v39: `E = M·M′` has the eigenvalues `+1` and `−1` (trace `0`,
determinant `−1`); `E² = 1`, `E·D̂₊ = D̂₊`, `E·D̂₋ = −D̂₋` with `D̂₊ = (A₁, −A₂/r)`,
`D̂₋ = (B₁, A₃/r)` linearly independent. -/
theorem n61_s_i (hτ : 0 < τ.im) :
    (n54_d_E τ).trace = 0 ∧ (n54_d_E τ).det = -1 ∧ n54_d_E τ * n54_d_E τ = 1 ∧
      n54_d_E τ *ᵥ n54_d_Dhp (n54_d_r τ) = n54_d_Dhp (n54_d_r τ) ∧
      n54_d_E τ *ᵥ n54_d_Dhm (n54_d_r τ) = -n54_d_Dhm (n54_d_r τ) :=
  ⟨(n61_refl hτ).1, (n61_refl hτ).2.1, (n61_refl hτ).2.2.1, (n54_d_E_col hτ).1,
    (n54_d_E_col hτ).2⟩

/-- **Proposition S (ii)** of v39: `D₊ = M·D₊′`, `D₊ ≠ 0`, and every `u` with `E·u = u` is a
multiple of `D₊`. -/
theorem n61_s_ii (hτ : 0 < τ.im) :
    n54_d_M τ *ᵥ n61_Dp (-1 / τ) = n61_Dp τ ∧ n61_Dp τ ≠ 0 ∧
      ∀ u, n54_d_E τ *ᵥ u = u → ∃ c : ℂ, u = c • n61_Dp τ := by
  refine ⟨?_, n61_Dp_ne hτ, fun u hu ↦ ?_⟩
  · rw [n61_Dp, n61_Dp, Matrix.mulVec_smul, (n54_d_Gp_i_col hτ).1, smul_smul, mul_comm,
      ← n61_g_law hτ]
  · obtain ⟨c, hc⟩ := (n61_refl hτ).2.2.2.1 u hu
    refine ⟨c / n61_g τ, ?_⟩
    rw [hc, n61_Dp, smul_smul, div_mul_cancel₀ _ (n61_g_ne hτ)]

/-- The law at `τ` and at `−1/τ`: `w = N + M·N′ + E·w`. -/
lemma n61_double (hτ : 0 < τ.im) :
    n58_gp_w (n54_d_r τ) = n61_K τ + n54_d_E τ *ᵥ n58_gp_w (n54_d_r τ) := by
  have hτ' := z9_im_neg_inv hτ
  have h1 := n58_gp_law hτ
  have h2 := n58_gp_law hτ'
  rw [n54_d_neg_inv_neg_inv hτ] at h2
  conv_lhs => rw [h1, h2]
  rw [n61_K, n54_d_E, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, add_assoc]

/-- **Proposition S (iii)** of v39: `(1 − E)·w = N + M·N′`; this vector lies in the
`(−1)`-eigenspace of `E`, and `w − ½(N + M·N′)` in the `(+1)`-eigenspace. So the component of
`w` in the `(−1)`-eigenspace (along the `(+1)`-eigenspace) is `½(N + M·N′)`. -/
theorem n61_s_iii (hτ : 0 < τ.im) :
    (1 - n54_d_E τ) *ᵥ n58_gp_w (n54_d_r τ) = n61_K τ ∧
      n54_d_E τ *ᵥ n61_K τ = -n61_K τ ∧
      n54_d_E τ *ᵥ (n58_gp_w (n54_d_r τ) - (1 / 2 : ℂ) • n61_K τ) =
        n58_gp_w (n54_d_r τ) - (1 / 2 : ℂ) • n61_K τ := by
  have hd := n61_double hτ
  have h1 : (1 - n54_d_E τ) *ᵥ n58_gp_w (n54_d_r τ) = n61_K τ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add]
    exact hd
  have hK : n54_d_E τ *ᵥ n61_K τ = -n61_K τ := by
    rw [← h1, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, n61_EE hτ]
    abel
  refine ⟨h1, hK, ?_⟩
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hK]
  have hEw : n54_d_E τ *ᵥ n58_gp_w (n54_d_r τ) = n58_gp_w (n54_d_r τ) - n61_K τ := by
    rw [eq_sub_iff_add_eq, add_comm]; exact hd.symm
  rw [hEw]
  module

/-- `w_c` solves the law: `w_c = N + M·w_c′`. -/
lemma n61_wc_law (hτ : 0 < τ.im) : n61_wc τ = n58_gp_N τ + n54_d_M τ *ᵥ n61_wc (-1 / τ) := by
  have hK := (n61_s_iii hτ).2.1
  rw [n61_wc, n61_wc, n54_d_neg_inv_neg_inv hτ, n54_d_E, n54_d_E, n54_d_neg_inv_neg_inv hτ]
  rw [n61_K, n54_d_E] at hK
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec] at hK ⊢
  linear_combination (norm := module) (-(1 / 4 : ℂ)) • hK

lemma n61_wc_E (hτ : 0 < τ.im) :
    n54_d_E τ *ᵥ (n58_gp_w (n54_d_r τ) - n61_wc τ) = n58_gp_w (n54_d_r τ) - n61_wc τ := by
  obtain ⟨h1, hK, -⟩ := n61_s_iii hτ
  have hEw : n54_d_E τ *ᵥ n58_gp_w (n54_d_r τ) = n58_gp_w (n54_d_r τ) - n61_K τ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
    rw [← h1]; abel
  have hEN := n61_EE hτ (n58_gp_N τ)
  rw [n61_K] at hK hEw
  rw [n61_wc]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul] at hK ⊢
  rw [hEw, hEN]
  linear_combination (norm := module) (-(1 / 2 : ℂ)) • hK

/-- The scalar `f` of Proposition S (iv): `f = m₊·(w − w_c)/(2g)`, `m₊ = (A₃, −r·B₁)`. -/
def n61_f (τ : ℂ) : ℂ :=
  n54_d_mp (n54_d_r τ) ⬝ᵥ (n58_gp_w (n54_d_r τ) - n61_wc τ) / (2 * n61_g τ)

lemma n61_w_eq (hτ : 0 < τ.im) : n58_gp_w (n54_d_r τ) = n61_wc τ + n61_f τ • n61_Dp τ := by
  obtain ⟨c, hc⟩ := (n61_s_ii hτ).2.2 _ (n61_wc_E hτ)
  have hf : n61_f τ = c := by
    rw [n61_f, hc, n61_Dp, smul_smul, dotProduct_smul, n61_dot_p hτ, smul_eq_mul]
    field_simp [n61_g_ne hτ]
  rw [hf, ← hc]; abel

/-- **Proposition S (iv)** of v39: `w = w_c + f·D₊` with `w_c = ¾N + ¼E·N + ½M·N′` and a scalar
`f` with `f(−1/τ) = f(τ)`. -/
theorem n61_s_iv :
    (∀ τ : ℂ, 0 < τ.im → n58_gp_w (n54_d_r τ) = n61_wc τ + n61_f τ • n61_Dp τ) ∧
      ∀ τ : ℂ, 0 < τ.im → n61_f (-1 / τ) = n61_f τ := by
  refine ⟨fun τ hτ ↦ n61_w_eq hτ, fun τ hτ ↦ ?_⟩
  have hτ' := z9_im_neg_inv hτ
  have h1 := n61_w_eq hτ
  have h2 := n61_w_eq hτ'
  have hl := n58_gp_law hτ
  have hc := n61_wc_law hτ
  have hD := (n61_s_ii hτ).1
  rw [h1, h2, hc, Matrix.mulVec_add, Matrix.mulVec_smul, hD] at hl
  have h0 : (n61_f τ - n61_f (-1 / τ)) • n61_Dp τ = 0 := by
    rw [sub_smul]
    linear_combination (norm := module) hl
  rcases smul_eq_zero.1 h0 with h | h
  · exact (sub_eq_zero.1 h).symm
  · exact absurd h (n61_Dp_ne hτ)

/-- **Proposition S** of v39. For `Im τ > 0`, with `M` the matrix of v39 §1 (`n54_d_M`),
`E = M·M′`, `w = (u, v)`, `N` and the law `w = N + M·w′`: (i) `E` has trace `0`, determinant
`−1`, `E² = 1`, eigenvectors `D̂₊` (`+1`) and `D̂₋` (`−1`); (ii) `D₊ = M·D₊′` spans the
`(+1)`-eigenspace; (iii) `(1 − E)·w = N + M·N′`, the `(−1)`-component; (iv) `w = w_c + f·D₊`,
`f(−1/τ) = f(τ)`.

Scope: `M`, `E`, `D̂_±` are `n54_d_M`, `n54_d_E`, `n54_d_Dhp`, `n54_d_Dhm` (v39 §1 with the state
integral of v12, see `N54.n54_d_propGp_whole`); `w = n58_gp_w r`, `N = n58_gp_N τ` (`J` on an
admissible line), the law is `N58.n58_gp_law`; `D₊ = r^{−1/12}(r²;r²)∞·D̂₊` (`n61_Dp`),
`w_c = n61_wc`, `f = n61_f`. The proof uses Proposition G′ (i) of v41 (`n54_d_Gp_i_col`, from
Theorem C of v12 and Lemma W of v30) instead of Theorem 26 of v34, and the `S`-law of `η`.
[formalises: v39 Proposition S] -/
theorem n61_s_whole :
    (∀ τ : ℂ, 0 < τ.im →
      (n54_d_E τ).trace = 0 ∧ (n54_d_E τ).det = -1 ∧ n54_d_E τ * n54_d_E τ = 1 ∧
        n54_d_E τ *ᵥ n54_d_Dhp (n54_d_r τ) = n54_d_Dhp (n54_d_r τ) ∧
        n54_d_E τ *ᵥ n54_d_Dhm (n54_d_r τ) = -n54_d_Dhm (n54_d_r τ)) ∧
    (∀ τ : ℂ, 0 < τ.im → n54_d_M τ *ᵥ n61_Dp (-1 / τ) = n61_Dp τ ∧ n61_Dp τ ≠ 0 ∧
      ∀ u, n54_d_E τ *ᵥ u = u → ∃ c : ℂ, u = c • n61_Dp τ) ∧
    (∀ τ : ℂ, 0 < τ.im → (1 - n54_d_E τ) *ᵥ n58_gp_w (n54_d_r τ) = n61_K τ ∧
      n54_d_E τ *ᵥ n61_K τ = -n61_K τ ∧
      n54_d_E τ *ᵥ (n58_gp_w (n54_d_r τ) - (1 / 2 : ℂ) • n61_K τ) =
        n58_gp_w (n54_d_r τ) - (1 / 2 : ℂ) • n61_K τ) ∧
    (∀ τ : ℂ, 0 < τ.im → n58_gp_w (n54_d_r τ) = n61_wc τ + n61_f τ • n61_Dp τ) ∧
      ∀ τ : ℂ, 0 < τ.im → n61_f (-1 / τ) = n61_f τ :=
  ⟨fun _ hτ ↦ n61_s_i hτ, fun _ hτ ↦ n61_s_ii hτ, fun _ hτ ↦ n61_s_iii hτ, n61_s_iv.1,
    n61_s_iv.2⟩

end MockTheta.N61
