module

public import MockTheta.N54DGp
public import MockTheta.N54YThmY
public import MockTheta.N34LIndep
public import QSeries.Modular.Weber
import Mathlib.Tactic

/-!
# v39 §1, the law `w = N + M·w′` at the fixed point, and v41 Proposition G′ (ii), (iv)

Notation of v39 §1 and v41 §2 above the axis (as in `MockTheta.N54DGp`): `Im τ > 0`,
`b = √τ`, `r = e^{πiτ}`, `p = r̃ = e^{−πi/τ}`, `a₁ = (1 + τ)/2`,
`ν = (i/b)·q^{1/48}·p^{−1/24}`, `M = n54_d_M τ`, and

  `w(t) = (u(t), v(t))`, `u = 𝔉(−1, −t; t²)`, `v = 𝔉(−t², −t; t²)`,
  `N(τ) = ν·(J(a₁/b), J((a₁ + τ)/b))`,

`J` the kernel integral (kernel `1/(1 − e^{2πs/b})`) on a line `e^{−iδ}(ih₀ + ℝ)` admissible for
the strip `0` at `c₀ = −τ/2`, i.e. between the kernel poles `−ib` and `0`.

* `n58_gp_notSigma`: `κ = 0 ∉ Σ(τ)`, so admissible lines exist (Lemma L (i) of v35);
* `n58_gp_Phi0`: `Φ_b(0) = q^{1/48}·p^{−1/24}`, from `𝔣(−1/τ) = 𝔣(τ)`;
* `n58_gp_nu`: `ν(a)` of Theorem Y′ at `c₀ = −τ/2` is `ν` of v39 for every `a`;
* `n58_gp_law_line`, `n58_gp_law`: **the law** `w(r) = N(τ) + M(τ)·w(r̃)` (v39 §1, Theorem Y′ of
  v35 at `(a, c₀, x) = (½, −τ/2, τ)` and at `a + τ`);
* `n58_gp_ii`, `n58_gp_iv`, `n58_gp_propGp_whole`: Proposition G′ (ii), (iv), and the whole.
-/

@[expose] public section

open Complex Matrix
open scoped QTheory Real

noncomputable section

namespace MockTheta.N58

open MockTheta.Z9 MockTheta.N21 MockTheta.N33 MockTheta.N34 MockTheta.N37 MockTheta.N54
  QSeries.Analytic QSeries.Modular

variable {τ : ℂ}

/-! ### Definitions -/

/-- `w(t) = (u(t), v(t))` with `u = 𝔉(−1, −t; t²) = Σ (−1)ⁿ t^{n²+n}(−t; t²)ₙ` and
`v = 𝔉(−t², −t; t²) = Σ (−1)ⁿ t^{n²+3n}(−t; t²)ₙ`. -/
def n58_gp_w (t : ℂ) : Fin 2 → ℂ :=
  ![n37_F (-1) (-t) (t ^ 2), n37_F (-(t ^ 2)) (-t) (t ^ 2)]

/-- `N = ν·(J(a₁/b), J((a₁ + τ)/b))` with `J` on the line `e^{−iδ}(ih₀ + ℝ)`. -/
def n58_gp_NL (τ : ℂ) (δ h₀ : ℝ) : Fin 2 → ℂ :=
  n54_d_nu τ • ![n33_m_Jup τ (-τ / 2) δ h₀ (n54_d_a1 τ / z9_b τ),
    n33_m_Jup τ (-τ / 2) δ h₀ ((n54_d_a1 τ + τ) / z9_b τ)]

open Classical in
/-- A line admissible for the strip `0` at `c₀ = −τ/2` (if one exists). -/
def n58_gp_line (τ : ℂ) : ℝ × ℝ :=
  if h : ∃ δ h₀ : ℝ, n34_l_adm τ (-τ / 2) 0 δ h₀ then (h.choose, h.choose_spec.choose)
  else (0, 0)

/-- `N(τ)`, on the chosen admissible line (any admissible line gives the same value,
`n58_gp_N_eq`). -/
def n58_gp_N (τ : ℂ) : Fin 2 → ℂ := n58_gp_NL τ (n58_gp_line τ).1 (n58_gp_line τ).2

/-! ### The point `κ = 0` -/

lemma n58_gp_b_re_pos (hτ : 0 < τ.im) : 0 < (z9_b τ).re := by
  have h := z9_arg_b hτ
  have hb := z9_b_ne_zero hτ
  have hc : 0 < Real.cos (arg (z9_b τ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h.2⟩
  rw [Complex.cos_arg hb] at hc
  have hn : 0 < ‖z9_b τ‖ := norm_pos_iff.2 hb
  have := mul_pos hc hn
  rwa [div_mul_cancel₀ _ hn.ne'] at this

/-- `κ = 0` is not in the sector `Σ(τ)`: `Re(w/b) < 0` on `Σ(τ)`. -/
theorem n58_gp_notSigma (hτ : 0 < τ.im) : (0 : ℂ) ∉ n34_l_Sigma τ := by
  rintro ⟨α, β, γ, hα, hβ, hγ, h⟩
  have hb := z9_b_ne_zero hτ
  have hb2 := z9_b_sq hτ
  have hre := n58_gp_b_re_pos hτ
  set b := z9_b τ
  have hns : 0 < normSq b := normSq_pos.2 hb
  have e : (0 : ℂ) = -(b + b⁻¹) / 2 + ((α : ℂ) * I + (β : ℂ) * (-b⁻¹) + (γ : ℂ) * (-b)) := by
    have h' := congrArg (· / b) h
    simp only [zero_div] at h'
    rw [h']
    rw [← hb2]
    field_simp
  have hre' := congrArg Complex.re e
  have hinv : (b⁻¹).re = b.re / normSq b := inv_re b
  simp only [zero_re, add_re, div_re, neg_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
    hinv] at hre'
  norm_num at hre'
  have h1 : 0 < b.re / normSq b := div_pos hre hns
  nlinarith [mul_nonneg hβ h1.le, mul_nonneg hγ hre.le]

lemma n58_gp_s0 (hτ : 0 < τ.im) : n34_l_s τ (-τ / 2) 0 = 0 := by
  have := z9_ne_zero hτ
  rw [n34_l_s]; field_simp; push_cast; ring

lemma n58_gp_notP (hτ : 0 < τ.im) : -τ / 2 + τ / 2 ∉ n34_mc_P τ := by
  rintro ⟨m, n, h⟩
  have := congrArg Complex.im h
  simp only [show -τ / 2 + τ / 2 = 0 by ring, zero_im, add_im, mul_im,
    natCast_im, one_div, inv_im] at this
  norm_num at this
  rcases this with h1 | h1
  · have : (0 : ℝ) < m + 1 / 2 := by positivity
    linarith
  · linarith

/-- Admissible lines for the strip `0` at `c₀ = −τ/2` exist. -/
theorem n58_gp_adm_exists (hτ : 0 < τ.im) : ∃ δ h₀ : ℝ, n34_l_adm τ (-τ / 2) 0 δ h₀ := by
  refine (n34_l_lemmaL_i hτ (-τ / 2) 0).2 ?_
  show -τ / 2 + τ / 2 + ((0 : ℤ) : ℂ) * τ ∉ n34_l_Sigma τ
  rw [show -τ / 2 + τ / 2 + ((0 : ℤ) : ℂ) * τ = 0 by push_cast; ring]
  exact n58_gp_notSigma hτ

lemma n58_gp_line_adm (hτ : 0 < τ.im) :
    n34_l_adm τ (-τ / 2) 0 (n58_gp_line τ).1 (n58_gp_line τ).2 := by
  have h := n58_gp_adm_exists hτ
  rw [n58_gp_line, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.choose_spec

/-- `N` does not depend on the admissible line (Lemma L (iii) of v35). -/
theorem n58_gp_N_eq (hτ : 0 < τ.im) {δ h₀ : ℝ} (hadm : n34_l_adm τ (-τ / 2) 0 δ h₀) :
    n58_gp_NL τ δ h₀ = n58_gp_N τ := by
  have hl := n58_gp_line_adm hτ
  simp only [n58_gp_N, n58_gp_NL, n34_l_lemmaL_iii hτ (-τ / 2) _ hadm hl]

/-! ### `Φ_b(0)` and `ν` -/

lemma n58_gp_N0 (τ : ℂ) : z9_N τ 0 = (-qOf (τ / 2); qOf τ)_∞ := by
  rw [z9_N, z9_aN, z9_Q, qOf, qOf, mul_zero, Complex.exp_zero, mul_one,
    show π * I * τ = 2 * π * I * (τ / 2) by ring]

lemma n58_gp_D0 (τ : ℂ) : z9_D τ 0 = (-qOf (-1 / τ / 2); qOf (-1 / τ))_∞ := by
  rw [z9_D, z9_aD, z9_Qt, qOf, qOf, mul_zero, zero_div, Complex.exp_zero, mul_one]
  rw [show -(π * I / τ) = 2 * π * I * (-1 / τ / 2) by ring,
    show -(2 * π * I / τ) = 2 * π * I * (-1 / τ) by ring]

/-- `Φ_b(0) = q^{1/48}·p^{−1/24} = e^{πiτ/24}·e^{πi/(24τ)}` (`𝔣(−1/τ) = 𝔣(τ)`). -/
theorem n58_gp_Phi0 (hτ : 0 < τ.im) :
    n34_l_Phi τ 0 = cexp (π * I * τ / 24) * cexp (π * I / (24 * τ)) := by
  have hτ' := z9_im_neg_inv hτ
  have h0 := z9_ne_zero hτ
  have hW := weberF_neg_inv hτ
  have hW0 := weberF_ne_zero hτ'
  unfold weberF at hW hW0
  have hD : z9_D τ 0 ≠ 0 := by
    rw [n58_gp_D0]; intro h; rw [h, mul_zero] at hW0; exact hW0 rfl
  rw [n34_l_Phi_eq hτ hD, z9_Phi, n58_gp_N0, n58_gp_D0]
  rw [n58_gp_D0] at hD
  have e1 : qOf (-τ / 48) * cexp (π * I * τ / 24) * cexp (π * I / (24 * τ)) =
      qOf (-(-1 / τ) / 48) := by
    rw [qOf, qOf, ← Complex.exp_add, ← Complex.exp_add]; congr 1; field_simp; ring
  rw [div_eq_iff hD]
  have hq : qOf (-τ / 48) ≠ 0 := qOf_ne_zero _
  apply mul_left_cancel₀ hq
  linear_combination -hW - (-qOf (-1 / τ / 2); qOf (-1 / τ))_∞ * e1

/-- `ν(a) = ν` at `c₀ = −τ/2`, for every `a`. -/
theorem n58_gp_nu (hτ : 0 < τ.im) (a : ℂ) : n34_l_nu τ a (-τ / 2) = n54_d_nu τ := by
  have h0 := z9_ne_zero hτ
  have hb := z9_b_ne_zero hτ
  rw [n34_l_nu, n58_gp_s0 hτ, n58_gp_Phi0 hτ, n54_d_nu]
  have e : cexp (-(π * I * a)) * cexp (π * I * (-τ / 2) ^ 2 / τ - 2 * π * I * a * (-τ / 2) / τ) =
      cexp (2 * π * I * τ / 8) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  have h8 : cexp (2 * π * I * τ / 8) ≠ 0 := Complex.exp_ne_zero _
  rw [mul_assoc (I * _), e]
  field_simp

/-! ### The kernel-free integral on another line -/

lemma n58_gp_I_del (hτ : 0 < τ.im) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b τ))
    (u : ℂ) : n21_I τ δ u = n21_I τ (n54_d_del τ) u := by
  rw [n54_d_I_G hτ hδ hδ' u, n54_d_I_G hτ (n54_d_del_pos hτ) (n54_d_del_lt hτ) u]

/-! ### The law -/

lemma n58_gp_Y (hτ : 0 < τ.im) {δ h₀ : ℝ} (hadm : n34_l_adm τ (-τ / 2) 0 δ h₀) (a : ℂ) :
    n37_F (cexp (2 * π * I * a)) (n34_l_yv τ (-τ / 2)) (z9_Q τ) =
      n54_d_nu τ * n54_y_Ybr τ δ h₀ a (-τ / 2) := by
  have hS : -τ / 2 + τ / 2 + ((0 : ℤ) : ℂ) * τ ∉ n34_l_Sigma τ := by
    rw [show -τ / 2 + τ / 2 + ((0 : ℤ) : ℂ) * τ = 0 by push_cast; ring]
    exact n58_gp_notSigma hτ
  obtain ⟨-, -, hk, hall⟩ := n54_y_thmYp hτ a (-τ / 2) 0 hS
  rw [← hk rfl, ((hall δ h₀ hadm).1 (n58_gp_notP hτ)), n58_gp_nu hτ]

lemma n58_gp_yv (τ : ℂ) : n34_l_yv τ (-τ / 2) = -n54_d_r τ := by
  rw [n34_l_yv, z9_Q, n54_d_r, neg_mul, ← Complex.exp_add]; congr 2; ring

lemma n58_gp_Q (τ : ℂ) : z9_Q τ = n54_d_r τ ^ 2 := by
  rw [z9_Q, n54_d_r, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n58_gp_wt (hτ : 0 < τ.im) : n37_wt τ (-τ / 2) = -1 := by
  have := z9_ne_zero hτ
  rw [n37_wt, show 2 * π * I * (-τ / 2) / τ = -(π * I) by field_simp]
  rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

lemma n58_gp_T1 : n37_T τ (1 / 2) = 1 := by
  rw [n37_T]; norm_num

lemma n58_gp_T2 (hτ : 0 < τ.im) : n37_T τ (1 / 2 + τ) = 1 := by
  have := z9_ne_zero hτ
  rw [n37_T, show π * I * (2 * (1 / 2 + τ) - 1) / τ = 2 * π * I by field_simp; ring,
    Complex.exp_two_pi_mul_I]

/-- **The law at the fixed point** (v39 §1, Theorem Y′ of v35 at `(½, −τ/2, τ)` and at
`a + τ`), on any admissible line: `w(r) = N(τ) + M(τ)·w(r̃)`. -/
theorem n58_gp_law_line (hτ : 0 < τ.im) {δ h₀ : ℝ} (hadm : n34_l_adm τ (-τ / 2) 0 δ h₀) :
    n58_gp_w (n54_d_r τ) = n58_gp_NL τ δ h₀ + n54_d_M τ *ᵥ n58_gp_w (n54_d_r (-1 / τ)) := by
  have h0 := z9_ne_zero hτ
  have hδ : 0 < δ := hadm.1
  have hδ' : δ < π / 2 - arg (z9_b τ) := n54_y_delta_lt hτ hadm
  have hI := n58_gp_I_del hτ hδ hδ'
  have h1 := n58_gp_Y hτ hadm (1 / 2)
  have h2 := n58_gp_Y hτ hadm (1 / 2 + τ)
  have ez1 : cexp (2 * π * I * (1 / 2)) = -1 := by
    rw [show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]
  have ez2 : cexp (2 * π * I * (1 / 2 + τ)) = -(n54_d_r τ ^ 2) := by
    rw [show 2 * π * I * (1 / 2 + τ) = π * I + 2 * (π * I * τ) by ring, Complex.exp_add,
      Complex.exp_pi_mul_I, n54_d_r, ← Complex.exp_nat_mul]
    push_cast; ring
  rw [ez1, n58_gp_yv, n58_gp_Q] at h1
  rw [ez2, n58_gp_yv, n58_gp_Q] at h2
  unfold n54_y_Ybr at h1 h2
  rw [n58_gp_wt hτ, n58_gp_T1, hI, hI] at h1
  rw [n58_gp_wt hτ, n58_gp_T2 hτ, hI, hI] at h2
  have ea1 : (1 / 2 - -τ / 2 : ℂ) = n54_d_a1 τ := by unfold n54_d_a1; ring
  have ea2 : (1 / 2 + τ - -τ / 2 : ℂ) = n54_d_a1 τ + τ := by unfold n54_d_a1; ring
  rw [ea1] at h1
  rw [ea2] at h2
  rw [← n54_d_r_neg_inv τ] at h1 h2
  ext i
  fin_cases i
  · simp only [n58_gp_w, n58_gp_NL, n54_d_M, n54_d_mulVec, Fin.zero_eta, Fin.isValue,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    rw [h1, n54_d_r_neg_inv τ]
    ring_nf
  · simp only [n58_gp_w, n58_gp_NL, n54_d_M, n54_d_mulVec, Fin.mk_one, Fin.isValue,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    rw [h2, n54_d_r_neg_inv τ]
    ring_nf

/-- **The law at the fixed point** (v39 §1): for `Im τ > 0`, `w(r) = N(τ) + M(τ)·w(r̃)`, with `N`
on the chosen admissible line (`n58_gp_N`; every admissible line gives the same `N`). -/
theorem n58_gp_law (hτ : 0 < τ.im) :
    n58_gp_w (n54_d_r τ) = n58_gp_N τ + n54_d_M τ *ᵥ n58_gp_w (n54_d_r (-1 / τ)) :=
  n58_gp_law_line hτ (n58_gp_line_adm hτ)

/-! ### Proposition G′ (ii) and (iv) -/

/-- **Proposition G′ (ii)** of v41: `μ_±(r) = n_±(τ) + λ_±(τ)·μ_±(r̃)`, with `μ_± = m_±·w` and
`n_± = m_±·N`.

Scope: `w = (u, v)` is `n58_gp_w` (`u = 𝔉(−1, −r; r²)`, `v = 𝔉(−r², −r; r²)`); `M`, `m_±`,
`λ_±` are those of `n54_d_propGp_whole` (`n54_d_M`, `n54_d_mp`, `n54_d_mm`, `n54_d_lamP`,
`n54_d_lamM`); `N = ν·(J(a₁/b), J((a₁ + τ)/b))` is `n58_gp_N τ`, with `J` the kernel integral
`n33_m_Jup τ (−τ/2) δ h₀` on a line admissible for the strip `0` (Lemma L of v35; the value
does not depend on the line, `n58_gp_N_eq`). The law `w = N + M·w′` is proved here from
Theorem Y′ of v35 (`n54_y_thmYp`), with `Φ_b(0) = q^{1/48}p^{−1/24}` from `𝔣(−1/τ) = 𝔣(τ)`.
[formalises: v41 Proposition G′ (ii)] -/
theorem n58_gp_ii (hτ : 0 < τ.im) :
    n54_d_mp (n54_d_r τ) ⬝ᵥ n58_gp_w (n54_d_r τ) = n54_d_mp (n54_d_r τ) ⬝ᵥ n58_gp_N τ +
        n54_d_lamP τ * (n54_d_mp (n54_d_r (-1 / τ)) ⬝ᵥ n58_gp_w (n54_d_r (-1 / τ))) ∧
      n54_d_mm (n54_d_r τ) ⬝ᵥ n58_gp_w (n54_d_r τ) = n54_d_mm (n54_d_r τ) ⬝ᵥ n58_gp_N τ +
        n54_d_lamM τ * (n54_d_mm (n54_d_r (-1 / τ)) ⬝ᵥ n58_gp_w (n54_d_r (-1 / τ))) := by
  obtain ⟨hp, hm⟩ := n54_d_Gp_i_row hτ
  rw [n58_gp_law hτ, dotProduct_add, dotProduct_add, dotProduct_mulVec, dotProduct_mulVec, hp, hm,
    smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  exact ⟨rfl, rfl⟩

/-- **Proposition G′ (iv)** of v41: `μ₋ = ½(n₋ + λ₋·n₋′)`, with `μ₋ = m₋·w`, `n₋ = m₋·N` and
`n₋′ = m₋(r̃)·N(−1/τ)`.

Scope: as in `n58_gp_ii` (`w = n58_gp_w`, `N = n58_gp_N`, `m₋ = n54_d_mm`,
`λ₋ = n54_d_lamM`); the proof is that of the text, (ii) at `−1/τ` inserted into (ii) at `τ`,
with `λ₋·λ₋′ = −1` (part (iii), `n54_d_propGp`).
[formalises: v41 Proposition G′ (iv)] -/
theorem n58_gp_iv (hτ : 0 < τ.im) :
    n54_d_mm (n54_d_r τ) ⬝ᵥ n58_gp_w (n54_d_r τ) = (1 / 2 : ℂ) *
      (n54_d_mm (n54_d_r τ) ⬝ᵥ n58_gp_N τ +
        n54_d_lamM τ * (n54_d_mm (n54_d_r (-1 / τ)) ⬝ᵥ n58_gp_N (-1 / τ))) := by
  have hτ' := z9_im_neg_inv hτ
  have h1 := (n58_gp_ii hτ).2
  have h2 := (n58_gp_ii hτ').2
  rw [n54_d_neg_inv_neg_inv hτ] at h2
  have hl := ((n54_d_propGp.1 τ hτ).2)
  rw [h2] at h1
  linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 * n54_d_mm (n54_d_r τ) ⬝ᵥ n58_gp_w (n54_d_r τ)) * hl

/-- **Proposition G′** of v41, all five parts. For `Im τ > 0`, with `M` the matrix of v39 §1,
`D̂₊ = (A₁, −A₂/r)`, `D̂₋ = (B₁, A₃/r)`, `m₊ = (A₃, −r·B₁)`, `m₋ = (A₂, r·A₁)`,
`λ₊ = e^{πi/4}·τ^{−1/2}·(r̃/r)^{1/6}`, `λ₋ = i·λ₊`, `μ_± = m_±·w`, `n_± = m_±·N`:
(i) `M·D̂_±′ = λ_±·D̂_±` and `m_±·M = λ_±·m_±′`; (ii) `μ_±(r) = n_±(τ) + λ_±(τ)·μ_±(r̃)`;
(iii) `λ₊·λ₊′ = 1`, `λ₋·λ₋′ = −1`; (iv) `μ₋ = ½(n₋ + λ₋·n₋′)`; (v) `w = ½(μ₊·D̂₊ + μ₋·D̂₋)`.

Scope: (i), (iii), (v) are `n54_d_propGp_whole` (see its Scope; (v) for every `w ∈ ℂ²`); (ii),
(iv) are `n58_gp_ii`, `n58_gp_iv` with `w = (u, v) = n58_gp_w` and `N = n58_gp_N` (`J` on an
admissible line between `−ib` and `0`); the law `w = N + M·w′` of v39 §1 is `n58_gp_law`.
[formalises: v41 Proposition G′] -/
theorem n58_gp_propGp_whole :
    ((∀ τ : ℂ, 0 < τ.im →
      (n54_d_M τ *ᵥ n54_d_Dhp (n54_d_r (-1 / τ)) = n54_d_lamP τ • n54_d_Dhp (n54_d_r τ) ∧
        n54_d_M τ *ᵥ n54_d_Dhm (n54_d_r (-1 / τ)) = n54_d_lamM τ • n54_d_Dhm (n54_d_r τ)) ∧
      (n54_d_mp (n54_d_r τ) ᵥ* n54_d_M τ = n54_d_lamP τ • n54_d_mp (n54_d_r (-1 / τ)) ∧
        n54_d_mm (n54_d_r τ) ᵥ* n54_d_M τ = n54_d_lamM τ • n54_d_mm (n54_d_r (-1 / τ)))) ∧
    (∀ τ : ℂ, 0 < τ.im → n54_d_lamP τ * n54_d_lamP (-1 / τ) = 1 ∧
      n54_d_lamM τ * n54_d_lamM (-1 / τ) = -1) ∧
    (∀ r : ℂ, ‖r‖ < 1 → r ≠ 0 → ∀ w : Fin 2 → ℂ,
      w = (1 / 2 : ℂ) • ((n54_d_mp r ⬝ᵥ w) • n54_d_Dhp r + (n54_d_mm r ⬝ᵥ w) • n54_d_Dhm r))) ∧
    (∀ τ : ℂ, 0 < τ.im →
      (n54_d_mp (n54_d_r τ) ⬝ᵥ n58_gp_w (n54_d_r τ) = n54_d_mp (n54_d_r τ) ⬝ᵥ n58_gp_N τ +
          n54_d_lamP τ * (n54_d_mp (n54_d_r (-1 / τ)) ⬝ᵥ n58_gp_w (n54_d_r (-1 / τ))) ∧
        n54_d_mm (n54_d_r τ) ⬝ᵥ n58_gp_w (n54_d_r τ) = n54_d_mm (n54_d_r τ) ⬝ᵥ n58_gp_N τ +
          n54_d_lamM τ * (n54_d_mm (n54_d_r (-1 / τ)) ⬝ᵥ n58_gp_w (n54_d_r (-1 / τ)))) ∧
      n54_d_mm (n54_d_r τ) ⬝ᵥ n58_gp_w (n54_d_r τ) = (1 / 2 : ℂ) *
        (n54_d_mm (n54_d_r τ) ⬝ᵥ n58_gp_N τ +
          n54_d_lamM τ * (n54_d_mm (n54_d_r (-1 / τ)) ⬝ᵥ n58_gp_N (-1 / τ)))) :=
  ⟨n54_d_propGp_whole, fun _ hτ ↦ ⟨n58_gp_ii hτ, n58_gp_iv hτ⟩⟩

end MockTheta.N58
