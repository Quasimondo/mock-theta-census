module

public import MockTheta.N61S
import Mathlib.Tactic

/-!
# v40 Proposition G: the scalar law of the free direction above the axis

Notation of v39 §1, §3 and v40 above the axis (as in `MockTheta.N61S`): `Im τ > 0`,
`r = e^{πiτ}`, a prime means "at `−1/τ`", `M = n54_d_M τ`, `E = M·M′`, `w = (u, v) = n58_gp_w r`,
`N = n58_gp_N τ` with the law `w = N + M·w′` (`n58_gp_law`), `D₊ = r^{−1/12}(r²;r²)∞·(A₁, −A₂/r)`
(`n61_Dp`), `w_c = ¾N + ¼E·N + ½M·N′` and the scalar `f` of Proposition S (`n61_f`). The covector
of Lemma L is

  `ℓ = ½r^{1/12}(A₃, −r·B₁)/(r²;r²)∞ = m₊/(2·r^{−1/12}(r²;r²)∞)`   (`n73b_ell`),

and `g = ℓ·w`, `n = ℓ·N` (`n73b_gG`, `n73b_nG`), `σ = (A₃·u − r·B₁·v)/(r²;r²)∞` (`n73b_sigma`).
-/

@[expose] public section

open Complex Matrix
open scoped QTheory Real

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N21 MockTheta.N54 MockTheta.N58 MockTheta.N61 QSeries.Modular
  QSeries.Analytic

variable {τ : ℂ}

/-- The covector `ℓ = m₊/(2·r^{−1/12}(r²;r²)∞)` of Lemma L (v40). -/
def n73b_ell (τ : ℂ) : Fin 2 → ℂ := (2 * n61_g τ)⁻¹ • n54_d_mp (n54_d_r τ)

/-- `g = ℓ·w` (v40). -/
def n73b_gG (τ : ℂ) : ℂ := n73b_ell τ ⬝ᵥ n58_gp_w (n54_d_r τ)

/-- `n = ℓ·N` (v40). -/
def n73b_nG (τ : ℂ) : ℂ := n73b_ell τ ⬝ᵥ n58_gp_N τ

/-- `σ(t) = (A₃(t)·u(t) − t·B₁(t)·v(t))/(t²; t²)∞` (v40 §2). -/
def n73b_sigma (t : ℂ) : ℂ :=
  (n54_d_mp t ⬝ᵥ n58_gp_w t) / qPochhammerInf (t ^ 2) (t ^ 2)

/-- `ℓ` is the covector of Lemma L: `ℓ = ½r^{1/12}(A₃, −r·B₁)/(r²;r²)∞`. -/
lemma n73b_ell_eq (τ : ℂ) :
    n73b_ell τ = ![1 / 2 * cexp (π * I * τ / 12) * n54_d_A3 (n54_d_r τ) /
        qPochhammerInf (n54_d_r τ ^ 2) (n54_d_r τ ^ 2),
      -(1 / 2 * cexp (π * I * τ / 12) * (n54_d_r τ * N20.n20_B1 (n54_d_r τ)) /
        qPochhammerInf (n54_d_r τ ^ 2) (n54_d_r τ ^ 2))] := by
  ext i
  fin_cases i <;>
  · simp only [n73b_ell, n61_g, n54_d_mp, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_inv, mul_inv, Complex.exp_neg, inv_inv]
    field_simp

lemma n73b_lamP_ne (hτ : 0 < τ.im) : n54_d_lamP τ ≠ 0 := fun h ↦ by
  have := n61_g_law hτ
  rw [h, zero_mul] at this
  exact n61_g_ne hτ this

/-- (i) `ℓ·M = ℓ′`. -/
theorem n73b_ell_M (hτ : 0 < τ.im) : n73b_ell τ ᵥ* n54_d_M τ = n73b_ell (-1 / τ) := by
  have hg := n61_g_law hτ
  have hl := n73b_lamP_ne hτ
  have hg' := n61_g_ne (z9_im_neg_inv hτ)
  rw [n73b_ell, n73b_ell, Matrix.smul_vecMul, (n54_d_Gp_i_row hτ).1, smul_smul, hg]
  congr 1
  field_simp

/-- `ℓ·D₊ = 1`. -/
lemma n73b_ell_Dp (hτ : 0 < τ.im) : n73b_ell τ ⬝ᵥ n61_Dp τ = 1 := by
  have hg := n61_g_ne hτ
  rw [n73b_ell, n61_Dp, smul_dotProduct, dotProduct_smul, n61_dot_p hτ, smul_eq_mul,
    smul_eq_mul]
  field_simp

/-- `ℓ·E = ℓ`. -/
lemma n73b_ell_E (hτ : 0 < τ.im) : n73b_ell τ ᵥ* n54_d_E τ = n73b_ell τ := by
  rw [n54_d_E, ← Matrix.vecMul_vecMul, n73b_ell_M hτ, n73b_ell_M (z9_im_neg_inv hτ),
    n54_d_neg_inv_neg_inv hτ]

/-- (ii) `g(τ) = g(−1/τ) + n(τ)`. -/
theorem n73b_gG_law (hτ : 0 < τ.im) : n73b_gG τ = n73b_gG (-1 / τ) + n73b_nG τ := by
  rw [n73b_gG, n58_gp_law hτ, dotProduct_add, dotProduct_mulVec, n73b_ell_M hτ, n73b_gG,
    n73b_nG, add_comm]

/-- (iii) `n(−1/τ) = −n(τ)`. -/
theorem n73b_nG_odd (hτ : 0 < τ.im) : n73b_nG (-1 / τ) = -n73b_nG τ := by
  have h1 := n73b_gG_law hτ
  have h2 := n73b_gG_law (z9_im_neg_inv hτ)
  rw [n54_d_neg_inv_neg_inv hτ] at h2
  linear_combination -h1 - h2

/-- `ℓ·(N + M·N′) = 0`. -/
lemma n73b_ell_K (hτ : 0 < τ.im) : n73b_ell τ ⬝ᵥ n61_K τ = 0 := by
  rw [n61_K, dotProduct_add, dotProduct_mulVec, n73b_ell_M hτ]
  change n73b_nG τ + n73b_nG (-1 / τ) = 0
  rw [n73b_nG_odd hτ, add_neg_cancel]

/-- (iv) `w = ½(N + M·N′) + g·D₊`. -/
theorem n73b_w_eq (hτ : 0 < τ.im) :
    n58_gp_w (n54_d_r τ) = (1 / 2 : ℂ) • n61_K τ + n73b_gG τ • n61_Dp τ := by
  obtain ⟨c, hc⟩ := (n61_s_ii hτ).2.2 _ (n61_s_iii hτ).2.2
  have h := congrArg (fun x ↦ n73b_ell τ ⬝ᵥ x) hc
  simp only [dotProduct_sub, dotProduct_smul, n73b_ell_K hτ, n73b_ell_Dp hτ, smul_eq_mul,
    mul_zero, sub_zero, mul_one] at h
  change n73b_gG τ = c at h
  rw [h, ← hc]
  abel

/-- (v) `f = g − ½n = ½(g + g′)`. -/
theorem n73b_f_eq (hτ : 0 < τ.im) :
    n61_f τ = n73b_gG τ - 1 / 2 * n73b_nG τ ∧
      n61_f τ = 1 / 2 * (n73b_gG τ + n73b_gG (-1 / τ)) := by
  have hw := n61_w_eq hτ
  have h := congrArg (fun x ↦ n73b_ell τ ⬝ᵥ x) hw
  simp only [dotProduct_add, dotProduct_smul, n73b_ell_Dp hτ, smul_eq_mul, mul_one] at h
  have hwc : n73b_ell τ ⬝ᵥ n61_wc τ = 1 / 2 * n73b_nG τ := by
    rw [n61_wc]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_mulVec, n73b_ell_E hτ,
      n73b_ell_M hτ]
    change 3 / 4 * n73b_nG τ + 1 / 4 * n73b_nG τ + 1 / 2 * n73b_nG (-1 / τ) = _
    rw [n73b_nG_odd hτ]
    ring
  change n73b_gG τ = _ at h
  rw [hwc] at h
  have hl := n73b_gG_law hτ
  constructor
  · linear_combination -h
  · linear_combination -h + 1 / 2 * hl

/-- (vi) `g = ½·r^{1/12}·σ(r)` and `g(τ + 2) = e^{πi/6}·g(τ)`. -/
theorem n73b_gG_sigma (τ : ℂ) :
    n73b_gG τ = 1 / 2 * cexp (π * I * τ / 12) * n73b_sigma (n54_d_r τ) ∧
      n73b_gG (τ + 2) = cexp (π * I / 6) * n73b_gG τ := by
  have hsig : ∀ σ : ℂ, n73b_gG σ = 1 / 2 * cexp (π * I * σ / 12) * n73b_sigma (n54_d_r σ) := by
    intro σ
    rw [n73b_gG, n73b_ell, smul_dotProduct, smul_eq_mul, n73b_sigma, n61_g, mul_inv, mul_inv,
      Complex.exp_neg, inv_inv]
    field_simp
  have hr : n54_d_r (τ + 2) = n54_d_r τ := by
    rw [n54_d_r, n54_d_r, show π * I * (τ + 2) = π * I * τ + 2 * π * I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  refine ⟨hsig τ, ?_⟩
  rw [hsig, hsig, hr, show π * I * (τ + 2) / 12 = π * I / 6 + π * I * τ / 12 by ring,
    Complex.exp_add]
  ring

/-- **Proposition G** (v40). For `Im τ > 0`, with `ℓ` the covector of Lemma L, `g = ℓ·w` and
`n = ℓ·N`: (i) `ℓ·M = ℓ′`; (ii) `g(τ) = g(−1/τ) + n(τ)`; (iii) `n(−1/τ) = −n(τ)`;
(iv) `w = ½(N + M·N′) + g·D₊`; (v) `f = g − ½n = ½(g + g′)`, with `f` the scalar of v39
(`w = w_c + f·D₊`); (vi) `g = ½·r^{1/12}·σ(r)`, and `g(τ + 2) = e^{πi/6}·g(τ)`.

Scope: `M`, `w`, `N`, `D₊`, `f` as in Proposition S of v39 (`N61.n61_s_whole`: `n54_d_M`,
`n58_gp_w`, `n58_gp_N` with `J` on an admissible line, `n61_Dp`, `n61_f`); `ℓ` is `n73b_ell`,
equal to the row of Lemma L (`n73b_ell_eq`, `N54.n54_d_lemmaL_whole`); `g`, `n` are `n73b_gG`,
`n73b_nG`. In (vi), `σ(t) = (A₃(t)u(t) − t·B₁(t)v(t))/(t²; t²)∞` is `n73b_sigma`, a function of
`t = r` holomorphic in the disc (its power-series coefficients, §2, are not formalised), and
`r^{1/12} = e^{πiτ/12}`. Lemma L is proved (v41), so the proviso of the text is not needed.
[formalises: v40 Proposition G] -/
theorem n73b_propositionG :
    ∀ τ : ℂ, 0 < τ.im →
      n73b_ell τ ᵥ* n54_d_M τ = n73b_ell (-1 / τ) ∧
      n73b_gG τ = n73b_gG (-1 / τ) + n73b_nG τ ∧
      n73b_nG (-1 / τ) = -n73b_nG τ ∧
      n58_gp_w (n54_d_r τ) = (1 / 2 : ℂ) • (n58_gp_N τ + n54_d_M τ *ᵥ n58_gp_N (-1 / τ)) +
        n73b_gG τ • n61_Dp τ ∧
      (n61_f τ = n73b_gG τ - 1 / 2 * n73b_nG τ ∧
        n61_f τ = 1 / 2 * (n73b_gG τ + n73b_gG (-1 / τ))) ∧
      (n73b_gG τ = 1 / 2 * cexp (π * I * τ / 12) * n73b_sigma (n54_d_r τ) ∧
        n73b_gG (τ + 2) = cexp (π * I / 6) * n73b_gG τ) :=
  fun _ hτ ↦ ⟨n73b_ell_M hτ, n73b_gG_law hτ, n73b_nG_odd hτ, n73b_w_eq hτ, n73b_f_eq hτ,
    n73b_gG_sigma _⟩

end MockTheta.N73
