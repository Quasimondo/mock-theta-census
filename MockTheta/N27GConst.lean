module

public import MockTheta.N27Defs
public import QSeries.Modular.Weber
import Mathlib.Tactic

/-!
# The constants of v57–v65 below the axis (helper G of N27)

For `Im τ < 0`, `R = e^{−πiτ}`, `P = e^{πi/τ}`, `c = e^{πi/4}τ^{−1/2}`, `u = −τ`:

* `n27_g_norm_R`, `n27_g_norm_P`, …: `0 < |R|, |P| < 1`; `n27_g_R_neg_inv`, `n27_g_P_neg_inv`:
  `R(−1/τ) = P(τ)`, `P(−1/τ) = R(τ)`;
* `n27_g_weber`: `R^{−1/24}(−R; R²)∞ = P^{−1/24}(−P; P²)∞` (Weber: `𝔣(u) = 𝔣(−1/u)`);
* `n27_g_sqrt_cc`: `(iτ)^{1/2}·c = i`, that is `(iτ)^{−1/2} = −i·c`;
* `n27_g_eta`: `R^{1/12}(R²; R²)∞ = −i·c·P^{1/12}(P²; P²)∞` (`η(u) = −i·c·η(−1/u)`);
* `n27_g_cc_mul`: `c(τ)·c(−1/τ) = −1`; `n27_g_rhoP_mul`, `n27_g_rhoM_mul`: `ρ₊ρ₊′ = 1`,
  `ρ₋ρ₋′ = −1`;
* `n27_g_nu_b`: `ν·b = i·R^{−1/24}·P^{1/24}`.

Fractional powers: `R^α = e^{−πiατ}`, `P^α = e^{πiα/τ}` (v59, notation).
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N27

open QSeries.Analytic QSeries.Modular

variable {τ : ℂ}

lemma n27_g_ne_zero (hτ : τ.im < 0) : τ ≠ 0 := fun h ↦ by simp [h] at hτ

lemma n27_g_neg_im (hτ : τ.im < 0) : 0 < (-τ).im := by simpa using hτ

lemma n27_g_neg_inv_im (hτ : τ.im < 0) : (-1 / τ).im < 0 := by
  have h0 := n27_g_ne_zero hτ
  rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
  exact div_neg_of_neg_of_pos hτ (normSq_pos.2 h0)

lemma n27_g_neg_inv_neg_inv (hτ : τ.im < 0) : -1 / (-1 / τ) = τ := by
  have h0 := n27_g_ne_zero hτ
  field_simp

lemma n27_g_R_eq (τ : ℂ) : n27_R τ = qOf (-τ / 2) := by
  rw [n27_R, qOf]; congr 1; ring

lemma n27_g_P_eq (hτ : τ.im < 0) : n27_P τ = qOf (-1 / -τ / 2) := by
  have h0 := n27_g_ne_zero hτ
  rw [n27_P, qOf]; congr 1; field_simp

lemma n27_g_R_ne (τ : ℂ) : n27_R τ ≠ 0 := Complex.exp_ne_zero _

lemma n27_g_P_ne (τ : ℂ) : n27_P τ ≠ 0 := Complex.exp_ne_zero _

lemma n27_g_norm_R (hτ : τ.im < 0) : ‖n27_R τ‖ < 1 := by
  rw [n27_g_R_eq]; exact norm_qOf_lt_one (im_half_pos (n27_g_neg_im hτ))

lemma n27_g_norm_P (hτ : τ.im < 0) : ‖n27_P τ‖ < 1 := by
  rw [n27_g_P_eq hτ]
  exact norm_qOf_lt_one (im_half_pos (im_neg_inv_pos (n27_g_neg_im hτ)))

lemma n27_g_R_neg_inv (τ : ℂ) : n27_R (-1 / τ) = n27_P τ := by
  rw [n27_R, n27_P]; congr 1; ring

lemma n27_g_P_neg_inv (hτ : τ.im < 0) : n27_P (-1 / τ) = n27_R τ := by
  have h0 := n27_g_ne_zero hτ
  rw [n27_R, n27_P]; congr 1; field_simp

/-- Weber's `𝔣(u) = 𝔣(−1/u)`, `u = −τ`: `R^{−1/24}(−R; R²)∞ = P^{−1/24}(−P; P²)∞`. -/
theorem n27_g_weber (hτ : τ.im < 0) :
    cexp (π * I * τ / 24) * (-n27_R τ; n27_R τ ^ 2)_∞ =
      cexp (-(π * I / (24 * τ))) * (-n27_P τ; n27_P τ ^ 2)_∞ := by
  have h0 := n27_g_ne_zero hτ
  have h := weberF_neg_inv (n27_g_neg_im hτ)
  rw [weberF, weberF, ← qOf_half_sq (-τ), ← qOf_half_sq (-1 / -τ), ← n27_g_R_eq,
    ← n27_g_P_eq hτ] at h
  have e1 : qOf (-(-τ) / 48) = cexp (π * I * τ / 24) := by rw [qOf]; congr 1; ring
  have e2 : qOf (-(-1 / -τ) / 48) = cexp (-(π * I / (24 * τ))) := by
    rw [qOf]; congr 1; field_simp; ring
  rw [e1, e2] at h
  exact h.symm

/-- `(iτ)^{1/2}·c = i` for `Im τ < 0`, i.e. `(iτ)^{−1/2} = −i·c`. -/
theorem n27_g_sqrt_cc (hτ : τ.im < 0) : (I * τ) ^ (1 / 2 : ℂ) * n27_cc τ = I := by
  have h0 := n27_g_ne_zero hτ
  have ha : arg τ < 0 := arg_neg_iff.mpr hτ
  have hb := neg_pi_lt_arg τ
  have hl : log (I * τ) = log I + log τ :=
    log_mul I_ne_zero h0 ⟨by rw [arg_I]; linarith [Real.pi_pos], by rw [arg_I]; linarith⟩
  rw [n27_cc, cpow_def_of_ne_zero (mul_ne_zero I_ne_zero h0), cpow_def_of_ne_zero h0, hl, log_I,
    ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  have e : (π / 2 * I + log τ) * (1 / 2) + π * I / 4 + log τ * -(1 / 2) = π / 2 * I := by ring
  rw [e, Complex.exp_mul_I]
  simp

/-- The eta law: `R^{1/12}(R²; R²)∞ = −i·c·P^{1/12}(P²; P²)∞` (`η(u) = −i·c·η(−1/u)`,
`u = −τ`). -/
theorem n27_g_eta (hτ : τ.im < 0) :
    cexp (-(π * I * τ / 12)) * (n27_R τ ^ 2; n27_R τ ^ 2)_∞ =
      -I * n27_cc τ * (cexp (π * I / (12 * τ)) * (n27_P τ ^ 2; n27_P τ ^ 2)_∞) := by
  have h0 := n27_g_ne_zero hτ
  have h := qPochhammerInf_self_dual (n27_g_neg_im hτ)
  rw [← qOf_half_sq (-τ), ← qOf_half_sq (-1 / -τ), ← n27_g_R_eq, ← n27_g_P_eq hτ,
    show -I * -τ = I * τ by ring] at h
  have e1 : qOf (-1 / -τ / 24) = cexp (π * I / (12 * τ)) := by
    rw [qOf]; congr 1; field_simp; ring
  have e2 : qOf (-τ / 24) = cexp (-(π * I * τ / 12)) := by rw [qOf]; congr 1; ring
  rw [e1, e2] at h
  have hs := n27_g_sqrt_cc hτ
  rw [h]
  linear_combination (I * (cexp (-(π * I * τ / 12)) * (n27_R τ ^ 2; n27_R τ ^ 2)_∞)) * hs +
    (cexp (-(π * I * τ / 12)) * (n27_R τ ^ 2; n27_R τ ^ 2)_∞) * I_sq

/-- Weber's law in the form `(−P; P²)∞ = R^{−1/24}P^{1/24}·(−R; R²)∞`. -/
theorem n27_g_weber_eq (hτ : τ.im < 0) :
    (-n27_P τ; n27_P τ ^ 2)_∞ =
      cexp (π * I * τ / 24) * cexp (π * I / (24 * τ)) * (-n27_R τ; n27_R τ ^ 2)_∞ := by
  have h := n27_g_weber hτ
  have e : cexp (π * I / (24 * τ)) * cexp (-(π * I / (24 * τ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination (-cexp (π * I / (24 * τ))) * h - (-n27_P τ; n27_P τ ^ 2)_∞ * e

/-- The eta law in the form `(P²; P²)∞ = i·R^{1/12}P^{−1/12}·(R²; R²)∞/c`. -/
theorem n27_g_eta_eq (hτ : τ.im < 0) :
    (n27_P τ ^ 2; n27_P τ ^ 2)_∞ = I * cexp (-(π * I * τ / 12)) * cexp (-(π * I / (12 * τ))) *
      (n27_R τ ^ 2; n27_R τ ^ 2)_∞ / n27_cc τ := by
  have h := n27_g_eta hτ
  have hc : n27_cc τ ≠ 0 := fun h0 ↦ by
    have := n27_g_sqrt_cc hτ
    rw [h0, mul_zero] at this
    exact I_ne_zero this.symm
  have e : cexp (π * I / (12 * τ)) * cexp (-(π * I / (12 * τ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [eq_div_iff hc]
  linear_combination (-I * cexp (-(π * I / (12 * τ)))) * h -
    (n27_P τ ^ 2; n27_P τ ^ 2)_∞ * n27_cc τ * e +
    (n27_cc τ * (cexp (π * I / (12 * τ)) * (n27_P τ ^ 2; n27_P τ ^ 2)_∞) *
      cexp (-(π * I / (12 * τ)))) * I_sq

lemma n27_g_cc_ne (hτ : τ.im < 0) : n27_cc τ ≠ 0 := fun h0 ↦ by
  have := n27_g_sqrt_cc hτ
  rw [h0, mul_zero] at this
  exact I_ne_zero this.symm

/-- `log τ + log(−1/τ) = −πi` for `Im τ < 0`. -/
lemma n27_g_log_add (hτ : τ.im < 0) : log τ + log (-1 / τ) = -(π * I) := by
  have h0 := n27_g_ne_zero hτ
  have ha : arg τ < 0 := arg_neg_iff.mpr hτ
  have hinv : 0 < (τ⁻¹).im := by
    rw [inv_im]; exact div_pos (neg_pos.mpr hτ) (normSq_pos.2 h0)
  have harg : arg (-1 / τ) = -arg τ - π := by
    rw [show -1 / τ = -τ⁻¹ by ring, arg_neg_eq_arg_sub_pi_of_im_pos hinv, arg_inv,
      ite_eq_right (show ¬arg τ = π by linarith [Real.pi_pos])]
  apply Complex.ext
  · rw [add_re, log_re, log_re, ← Real.log_mul (norm_ne_zero_iff.mpr h0)
      (norm_ne_zero_iff.mpr (by simpa using h0)), norm_div, norm_neg, norm_one,
      mul_one_div_cancel (norm_ne_zero_iff.mpr h0)]
    simp
  · rw [add_im, log_im, log_im, harg]
    simp only [neg_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring

/-- `c(τ)·c(−1/τ) = −1` for `Im τ < 0`. -/
theorem n27_g_cc_mul (hτ : τ.im < 0) : n27_cc τ * n27_cc (-1 / τ) = -1 := by
  have h0 := n27_g_ne_zero hτ
  have h1 : (-1 / τ) ≠ 0 := by simpa using h0
  rw [n27_cc, n27_cc, cpow_def_of_ne_zero h0, cpow_def_of_ne_zero h1]
  have e : cexp (π * I / 4) * cexp (log τ * -(1 / 2)) *
      (cexp (π * I / 4) * cexp (log (-1 / τ) * -(1 / 2))) =
      cexp (π * I / 2 - (log τ + log (-1 / τ)) / 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [e, n27_g_log_add hτ, show π * I / 2 - -(π * I) / 2 = π * I by ring, exp_pi_mul_I]

/-- `ρ₊(τ)·ρ₊(−1/τ) = 1`. -/
theorem n27_g_rhoP_mul (hτ : τ.im < 0) : n27_rhoP τ * n27_rhoP (-1 / τ) = 1 := by
  have h0 := n27_g_ne_zero hτ
  have hc := n27_g_cc_mul hτ
  have e : cexp (-(π * I * (τ + 1 / τ) / 6)) * cexp (-(π * I * (-1 / τ + 1 / (-1 / τ)) / 6)) =
      1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; field_simp; ring
  rw [n27_rhoP, n27_rhoP]
  rw [n27_cc, n27_cc] at hc
  linear_combination (-(cexp (-(π * I * (τ + 1 / τ) / 6)) *
    cexp (-(π * I * (-1 / τ + 1 / (-1 / τ)) / 6)))) * hc + e +
    cexp (π * I / 4) ^ 2 * τ ^ (-(1 / 2) : ℂ) * cexp (-(π * I * (τ + 1 / τ) / 6)) *
      (-1 / τ) ^ (-(1 / 2) : ℂ) * cexp (-(π * I * (-1 / τ + 1 / (-1 / τ)) / 6)) * I_sq

/-- `ρ₋(τ)·ρ₋(−1/τ) = −1`. -/
theorem n27_g_rhoM_mul (hτ : τ.im < 0) : n27_rhoM τ * n27_rhoM (-1 / τ) = -1 := by
  have h0 := n27_g_ne_zero hτ
  have hc := n27_g_cc_mul hτ
  have e : cexp (-(π * I * (τ + 1 / τ) / 6)) * cexp (-(π * I * (-1 / τ + 1 / (-1 / τ)) / 6)) =
      1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; field_simp; ring
  rw [n27_rhoM, n27_rhoM]
  rw [n27_cc, n27_cc] at hc
  linear_combination (cexp (-(π * I * (τ + 1 / τ) / 6)) *
    cexp (-(π * I * (-1 / τ + 1 / (-1 / τ)) / 6))) * hc - e

/-- `ν·b = i·R^{−1/24}·P^{1/24}`. -/
theorem n27_g_nu_b (hτ : τ.im < 0) :
    n27_nu τ * n27_b τ = I * cexp (π * I * τ / 24) * cexp (π * I / (24 * τ)) := by
  have h0 := n27_g_ne_zero hτ
  have hinv : 0 < (τ⁻¹).im := by
    rw [inv_im]; exact div_pos (neg_pos.mpr hτ) (normSq_pos.2 h0)
  have hb : n27_b τ ≠ 0 := inv_ne_zero (MockTheta.Z9.z9_b_ne_zero hinv)
  have e : cexp (2 * π * I * τ / 48) = cexp (π * I * τ / 24) := by congr 1; ring
  rw [n27_nu, e]
  field_simp

/-! ### The exponentials as powers of `R^{−1/24} = e^{πiτ/24}` and `P^{1/24} = e^{πi/(24τ)}` -/

lemma n27_g_e1 (τ : ℂ) : cexp (π * I * τ / 4) = cexp (π * I * τ / 24) ^ 6 := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n27_g_e2 (τ : ℂ) : cexp (-(π * I * τ / 4)) = (cexp (π * I * τ / 24) ^ 6)⁻¹ := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring

lemma n27_g_e3 (hτ : τ.im < 0) : n27_Pp τ (-(1 / 4)) = (cexp (π * I / (24 * τ)) ^ 6)⁻¹ := by
  have h0 := n27_g_ne_zero hτ
  rw [n27_Pp, ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; field_simp; norm_num

lemma n27_g_e4 (hτ : τ.im < 0) : cexp (-(π * I * (τ + 1 / τ) / 6)) =
    (cexp (π * I * τ / 24) ^ 4 * cexp (π * I / (24 * τ)) ^ 4)⁻¹ := by
  have h0 := n27_g_ne_zero hτ
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_neg]
  congr 1; push_cast; field_simp; ring

lemma n27_g_e5 (τ : ℂ) : cexp (-(π * I * τ / 12)) = (cexp (π * I * τ / 24) ^ 2)⁻¹ := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring

lemma n27_g_e6 (hτ : τ.im < 0) :
    cexp (-(π * I / (12 * τ))) = (cexp (π * I / (24 * τ)) ^ 2)⁻¹ := by
  have h0 := n27_g_ne_zero hτ
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; field_simp; ring

lemma n27_g_e7 (τ : ℂ) : cexp (-(π * I * τ / 6)) = (cexp (π * I * τ / 24) ^ 4)⁻¹ := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring

/-- Weber's `𝔣(u) = R^{−1/24}(−R; R²)∞` at `u = −τ`. -/
lemma n27_g_weberF (τ : ℂ) :
    weberF (-τ) = cexp (π * I * τ / 24) * (-n27_R τ; n27_R τ ^ 2)_∞ := by
  rw [weberF, ← qOf_half_sq (-τ), ← n27_g_R_eq, qOf]
  congr 2; ring

end MockTheta.N27
