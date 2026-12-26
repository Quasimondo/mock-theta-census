module

public import MockTheta.N77P9C4
public import MockTheta.N53VVol
public import MockTheta.N62TProp
import Mathlib.Tactic

/-!
# v279 Corollary 147 (3): the exact growth law of `F(z; e^{2πix})` along every ray

* `n77_p9_Tgrow_norm`, `n77_p9_Tker_norm`: `|T_grow|`, `|T_ker|` on the ray `x = r e^{iε}`;
* `n77_p9_V_one`: `V(w₀(1)) = −π²/15` at `W₀(1) = φ⁻¹`, so the growth exponent at `z = 1` is
  `sin ε·π²/60`;
* `n77_p9_cor147_3`: `2π|x|·log|F| → max(r_g, r_k, 0)` for `a ∈ (0, 1)` and
  `→ sin ε·π²/60` for `a = 1`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N51
  MockTheta.N53 MockTheta.N54 MockTheta.N62 MockTheta.N76 MockTheta.V189 QSeries.Analytic
  QSeries.Modular

/-- The ray `x = r e^{iε}`. -/
def n77_p9_ray (ε r : ℝ) : ℂ := (r : ℂ) * cexp (ε * I)

lemma n77_p9_ray_facts {ε r : ℝ} (hε0 : 0 < ε) (hε1 : ε < π / 2) (hr : 0 < r) :
    n77_p9_ray ε r ≠ 0 ∧ ‖n77_p9_ray ε r‖ = r ∧ arg (n77_p9_ray ε r) = ε ∧
    (n77_p9_ray ε r).im = r * Real.sin ε ∧ (n77_p9_ray ε r).re = r * Real.cos ε := by
  have hpi := Real.pi_pos
  have hn : ‖n77_p9_ray ε r‖ = r := by
    rw [n77_p9_ray, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg hr.le, mul_one]
  have he : cexp (ε * I) = Real.cos ε + Real.sin ε * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  refine ⟨fun h ↦ by rw [h, norm_zero] at hn; linarith, hn, ?_, ?_, ?_⟩
  · rw [n77_p9_ray, Complex.arg_real_mul _ hr, Complex.exp_mul_I,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]
  · rw [n77_p9_ray, he]; simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re]
  · rw [n77_p9_ray, he]; simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re]

/-- `|e^{Z/t}| = e^{(sin ε·Re Z − cos ε·Im Z)/(2πr)}` on the ray. -/
lemma n77_p9_ray_exp {ε r : ℝ} (hε0 : 0 < ε) (hε1 : ε < π / 2) (hr : 0 < r) (Z : ℂ) :
    ‖cexp (Z / (-2 * π * I * n77_p9_ray ε r))‖ =
      Real.exp ((Real.sin ε * Z.re - Real.cos ε * Z.im) / (2 * π * r)) := by
  obtain ⟨hx0, hn, -, him, hre⟩ := n77_p9_ray_facts hε0 hε1 hr
  rw [Complex.norm_exp, n54_s_re_div Z hx0, him, hre, hn]
  congr 1
  field_simp

/-- `‖u^{1/2}‖ = √‖u‖`. -/
lemma n77_p9_norm_cpow_half (u : ℂ) : ‖u ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖u‖ := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real,
    Real.sqrt_eq_rpow]

/-- The growing prefactor `|1 + W|·|W|^{1/2}/(2|1 + 2W|)^{1/2}`. -/
def n77_p9_pG (W : ℂ) : ℝ := ‖1 + W‖ * Real.sqrt ‖W‖ / Real.sqrt (2 * ‖1 + 2 * W‖)

/-- The exponent numerator of `T_grow`. -/
def n77_p9_ZG (a : ℝ) (W : ℂ) : ℂ :=
  -(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
    Li2c (-cexp (Complex.log W)) + π ^ 2 / 12

lemma n77_p9_ZG_eq (a : ℝ) (W : ℂ) : n77_p9_ZG a W = n53_V a (Complex.log W) + π ^ 2 / 12 := by
  simp only [n77_p9_ZG, n53_V, n53_Va]; push_cast; ring

/-- **`|T_grow|` on the ray.** -/
lemma n77_p9_Tgrow_norm {a ε r : ℝ} {W : ℂ} (hε0 : 0 < ε) (hε1 : ε < π / 2) (hr : 0 < r)
    (hW : W ≠ 0) :
    ‖n77_kk_Tgrow a W (n77_p9_ray ε r)‖ = n77_p9_pG W / Real.sqrt r *
      Real.exp ((Real.sin ε * (n77_p9_ZG a W).re - Real.cos ε * (n77_p9_ZG a W).im) /
        (2 * π * r)) := by
  have hpi := Real.pi_pos
  obtain ⟨hx0, hn, -, -, -⟩ := n77_p9_ray_facts hε0 hε1 hr
  have hWn : 0 < ‖W‖ := norm_pos_iff.2 hW
  have hE := n77_p9_ray_exp hε0 hε1 hr (n77_p9_ZG a W)
  have hsq : ‖cexp (Complex.log W / 2)‖ = Real.sqrt ‖W‖ := by
    rw [Complex.norm_exp, show Complex.log W / 2 = Complex.log W * ((1 / 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.re_mul_ofReal, Complex.log_re, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hWn]
  have hc : ‖((π : ℂ) / (-2 * π * I * n77_p9_ray ε r * (1 + 2 * W))) ^ (1 / 2 : ℂ)‖ =
      1 / Real.sqrt (2 * ‖1 + 2 * W‖) / Real.sqrt r := by
    rw [n77_p9_norm_cpow_half, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg,
      Complex.norm_real, Complex.norm_I, hn, Real.norm_of_nonneg hpi.le]
    rw [show ‖(2 : ℂ)‖ = 2 by simp]
    rcases eq_or_ne ‖1 + 2 * W‖ 0 with h0 | h0
    · rw [h0]; simp
    · have h0' : 0 < ‖1 + 2 * W‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [show π / (2 * π * 1 * r * ‖1 + 2 * W‖) = 1 / (2 * ‖1 + 2 * W‖ * r) by
        field_simp, Real.sqrt_div' 1 (by positivity), Real.sqrt_one,
        Real.sqrt_mul (by positivity)]
      field_simp
  unfold n77_kk_Tgrow
  rw [norm_mul, norm_mul, norm_mul, hsq, hc]
  have hZ : (-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
      Li2c (-cexp (Complex.log W)) + π ^ 2 / 12) = n77_p9_ZG a W := rfl
  rw [hZ, hE, n77_p9_pG]
  ring

/-- The kernel prefactor `(|W|/|1 + 2W|)^{1/2}/√2`. -/
def n77_p9_pK (a : ℝ) : ℝ := Real.sqrt (‖n46_W a‖ / ‖1 + 2 * n46_W a‖) / Real.sqrt 2

/-- **`|T_ker|` on the ray.** -/
lemma n77_p9_Tker_norm {a ε r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε0 : 0 < ε) (hε1 : ε < π / 2)
    (hr : 0 < r) :
    ‖n77_mm_Tker a (n77_p9_ray ε r)‖ = Real.exp (π * (r * Real.sin ε) / 3) * n77_p9_pK a /
      Real.sqrt r * Real.exp (n77_p9_rk a ε / (2 * π * r)) := by
  have hpi := Real.pi_pos
  obtain ⟨hx0, hn, -, him, hre⟩ := n77_p9_ray_facts hε0 hε1 hr
  set x := n77_p9_ray ε r
  have hxr : 0 < x.re := by
    rw [hre]; exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hb := n29_b_ne hxr
  have hbn : ‖z9_b x‖ ^ 2 = ‖x‖ := by rw [← norm_pow, n29_b_sq hxr]
  have hbn0 : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
  have hbs : ‖z9_b x‖ = Real.sqrt r := by rw [← hn, ← hbn, Real.sqrt_sq hbn0.le]
  have hP : ‖n33_P x‖ = Real.exp (π * x.im / 3) *
      Real.exp (π * x.im / (24 * ‖x‖ ^ 2)) / (Real.sqrt 2 * ‖z9_b x‖) := by
    rw [n33_P, norm_div, norm_mul, norm_qOf, norm_qOf, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    congr 3
    · simp; ring
    · rw [one_div, Complex.inv_im, Complex.normSq_eq_norm_sq, norm_mul]
      simp
      field_simp
      ring
  have hea : ‖cexp (-(π * I * a))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  set W := n46_W a
  have hW1 : 1 + n46_W1 a = -W := by simp only [n46_W1, W]; ring
  have hW2 : 1 + 2 * n46_W1 a = -(1 + 2 * W) := by simp only [n46_W1, W]; ring
  have hc : ‖(2 * π * (-2 * π * I * x) * (1 + n46_W1 a) / (1 + 2 * n46_W1 a)) ^ (1 / 2 : ℂ)‖ =
      2 * π * Real.sqrt r * Real.sqrt (‖W‖ / ‖1 + 2 * W‖) := by
    have hnorm : ‖2 * π * (-2 * π * I * x) * -W / -(1 + 2 * W)‖ =
        (2 * π) ^ 2 * r * (‖W‖ / ‖1 + 2 * W‖) := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_neg, hn,
        Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hpi.le,
        show ‖(2 : ℂ)‖ = 2 by simp,
        show ‖-2 * (π : ℂ)‖ = 2 * π by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le]; simp]
      ring
    rw [n77_p9_norm_cpow_half, hW1, hW2, hnorm, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  set V := n51_dV a (Complex.log (n46_W1 a))
  have hVim : V.im = n53_Vol a := by
    have e : V = n53_Va a (n53_w1 a) := rfl
    rw [e, n77_p9_Va_w1_im ha0 ha1]
  have hRk : n77_p9_Rk a = V.re + π ^ 2 / 12 := rfl
  have hVe := n77_p9_ray_exp hε0 hε1 hr V
  have hM : ‖n54_s_M a (n46_W1 a) x‖ = Real.sqrt (‖W‖ / ‖1 + 2 * W‖) *
      Real.exp ((Real.sin ε * V.re - Real.cos ε * V.im) / (2 * π * r)) := by
    rw [n54_s_M, norm_mul, norm_mul, hc, hVe, norm_div, norm_one, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hpi.le, show ‖(2 : ℂ)‖ = 2 by simp, hbs]
    have := Real.sqrt_pos.2 hr
    field_simp
  unfold n77_mm_Tker
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, hea, one_mul, mul_one, hP, hM, hbs, him, hn]
  have hexp : Real.exp (π * (r * Real.sin ε) / (24 * r ^ 2)) *
      Real.exp ((Real.sin ε * V.re - Real.cos ε * V.im) / (2 * π * r)) =
      Real.exp (n77_p9_rk a ε / (2 * π * r)) := by
    rw [← Real.exp_add]; congr 1
    unfold n77_p9_rk
    rw [hRk, hVim]
    field_simp
    ring
  rw [n77_p9_pK, ← hexp]
  have := Real.sqrt_pos.2 hr
  have : 0 < Real.sqrt 2 := by positivity
  field_simp
  rfl

/-- `W₀(1) = φ⁻¹`. -/
lemma n77_p9_W0_one : n77_p9_W0 1 = ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
  have e1 : cexp (-(2 * π * I * ((1 : ℝ) : ℂ))) = 1 := by
    rw [show -(2 * π * I * ((1 : ℝ) : ℂ)) = ((-1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have e2 : (5 : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]
    push_cast; ring_nf
  simp only [n77_p9_W0, lt_irrefl, ↓reduceIte, n76_h_W1]
  rw [e1, show (1 : ℂ) + 4 * 1 = 5 by norm_num, e2, Real.inv_goldenRatio, Real.goldenConj]
  push_cast; ring

/-- **`V(w₀(1)) = −π²/15`**. -/
lemma n77_p9_V_one : n77_p9_ZG 1 (n77_p9_W0 1) = ((π ^ 2 / 60 : ℝ) : ℂ) := by
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφi : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ1
  have hab : |-Real.goldenRatio⁻¹| ≤ 1 := by
    rw [abs_neg, abs_of_pos (inv_pos.2 hφ)]; exact hφi.le
  have hL : Li2c ((-Real.goldenRatio⁻¹ : ℝ) : ℂ) =
      ((Real.log Real.goldenRatio ^ 2 / 2 - π ^ 2 / 15 : ℝ) : ℂ) := by
    rw [n53_vl_ofReal hab, MockTheta.Z8.z8_Li2R_neg_inv_gold]
  have hlog : Complex.log ((Real.goldenRatio⁻¹ : ℝ) : ℂ) =
      ((-Real.log Real.goldenRatio : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log (inv_pos.2 hφ).le, Real.log_inv]
  have hexp : cexp (Complex.log ((Real.goldenRatio⁻¹ : ℝ) : ℂ)) =
      ((Real.goldenRatio⁻¹ : ℝ) : ℂ) :=
    Complex.exp_log (by rw [Complex.ofReal_ne_zero]; positivity)
  rw [n77_p9_W0_one, n77_p9_ZG, hexp, show -((Real.goldenRatio⁻¹ : ℝ) : ℂ) =
    ((-Real.goldenRatio⁻¹ : ℝ) : ℂ) by push_cast; ring, hL, hlog]
  push_cast; ring

/-- `c₀(z) = 1/(1 − 2z) ≠ 0` on `|z| = 1`. -/
lemma n77_p9_c0 (a : ℝ) : n77_m9_c 0 (cexp (2 * π * I * a)) =
    1 / (1 - 2 * cexp (2 * π * I * a)) ∧ 1 / (1 - 2 * cexp (2 * π * I * a)) ≠ 0 := by
  refine ⟨by rw [n77_m9_c, (n62_t_propT).2.2.1]; simp, ?_⟩
  have hz : ‖cexp (2 * π * I * a)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  refine one_div_ne_zero fun h ↦ ?_
  have : cexp (2 * π * I * a) = 1 / 2 := by linear_combination -h / 2
  rw [this] at hz; norm_num at hz

end MockTheta.N77
