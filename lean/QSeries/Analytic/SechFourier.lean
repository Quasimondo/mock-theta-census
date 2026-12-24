module

public import QSeries.Analytic.SinhFourier
import Mathlib.Tactic

/-!
# The Fourier transform of `1/cosh`

For `|Im w| < π`,

  `∫_ℝ e^{−iwt}/cosh(πt) dt = 1/cosh(w/2)`   (`integral_cexp_div_cosh`),

from the functional equation of `sinhK` (`sinhK_mul_one_add_exp`) with `a = 1`, `c = ½`: on the
line `Im σ = ½` one has `sinh(πσ) = i cosh(πt)`. Consequences:

* `integral_exp_mul_div_cosh`: `∫_ℝ e^{κt}/cosh(πt) dt = 1/cos(κ/2)` for real `|κ| < π`;
* `integral_Ioi_cosh_div_cosh`: `∫₀^∞ cosh(by)/cosh(cy) dy = (π/(2c))/cos(πb/(2c))` for
  `|b| < c`;
* `integral_cpow_div_cosh`: `½∫_ℝ r^{−½+iτ}/cosh(πτ) dτ = 1/(1 + r)` for `r > 0`.
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Set Filter MeasureTheory
open scoped Real

lemma sinh_pi_mul_add_half_I (t : ℝ) :
    Complex.sinh (π * 1 * ((t : ℂ) + (1 / 2 : ℝ) * I)) = I * Complex.cosh (π * t) := by
  have e : (π : ℂ) * 1 * ((t : ℂ) + (1 / 2 : ℝ) * I) = π * t + π / 2 * I := by push_cast; ring
  rw [e, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  have h1 : Complex.cos (π / 2) = 0 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos, Real.cos_pi_div_two]
    simp
  have h2 : Complex.sin (π / 2) = 1 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_sin, Real.sin_pi_div_two]
    simp
  rw [h1, h2]; ring

lemma cosh_pi_mul_ofReal_ne_zero (t : ℝ) : Complex.cosh (π * t) ≠ 0 := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
  exact_mod_cast (Real.cosh_pos _).ne'

/-- The integrand of `sinhK 1 w ½` is `e^{w/2}/i` times `e^{−iwt}/cosh(πt)`. -/
lemma sinhK_one_half_integrand (w : ℂ) (t : ℝ) :
    cexp (-(I * w * (t + (1 / 2 : ℝ) * I))) / Complex.sinh (π * 1 * (t + (1 / 2 : ℝ) * I)) =
      cexp (w / 2) / I * (cexp (-(I * w * t)) / Complex.cosh (π * t)) := by
  rw [sinh_pi_mul_add_half_I]
  have e : -(I * w * ((t : ℂ) + (1 / 2 : ℝ) * I)) = -(I * w * t) + w / 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [e, Complex.exp_add]
  have := cosh_pi_mul_ofReal_ne_zero t
  field_simp

/-- `t ↦ e^{−iwt}/cosh(πt)` is integrable for `|Im w| < π`. -/
theorem integrable_cexp_div_cosh {w : ℂ} (hw : |w.im| < π) :
    Integrable fun t : ℝ ↦ cexp (-(I * w * t)) / Complex.cosh (π * t) := by
  have h := integrable_sinhK_integrand (a := 1) (w := w) (c := 1 / 2) (by simp) (by norm_num)
    (by simp; norm_num) (by simpa using hw)
  have h2 := h.const_mul (I / cexp (w / 2))
  refine h2.congr (Eventually.of_forall fun t ↦ ?_)
  simp only
  rw [sinhK_one_half_integrand]
  have := Complex.exp_ne_zero (w / 2)
  field_simp

/-- **The Fourier transform of `1/cosh`**: `∫_ℝ e^{−iwt}/cosh(πt) dt = 1/cosh(w/2)` for
`|Im w| < π`. -/
theorem integral_cexp_div_cosh {w : ℂ} (hw : |w.im| < π) :
    ∫ t : ℝ, cexp (-(I * w * t)) / Complex.cosh (π * t) = 1 / Complex.cosh (w / 2) := by
  have hK := sinhK_mul_one_add_exp (a := 1) (w := w) (c := 1 / 2) (by simp) (by norm_num)
    (by simp; norm_num) (by simpa using hw)
  have hK2 : sinhK 1 w (1 / 2) =
      cexp (w / 2) / I * ∫ t : ℝ, cexp (-(I * w * t)) / Complex.cosh (π * t) := by
    rw [sinhK, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simpa using sinhK_one_half_integrand w t
  rw [hK2, div_one, div_one] at hK
  set J := ∫ t : ℝ, cexp (-(I * w * t)) / Complex.cosh (π * t)
  have hE : cexp w = cexp (w / 2) * cexp (w / 2) := by rw [← Complex.exp_add]; ring_nf
  have h1 : 1 + cexp w ≠ 0 := by
    intro h0
    have h0' : cexp (w - π * I) = 1 := by
      rw [Complex.exp_sub, Complex.exp_pi_mul_I]
      rw [show cexp w = -1 by linear_combination h0]; norm_num
    rw [Complex.exp_eq_one_iff] at h0'
    obtain ⟨n, hn⟩ := h0'
    have him : w.im = (2 * n + 1) * π := by
      have := congrArg Complex.im hn
      simp at this
      linarith
    rw [him, abs_mul, abs_of_pos Real.pi_pos] at hw
    have : |(2 * (n : ℝ) + 1)| < 1 := by
      have := Real.pi_pos; nlinarith [abs_nonneg (2 * (n : ℝ) + 1)]
    rw [abs_lt] at this
    have h3 : (-1 : ℝ) < 2 * n + 1 := this.1
    have h4 : (2 * n + 1 : ℝ) < 1 := this.2
    have : (n : ℝ) < 0 := by linarith
    have : (-1 : ℝ) < n := by linarith
    have h5 : n < 0 := by exact_mod_cast ‹(n : ℝ) < 0›
    have h6 : -1 < n := by exact_mod_cast ‹(-1 : ℝ) < n›
    omega
  have hc : Complex.cosh (w / 2) * (2 * cexp (w / 2)) = 1 + cexp w := by
    rw [Complex.cosh, hE]
    have := Complex.exp_ne_zero (w / 2)
    rw [Complex.exp_neg]; field_simp; ring
  have hcosh : Complex.cosh (w / 2) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hc; exact h1 hc.symm
  have he := Complex.exp_ne_zero (w / 2)
  have hJ : J * (1 + cexp w) = 2 * cexp (w / 2) := by
    have := hK
    rw [hE] at this ⊢
    field_simp at this
    linear_combination this + (-2 * cexp (w / 2)) * I_sq
  rw [eq_div_iff hcosh]
  have := hJ
  rw [← hc] at this
  apply mul_right_cancel₀ (mul_ne_zero two_ne_zero he)
  linear_combination this

/-- `t ↦ e^{κt}/cosh(πt)` is integrable for real `|κ| < π`. -/
theorem integrable_exp_mul_div_cosh {κ : ℝ} (hκ : |κ| < π) :
    Integrable fun t : ℝ ↦ Real.exp (κ * t) / Real.cosh (π * t) := by
  have h := (integrable_cexp_div_cosh (w := κ * I) (by simpa using hκ)).re
  refine h.congr (Eventually.of_forall fun t ↦ ?_)
  have e : cexp (-(I * (κ * I) * t)) / Complex.cosh (π * t) =
      ((Real.exp (κ * t) / Real.cosh (π * t) : ℝ) : ℂ) := by
    have : -(I * (κ * I) * t) = ((κ * t : ℝ) : ℂ) := by push_cast; ring_nf; rw [I_sq]; ring
    rw [this]; push_cast; rfl
  simp only
  exact (congrArg Complex.re e).trans (Complex.ofReal_re _)

/-- `∫_ℝ e^{κt}/cosh(πt) dt = 1/cos(κ/2)` for real `|κ| < π`. -/
theorem integral_exp_mul_div_cosh {κ : ℝ} (hκ : |κ| < π) :
    ∫ t : ℝ, Real.exp (κ * t) / Real.cosh (π * t) = 1 / Real.cos (κ / 2) := by
  have h := integral_cexp_div_cosh (w := κ * I) (by simpa using hκ)
  have e : ∀ t : ℝ, cexp (-(I * (κ * I) * t)) / Complex.cosh (π * t) =
      ((Real.exp (κ * t) / Real.cosh (π * t) : ℝ) : ℂ) := by
    intro t
    have : -(I * (κ * I) * t) = ((κ * t : ℝ) : ℂ) := by push_cast; ring_nf; rw [I_sq]; ring
    rw [this]; push_cast; rfl
  simp_rw [e] at h
  rw [integral_complex_ofReal] at h
  have e2 : Complex.cosh (κ * I / 2) = ((Real.cos (κ / 2) : ℝ) : ℂ) := by
    rw [show (κ : ℂ) * I / 2 = ((κ / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.cosh_mul_I]
    push_cast; rfl
  rw [e2] at h
  exact_mod_cast h

/-- `y ↦ e^{by}/cosh(cy)` is integrable for `|b| < c`. -/
theorem integrable_exp_mul_div_cosh_mul {b c : ℝ} (hc : 0 < c) (hb : |b| < c) :
    Integrable fun y : ℝ ↦ Real.exp (b * y) / Real.cosh (c * y) := by
  have hκ : |b * π / c| < π := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hc, div_lt_iff₀ hc]
    exact mul_lt_mul_of_pos_right hb Real.pi_pos |>.trans_le (by rw [mul_comm])
  have h := (integrable_exp_mul_div_cosh hκ).comp_mul_left' (show c / π ≠ 0 by positivity)
  refine h.congr (Eventually.of_forall fun y ↦ ?_)
  simp only
  have hπ := Real.pi_ne_zero
  congr 2 <;> field_simp

/-- `∫_ℝ e^{by}/cosh(cy) dy = (π/c)/cos(πb/(2c))` for `|b| < c`. -/
theorem integral_exp_mul_div_cosh_mul {b c : ℝ} (hc : 0 < c) (hb : |b| < c) :
    ∫ y : ℝ, Real.exp (b * y) / Real.cosh (c * y) = π / c / Real.cos (π * b / (2 * c)) := by
  have hκ : |b * π / c| < π := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hc, div_lt_iff₀ hc]
    exact mul_lt_mul_of_pos_right hb Real.pi_pos |>.trans_le (by rw [mul_comm])
  have h := integral_exp_mul_div_cosh hκ
  have hs := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ Real.exp (b * y) / Real.cosh (c * y)) (π / c)
  have hπ := Real.pi_ne_zero
  have e : ∀ t : ℝ, Real.exp (b * (π / c * t)) / Real.cosh (c * (π / c * t)) =
      Real.exp (b * π / c * t) / Real.cosh (π * t) := by
    intro t; congr 2 <;> field_simp
  simp_rw [e, h] at hs
  rw [abs_of_pos (by positivity : 0 < (π / c)⁻¹), smul_eq_mul] at hs
  have e2 : b * π / c / 2 = π * b / (2 * c) := by ring
  rw [e2] at hs
  rw [div_eq_mul_one_div (π / c), hs, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- `y ↦ cosh(by)/cosh(cy)` is integrable for `|b| < c`. -/
theorem integrable_cosh_mul_div_cosh_mul {b c : ℝ} (hc : 0 < c) (hb : |b| < c) :
    Integrable fun y : ℝ ↦ Real.cosh (b * y) / Real.cosh (c * y) := by
  have h1 := integrable_exp_mul_div_cosh_mul hc hb
  have h2 := integrable_exp_mul_div_cosh_mul (b := -b) hc (by rwa [abs_neg])
  refine ((h1.add h2).div_const 2).congr (Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.add_apply]
  rw [Real.cosh_eq (b * y)]
  ring_nf

/-- `∫₀^∞ cosh(by)/cosh(cy) dy = (π/(2c))/cos(πb/(2c))` for `|b| < c`. -/
theorem integral_Ioi_cosh_div_cosh {b c : ℝ} (hc : 0 < c) (hb : |b| < c) :
    ∫ y in Ioi (0 : ℝ), Real.cosh (b * y) / Real.cosh (c * y) =
      π / (2 * c) / Real.cos (π * b / (2 * c)) := by
  have h1 := integral_exp_mul_div_cosh_mul hc hb
  have h2 := integral_exp_mul_div_cosh_mul (b := -b) hc (by rwa [abs_neg])
  have hfull : ∫ y : ℝ, Real.cosh (b * y) / Real.cosh (c * y) =
      π / c / Real.cos (π * b / (2 * c)) := by
    have e : (fun y : ℝ ↦ Real.cosh (b * y) / Real.cosh (c * y)) = fun y ↦
        (Real.exp (b * y) / Real.cosh (c * y) + Real.exp (-b * y) / Real.cosh (c * y)) / 2 := by
      funext y; simp only [Real.cosh_eq, neg_mul]; ring
    rw [e, integral_div, integral_add (integrable_exp_mul_div_cosh_mul hc hb)
      (integrable_exp_mul_div_cosh_mul (b := -b) hc (by rwa [abs_neg])), h1, h2]
    rw [show π * -b / (2 * c) = -(π * b / (2 * c)) by ring, Real.cos_neg]
    ring
  have habs := integral_comp_abs (f := fun y : ℝ ↦ Real.cosh (b * y) / Real.cosh (c * y))
  have e : (fun y : ℝ ↦ Real.cosh (b * |y|) / Real.cosh (c * |y|)) =
      fun y ↦ Real.cosh (b * y) / Real.cosh (c * y) := by
    funext y
    rcases abs_choice y with h | h <;> rw [h]
    simp only [mul_neg, Real.cosh_neg]
  rw [e, hfull] at habs
  rw [show π / (2 * c) / Real.cos (π * b / (2 * c)) = π / c / Real.cos (π * b / (2 * c)) / 2 by
    ring]
  linarith

/-- `½∫_ℝ r^{−½+iτ}/cosh(πτ) dτ = 1/(1 + r)` for `r > 0`. -/
theorem integral_cpow_div_cosh {r : ℝ} (hr : 0 < r) :
    (1 / 2 : ℂ) * ∫ τ : ℝ, (r : ℂ) ^ (-(1 / 2 : ℂ) + I * τ) / Complex.cosh (π * τ) =
      1 / (1 + r) := by
  set L := Real.log r
  have hw : |((-L : ℝ) : ℂ).im| < π := by simpa using Real.pi_pos
  have h := integral_cexp_div_cosh hw
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e : ∀ τ : ℝ, (r : ℂ) ^ (-(1 / 2 : ℂ) + I * τ) / Complex.cosh (π * τ) =
      cexp (-(L / 2 : ℝ)) * (cexp (-(I * ((-L : ℝ) : ℂ) * τ)) / Complex.cosh (π * τ)) := by
    intro τ
    rw [Complex.cpow_def_of_ne_zero hr0, ← Complex.ofReal_log hr.le]
    rw [mul_div_assoc', ← Complex.exp_add]
    congr 2
    push_cast; ring
  simp_rw [e]
  rw [integral_const_mul, h]
  have hs : Real.exp (L / 2) ^ 2 = r := by
    rw [← Real.exp_nat_mul]; push_cast
    rw [show (2 : ℝ) * (L / 2) = L by ring, Real.exp_log hr]
  have hc : Complex.cosh (((-L : ℝ) : ℂ) / 2) =
      ((Real.exp (L / 2) + Real.exp (-(L / 2))) / 2 : ℝ) := by
    rw [show ((-L : ℝ) : ℂ) / 2 = ((-(L / 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cosh,
      Real.cosh_neg, Real.cosh_eq]
  rw [hc, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← hs, Real.exp_neg]
  have hE := Real.exp_pos (L / 2)
  have : (Real.exp (L / 2) : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  have h2 : (Real.exp (L / 2) : ℂ) ^ 2 + 1 ≠ 0 := by
    have : (0 : ℝ) < Real.exp (L / 2) ^ 2 + 1 := by positivity
    exact_mod_cast this.ne'
  push_cast
  field_simp
  ring

end QSeries.Analytic
