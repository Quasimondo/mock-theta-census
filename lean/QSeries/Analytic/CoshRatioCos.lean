module

public import QSeries.Analytic.SechFourier
import Mathlib.Tactic

/-!
# The cosine transform of `cosh y/cosh 2y`

For real `x`,

  `∫₀^∞ cos(xy)·cosh(y)/cosh(2y) dy = (π/(2√2))·cosh(πx/4)/cosh(πx/2)`
  (`integral_Ioi_cos_mul_cosh_div_cosh_two`).

Proof: `cos(xy)·cosh(y)` is a sum of four exponentials; after `y = πt/2` each is a Fourier
integral of `1/cosh(πt)` at a frequency `w` with `|Im w| = π/2`
(`QSeries.Analytic.integral_cexp_div_cosh`), and
`1/cosh(A + iπ/4) + 1/cosh(A − iπ/4) = 2√2·cosh A/cosh 2A`.

* `integrable_cexp_mul_cosh_div_cosh_two`, `integral_cexp_mul_cosh_div_cosh_two`: the full-line
  integral `∫_ℝ e^{−ixy}·cosh(y)/cosh(2y) dy = (π/√2)·cosh(πx/4)/cosh(πx/2)`;
* `integrableOn_cos_mul_cosh_div_cosh_two`: the integrand of the half-line integral is integrable.
-/

@[expose] public section

open Complex Set Filter MeasureTheory
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-- `cexp(σ y)/cosh(2y)` as a rescaled Fourier integrand of `1/cosh(πt)`. -/
lemma cexp_div_cosh_two_eq (σ : ℂ) (y : ℝ) :
    cexp (σ * y) / Complex.cosh (2 * y) =
      (fun t : ℝ ↦ cexp (-(I * (I * σ * π / 2) * t)) / Complex.cosh (π * t)) (2 / π * y) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only
  push_cast
  congr 2
  · field_simp; ring_nf; rw [I_sq]; ring
  · field_simp

lemma im_I_mul_pm (x : ℝ) (s : ℝ) : (I * ((-I * x + s : ℂ)) * π / 2).im = s * π / 2 := by
  simp [mul_comm]

lemma integrable_cexp_div_cosh_two (x : ℝ) {s : ℝ} (hs : |s| < 2) :
    Integrable fun y : ℝ ↦ cexp ((-I * x + s) * y) / Complex.cosh (2 * y) := by
  have hw : |(I * (-I * x + s : ℂ) * π / 2).im| < π := by
    rw [im_I_mul_pm, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
    nlinarith [Real.pi_pos]
  have h := (integrable_cexp_div_cosh hw).comp_mul_left' (R := 2 / π)
    (div_ne_zero two_ne_zero Real.pi_ne_zero)
  refine h.congr (Eventually.of_forall fun y ↦ ?_)
  exact (cexp_div_cosh_two_eq _ y).symm

lemma integral_cexp_div_cosh_two (x : ℝ) {s : ℝ} (hs : |s| < 2) :
    ∫ y : ℝ, cexp ((-I * x + s) * y) / Complex.cosh (2 * y) =
      π / 2 * (1 / Complex.cosh ((I * (-I * x + s : ℂ) * π / 2) / 2)) := by
  have hw : |(I * (-I * x + s : ℂ) * π / 2).im| < π := by
    rw [im_I_mul_pm, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
    nlinarith [Real.pi_pos]
  simp only [cexp_div_cosh_two_eq]
  rw [Measure.integral_comp_mul_left
    (fun t : ℝ ↦ cexp (-(I * (I * (-I * x + s : ℂ) * π / 2) * t)) / Complex.cosh (π * t)),
    integral_cexp_div_cosh hw, inv_div, abs_of_pos (by positivity), Complex.real_smul]
  push_cast; ring

/-- `1/cosh(A + iπ/4) + 1/cosh(A − iπ/4) = 2√2·cosh A/cosh 2A`. -/
lemma inv_cosh_add_inv_cosh_quarter (A : ℝ) :
    1 / Complex.cosh (A + π / 4 * I) + 1 / Complex.cosh (A - π / 4 * I) =
      2 * (√2 : ℝ) * (Real.cosh A : ℂ) / (Real.cosh (2 * A) : ℂ) := by
  have hc : Complex.cosh (A + π / 4 * I) = (√2 / 2 : ℝ) * (Real.cosh A + Real.sinh A * I) := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      show (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos, ← ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four, ← ofReal_cosh, ← ofReal_sinh]
    ring
  have hd : Complex.cosh (A - π / 4 * I) = (√2 / 2 : ℝ) * (Real.cosh A - Real.sinh A * I) := by
    rw [Complex.cosh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I,
      show (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos, ← ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four, ← ofReal_cosh, ← ofReal_sinh]
    ring
  have h2 : Real.cosh (2 * A) = Real.cosh A ^ 2 + Real.sinh A ^ 2 := by
    rw [Real.cosh_two_mul]
  have hprod : ((Real.cosh A : ℂ) + Real.sinh A * I) * ((Real.cosh A : ℂ) - Real.sinh A * I) =
      (Real.cosh (2 * A) : ℂ) := by
    rw [h2]; push_cast; ring_nf; rw [I_sq]; ring
  have hC : (Real.cosh (2 * A) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  have h1 : ((Real.cosh A : ℂ) + Real.sinh A * I) ≠ 0 := by
    intro h; apply hC; rw [← hprod, h, zero_mul]
  have h3 : ((Real.cosh A : ℂ) - Real.sinh A * I) ≠ 0 := by
    intro h; apply hC; rw [← hprod, h, mul_zero]
  have hk : (((√2 / 2 : ℝ) : ℂ))⁻¹ = ((√2 : ℝ) : ℂ) := by
    rw [← ofReal_inv]
    congr 1
    have hs0 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
    rw [inv_div, div_eq_iff hs0, Real.mul_self_sqrt (by norm_num)]
  rw [hc, hd, ← hprod, one_div, one_div, mul_inv, mul_inv, hk, ← mul_add, inv_add_inv h1 h3]
  ring

lemma integrable_cexp_mul_cosh_div_cosh_two (x : ℝ) :
    Integrable fun y : ℝ ↦ cexp (-I * x * y) * (Complex.cosh y / Complex.cosh (2 * y)) := by
  have h1 := integrable_cexp_div_cosh_two x (s := 1) (by norm_num)
  have h2 := integrable_cexp_div_cosh_two x (s := -1) (by norm_num)
  refine ((h1.add h2).const_mul (1 / 2)).congr (Eventually.of_forall fun y ↦ ?_)
  simp only [Complex.cosh, Pi.add_apply]
  push_cast
  rw [show ((-I * x + 1) * y : ℂ) = -I * x * y + y by ring,
    show ((-I * x + -1) * y : ℂ) = -I * x * y + -y by ring, Complex.exp_add, Complex.exp_add]
  ring

/-- `∫_ℝ e^{−ixy}·cosh(y)/cosh(2y) dy = (π/√2)·cosh(πx/4)/cosh(πx/2)`. -/
theorem integral_cexp_mul_cosh_div_cosh_two (x : ℝ) :
    ∫ y : ℝ, cexp (-I * x * y) * (Complex.cosh y / Complex.cosh (2 * y)) =
      π / (√2 : ℝ) * (Real.cosh (π * x / 4) : ℂ) / (Real.cosh (π * x / 2) : ℂ) := by
  have h1 := integrable_cexp_div_cosh_two x (s := 1) (by norm_num)
  have h2 := integrable_cexp_div_cosh_two x (s := -1) (by norm_num)
  have e : ∀ y : ℝ, cexp (-I * x * y) * (Complex.cosh y / Complex.cosh (2 * y)) =
      1 / 2 * (cexp ((-I * x + (1 : ℝ)) * y) / Complex.cosh (2 * y) +
        cexp ((-I * x + (-1 : ℝ)) * y) / Complex.cosh (2 * y)) := by
    intro y
    simp only [Complex.cosh]
    push_cast
    rw [show ((-I * x + 1) * y : ℂ) = -I * x * y + y by ring,
      show ((-I * x + -1) * y : ℂ) = -I * x * y + -y by ring, Complex.exp_add, Complex.exp_add]
    ring
  simp only [e]
  rw [integral_const_mul, integral_add h1 h2, integral_cexp_div_cosh_two x (by norm_num),
    integral_cexp_div_cosh_two x (by norm_num)]
  have ea : (I * (-I * x + ((1 : ℝ) : ℂ)) * π / 2) / 2 = ((π * x / 4 : ℝ) : ℂ) + π / 4 * I := by
    push_cast; ring_nf; rw [I_sq]; ring
  have eb : (I * (-I * x + ((-1 : ℝ) : ℂ)) * π / 2) / 2 = ((π * x / 4 : ℝ) : ℂ) - π / 4 * I := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [ea, eb, ← mul_add, inv_cosh_add_inv_cosh_quarter,
    show 2 * (π * x / 4) = π * x / 2 by ring]
  have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have hC : (Real.cosh (π * x / 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  field_simp
  linear_combination ((Real.cosh (π * x / 4) : ℂ)) * hs

lemma cexp_mul_cosh_div_cosh_two_eq (x y : ℝ) :
    cexp (-I * x * y) * (Complex.cosh y / Complex.cosh (2 * y)) =
      ((Real.cos (x * y) * (Real.cosh y / Real.cosh (2 * y)) : ℝ) : ℂ) +
        ((-Real.sin (x * y) * (Real.cosh y / Real.cosh (2 * y)) : ℝ) : ℂ) * I := by
  rw [show -I * (x : ℂ) * y = ((-(x * y) : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

lemma integrableOn_cos_mul_cosh_div_cosh_two (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.cos (x * y) * (Real.cosh y / Real.cosh (2 * y))) (Ioi 0) := by
  have h := (integrable_cexp_mul_cosh_div_cosh_two x).re.integrableOn (s := Ioi 0)
  refine h.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  simp only [RCLike.re_to_complex]
  rw [cexp_mul_cosh_div_cosh_two_eq, add_re, re_ofReal_mul, ofReal_re]
  simp

/-- `∫₀^∞ cos(xy)·cosh(y)/cosh(2y) dy = (π/(2√2))·cosh(πx/4)/cosh(πx/2)`. -/
theorem integral_Ioi_cos_mul_cosh_div_cosh_two (x : ℝ) :
    ∫ y in Ioi (0 : ℝ), Real.cos (x * y) * (Real.cosh y / Real.cosh (2 * y)) =
      π / (2 * √2) * Real.cosh (π * x / 4) / Real.cosh (π * x / 2) := by
  have hi := integrable_cexp_mul_cosh_div_cosh_two x
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := 0) (μ := volume)
    hi.integrableOn hi.integrableOn
  have hneg := integral_comp_neg_Ioi 0
    (fun y : ℝ ↦ cexp (-I * x * y) * (Complex.cosh y / Complex.cosh (2 * y)))
  rw [neg_zero] at hneg
  have hfull := integral_cexp_mul_cosh_div_cosh_two x
  rw [← hsplit, ← hneg] at hfull
  have hi2 : IntegrableOn (fun y : ℝ ↦ cexp (-I * x * ((-y : ℝ) : ℂ)) *
      (Complex.cosh ((-y : ℝ) : ℂ) / Complex.cosh (2 * ((-y : ℝ) : ℂ)))) (Ioi 0) :=
    (hi.comp_neg).integrableOn
  rw [← integral_add hi2 hi.integrableOn] at hfull
  have e : ∀ y : ℝ, cexp (-I * x * ((-y : ℝ) : ℂ)) *
      (Complex.cosh ((-y : ℝ) : ℂ) / Complex.cosh (2 * ((-y : ℝ) : ℂ))) +
      cexp (-I * x * y) * (Complex.cosh y / Complex.cosh (2 * y)) =
      ((2 * (Real.cos (x * y) * (Real.cosh y / Real.cosh (2 * y))) : ℝ) : ℂ) := by
    intro y
    rw [cexp_mul_cosh_div_cosh_two_eq, cexp_mul_cosh_div_cosh_two_eq]
    simp only [neg_mul, mul_neg, Real.cos_neg, Real.sin_neg, Real.cosh_neg]
    push_cast
    ring
  rw [integral_congr_ae (Eventually.of_forall e)] at hfull
  rw [integral_complex_ofReal, integral_const_mul] at hfull
  have hfull' : 2 * ∫ y in Ioi (0 : ℝ), Real.cos (x * y) * (Real.cosh y / Real.cosh (2 * y)) =
      π / √2 * Real.cosh (π * x / 4) / Real.cosh (π * x / 2) := by
    exact_mod_cast hfull
  rw [show π / (2 * √2) * Real.cosh (π * x / 4) / Real.cosh (π * x / 2) =
    (π / √2 * Real.cosh (π * x / 4) / Real.cosh (π * x / 2)) / 2 by ring, ← hfull']
  ring

end QSeries.Analytic
