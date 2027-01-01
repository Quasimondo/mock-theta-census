module

public import MockTheta.N62DThm
public import MockTheta.N21M2
import Mathlib.Tactic

/-!
# The constants of v19 Theorem 8: `P·I(±1/(2b))` from the main terms of Theorem 6

Notation: `Im x > 0`, `t = −2πix`, `b = √x`, `P = n21_P x = 2^{−1/2}e^{π²/(12t) + t/6}/b`
(`N21.n21_m_P`), `A = (π/√3)^{1/2}` (`n62_A`), `S = π²/3 − i·Cl₂(π/3)` (`n62_S`), `S̄ = conj S`.
With the main terms `M_d = n62_dM6 x`, `M_g = n62_gM6 x` of v19 Theorem 6
(`(t/2π)^{1/2}·3^{−1/4}·e^{±iπ/12}·b^{−1}·exp((−5π²/12 ± i·Cl₂(π/3))/t)`), for `0 < arg x ≤ π/3`:

* `n62_f_P_dM6`: `P·M_d = A·e^{−5πi/12}·t^{−1/2}·e^{−S/t}·e^{t/6}`;
* `n62_f_P_gM6`: `P·M_g = −A·e^{5πi/12}·t^{−1/2}·e^{−S̄/t}·e^{t/6}`,

with the principal `t^{−1/2}` (v19 §6.1).
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.N21 MockTheta.N29 MockTheta.N49 MockTheta.N51 MockTheta.N54 MockTheta.V189

/-- `A = (π/√3)^{1/2}`. -/
def n62_A : ℝ := Real.sqrt (π / Real.sqrt 3)

/-- `S = π²/3 − i·Cl₂(π/3)`, the Borel singularity of `Φ`. -/
def n62_S : ℂ := (π : ℂ) ^ 2 / 3 - I * (Cl2 (π / 3) : ℂ)

/-- The main term of the growing half of v19 Theorem 6:
`(t/2π)^{1/2}·3^{−1/4}·e^{−iπ/12}·b^{−1}·exp((−5π²/12 − i·Cl₂(π/3))/t)`. -/
def n62_gM6 (x : ℂ) : ℂ :=
  (-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
    cexp (-(π * I / 12)) * (1 / z9_b x) *
    cexp ((-(5 * (π : ℂ) ^ 2 / 12) - I * (Cl2 (π / 3) : ℂ)) / (-2 * π * I * x))

/-- `(t/2π)^{1/2}·(1/x) = −i·(2π)^{1/2}·t^{−1/2}` for `t = −2πix`, `x ≠ 0`. -/
lemma n62_f_sqrt {x : ℂ} (hx0 : x ≠ 0) :
    (-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) * (1 / x) =
      -I * ((Real.sqrt (2 * π) : ℝ) : ℂ) * (-2 * π * I * x) ^ (-(1 / 2) : ℂ) := by
  have hpi := Real.pi_pos
  set t : ℂ := -2 * π * I * x with ht
  have ht0 : t ≠ 0 := by simp [t, hpi.ne', hx0, I_ne_zero]
  have hr : (0 : ℝ) ≤ 1 / (2 * π) := by positivity
  have e1 : t / (2 * π) = t * ((1 / (2 * π) : ℝ) : ℂ) := by push_cast; ring
  have harg : arg t + arg ((1 / (2 * π) : ℝ) : ℂ) ∈ Set.Ioc (-π) π := by
    rw [arg_ofReal_of_nonneg hr, add_zero]; exact ⟨neg_pi_lt_arg t, arg_le_pi t⟩
  rw [e1, mul_cpow harg]
  have e3 : ((1 / (2 * π) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((1 / Real.sqrt (2 * π) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hr]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
  have e4 : t ^ (-(1 / 2) : ℂ) = t ^ (1 / 2 : ℂ) / t := by
    rw [show (-(1 / 2) : ℂ) = 1 / 2 - 1 by norm_num, cpow_sub _ _ ht0, cpow_one]
  rw [e3, e4]
  have hx : x = t / (-2 * π * I) := by
    rw [ht]; field_simp
  have hs : (Real.sqrt (2 * π) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have hss : ((Real.sqrt (2 * π) : ℝ) : ℂ) ^ 2 = 2 * π := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  rw [hx]
  have hpc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  push_cast
  field_simp
  rw [hss]
  ring_nf

lemma n62_f_three_c : (3 : ℂ) ^ (-(1 / 4 : ℂ)) = ((1 / Real.sqrt (Real.sqrt 3) : ℝ) : ℂ) := by
  rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, show (-(1 / 4 : ℂ)) = ((-(1 / 4) : ℝ) : ℂ) by
    push_cast; ring, ← ofReal_cpow (by norm_num)]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), Real.rpow_neg
    (by norm_num), one_div]
  norm_num

lemma n62_f_three_r : (3 : ℝ) ^ (-(1 / 4) : ℝ) = 1 / Real.sqrt (Real.sqrt 3) := by
  have := n62_f_three_c
  rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, show (-(1 / 4 : ℂ)) = ((-(1 / 4) : ℝ) : ℂ) by
    push_cast; ring, ← ofReal_cpow (by norm_num)] at this
  exact_mod_cast this

/-- `√(2π)·3^{−1/4}/√2 = A`. -/
lemma n62_f_const : Real.sqrt (2 * π) * (1 / Real.sqrt (Real.sqrt 3)) / Real.sqrt 2 = n62_A := by
  have hpi := Real.pi_pos
  rw [n62_A, Real.sqrt_div' _ (Real.sqrt_nonneg 3), Real.sqrt_mul' _ hpi.le]
  have h2 : 0 < Real.sqrt 2 := by positivity
  field_simp

/-- The exponent: `e^{2πi/(48x)}·e^{(−5π²/12 + i·Cl₂)/t} = e^{−S/t}`. -/
lemma n62_f_exp_d {x : ℂ} (hx0 : x ≠ 0) :
    qOf (1 / (48 * x)) * cexp ((-(5 * π ^ 2 / 12 : ℝ) + (Cl2 (π / 3) : ℂ) * I) /
      (-2 * π * I * x)) = cexp (-n62_S / (-2 * π * I * x)) := by
  have hpi := Real.pi_pos
  have hpc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  rw [qOf, ← Complex.exp_add, n62_S]
  congr 1
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma n62_f_exp_g {x : ℂ} (hx0 : x ≠ 0) :
    qOf (1 / (48 * x)) * cexp ((-(5 * (π : ℂ) ^ 2 / 12) - I * (Cl2 (π / 3) : ℂ)) /
      (-2 * π * I * x)) = cexp (-(starRingEnd ℂ n62_S) / (-2 * π * I * x)) := by
  have hpi := Real.pi_pos
  have hpc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  have hS : starRingEnd ℂ n62_S = (π : ℂ) ^ 2 / 3 + I * (Cl2 (π / 3) : ℂ) := by
    rw [n62_S]; simp [map_sub, map_div₀, Complex.conj_ofReal, map_ofNat]
  rw [qOf, ← Complex.exp_add, hS]
  congr 1
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **`P·M_d = A·e^{−5πi/12}·t^{−1/2}·e^{−S/t}·e^{t/6}`** for `Im x > 0`. -/
theorem n62_f_P_dM6 {x : ℂ} (hxi : 0 < x.im) :
    n21_P x * n62_dM6 x = n62_A * cexp (-(5 * π * I / 12)) *
      (-2 * π * I * x) ^ (-(1 / 2) : ℂ) * cexp (-n62_S / (-2 * π * I * x)) *
      cexp ((-2 * π * I * x) / 6) := by
  have hx0 : x ≠ 0 := z9_ne_zero hxi
  have hb := z9_b_ne_zero hxi
  rw [n21_m_P hxi, n62_dM6, n62_f_three_c]
  have hs := n62_f_sqrt hx0
  have hE := n62_f_exp_d hx0
  have hq6 : qOf (-x / 6) = cexp ((-2 * π * I * x) / 6) := by rw [qOf]; congr 1; ring
  have hC := n62_f_const
  have e5 : cexp (-(5 * π * I / 12)) = -I * cexp (π * I / 12) := by
    rw [show -(5 * π * I / 12) = -(π / 2 : ℂ) * I + π * I / 12 by ring, Complex.exp_add]
    congr 1
    rw [show -(π / 2 : ℂ) * I = ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    push_cast; ring
  rw [e5, ← hq6, ← hE, ← hC]
  have h2c : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hsx : (-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) =
      -I * ((Real.sqrt (2 * π) : ℝ) : ℂ) * (-2 * π * I * x) ^ (-(1 / 2) : ℂ) * x := by
    rw [← hs]; field_simp
  have h2 := z9_b_sq hxi
  rw [hsx]
  push_cast
  rw [show (√2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) from rfl]
  field_simp
  try simp only [h2]
  ring

/-- **`P·M_g = −A·e^{5πi/12}·t^{−1/2}·e^{−S̄/t}·e^{t/6}`** for `Im x > 0`. -/
theorem n62_f_P_gM6 {x : ℂ} (hxi : 0 < x.im) :
    n21_P x * n62_gM6 x = -(n62_A * cexp (5 * π * I / 12) *
      (-2 * π * I * x) ^ (-(1 / 2) : ℂ) * cexp (-(starRingEnd ℂ n62_S) / (-2 * π * I * x)) *
      cexp ((-2 * π * I * x) / 6)) := by
  have hx0 : x ≠ 0 := z9_ne_zero hxi
  have hb := z9_b_ne_zero hxi
  rw [n21_m_P hxi, n62_gM6, n62_f_three_r]
  have hs := n62_f_sqrt hx0
  have hE := n62_f_exp_g hx0
  have hq6 : qOf (-x / 6) = cexp ((-2 * π * I * x) / 6) := by rw [qOf]; congr 1; ring
  have hC := n62_f_const
  have e5 : cexp (5 * π * I / 12) = -(-I * cexp (-(π * I / 12))) := by
    rw [show 5 * π * I / 12 = (π / 2 : ℂ) * I + -(π * I / 12) by ring, Complex.exp_add]
    rw [show (π / 2 : ℂ) * I = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast; ring_nf
  rw [e5, ← hq6, ← hE, ← hC]
  have h2c : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hsx : (-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) =
      -I * ((Real.sqrt (2 * π) : ℝ) : ℂ) * (-2 * π * I * x) ^ (-(1 / 2) : ℂ) * x := by
    rw [← hs]; field_simp
  have h2 := z9_b_sq hxi
  rw [hsx]
  push_cast
  rw [show (√2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) from rfl]
  field_simp
  try simp only [h2]
  ring

end MockTheta.N62
