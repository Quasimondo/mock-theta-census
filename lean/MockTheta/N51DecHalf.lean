module

public import MockTheta.N51DecV
import Mathlib.Tactic

/-!
# v19 Theorem 6: the constants at `a = ½`

`W = e^{−2πi/3}` is the root of `W² + W = e^{−πi} = −1` with `Im W < 0`, `w₁ = Log W = −2πi/3`,
and (v19 §4, Result):

* `n51_dh_V0`: `V(w₁) = −5π²/12 + i·Cl₂(π/3)`;
* `n51_dh_pref`: `(1/(2πb))·(2πt(1 + W)/(1 + 2W))^{1/2} = (t/2π)^{1/2}·3^{−1/4}·e^{iπ/12}·b^{−1}`
  for `t = −2πix`, `b = √x`, `x > 0` (principal roots; both sides are `3^{−1/4}e^{−iπ/6}`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N51

open MockTheta.V189

/-- `(r·e^{iθ})^{1/2} = √r·e^{iθ/2}` for `r > 0`, `−π < θ ≤ π` (principal root). -/
lemma n51_dh_sqrt_polar {r θ : ℝ} (hr : 0 < r) (hθ1 : -π < θ) (hθ2 : θ ≤ π) :
    ((r : ℂ) * cexp (θ * I)) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) * cexp ((θ / 2 : ℝ) * I) := by
  rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)),
    log_ofReal_mul hr (Complex.exp_ne_zero _), Complex.log_exp (by simpa using hθ1)
      (by simpa using hθ2), Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, ofReal_exp,
    ← Complex.exp_add]
  congr 1; push_cast; ring

lemma n51_dh_E : cexp ((π / 3 : ℝ) * I) = 1 / 2 + (Real.sqrt 3 / 2 : ℝ) * I := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

/-- `e^{−2πi/3} = −½ − (√3/2)i`. -/
lemma n51_dh_W : cexp (-(2 * π * I / 3)) = -(1 / 2) - (Real.sqrt 3 / 2 : ℝ) * I := by
  have h : -(2 * π * I / 3) = ((π / 3 : ℝ) : ℂ) * I + (-(π * I)) := by push_cast; ring
  rw [h, Complex.exp_add, n51_dh_E, Complex.exp_neg, exp_pi_mul_I]
  ring

lemma n51_dh_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma n51_dh_eq : cexp (-(2 * π * I / 3)) ^ 2 + cexp (-(2 * π * I / 3)) =
    cexp (-(2 * π * I * ((1 / 2 : ℝ) : ℂ))) := by
  rw [n51_dh_W, show -(2 * π * I * ((1 / 2 : ℝ) : ℂ)) = -(π * I) by push_cast; ring,
    Complex.exp_neg, exp_pi_mul_I]
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast n51_dh_sqrt3
  push_cast
  linear_combination (1 / 4 : ℂ) * I ^ 2 * h3 + (3 / 4 : ℂ) * I_sq

lemma n51_dh_im : (cexp (-(2 * π * I / 3))).im < 0 := by
  rw [n51_dh_W]
  simp only [sub_im, neg_im, one_im, div_ofNat_im, im_ofReal_mul, I_im]
  have : 0 < Real.sqrt 3 := by positivity
  norm_num

lemma n51_dh_log : Complex.log (cexp (-(2 * π * I / 3))) = -(2 * π * I / 3) := by
  have hpi := Real.pi_pos
  apply Complex.log_exp <;> simp <;> nlinarith

/-- **`V(w₁) = −5π²/12 + i·Cl₂(π/3)`** at `a = ½`. -/
lemma n51_dh_V0 : n51_dV (1 / 2) (Complex.log (cexp (-(2 * π * I / 3)))) =
    -(5 * π ^ 2 / 12 : ℝ) + (Cl2 (π / 3) : ℂ) * I := by
  have hpi := Real.pi_pos
  rw [n51_dh_log, n51_dV, Complex.exp_neg]
  have hE : -(cexp (2 * π * I / 3))⁻¹ = cexp ((π / 3 : ℝ) * I) := by
    rw [← Complex.exp_neg, ← neg_one_mul, ← exp_pi_mul_I, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hE, Li2c_eq_Li2 (by rw [norm_exp_ofReal_mul_I]) ?_, Li2_exp,
    Cc2_eq (by positivity) (by nlinarith)]
  · push_cast; ring_nf; rw [I_sq]; ring
  · rw [n51_dh_E]; intro h
    have := congrArg Complex.re h
    simp at this

/-- **The prefactor** at `a = ½`. -/
lemma n51_dh_pref {x : ℝ} (hx : 0 < x) :
    1 / (2 * π * (Real.sqrt x : ℂ)) * (2 * π * (-2 * π * I * x) * (1 + cexp (-(2 * π * I / 3))) /
      (1 + 2 * cexp (-(2 * π * I / 3)))) ^ (1 / 2 : ℂ) =
    ((-2 * π * I * x) / (2 * π)) ^ (1 / 2 : ℂ) * (3 : ℂ) ^ (-(1 / 4 : ℂ)) *
      cexp (π * I / 12) / (Real.sqrt x : ℂ) := by
  have hpi := Real.pi_pos
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast n51_dh_sqrt3
  have hs3c : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs3.ne'
  -- the two radicands in polar form
  have hA : 2 * π * (-2 * π * I * x) * (1 + cexp (-(2 * π * I / 3))) /
      (1 + 2 * cexp (-(2 * π * I / 3))) =
      ((4 * π ^ 2 * x / Real.sqrt 3 : ℝ) : ℂ) * cexp ((-(π / 3) : ℝ) * I) := by
    rw [n51_dh_W, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    have h1 : (1 : ℂ) + 2 * (-(1 / 2) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I) =
        -((Real.sqrt 3 : ℝ) : ℂ) * I := by push_cast; ring
    have h2 : (1 : ℂ) + (-(1 / 2) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I) =
        1 / 2 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by ring
    rw [h1, h2, div_eq_iff (mul_ne_zero (neg_ne_zero.2 hs3c) I_ne_zero)]
    push_cast
    field_simp
    ring
  have hB : (-2 * π * I * x) / (2 * π) = ((x : ℝ) : ℂ) * cexp ((-(π / 2) : ℝ) * I) := by
    rw [show ((-(π / 2) : ℝ) : ℂ) * I = -(((π / 2 : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.exp_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    push_cast
    field_simp
    ring_nf
    rw [I_sq]; ring
  rw [hA, hB, n51_dh_sqrt_polar (by positivity) (by linarith) (by linarith),
    n51_dh_sqrt_polar hx (by linarith) (by linarith)]
  -- `3^{−1/4} = 1/√√3` and `√(4π²x/√3) = 2π√x/√√3`
  have h34 : (3 : ℂ) ^ (-(1 / 4 : ℂ)) = ((1 / Real.sqrt (Real.sqrt 3) : ℝ) : ℂ) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, show (-(1 / 4 : ℂ)) = ((-(1 / 4) : ℝ) : ℂ) by
      push_cast; ring, ← ofReal_cpow (by norm_num)]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), Real.rpow_neg
      (by norm_num), one_div]
    norm_num
  have hss : Real.sqrt (4 * π ^ 2 * x / Real.sqrt 3) =
      2 * π * Real.sqrt x / Real.sqrt (Real.sqrt 3) := by
    rw [Real.sqrt_div' _ hs3.le, Real.sqrt_mul' _ hx.le, Real.sqrt_mul' _ (by positivity),
      Real.sqrt_sq_eq_abs, abs_of_pos hpi, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h34, hss]
  have hq : 0 < Real.sqrt (Real.sqrt 3) := Real.sqrt_pos.2 hs3
  have hexp : cexp (((-(π / 2) : ℝ) / 2 : ℝ) * I) * cexp (π * I / 12) =
      cexp (((-(π / 3) : ℝ) / 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  have hxc : ((Real.sqrt x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hsx.ne'
  have hqc : ((Real.sqrt (Real.sqrt 3) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
  rw [← hexp]
  push_cast
  field_simp

end MockTheta.N51
