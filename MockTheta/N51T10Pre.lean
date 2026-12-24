module

public import MockTheta.N43J
public import MockTheta.Clausen
import Mathlib.Tactic

/-!
# The leading terms of the state integrals at `z = −1` and real `x`, times `P`

Notation of v19 §3 and v20 §3: for real `x > 0`, `t = −2πix`, `b = √x`, `Cl = Cl₂(π/3)`,

* `n51_Mg x = (t/2π)^{1/2}·3^{−1/4}·e^{−iπ/12}·b^{−1}·exp((−5π²/12 − i·Cl)/t)` (growing),
* `n51_Md x = (t/2π)^{1/2}·3^{−1/4}·e^{+iπ/12}·b^{−1}·exp((−5π²/12 + i·Cl)/t)` (decaying),
* `n51_Lead x = 3^{−1/4}·(1/(2x))^{1/2}·e^{Cl/(2πx)}·e^{i(2π/3 − π/(6x))}`, the leading term
  of Theorem 10 of v20 at `x = 1/X`.

`n51_PMg`: `P·Mg = −Lead·e^{t/6}`; `n51_PMd`: `P·Md = −Lead·e^{t/6}·e^{iπ/6}·e^{2i·Cl/t}`,
`P = n33_P x`; `n51_norm_exp_two_Cl`: `|e^{2i·Cl/t}| = e^{−Cl/(πx)}`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N51

open MockTheta.N33 MockTheta.N29 QSeries.Modular

/-- `t = −2πix`. -/
def n51_t (x : ℝ) : ℂ := -2 * π * I * x

/-- `Cl₂(π/3)`. -/
def n51_Cl : ℝ := MockTheta.V189.Cl2 (π / 3)

/-- The growing leading term `(t/2π)^{1/2}·3^{−1/4}·e^{−iπ/12}·b^{−1}·e^{(−5π²/12 − i·Cl)/t}`. -/
def n51_Mg (x : ℝ) : ℂ :=
  (n51_t x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) * cexp (-(π * I / 12)) /
    (Real.sqrt x : ℂ) * cexp ((-(5 * π ^ 2 / 12) - n51_Cl * I) / n51_t x)

/-- The decaying leading term `(t/2π)^{1/2}·3^{−1/4}·e^{iπ/12}·b^{−1}·e^{(−5π²/12 + i·Cl)/t}`. -/
def n51_Md (x : ℝ) : ℂ :=
  (n51_t x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) * cexp (π * I / 12) /
    (Real.sqrt x : ℂ) * cexp ((-(5 * π ^ 2 / 12) + n51_Cl * I) / n51_t x)

/-- The leading term of Theorem 10: `3^{−1/4}(1/(2x))^{1/2}e^{Cl/(2πx)}e^{i(2π/3 − π/(6x))}`. -/
def n51_Lead (x : ℝ) : ℂ :=
  (((3 : ℝ) ^ (-(1 / 4) : ℝ) * Real.sqrt (1 / (2 * x)) * Real.exp (n51_Cl / (2 * π * x)) : ℝ) :
    ℂ) * cexp (I * (2 * π / 3 - π / (6 * x)))

lemma n51_sqrt_t {x : ℝ} (hx : 0 < x) :
    (n51_t x / (2 * π)) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) * cexp (-(π * I / 4)) := by
  have hpi := Real.pi_pos
  have e : n51_t x / (2 * π) = (x : ℂ) * (-I) := by
    rw [n51_t]; field_simp
  have hne : (x : ℂ) * (-I) ≠ 0 := mul_ne_zero (by exact_mod_cast hx.ne') (by simp)
  rw [e, cpow_def_of_ne_zero hne, log_ofReal_mul hx (by simp), log_neg_I]
  rw [show ((Real.log x : ℂ) + -(π / 2) * I) * (1 / 2) = ((Real.log x / 2 : ℝ) : ℂ) +
    -(π * I / 4) by push_cast; ring, Complex.exp_add, ← ofReal_exp]
  congr 2
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]; ring_nf

lemma n51_norm_Lead (x : ℝ) : ‖n51_Lead x‖ =
    (3 : ℝ) ^ (-(1 / 4) : ℝ) * Real.sqrt (1 / (2 * x)) * Real.exp (n51_Cl / (2 * π * x)) := by
  rw [n51_Lead, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show I * ((2 * π / 3 - π / (6 * x) : ℂ)) = (((2 * π / 3 - π / (6 * x)) : ℝ) : ℂ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I, mul_one]

/-- `P·Mg = −Lead·e^{t/6}` at real `x > 0`. -/
theorem n51_PMg {x : ℝ} (hx : 0 < x) :
    n33_P x * n51_Mg x = -n51_Lead x * cexp (n51_t x / 6) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hs2 : (Real.sqrt x : ℂ) ^ 2 = x := by
    rw [← ofReal_pow, Real.sq_sqrt hx.le]
  have hb := n29_b_real hx
  have hsq12 : Real.sqrt (1 / (2 * x)) = 1 / (Real.sqrt 2 * Real.sqrt x) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_mul (by norm_num)]
  rw [n33_P, n51_Mg, n51_Lead, hb, n51_sqrt_t hx, hsq12, qOf, qOf]
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hs0 : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h20 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < Real.sqrt 2).ne'
  have hpi0 : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hneg : (-1 : ℂ) = cexp (-(π * I)) := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  push_cast
  have key : cexp (2 * π * I * (-x / 6)) * cexp (2 * π * I * (1 / (48 * x))) *
      cexp (-(π * I / 4)) * cexp (-(π * I / 12)) *
      cexp ((-(5 * π ^ 2 / 12) - n51_Cl * I) / n51_t x) =
      cexp (-(π * I)) * cexp (n51_Cl / (2 * π * x)) * cexp (I * (2 * π / 3 - π / (6 * x))) *
      cexp (n51_t x / 6) := by
    simp only [← Complex.exp_add]
    congr 1
    rw [n51_t]
    field_simp
    ring_nf
    rw [I_sq]; ring
  have e2 : (Real.sqrt x : ℂ) / ((Real.sqrt 2 : ℂ) * Real.sqrt x * Real.sqrt x) =
      1 / ((Real.sqrt 2 : ℂ) * Real.sqrt x) := by field_simp
  calc cexp (2 * π * I * (-x / 6)) * cexp (2 * π * I * (1 / (48 * x))) /
        ((Real.sqrt 2 : ℂ) * Real.sqrt x) *
        ((Real.sqrt x : ℂ) * cexp (-(π * I / 4)) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
          cexp (-(π * I / 12)) / Real.sqrt x *
          cexp ((-(5 * π ^ 2 / 12) - n51_Cl * I) / n51_t x))
      = ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) * (1 / ((Real.sqrt 2 : ℂ) * Real.sqrt x)) *
        (cexp (2 * π * I * (-x / 6)) * cexp (2 * π * I * (1 / (48 * x))) *
        cexp (-(π * I / 4)) * cexp (-(π * I / 12)) *
        cexp ((-(5 * π ^ 2 / 12) - n51_Cl * I) / n51_t x)) := by
          field_simp
    _ = _ := by rw [key, ← hneg]; ring

lemma n51_Md_eq (x : ℝ) :
    n51_Md x = n51_Mg x * cexp (π * I / 6) * cexp (2 * n51_Cl * I / n51_t x) := by
  rw [n51_Md, n51_Mg]
  have : cexp (π * I / 12) * cexp ((-(5 * π ^ 2 / 12) + n51_Cl * I) / n51_t x) =
      cexp (-(π * I / 12)) * cexp ((-(5 * π ^ 2 / 12) - n51_Cl * I) / n51_t x) *
        cexp (π * I / 6) * cexp (2 * n51_Cl * I / n51_t x) := by
    simp only [← Complex.exp_add]; congr 1; ring
  calc _ = (n51_t x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) /
        (Real.sqrt x : ℂ) * (cexp (π * I / 12) *
          cexp ((-(5 * π ^ 2 / 12) + n51_Cl * I) / n51_t x)) := by ring
    _ = _ := by rw [this]; ring

/-- `P·Md = −Lead·e^{t/6}·e^{iπ/6}·e^{2i·Cl/t}` at real `x > 0`. -/
theorem n51_PMd {x : ℝ} (hx : 0 < x) :
    n33_P x * n51_Md x =
      -n51_Lead x * cexp (n51_t x / 6) * cexp (π * I / 6) * cexp (2 * n51_Cl * I / n51_t x) := by
  rw [n51_Md_eq, ← n51_PMg hx]; ring

lemma n51_norm_exp_two_Cl (x : ℝ) :
    ‖cexp (2 * n51_Cl * I / n51_t x)‖ = Real.exp (-(n51_Cl / (π * x))) := by
  have hpi := Real.pi_pos
  rw [Complex.norm_exp]
  congr 1
  have : 2 * (n51_Cl : ℂ) * I / n51_t x = ((-(n51_Cl / (π * x))) : ℝ) := by
    rw [n51_t]; push_cast; field_simp
  rw [this, ofReal_re]

lemma n51_norm_exp_t6 (x : ℝ) : ‖cexp (n51_t x / 6)‖ = 1 := by
  rw [Complex.norm_exp, n51_t]; simp

end MockTheta.N51
