module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic

/-!
# The segment integral `∫₀¹ (1 − t)^{−1/2} t^{−3/2} e^{−b/t} dt`

For `Re b > 0`:

* `integrableOn_segInvExp`: `t ↦ (1 − t)^{−1/2}·t^{−3/2}·e^{−b/t}` is integrable on `(0, 1)`;
* `integral_segInvExp`: `∫₀¹ (1 − t)^{−1/2}·t^{−3/2}·e^{−b/t} dt = e^{−b}·(π/b)^{1/2}`
  (principal root);
* `norm_segInvExp`, `integral_norm_segInvExp`: the norm of the integrand and its integral
  `e^{−Re b}·(π/Re b)^{1/2}`.

The substitution `t = 1/(1 + s²)` turns the integral into `2e^{−b}·∫₀^∞ e^{−bs²} ds`. This is
the integral `∫₁^∞ e^{−bu}(u − 1)^{−1/2} du` (`u = 1/t`) of a termwise Lemma-P4-type evaluation
of segment Eichler integrals.
-/

@[expose] public section

open Complex Set MeasureTheory
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-- The integrand `(1 − t)^{−1/2}·t^{−3/2}·e^{−b/t}`. -/
def segInvExp (b : ℂ) (t : ℝ) : ℂ :=
  ((1 - t : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * (t : ℂ) ^ (-(3 / 2 : ℂ)) * cexp (-(b / t))

/-- The substitution `t = 1/(1 + s²)`. -/
def segInvSub (s : ℝ) : ℝ := 1 / (1 + s ^ 2)

theorem segInvSub_image : segInvSub '' Ioi 0 = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs' : (0 : ℝ) < s := hs
    have h1 : 0 < 1 + s ^ 2 := by positivity
    refine ⟨by unfold segInvSub; positivity, ?_⟩
    unfold segInvSub
    rw [div_lt_one h1]; nlinarith
  · rintro ⟨h0, h1⟩
    refine ⟨Real.sqrt (1 / t - 1), Real.sqrt_pos.2 ?_, ?_⟩
    · rw [sub_pos, lt_div_iff₀ h0]; linarith
    · unfold segInvSub
      rw [Real.sq_sqrt (by rw [sub_nonneg, le_div_iff₀ h0]; linarith)]
      field_simp
      ring

theorem segInvSub_injOn : InjOn segInvSub (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  unfold segInvSub at hxy
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have h2 : 0 < 1 + y ^ 2 := by positivity
  rw [div_eq_div_iff h1.ne' h2.ne', one_mul, one_mul] at hxy
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

theorem segInvSub_deriv (s : ℝ) :
    HasDerivWithinAt segInvSub (-(2 * s) / (1 + s ^ 2) ^ 2) (Ioi 0) s := by
  have h1 : 1 + s ^ 2 ≠ 0 := by positivity
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_pow 2 s).const_add 1)
  have := hd.inv h1
  refine (this.congr_of_eventuallyEq ?_).hasDerivWithinAt |>.congr_deriv ?_
  · exact Filter.Eventually.of_forall fun x ↦ by simp [segInvSub]
  · ring

/-- On `s > 0`: `|t′(s)|·(integrand at t(s)) = 2e^{−b}·e^{−bs²}`. -/
theorem segInvExp_sub (b : ℂ) {s : ℝ} (hs : 0 < s) :
    |(-(2 * s) / (1 + s ^ 2) ^ 2)| • segInvExp b (segInvSub s) =
      2 * cexp (-b) * cexp (-b * (s : ℂ) ^ 2) := by
  set u : ℝ := 1 + s ^ 2 with hu
  have hu0 : 0 < u := by positivity
  have hsu : segInvSub s = 1 / u := rfl
  have h1 : 1 - 1 / u = s ^ 2 / u := by rw [hu]; field_simp; ring
  have hab : |(-(2 * s) / u ^ 2)| = 2 * s / u ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  have hc1 : ((s ^ 2 / u : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt u / s : ℝ) : ℂ) := by
    rw [show -(1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (by positivity)]
    congr 1
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div' _ hu0.le,
      Real.sqrt_sq hs.le, inv_div]
  have hc2 : ((1 / u : ℝ) : ℂ) ^ (-(3 / 2 : ℂ)) = ((u * Real.sqrt u : ℝ) : ℂ) := by
    rw [show -(3 / 2 : ℂ) = ((-(3 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (by positivity)]
    congr 1
    rw [Real.rpow_neg (by positivity), one_div, Real.inv_rpow hu0.le, inv_inv,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
  unfold segInvExp
  rw [hsu, h1, hc1, hc2, hab, Complex.real_smul]
  have he : cexp (-(b / ((1 / u : ℝ) : ℂ))) = cexp (-b) * cexp (-b * (s : ℂ) ^ 2) := by
    rw [← Complex.exp_add]; congr 1
    rw [show ((1 / u : ℝ) : ℂ) = 1 / ((1 : ℂ) + (s : ℂ) ^ 2) by rw [hu]; push_cast; ring]
    field_simp
    ring
  rw [he]
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hu0' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  have hsq' : ((Real.sqrt u : ℝ) : ℂ) * ((Real.sqrt u : ℝ) : ℂ) = (u : ℂ) := by
    exact_mod_cast hsq
  push_cast
  field_simp
  linear_combination hsq'

theorem integrableOn_segInvExp {b : ℂ} (hb : 0 < b.re) :
    IntegrableOn (segInvExp b) (Ioo 0 1) := by
  rw [← segInvSub_image, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun s _ ↦ segInvSub_deriv s) segInvSub_injOn]
  refine (((integrable_cexp_neg_mul_sq hb).const_mul (2 * cexp (-b))).integrableOn).congr_fun
    (fun s hs ↦ (segInvExp_sub b hs).symm) measurableSet_Ioi

/-- `∫₀¹ (1 − t)^{−1/2}·t^{−3/2}·e^{−b/t} dt = e^{−b}·(π/b)^{1/2}` for `Re b > 0`. -/
theorem integral_segInvExp {b : ℂ} (hb : 0 < b.re) :
    ∫ t in Ioo (0 : ℝ) 1, segInvExp b t = cexp (-b) * (π / b) ^ (1 / 2 : ℂ) := by
  rw [← segInvSub_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun s _ ↦ segInvSub_deriv s) segInvSub_injOn,
    setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ segInvExp_sub b hs),
    integral_const_mul, integral_gaussian_complex_Ioi hb]
  ring

theorem segInvExp_ofReal (r : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    segInvExp r t =
      (((1 - t) ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(r / t)) : ℝ) : ℂ) := by
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  unfold segInvExp
  rw [show -(1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
    show -(3 / 2 : ℂ) = ((-(3 / 2) : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow h1, ← ofReal_cpow ht.1.le, ofReal_mul, ofReal_mul, ofReal_exp]
  push_cast
  ring_nf

theorem norm_segInvExp (b : ℂ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖segInvExp b t‖ = (1 - t) ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(b.re / t)) := by
  have h1 : 0 < 1 - t := by linarith [ht.2]
  unfold segInvExp
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos h1, norm_cpow_eq_rpow_re_of_pos ht.1,
    Complex.norm_exp]
  congr 2
  · norm_num
  · norm_num
  · rw [neg_re, div_ofReal_re]

/-- `∫₀¹ ‖(1 − t)^{−1/2}·t^{−3/2}·e^{−b/t}‖ dt = e^{−Re b}·(π/Re b)^{1/2}` for `Re b > 0`. -/
theorem integral_norm_segInvExp {b : ℂ} (hb : 0 < b.re) :
    ∫ t in Ioo (0 : ℝ) 1, ‖segInvExp b t‖ = Real.exp (-b.re) * √(π / b.re) := by
  have h1 := integral_segInvExp (b := (b.re : ℂ)) (by simpa using hb)
  rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ segInvExp_ofReal b.re ht),
    integral_complex_ofReal] at h1
  rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ norm_segInvExp b ht)]
  apply Complex.ofReal_injective
  rw [h1, ofReal_mul, ofReal_exp, ofReal_neg, Real.sqrt_eq_rpow,
    ofReal_cpow (by positivity : 0 ≤ π / b.re)]
  push_cast
  ring_nf

end QSeries.Analytic

end
