module

public import MockTheta.N75AThm199
public import QSeries.Analytic.FalseThetaAnalytic
public import QSeries.Analytic.ThetaOddRoot
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# v193 Theorem 202, part 1: the theta form and the Gaussian integrals

* `n75_dawson`: Dawson's function `F(x) = e^{−x²}∫₀^x e^{s²} ds = x·∫₀¹ e^{−x²(1−u²)} du` (the
  integral along the segment `[0, x]`, `s = xu`);
* `n75_theta_form`: `e^{−τ/24}Ψ(e^{−τ}) = Σ_{n≥0} (e^{−α(n+1/6)²} − e^{−α(n+5/6)²})`,
  `α = 3τ/2` (Rogers' false theta identity over `ℂ`, `QSeries.Analytic.falseTheta_complex`;
  the analytic form of Lemma P200 of v193);
* `n75_gauss_x`: `∫_{w>0} x e^{−α(1+w²)x²} dw = sgn(x)·e^{−αx²}·√π/(2√α)` for real `x ≠ 0`.
-/

@[expose] public section

open Filter Topology Finset Complex MeasureTheory Set
open scoped Real

noncomputable section

namespace MockTheta.N75

/-- Dawson's function, `F(x) = x·∫₀¹ e^{−x²(1−u²)} du`. -/
def n75_dawson (x : ℂ) : ℂ := x * ∫ u in (0 : ℝ)..1, cexp (-(x ^ 2) * (1 - (u : ℂ) ^ 2))

/-- `F(x) = e^{−x²}·∫₀^x e^{s²} ds`, the integral taken along the segment (`s = xu`). -/
lemma n75_dawson_eq (x : ℂ) :
    n75_dawson x = cexp (-(x ^ 2)) * (x * ∫ u in (0 : ℝ)..1, cexp ((x * u) ^ 2)) := by
  rw [n75_dawson, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  rw [← mul_assoc, mul_comm (cexp _) x, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- `(a·z)^s = a^s·z^s` for real `a ≥ 0`. -/
lemma n75_cpow_ofReal_mul {a : ℝ} (ha : 0 ≤ a) (z s : ℂ) :
    ((a : ℂ) * z) ^ s = (a : ℂ) ^ s * z ^ s := by
  rcases ha.lt_or_eq with ha | rfl
  · rcases eq_or_ne z 0 with rfl | hz
    · rcases eq_or_ne s 0 with rfl | hs
      · simp
      · simp [zero_cpow hs]
    refine mul_cpow ?_ s
    rw [arg_ofReal_of_nonneg ha.le, zero_add]
    exact arg_mem_Ioc z
  · rcases eq_or_ne s 0 with rfl | hs
    · simp
    · simp [zero_cpow hs]

lemma n75_tri3_cast (n : ℕ) : ((n * (3 * n + 1) / 2 : ℕ) : ℂ) = (n : ℂ) * (3 * n + 1) / 2 := by
  have h : 2 ∣ n * (3 * n + 1) := by
    rw [show n * (3 * n + 1) = n * (n + 1) + 2 * n ^ 2 by ring]
    exact dvd_add (Nat.even_mul_succ_self n).two_dvd (dvd_mul_right 2 _)
  rw [Nat.cast_div h (by norm_num)]
  push_cast
  ring

/-- **The theta form**: `e^{−τ/24}Ψ(e^{−τ}) = Σ_{n≥0} (e^{−α(n+1/6)²} − e^{−α(n+5/6)²})`,
`α = 3τ/2`, for `Re τ > 0`. -/
theorem n75_theta_form {τ : ℂ} (hτ : 0 < τ.re) :
    HasSum (fun n : ℕ ↦ cexp (-(3 * τ / 2) * ((n : ℂ) + 1 / 6) ^ 2) -
        cexp (-(3 * τ / 2) * ((n : ℂ) + 5 / 6) ^ 2))
      (cexp (-τ / 24) * n75_Psi (cexp (-τ))) := by
  set q := cexp (-τ)
  have hq : ‖q‖ < 1 := by
    rw [Complex.norm_exp, neg_re]; exact Real.exp_lt_one_iff.2 (by linarith)
  obtain ⟨hs, he⟩ := QSeries.Analytic.falseTheta_complex hq
  have hPsi : n75_Psi q = ∑' n : ℕ, q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1)) := by
    rw [← he]; rfl
  rw [hPsi, ← tsum_mul_left]
  refine (hs.mul_left _).hasSum.congr_fun fun n ↦ ?_
  have hpow : ∀ m : ℕ, q ^ m = cexp (-(m * τ)) := fun m ↦ by
    rw [← Complex.exp_nat_mul]; ring_nf
  rw [mul_sub, mul_one, ← pow_add, hpow, hpow, mul_sub, ← Complex.exp_add,
    ← Complex.exp_add, Nat.cast_add, n75_tri3_cast]
  push_cast
  congr 1 <;> congr 1 <;> ring

/-- `(α⁻¹)^{1/2} = (α^{1/2})⁻¹` for `Re α > 0`. -/
lemma n75_inv_sqrt {α : ℂ} (hα : 0 < α.re) : (α⁻¹) ^ (1 / 2 : ℂ) = (α ^ (1 / 2 : ℂ))⁻¹ := by
  rw [inv_cpow]
  intro h
  have := (Complex.arg_eq_pi_iff.1 h).1
  linarith

/-- `∫_{w>0} x·e^{−α(1+w²)x²} dw = sgn(x)·e^{−αx²}·√π/(2√α)` for real `x ≠ 0`, `Re α > 0`. -/
theorem n75_gauss_x {α : ℂ} (hα : 0 < α.re) {x : ℝ} (hx : x ≠ 0) :
    ∫ w in Ioi (0 : ℝ), (x : ℂ) * cexp (-(α * (1 + (w : ℂ) ^ 2)) * (x : ℂ) ^ 2) =
      (if 0 < x then 1 else -1) * cexp (-α * (x : ℂ) ^ 2) *
        ((π : ℂ) ^ (1 / 2 : ℂ) / (2 * α ^ (1 / 2 : ℂ))) := by
  have hx2 : 0 < x ^ 2 := by positivity
  have hb : 0 < (α * (x : ℂ) ^ 2).re := by
    rw [show (x : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) by push_cast; ring, mul_re, ofReal_re, ofReal_im,
      mul_zero, sub_zero]
    positivity
  have e1 : ∀ w : ℝ, (x : ℂ) * cexp (-(α * (1 + (w : ℂ) ^ 2)) * (x : ℂ) ^ 2) =
      (x : ℂ) * cexp (-α * (x : ℂ) ^ 2) * cexp (-(α * (x : ℂ) ^ 2) * (w : ℂ) ^ 2) := by
    intro w
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [e1]
  rw [integral_const_mul, integral_gaussian_complex_Ioi hb]
  have hsplit : (π : ℂ) / (α * (x : ℂ) ^ 2) = ((π / x ^ 2 : ℝ) : ℂ) * α⁻¹ := by
    push_cast
    field_simp
  rw [hsplit, n75_cpow_ofReal_mul (by positivity), n75_inv_sqrt hα]
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hpi : (π : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt π : ℝ) : ℂ) := by
    rw [hhalf, ← ofReal_cpow Real.pi_pos.le, Real.sqrt_eq_rpow]
  have hre : ((π / x ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt π / |x| : ℝ) : ℂ) := by
    rw [hhalf, ← ofReal_cpow (by positivity), Real.div_rpow Real.pi_pos.le hx2.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  rw [hre, hpi]
  have hα0 : α ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    intro h
    rw [h.1, zero_re] at hα
    exact lt_irrefl _ hα
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx
  by_cases hxp : 0 < x
  · simp only [hxp, ite_true, abs_of_pos hxp]
    push_cast
    field_simp
  · have hxn : x < 0 := lt_of_le_of_ne (not_lt.1 hxp) hx
    simp only [hxp, ite_false, abs_of_neg hxn]
    push_cast
    field_simp

end MockTheta.N75
