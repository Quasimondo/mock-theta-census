module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# The Laplace transform of `y^{−3/2}·e^{−A/y}`

For `A, B > 0`:

  `∫₀^∞ y^{−3/2}·e^{−A/y − By} dy = √(π/A)·e^{−2√(AB)}`   (`integral_rpow_exp_inv_add`).

Proof: after `y = e^t` put `u = √B e^{t/2} − √A e^{−t/2}`, `v = √B e^{t/2} + √A e^{−t/2}`, so that
`u² = Be^t + Ae^{−t} − 2√(AB)`, `v² = … + 2√(AB)`, `u' = v/2`, `v' = u/2`. With
`E(T) = ∫₀^T e^{−x²} dx` the derivatives of `E∘u`, `E∘v` are `e^{−u²}v/2 ≥ 0` and `e^{−v²}u/2`;
`E∘u` runs from `−√π/2` to `√π/2` and `E∘v` from `√π/2` to `√π/2`, and the integrand is
`e^{−2√(AB)}·(E∘u)' − e^{2√(AB)}·(E∘v)'` divided by `√A`.
-/

@[expose] public section

namespace QSeries.Analytic

open Real Set Filter Topology MeasureTheory

noncomputable section

/-- `E(T) = ∫₀^T e^{−x²} dx`. -/
def gaussPrim (T : ℝ) : ℝ := ∫ x in (0 : ℝ)..T, exp (-x ^ 2)

lemma hasDerivAt_gaussPrim (T : ℝ) : HasDerivAt gaussPrim (exp (-T ^ 2)) T := by
  have hc : Continuous fun x : ℝ ↦ exp (-x ^ 2) := by fun_prop
  exact (hc.integral_hasStrictDerivAt 0 T).hasDerivAt

lemma integrable_exp_neg_sq : Integrable fun x : ℝ ↦ exp (-x ^ 2) := by
  simpa using integrable_exp_neg_mul_sq (b := 1) one_pos

lemma integral_Ioi_exp_neg_sq : ∫ x in Ioi (0 : ℝ), exp (-x ^ 2) = √π / 2 := by
  simpa using integral_gaussian_Ioi 1

lemma tendsto_gaussPrim_atTop : Tendsto gaussPrim atTop (𝓝 (√π / 2)) := by
  rw [← integral_Ioi_exp_neg_sq]
  exact intervalIntegral_tendsto_integral_Ioi 0 integrable_exp_neg_sq.integrableOn tendsto_id

lemma tendsto_gaussPrim_atBot : Tendsto gaussPrim atBot (𝓝 (-(√π / 2))) := by
  have hI : ∫ x in Iic (0 : ℝ), exp (-x ^ 2) = √π / 2 := by
    have h := integral_comp_neg_Iic 0 (fun x : ℝ ↦ exp (-x ^ 2))
    simp only [neg_sq, neg_zero] at h
    rw [h, integral_Ioi_exp_neg_sq]
  have h := intervalIntegral_tendsto_integral_Iic (f := fun x : ℝ ↦ exp (-x ^ 2)) 0
    integrable_exp_neg_sq.integrableOn tendsto_id
  rw [hI] at h
  have e : ∀ T, gaussPrim T = -∫ x in T..(0 : ℝ), exp (-x ^ 2) := fun T ↦ by
    rw [gaussPrim, intervalIntegral.integral_symm]
  exact h.neg.congr fun T ↦ (e T).symm

variable {A B : ℝ}

/-- `u(t) = √B e^{t/2} − √A e^{−t/2}`. -/
def lapU (A B t : ℝ) : ℝ := √B * exp (t / 2) - √A * exp (-t / 2)

/-- `v(t) = √B e^{t/2} + √A e^{−t/2}`. -/
def lapV (A B t : ℝ) : ℝ := √B * exp (t / 2) + √A * exp (-t / 2)

lemma hasDerivAt_lapU (A B t : ℝ) : HasDerivAt (lapU A B) (lapV A B t / 2) t := by
  have h1 := ((hasDerivAt_id' t).div_const 2).exp.const_mul √B
  have h2 := (((hasDerivAt_id' t).neg).div_const 2).exp.const_mul √A
  convert h1.sub h2 using 1
  · ext s; simp [lapU, neg_div]
  · simp only [lapV, Pi.neg_apply]; ring

lemma hasDerivAt_lapV (A B t : ℝ) : HasDerivAt (lapV A B) (lapU A B t / 2) t := by
  have h1 := ((hasDerivAt_id' t).div_const 2).exp.const_mul √B
  have h2 := (((hasDerivAt_id' t).neg).div_const 2).exp.const_mul √A
  convert h1.add h2 using 1
  · ext s; simp [lapV, neg_div]
  · simp only [lapU, Pi.neg_apply]; ring

lemma exp_half_sq (t : ℝ) : exp (t / 2) ^ 2 = exp t := by
  rw [← exp_nat_mul]; congr 1; push_cast; ring

lemma exp_half_mul (t : ℝ) : exp (t / 2) * exp (-t / 2) = 1 := by
  rw [← exp_add]; simp [neg_div]

lemma exp_neg_half_sq (t : ℝ) : exp (-t / 2) ^ 2 = exp (-t) := by
  rw [← exp_nat_mul]; congr 1; push_cast; ring

lemma lapU_sq (hA : 0 ≤ A) (hB : 0 ≤ B) (t : ℝ) :
    lapU A B t ^ 2 = B * exp t + A * exp (-t) - 2 * √(A * B) := by
  rw [lapU, Real.sqrt_mul hA]
  have h1 := exp_half_sq t
  have h2 := exp_half_mul t
  have h3 := exp_neg_half_sq t
  have hA2 := Real.sq_sqrt hA
  have hB2 := Real.sq_sqrt hB
  linear_combination (√B ^ 2) * h1 + (√A ^ 2) * h3 - 2 * √A * √B * h2 + exp t * hB2 +
    exp (-t) * hA2

lemma lapV_sq (hA : 0 ≤ A) (hB : 0 ≤ B) (t : ℝ) :
    lapV A B t ^ 2 = B * exp t + A * exp (-t) + 2 * √(A * B) := by
  rw [lapV, Real.sqrt_mul hA]
  have h1 := exp_half_sq t
  have h2 := exp_half_mul t
  have h3 := exp_neg_half_sq t
  have hA2 := Real.sq_sqrt hA
  have hB2 := Real.sq_sqrt hB
  linear_combination (√B ^ 2) * h1 + (√A ^ 2) * h3 + 2 * √A * √B * h2 + exp t * hB2 +
    exp (-t) * hA2

lemma lapV_pos (hA : 0 < A) (t : ℝ) : 0 < lapV A B t := by
  unfold lapV; have := Real.sqrt_pos.2 hA; positivity

lemma tendsto_exp_half_atTop : Tendsto (fun t : ℝ ↦ exp (t / 2)) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)

lemma tendsto_exp_neg_half_atTop : Tendsto (fun t : ℝ ↦ exp (-t / 2)) atTop (𝓝 0) := by
  have : Tendsto (fun t : ℝ ↦ -t / 2) atTop atBot := by
    simp_rw [neg_div]; exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const two_pos)
  exact tendsto_exp_atBot.comp this

lemma tendsto_exp_half_atBot : Tendsto (fun t : ℝ ↦ exp (t / 2)) atBot (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_id.atBot_div_const two_pos)

lemma tendsto_exp_neg_half_atBot : Tendsto (fun t : ℝ ↦ exp (-t / 2)) atBot atTop := by
  have : Tendsto (fun t : ℝ ↦ -t / 2) atBot atTop := by
    simp_rw [neg_div]; exact tendsto_neg_atBot_atTop.comp (tendsto_id.atBot_div_const two_pos)
  exact tendsto_exp_atTop.comp this

lemma tendsto_lapU_atTop (hB : 0 < B) : Tendsto (lapU A B) atTop atTop := by
  have h1 := tendsto_exp_half_atTop.const_mul_atTop (Real.sqrt_pos.2 hB)
  have h2 := (tendsto_exp_neg_half_atTop.const_mul √A)
  rw [mul_zero] at h2
  refine (h1.atTop_add h2.neg).congr fun t ↦ ?_
  simp only [lapU]; ring

lemma tendsto_lapU_atBot (hA : 0 < A) : Tendsto (lapU A B) atBot atBot := by
  have h1 := tendsto_exp_neg_half_atBot.const_mul_atTop (Real.sqrt_pos.2 hA)
  have h2 := (tendsto_exp_half_atBot.const_mul √B)
  rw [mul_zero] at h2
  have := (tendsto_neg_atTop_atBot.comp h1).atBot_add h2
  refine this.congr fun t ↦ ?_
  simp [lapU]; ring

lemma tendsto_lapV_atTop (hB : 0 < B) : Tendsto (lapV A B) atTop atTop := by
  have h1 := tendsto_exp_half_atTop.const_mul_atTop (Real.sqrt_pos.2 hB)
  have h2 := (tendsto_exp_neg_half_atTop.const_mul √A)
  rw [mul_zero] at h2
  exact (h1.atTop_add h2).congr fun t ↦ rfl

lemma tendsto_lapV_atBot (hA : 0 < A) : Tendsto (lapV A B) atBot atTop := by
  have h1 := tendsto_exp_neg_half_atBot.const_mul_atTop (Real.sqrt_pos.2 hA)
  have h2 := (tendsto_exp_half_atBot.const_mul √B)
  rw [mul_zero] at h2
  have := h1.atTop_add h2
  refine this.congr fun t ↦ ?_
  simp [lapV]; ring

/-- The derivative of `E∘u`. -/
def lapDU (A B t : ℝ) : ℝ := exp (-lapU A B t ^ 2) * (lapV A B t / 2)

/-- The derivative of `E∘v`. -/
def lapDV (A B t : ℝ) : ℝ := exp (-lapV A B t ^ 2) * (lapU A B t / 2)

lemma hasDerivAt_gaussPrim_lapU (A B t : ℝ) :
    HasDerivAt (fun s ↦ gaussPrim (lapU A B s)) (lapDU A B t) t :=
  (hasDerivAt_gaussPrim _).comp t (hasDerivAt_lapU A B t)

lemma hasDerivAt_gaussPrim_lapV (A B t : ℝ) :
    HasDerivAt (fun s ↦ gaussPrim (lapV A B s)) (lapDV A B t) t :=
  (hasDerivAt_gaussPrim _).comp t (hasDerivAt_lapV A B t)

lemma lapDU_nonneg (hA : 0 < A) (t : ℝ) : 0 ≤ lapDU A B t := by
  unfold lapDU; have := lapV_pos (B := B) hA t; positivity

/-- `(E∘u)'` is integrable on `(0, ∞)` for all `A, B > 0`. -/
lemma integrableOn_lapDU_Ioi (hA : 0 < A) (hB : 0 < B) : IntegrableOn (lapDU A B) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hasDerivAt_gaussPrim_lapU A B t)
    (fun t _ ↦ lapDU_nonneg hA t) (tendsto_gaussPrim_atTop.comp (tendsto_lapU_atTop hB))

lemma lapU_neg (A B t : ℝ) : lapU A B (-t) = -lapU B A t := by
  simp only [lapU, neg_neg, neg_div]; ring

lemma lapV_neg (A B t : ℝ) : lapV A B (-t) = lapV B A t := by
  simp only [lapV, neg_neg, neg_div]; ring

lemma lapDU_neg (A B t : ℝ) : lapDU A B (-t) = lapDU B A t := by
  simp [lapDU, lapU_neg, lapV_neg]

lemma integrable_lapDU (hA : 0 < A) (hB : 0 < B) : Integrable (lapDU A B) := by
  have h1 := integrableOn_lapDU_Ioi hA hB
  have h2 : IntegrableOn (lapDU A B) (Iic 0) := by
    have h0 : IntegrableOn (lapDU B A) (Ioi (-0)) := by
      rw [neg_zero]; exact integrableOn_lapDU_Ioi hB hA
    have h := h0.comp_neg_Iio
    have h' : IntegrableOn (lapDU A B) (Iio 0) := h.congr_fun (fun t _ ↦ by
      simp only [lapDU_neg]) measurableSet_Iio
    rw [integrableOn_Iic_iff_integrableOn_Iio]; exact h'
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

lemma norm_lapDV_le (hA : 0 ≤ A) (hB : 0 ≤ B) (t : ℝ) : ‖lapDV A B t‖ ≤ lapDU A B t := by
  have hu := lapU_sq hA hB t
  have hv := lapV_sq hA hB t
  have hs : 0 ≤ √(A * B) := Real.sqrt_nonneg _
  have habs : |lapU A B t| ≤ lapV A B t := by
    rw [abs_le]; unfold lapU lapV
    have : 0 ≤ √B * exp (t / 2) := by positivity
    have : 0 ≤ √A * exp (-t / 2) := by positivity
    constructor <;> linarith
  rw [lapDV, lapDU, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_div,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  refine mul_le_mul (exp_le_exp.2 (by linarith)) (by linarith) (by positivity) (exp_pos _).le

lemma integral_lapDU (hA : 0 < A) (hB : 0 < B) : ∫ t, lapDU A B t = √π := by
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_gaussPrim_lapU A B) (integrable_lapDU hA hB)
    (tendsto_gaussPrim_atBot.comp (tendsto_lapU_atBot hA))
    (tendsto_gaussPrim_atTop.comp (tendsto_lapU_atTop hB))]
  ring

lemma integrable_lapDV (hA : 0 < A) (hB : 0 < B) : Integrable (lapDV A B) := by
  refine (integrable_lapDU hA hB).mono' ?_ (Eventually.of_forall (norm_lapDV_le hA.le hB.le))
  exact (Continuous.aestronglyMeasurable (by unfold lapDV lapU lapV; fun_prop))

lemma integral_lapDV (hA : 0 < A) (hB : 0 < B) : ∫ t, lapDV A B t = 0 := by
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_gaussPrim_lapV A B) (integrable_lapDV hA hB)
    (tendsto_gaussPrim_atTop.comp (tendsto_lapV_atBot hA))
    (tendsto_gaussPrim_atTop.comp (tendsto_lapV_atTop hB))]
  ring

/-- The integrand after `y = e^t`. -/
lemma lap_integrand_eq (hA : 0 < A) (hB : 0 < B) (t : ℝ) :
    exp t * ((exp t) ^ (-(3 / 2) : ℝ) * exp (-(A / exp t) - B * exp t)) =
      (exp (-(2 * √(A * B))) * lapDU A B t - exp (2 * √(A * B)) * lapDV A B t) / √A := by
  have hA0 : (0 : ℝ) < √A := Real.sqrt_pos.2 hA
  have hu := lapU_sq hA.le hB.le t
  have hv := lapV_sq hA.le hB.le t
  have e1 : exp t * (exp t) ^ (-(3 / 2) : ℝ) = exp (-t / 2) := by
    rw [← Real.exp_mul, ← exp_add]; congr 1; ring
  have e2 : A / exp t = A * exp (-t) := by rw [exp_neg, div_eq_mul_inv]
  rw [← mul_assoc, e1, e2, lapDU, lapDV, hu, hv, eq_div_iff hA0.ne']
  have k1 : exp (-(2 * √(A * B))) * exp (-(B * exp t + A * exp (-t) - 2 * √(A * B))) =
      exp (-(A * exp (-t)) - B * exp t) := by rw [← exp_add]; congr 1; ring
  have k2 : exp (2 * √(A * B)) * exp (-(B * exp t + A * exp (-t) + 2 * √(A * B))) =
      exp (-(A * exp (-t)) - B * exp t) := by rw [← exp_add]; congr 1; ring
  rw [show exp (-(2 * √(A * B))) * (exp (-(B * exp t + A * exp (-t) - 2 * √(A * B))) *
      (lapV A B t / 2)) - exp (2 * √(A * B)) * (exp (-(B * exp t + A * exp (-t) +
        2 * √(A * B))) * (lapU A B t / 2)) =
      (exp (-(2 * √(A * B))) * exp (-(B * exp t + A * exp (-t) - 2 * √(A * B)))) *
        (lapV A B t / 2) - (exp (2 * √(A * B)) * exp (-(B * exp t + A * exp (-t) +
          2 * √(A * B)))) * (lapU A B t / 2) by ring, k1, k2, lapU, lapV]
  ring

/-- **The Laplace transform of `y^{−3/2}e^{−A/y}`**: for `A, B > 0`,
`∫₀^∞ y^{−3/2}·e^{−A/y − By} dy = √(π/A)·e^{−2√(AB)}`. -/
theorem integral_rpow_exp_inv_add (hA : 0 < A) (hB : 0 < B) :
    ∫ y in Ioi (0 : ℝ), y ^ (-(3 / 2) : ℝ) * exp (-(A / y) - B * y) =
      √(π / A) * exp (-(2 * √(A * B))) := by
  rw [← integral_comp_exp]
  simp only [smul_eq_mul]
  simp_rw [lap_integrand_eq hA hB]
  rw [integral_div, integral_sub ((integrable_lapDU hA hB).const_mul _)
    ((integrable_lapDV hA hB).const_mul _), integral_const_mul, integral_const_mul,
    integral_lapDU hA hB, integral_lapDV hA hB, Real.sqrt_div' _ hA.le]
  ring

/-- The integrand of `integral_rpow_exp_inv_add` is integrable. -/
theorem integrableOn_rpow_exp_inv_add (hA : 0 < A) (hB : 0 < B) :
    IntegrableOn (fun y : ℝ ↦ y ^ (-(3 / 2) : ℝ) * exp (-(A / y) - B * y)) (Ioi 0) := by
  rw [← integrable_comp_exp]
  simp only [smul_eq_mul]
  simp_rw [lap_integrand_eq hA hB]
  exact (((integrable_lapDU hA hB).const_mul _).sub
    ((integrable_lapDV hA hB).const_mul _)).div_const _

end

end QSeries.Analytic
