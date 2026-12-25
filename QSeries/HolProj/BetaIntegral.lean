module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The β-integral of the holomorphic projection of Zagier's class-number series

`betaInt t = ∫_1^∞ w^{-3/2} e^{-tw} dw` is the function `β(t)` of Zagier and Hirzebruch–Zagier
appearing in the non-holomorphic part of Zagier's weight 3/2 Eisenstein series.

* `betaInt_integrableOn`, `betaInt_nonneg`, `betaInt_le`: integrability for `t ≥ 0`,
  `0 ≤ β(t) ≤ 2 e^{-t}`;
* `integral_rpow_betaInt_exp`, `integrableOn_rpow_betaInt_exp`: for `a ≥ 0`, `b > 0`,
  `∫_0^∞ v^{-1/2} β(av) e^{-bv} dv = 2√π (√(a+b) - √a) / b`;
* `integral_rpow_betaInt_exp_sq`: the specialisation `a = 4πx²`, `b = 4πD`, with value
  `(√(x²+D) - |x|) / D`.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Set Filter Topology

namespace QSeries.HolProj

/-- `β(t) = ∫_1^∞ w^{-3/2} e^{-tw} dw`. -/
def betaInt (t : ℝ) : ℝ := ∫ w in Ioi (1 : ℝ), w ^ (-(3 / 2 : ℝ)) * Real.exp (-(t * w))

/-- For `t ≥ 0` and `w ≥ 1`, the integrand of `β(t)` is bounded by `e^{-t} w^{-3/2}`. -/
lemma betaInt_integrand_le {t w : ℝ} (ht : 0 ≤ t) (hw : 1 ≤ w) :
    w ^ (-(3 / 2 : ℝ)) * Real.exp (-(t * w)) ≤ Real.exp (-t) * w ^ (-(3 / 2 : ℝ)) := by
  rw [mul_comm]
  gcongr
  nlinarith

/-- The integrand of `β(t)` is integrable on `(1, ∞)` for `t ≥ 0`. -/
lemma betaInt_integrableOn {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun w : ℝ => w ^ (-(3 / 2 : ℝ)) * Real.exp (-(t * w))) (Ioi 1) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (by norm_num) one_pos).const_mul
    (Real.exp (-t))) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro w hw
    have : (0 : ℝ) < w := lt_trans one_pos hw
    exact ((continuousAt_rpow_const _ _ (Or.inl this.ne')).mul
      (by fun_prop)).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun w hw => ?_)
    have hw0 : (0 : ℝ) < w := lt_trans one_pos hw
    rw [Real.norm_of_nonneg (by positivity)]
    exact betaInt_integrand_le ht (le_of_lt hw)

/-- `0 ≤ β(t)`. -/
lemma betaInt_nonneg (t : ℝ) : 0 ≤ betaInt t :=
  setIntegral_nonneg measurableSet_Ioi fun w hw => by
    have : (0 : ℝ) < w := lt_trans one_pos hw
    positivity

/-- `β(t) ≤ 2 e^{-t}` for `t ≥ 0`. -/
lemma betaInt_le {t : ℝ} (ht : 0 ≤ t) : betaInt t ≤ 2 * Real.exp (-t) := by
  have h1 : ∫ w in Ioi (1 : ℝ), Real.exp (-t) * w ^ (-(3 / 2 : ℝ)) = Real.exp (-t) * 2 := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
    norm_num
  rw [mul_comm, ← h1]
  refine setIntegral_mono_on (betaInt_integrableOn ht)
    ((integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (by norm_num) one_pos).const_mul _)
    measurableSet_Ioi
    fun w hw => betaInt_integrand_le ht (le_of_lt hw)

/-- `∫_0^∞ v^{-1/2} e^{-rv} dv = √π / √r` for `r > 0`, with integrability. -/
lemma integral_rpow_neg_half_exp {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * Real.exp (-(r * v))) (Ioi 0) ∧
    ∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * Real.exp (-(r * v)) = √π / √r := by
  constructor
  · refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2)) (b := r)
      (by norm_num) one_pos hr).congr_fun (fun v _ => ?_) measurableSet_Ioi
    simp [Real.rpow_one, neg_mul]
  · have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (by norm_num) hr
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.Gamma_one_half_eq] at this
    rw [this, ← Real.sqrt_eq_rpow, Real.sqrt_div' _ hr.le, Real.sqrt_one, div_mul_eq_mul_div,
      one_mul]

/-- For `a ≥ 0`, `b > 0`, `w > 0`: `-(2/b)√(a + b/w)` has derivative `w^{-3/2} / √(aw+b)`. -/
lemma hasDerivAt_betaPrimitive {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hw : 0 < w) :
    HasDerivAt (fun u : ℝ => -(2 / b) * √(a + b / u))
      (w ^ (-(3 / 2 : ℝ)) / √(a * w + b)) w := by
  have hpos : 0 < a + b / w := by positivity
  have h1 : HasDerivAt (fun u : ℝ => a + b / u) (-(b / w ^ 2)) w := by
    have := (hasDerivAt_inv hw.ne').const_mul b
    simpa [div_eq_mul_inv, neg_div] using this.const_add a
  have h2 := (h1.sqrt hpos.ne').const_mul (-(2 / b))
  convert h2 using 1
  have hsw : √w ^ 2 = w := Real.sq_sqrt hw.le
  have hsw0 : 0 < √w := Real.sqrt_pos.2 hw
  have hrp : w ^ (-(3 / 2 : ℝ)) = 1 / (w * √w) := by
    rw [Real.rpow_neg hw.le, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hw.le (by norm_num)]
    norm_num
  have hsq : √(a * w + b) = √w * √(a + b / w) := by
    rw [← Real.sqrt_mul hw.le]
    congr 1
    field_simp
  rw [hrp, hsq]
  have h3 : 0 < √(a + b / w) := Real.sqrt_pos.2 hpos
  field_simp
  set s := √w
  rw [← hsw]

/-- `∫_1^∞ w^{-3/2} / √(aw+b) dw = 2(√(a+b) - √a)/b` for `a ≥ 0`, `b > 0`, with integrability. -/
lemma integral_rpow_div_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IntegrableOn (fun w : ℝ => w ^ (-(3 / 2 : ℝ)) / √(a * w + b)) (Ioi 1) ∧
    ∫ w in Ioi (1 : ℝ), w ^ (-(3 / 2 : ℝ)) / √(a * w + b) = 2 * (√(a + b) - √a) / b := by
  have hint : IntegrableOn (fun w : ℝ => w ^ (-(3 / 2 : ℝ)) / √(a * w + b)) (Ioi 1) := by
    refine Integrable.mono'
      ((integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (by norm_num) one_pos).div_const
      (√b)) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro w hw
      have hw0 : (0 : ℝ) < w := lt_trans one_pos hw
      refine ContinuousAt.continuousWithinAt (ContinuousAt.div
        (continuousAt_rpow_const _ _ (Or.inl hw0.ne')) ?_ (Real.sqrt_pos.2 (by positivity)).ne')
      exact (continuous_sqrt.comp (by fun_prop : Continuous fun u : ℝ => a * u + b)).continuousAt
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun w hw => ?_)
      have hw0 : (0 : ℝ) < w := lt_trans one_pos hw
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      nlinarith
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (f := fun u : ℝ => -(2 / b) * √(a + b / u))
    (m := -(2 / b) * √a) ?_ (fun w hw => hasDerivAt_betaPrimitive ha hb (lt_trans one_pos hw))
    hint ?_]
  · simp only [div_one]
    ring
  · exact (hasDerivAt_betaPrimitive ha hb one_pos).continuousAt.continuousWithinAt
  · refine Tendsto.const_mul _ (Tendsto.sqrt ?_)
    have h0 : Tendsto (fun u : ℝ => b / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using h0.const_add a

/-- The integrand of the Tonelli argument, as a function of `(w, v)`. -/
def betaKernel (a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 ^ (-(1 / 2 : ℝ)) * (p.1 ^ (-(3 / 2 : ℝ)) * Real.exp (-(a * p.2 * p.1))) *
    Real.exp (-(b * p.2))

/-- The inner `v`-integral of `betaKernel` is `√π w^{-3/2} / √(aw+b)`, with integrability. -/
lemma betaKernel_inner {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hw : 0 < w) :
    IntegrableOn (fun v => betaKernel a b (w, v)) (Ioi 0) ∧
    ∫ v in Ioi (0 : ℝ), betaKernel a b (w, v) = √π * (w ^ (-(3 / 2 : ℝ)) / √(a * w + b)) := by
  have hr : 0 < a * w + b := by positivity
  obtain ⟨hi, he⟩ := integral_rpow_neg_half_exp hr
  have hfun : (fun v => betaKernel a b (w, v)) =
      fun v => w ^ (-(3 / 2 : ℝ)) * (v ^ (-(1 / 2 : ℝ)) * Real.exp (-((a * w + b) * v))) := by
    funext v
    simp only [betaKernel]
    rw [show -((a * w + b) * v) = -(a * v * w) + -(b * v) by ring, Real.exp_add]
    ring
  rw [hfun]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he]
  ring

/-- `betaKernel a b` is integrable on `(1, ∞) × (0, ∞)` for `a ≥ 0`, `b > 0`. -/
lemma betaKernel_integrable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Integrable (betaKernel a b) ((volume.restrict (Ioi 1)).prod (volume.restrict (Ioi 0))) := by
  have hmeas : Measurable (betaKernel a b) := by
    unfold betaKernel
    fun_prop
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  constructor
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun w hw => ?_)
    exact (betaKernel_inner ha hb (lt_trans one_pos hw)).1
  · refine IntegrableOn.congr_fun (f := fun w => √π * (w ^ (-(3 / 2 : ℝ)) / √(a * w + b)))
      ((integral_rpow_div_sqrt ha hb).1.const_mul √π) (fun w hw => ?_) measurableSet_Ioi
    have hw0 : (0 : ℝ) < w := lt_trans one_pos hw
    dsimp only
    rw [← (betaKernel_inner ha hb hw0).2]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have : (0 : ℝ) < v := hv
    exact (Real.norm_of_nonneg (by simp only [betaKernel]; positivity)).symm

/-- The `w`-integral of `betaKernel` is `v^{-1/2} β(av) e^{-bv}`. -/
lemma betaKernel_outer (a b v : ℝ) :
    ∫ w in Ioi (1 : ℝ), betaKernel a b (w, v) =
      v ^ (-(1 / 2 : ℝ)) * betaInt (a * v) * Real.exp (-(b * v)) := by
  simp only [betaKernel, betaInt]
  rw [integral_mul_const, integral_const_mul]

/-- For `a ≥ 0` and `b > 0`, `v ↦ v^{-1/2} β(av) e^{-bv}` is integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_betaInt_exp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * betaInt (a * v) * Real.exp (-(b * v)))
      (Ioi 0) := by
  have := (betaKernel_integrable ha hb).integral_prod_right
  refine this.congr (Eventually.of_forall fun v => ?_)
  exact betaKernel_outer a b v

/-- For `a ≥ 0` and `b > 0`,
`∫_0^∞ v^{-1/2} β(av) e^{-bv} dv = 2√π (√(a+b) - √a) / b`. -/
theorem integral_rpow_betaInt_exp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * betaInt (a * v) * Real.exp (-(b * v)) =
      2 * √π * (√(a + b) - √a) / b := by
  have hsw := integral_integral_swap (f := fun w v => betaKernel a b (w, v))
    (betaKernel_integrable ha hb)
  simp_rw [betaKernel_outer] at hsw
  rw [← hsw]
  calc ∫ w in Ioi (1 : ℝ), ∫ v in Ioi (0 : ℝ), betaKernel a b (w, v)
      = ∫ w in Ioi (1 : ℝ), √π * (w ^ (-(3 / 2 : ℝ)) / √(a * w + b)) :=
        setIntegral_congr_fun measurableSet_Ioi fun w hw =>
          (betaKernel_inner ha hb (lt_trans one_pos hw)).2
    _ = 2 * √π * (√(a + b) - √a) / b := by
        rw [integral_const_mul, (integral_rpow_div_sqrt ha hb).2]
        ring

/-- For real `x` and `D > 0`,
`∫_0^∞ v^{-1/2} β(4πx²v) e^{-4πDv} dv = (√(x²+D) - |x|) / D`. -/
theorem integral_rpow_betaInt_exp_sq (x : ℝ) {D : ℝ} (hD : 0 < D) :
    ∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * betaInt (4 * π * x ^ 2 * v) *
        Real.exp (-(4 * π * D * v)) = (√(x ^ 2 + D) - |x|) / D := by
  have h := integral_rpow_betaInt_exp (a := 4 * π * x ^ 2) (b := 4 * π * D) (by positivity)
    (by positivity)
  have h4 : √(4 * π) = 2 * √π := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have e1 : √(4 * π * x ^ 2 + 4 * π * D) = 2 * √π * √(x ^ 2 + D) := by
    rw [show 4 * π * x ^ 2 + 4 * π * D = (4 * π) * (x ^ 2 + D) by ring,
      Real.sqrt_mul (by positivity), h4]
  have e2 : √(4 * π * x ^ 2) = 2 * √π * |x| := by
    rw [Real.sqrt_mul (by positivity), h4, Real.sqrt_sq_eq_abs]
  rw [h, e1, e2]
  have hpi : √π ^ 2 = π := Real.sq_sqrt pi_pos.le
  have hpi0 : 0 < √π := Real.sqrt_pos.2 pi_pos
  field_simp
  set s := √π
  rw [← hpi]
  ring

end QSeries.HolProj
