module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The moments `∫₀^∞ coshʲ s·e^{−t cosh s} ds` and Bessel's equation for `K₀`

`coshMoment j t = ∫₀^∞ coshʲ s·e^{−t cosh s} ds` (`t > 0`); `coshMoment 0 = K₀` and
`coshMoment 1 = K₁` are the modified Bessel functions in their integral representation.

* `integrableOn_coshMoment`: the integrand is integrable on `(0, ∞)` for `t > 0`;
* `hasDerivAt_coshMoment`: `d/dt coshMoment j t = −coshMoment (j + 1) t` (differentiation under
  the integral sign);
* `coshMoment_ode`: `t·(coshMoment 2 t − coshMoment 0 t) = coshMoment 1 t` (integration by parts
  of `∫ sinh s·(t sinh s·e^{−t cosh s}) ds`); with the previous item this is Bessel's equation
  `t²K₀″ + tK₀′ − t²K₀ = 0`;
* `coshMoment_le_exp`: `coshMoment j t ≤ e^{−(t−s)}·coshMoment j s` for `0 < s ≤ t`.
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open MeasureTheory Set Filter Topology

/-- `∫₀^∞ coshʲ s·e^{−t cosh s} ds`. -/
def coshMoment (j : ℕ) (t : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), Real.cosh s ^ j * Real.exp (-t * Real.cosh s)

lemma one_add_sq_half_le_cosh (y : ℝ) : 1 + y ^ 2 / 2 ≤ Real.cosh y := by
  have h := Real.cosh_two_mul (y / 2)
  rw [show 2 * (y / 2) = y by ring, Real.cosh_sq] at h
  have h1 : (y / 2) ^ 2 ≤ Real.sinh (y / 2) ^ 2 := by
    rcases le_total 0 (y / 2) with h0 | h0
    · exact pow_le_pow_left₀ h0 (Real.self_le_sinh_iff.2 h0) 2
    · have := Real.sinh_le_self_iff.2 h0
      nlinarith
  nlinarith

lemma coshMoment_integrand_le (j : ℕ) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    Real.cosh s ^ j * Real.exp (-t * Real.cosh s) ≤
      j.factorial * (2 / t) ^ j * Real.exp (-(t / 2)) * Real.exp (-(t / 4) * s ^ 2) := by
  have hc : 0 < Real.cosh s := Real.cosh_pos s
  have h1 := Real.pow_div_factorial_le_exp (x := t / 2 * Real.cosh s) (by positivity) j
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have h2 : Real.cosh s ^ j ≤ j.factorial * (2 / t) ^ j * Real.exp (t / 2 * Real.cosh s) := by
    rw [div_le_iff₀ hf, mul_pow] at h1
    have : (t / 2) ^ j * (2 / t) ^ j = 1 := by
      rw [← mul_pow]; field_simp; simp
    calc Real.cosh s ^ j = (2 / t) ^ j * ((t / 2) ^ j * Real.cosh s ^ j) := by
          rw [← mul_assoc, mul_comm ((2 / t) ^ j), this, one_mul]
      _ ≤ (2 / t) ^ j * (Real.exp (t / 2 * Real.cosh s) * j.factorial) := by gcongr
      _ = _ := by ring
  calc Real.cosh s ^ j * Real.exp (-t * Real.cosh s)
      ≤ j.factorial * (2 / t) ^ j * Real.exp (t / 2 * Real.cosh s) *
          Real.exp (-t * Real.cosh s) := by gcongr
    _ = j.factorial * (2 / t) ^ j * Real.exp (-(t / 2) * Real.cosh s) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
        rw [mul_assoc _ (Real.exp (-(t / 2))), ← Real.exp_add]
        gcongr
        nlinarith [one_add_sq_half_le_cosh s]

lemma continuous_coshMoment_integrand (j : ℕ) (t : ℝ) :
    Continuous fun s ↦ Real.cosh s ^ j * Real.exp (-t * Real.cosh s) := by fun_prop

lemma integrableOn_coshMoment (j : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s ↦ Real.cosh s ^ j * Real.exp (-t * Real.cosh s)) (Ioi 0) := by
  have hg : Integrable (fun s : ℝ ↦
      j.factorial * (2 / t) ^ j * Real.exp (-(t / 2)) * Real.exp (-(t / 4) * s ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  refine (hg.mono' (continuous_coshMoment_integrand j t).aestronglyMeasurable
    (ae_of_all _ fun s ↦ ?_)).integrableOn
  rw [Real.norm_of_nonneg (by positivity)]
  exact coshMoment_integrand_le j ht s

lemma coshMoment_nonneg (j : ℕ) (t : ℝ) : 0 ≤ coshMoment j t :=
  setIntegral_nonneg measurableSet_Ioi fun s _ ↦ by positivity

/-- `d/dt coshMoment j t = −coshMoment (j + 1) t` for `t > 0`. -/
theorem hasDerivAt_coshMoment (j : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (coshMoment j) (-coshMoment (j + 1) t) t := by
  have hs : Metric.ball t (t / 2) ∈ 𝓝 t := Metric.ball_mem_nhds t (by positivity)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun x s ↦ Real.cosh s ^ j * Real.exp (-x * Real.cosh s))
    (F' := fun x s ↦ -(Real.cosh s ^ (j + 1) * Real.exp (-x * Real.cosh s)))
    (bound := fun s ↦ Real.cosh s ^ (j + 1) * Real.exp (-(t / 2) * Real.cosh s)) hs
    (Eventually.of_forall fun x ↦ (continuous_coshMoment_integrand j x).aestronglyMeasurable)
    (integrableOn_coshMoment j ht)
    ((continuous_coshMoment_integrand (j + 1) t).neg.aestronglyMeasurable)
    (ae_of_all _ fun s x hx ↦ ?_) (integrableOn_coshMoment (j + 1) (by positivity))
    (ae_of_all _ fun s x _ ↦ ?_)
  · rw [integral_neg] at h
    exact h.2
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    have hc : 0 < Real.cosh s := Real.cosh_pos s
    gcongr
    nlinarith
  · have hc := Real.cosh s
    have h1 : HasDerivAt (fun x ↦ -x * Real.cosh s) (-Real.cosh s) x := by
      simpa using (hasDerivAt_id x).neg.mul_const (Real.cosh s)
    have h2 := (h1.exp).const_mul (Real.cosh s ^ j)
    convert h2 using 1
    ring

lemma integrable_sinh_sq_integrand {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s ↦ Real.sinh s ^ 2 * Real.exp (-t * Real.cosh s)) (Ioi 0) := by
  refine ((integrableOn_coshMoment 2 ht).sub (integrableOn_coshMoment 0 ht)).congr_fun
    (fun s _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, pow_zero, one_mul, Real.sinh_sq]; ring

/-- **Bessel's equation in integral form**: `t·(coshMoment 2 t − coshMoment 0 t) =
coshMoment 1 t` for `t > 0`. -/
theorem coshMoment_ode {t : ℝ} (ht : 0 < t) :
    t * (coshMoment 2 t - coshMoment 0 t) = coshMoment 1 t := by
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt Real.sinh (Real.cosh x) x :=
    fun x _ ↦ Real.hasDerivAt_sinh x
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ Real.exp (-t * Real.cosh s))
      (-t * Real.sinh x * Real.exp (-t * Real.cosh x)) x := fun x _ ↦ by
    have := ((Real.hasDerivAt_cosh x).const_mul (-t)).exp
    exact this.congr_deriv (by ring)
  have hint : IntegrableOn (Real.cosh * (fun s ↦ Real.exp (-t * Real.cosh s)) +
      Real.sinh * (fun s ↦ -t * Real.sinh s * Real.exp (-t * Real.cosh s))) (Ioi 0) := by
    refine ((integrableOn_coshMoment 1 ht).sub
      ((integrable_sinh_sq_integrand ht).const_mul t)).congr_fun (fun s _ ↦ ?_)
      measurableSet_Ioi
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, pow_one]; ring
  have h0 : Tendsto (Real.sinh * fun s ↦ Real.exp (-t * Real.cosh s)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (Real.sinh * fun s ↦ Real.exp (-t * Real.cosh s)) := by
      change Continuous fun s ↦ Real.sinh s * Real.exp (-t * Real.cosh s); fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hinf : Tendsto (Real.sinh * fun s ↦ Real.exp (-t * Real.cosh s)) atTop (𝓝 0) := by
    set C : ℝ := ((Nat.factorial 1 : ℕ) : ℝ) * (2 / t) ^ 1 * Real.exp (-(t / 2))
    have hg : Tendsto (fun s : ℝ ↦ C * Real.exp (-(t / 4) * s ^ 2)) atTop (𝓝 0) := by
      have : Tendsto (fun s : ℝ ↦ -(t / 4) * s ^ 2) atTop atBot :=
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by linarith)
      have h := (Real.tendsto_exp_atBot.comp this).const_mul C
      rw [mul_zero] at h
      exact h
    refine squeeze_zero' ?_ ?_ hg
    · filter_upwards [eventually_ge_atTop 0] with s hs
      exact mul_nonneg (Real.sinh_nonneg_iff.2 hs) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop 0] with s hs
      have h1 := coshMoment_integrand_le 1 ht s
      refine le_trans ?_ h1
      simp only [Pi.mul_apply, pow_one]
      gcongr
      exact (Real.sinh_lt_cosh s).le
  have key := integral_Ioi_deriv_mul_eq_sub hu hv hint h0 hinf
  have e : ∀ s : ℝ, Real.cosh s * Real.exp (-t * Real.cosh s) +
      Real.sinh s * (-t * Real.sinh s * Real.exp (-t * Real.cosh s)) =
      Real.cosh s ^ 1 * Real.exp (-t * Real.cosh s) -
        t * (Real.cosh s ^ 2 * Real.exp (-t * Real.cosh s) -
          Real.cosh s ^ 0 * Real.exp (-t * Real.cosh s)) := fun s ↦ by
    rw [Real.cosh_sq]; ring
  simp_rw [e] at key
  have i2 : IntegrableOn (fun s ↦ t * (Real.cosh s ^ 2 * Real.exp (-t * Real.cosh s) -
      Real.cosh s ^ 0 * Real.exp (-t * Real.cosh s))) (Ioi 0) :=
    ((integrableOn_coshMoment 2 ht).sub (integrableOn_coshMoment 0 ht)).const_mul t
  rw [integral_sub (integrableOn_coshMoment 1 ht) i2,
    integral_const_mul, integral_sub (integrableOn_coshMoment 2 ht)
      (integrableOn_coshMoment 0 ht)] at key
  unfold coshMoment
  linarith

/-- `coshMoment j t ≤ e^{−(t−s)}·coshMoment j s` for `0 < s ≤ t`. -/
theorem coshMoment_le_exp (j : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    coshMoment j t ≤ Real.exp (-(t - s)) * coshMoment j s := by
  rw [coshMoment, coshMoment, ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_coshMoment j (hs.trans_le hst))
    ((integrableOn_coshMoment j hs).const_mul _) measurableSet_Ioi fun u _ ↦ ?_
  rw [mul_left_comm, ← Real.exp_add]
  have h1 := Real.one_le_cosh u
  gcongr
  nlinarith

/-! ### `√y·K₀(αy)` and its derivatives -/

/-- `√y·K₀(αy)`, with `K₀ = coshMoment 0`. -/
def sqrtK0 (α y : ℝ) : ℝ := √y * coshMoment 0 (α * y)

/-- The derivative of `√y·K₀(αy)`: `K₀(αy)/(2√y) − α√y·K₁(αy)`. -/
def sqrtK0D (α y : ℝ) : ℝ := (2 * √y)⁻¹ * coshMoment 0 (α * y) - α * √y * coshMoment 1 (α * y)

lemma hasDerivAt_coshMoment_mul (j : ℕ) {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    HasDerivAt (fun y ↦ coshMoment j (α * y)) (-α * coshMoment (j + 1) (α * y)) y := by
  have := (hasDerivAt_coshMoment j (mul_pos hα hy)).comp y ((hasDerivAt_id y).const_mul α)
  exact this.congr_deriv (by ring)

theorem hasDerivAt_sqrtK0 {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    HasDerivAt (sqrtK0 α) (sqrtK0D α y) y := by
  have h := (Real.hasDerivAt_sqrt hy.ne').mul (hasDerivAt_coshMoment_mul 0 hα hy)
  refine h.congr_deriv ?_
  have hs : 0 < √y := Real.sqrt_pos.2 hy
  rw [sqrtK0D]; field_simp; ring

/-- **Bessel's equation for `√y·K₀(αy)`**: its second derivative is `(α² − 1/(4y²))·√y·K₀(αy)`;
so `y²(∂ₓ² + ∂_y²)` of `√y·K₀(2π|ν|y)·e^{2πiνx}` is `−¼` times the function. -/
theorem hasDerivAt_sqrtK0D {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    HasDerivAt (sqrtK0D α) ((α ^ 2 - 1 / (4 * y ^ 2)) * sqrtK0 α y) y := by
  have hs : 0 < √y := Real.sqrt_pos.2 hy
  have h2 : HasDerivAt (fun y ↦ (2 * √y)⁻¹) (-(2 * (1 / (2 * √y))) / (2 * √y) ^ 2) y :=
    ((Real.hasDerivAt_sqrt hy.ne').const_mul 2).inv (by positivity)
  have h := (h2.mul (hasDerivAt_coshMoment_mul 0 hα hy)).sub
    (((Real.hasDerivAt_sqrt hy.ne').const_mul α).mul (hasDerivAt_coshMoment_mul 1 hα hy))
  refine h.congr_deriv ?_
  have hode := coshMoment_ode (mul_pos hα hy)
  have hs2 : √y * √y = y := Real.mul_self_sqrt hy.le
  rw [sqrtK0]
  generalize coshMoment 0 (α * y) = A at *
  generalize coshMoment 1 (α * y) = B at *
  generalize coshMoment (1 + 1) (α * y) = C at *
  generalize √y = s at *
  subst hs2
  field_simp
  linear_combination (16 * s ^ 2 * α) * hode

lemma abs_sqrtK0_le {α t y₂ : ℝ} (ht2 : t ≤ y₂) :
    |sqrtK0 α t| ≤ √y₂ * coshMoment 0 (α * t) := by
  rw [sqrtK0, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (coshMoment_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht2) (coshMoment_nonneg _ _)

lemma abs_sqrtK0D_le {α t y₁ y₂ : ℝ} (hα : 0 ≤ α) (hy₁ : 0 < y₁) (ht1 : y₁ ≤ t) (ht2 : t ≤ y₂) :
    |sqrtK0D α t| ≤ (2 * √y₁)⁻¹ * coshMoment 0 (α * t) + α * √y₂ * coshMoment 1 (α * t) := by
  rw [sqrtK0D]
  refine (abs_sub _ _).trans ?_
  have h0 := coshMoment_nonneg 0 (α * t)
  have h1 := coshMoment_nonneg 1 (α * t)
  have hs1 : 0 < √y₁ := Real.sqrt_pos.2 hy₁
  have hst : 0 < √t := Real.sqrt_pos.2 (hy₁.trans_le ht1)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg hα,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by positivity : 0 < (2 * √t)⁻¹)]
  gcongr

end QSeries.Analytic
