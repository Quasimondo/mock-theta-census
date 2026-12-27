module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# Cauchy's theorem on a left half-strip with Gaussian decay

* `halfStrip_gauss_le`: `e^{−αs² + β|s|} ≤ e^{β²/(2α)}·e^{−(α/2)s²}`;
* `halfStrip_integrableOn`: a function continuous on the horizontal ray `Im z = y₀`, `Re z ≤ 0`,
  and bounded there by `Me^{−α(Re z)² + β|Re z|}` (`α > 0`) is integrable along it;
* `halfStrip_cauchy`: if `f` is holomorphic at every point of the closed half-strip
  `Re z ≤ 0`, `a ≤ Im z ≤ b`, and `‖f(z)‖ ≤ Me^{−α(Re z)² + β|Re z|}` there (`α > 0`), then
  `∫_{−∞}^0 f(s + ib) ds = ∫_{−∞}^0 f(s + ia) ds + i∫_a^b f(iy) dy` (both integrals exist).
  Cauchy's theorem on the rectangles `[−R, 0] × [a, b]`, and `R → ∞`.
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

/-- `e^{−αs² + β|s|} ≤ e^{β²/(2α)}·e^{−(α/2)s²}`. -/
lemma halfStrip_gauss_le {α β : ℝ} (hα : 0 < α) (s : ℝ) :
    Real.exp (-α * s ^ 2 + β * |s|) ≤
      Real.exp (β ^ 2 / (2 * α)) * Real.exp (-(α / 2) * s ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h : 0 ≤ (α / 2) * (|s| - β / α) ^ 2 := by positivity
  have e : (α / 2) * (|s| - β / α) ^ 2 = α / 2 * s ^ 2 - β * |s| + β ^ 2 / (2 * α) := by
    rw [sub_sq, sq_abs]; field_simp
  nlinarith

/-- Integrability along a horizontal ray to the left under a Gaussian bound. -/
lemma halfStrip_integrableOn {f : ℂ → ℂ} {y₀ M α β : ℝ} (hα : 0 < α)
    (hc : ContinuousOn (fun s : ℝ ↦ f (s + y₀ * I)) (Iic 0))
    (hM : ∀ s : ℝ, s ≤ 0 → ‖f (s + y₀ * I)‖ ≤ M * Real.exp (-α * s ^ 2 + β * |s|)) :
    IntegrableOn (fun s : ℝ ↦ f (s + y₀ * I)) (Iic 0) := by
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (b := α / 2) (by positivity)).const_mul
    (|M| * Real.exp (β ^ 2 / (2 * α)))).integrableOn
    (hc.aestronglyMeasurable measurableSet_Iic) ?_
  refine (ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall fun s hs ↦ ?_)
  refine (hM s hs).trans ?_
  calc M * Real.exp (-α * s ^ 2 + β * |s|) ≤ |M| * Real.exp (-α * s ^ 2 + β * |s|) :=
        mul_le_mul_of_nonneg_right (le_abs_self M) (Real.exp_pos _).le
    _ ≤ |M| * (Real.exp (β ^ 2 / (2 * α)) * Real.exp (-(α / 2) * s ^ 2)) :=
        mul_le_mul_of_nonneg_left (halfStrip_gauss_le hα s) (abs_nonneg M)
    _ = _ := by ring

/-- **Cauchy's theorem on a left half-strip**: for `f` holomorphic at every point of
`Re z ≤ 0`, `a ≤ Im z ≤ b`, with `‖f(z)‖ ≤ Me^{−α(Re z)² + β|Re z|}` there (`α > 0`),
`∫_{−∞}^0 f(s + ib) ds = ∫_{−∞}^0 f(s + ia) ds + i∫_a^b f(iy) dy`. -/
theorem halfStrip_cauchy {f : ℂ → ℂ} {a b M α β : ℝ} (hab : a ≤ b) (hα : 0 < α)
    (hd : ∀ z : ℂ, z.re ≤ 0 → a ≤ z.im → z.im ≤ b → DifferentiableAt ℂ f z)
    (hM : ∀ z : ℂ, z.re ≤ 0 → a ≤ z.im → z.im ≤ b →
      ‖f z‖ ≤ M * Real.exp (-α * z.re ^ 2 + β * |z.re|)) :
    IntegrableOn (fun s : ℝ ↦ f (s + a * I)) (Iic 0) ∧
    IntegrableOn (fun s : ℝ ↦ f (s + b * I)) (Iic 0) ∧
    ∫ s in Iic (0 : ℝ), f (s + b * I) =
      (∫ s in Iic (0 : ℝ), f (s + a * I)) + I * ∫ y in a..b, f ((0 : ℝ) + y * I) := by
  have hint : ∀ y₀ : ℝ, a ≤ y₀ → y₀ ≤ b → IntegrableOn (fun s : ℝ ↦ f (s + y₀ * I)) (Iic 0) :=
    fun y₀ h1 h2 ↦ by
      refine halfStrip_integrableOn (M := M) (β := β) hα (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · refine ((hd _ ?_ ?_ ?_).continuousAt.comp (by fun_prop)).continuousWithinAt <;>
          simp_all
      · have h := hM (s + y₀ * I) (by simpa using hs) (by simpa using h1) (by simpa using h2)
        simpa using h
  have ha := hint a le_rfl hab
  have hb := hint b hab le_rfl
  refine ⟨ha, hb, ?_⟩
  -- the rectangles
  have hrect : ∀ R : ℝ, 0 ≤ R →
      (∫ s in (-R)..0, f (s + a * I)) - (∫ s in (-R)..0, f (s + b * I)) +
        I • (∫ y in a..b, f ((0 : ℝ) + y * I)) - I • (∫ y in a..b, f ((-R : ℝ) + y * I)) = 0 :=
    fun R hR ↦ by
      have h := integral_boundary_rect_eq_zero_of_differentiableOn f ⟨-R, a⟩ ⟨0, b⟩ ?_
      · simpa using h
      intro z hz
      have h1 := (mem_reProdIm.1 hz).1
      have h2 := (mem_reProdIm.1 hz).2
      simp only [uIcc_of_le (by linarith : -R ≤ 0), uIcc_of_le hab, mem_Icc] at h1 h2
      exact (hd z h1.2 h2.1 h2.2).differentiableWithinAt
  have hlb := intervalIntegral_tendsto_integral_Iic (μ := volume) 0 ha tendsto_neg_atTop_atBot
  have hlt := intervalIntegral_tendsto_integral_Iic (μ := volume) 0 hb tendsto_neg_atTop_atBot
  -- the left side vanishes
  have hl : Tendsto (fun R : ℝ ↦ ∫ y in a..b, f ((-R : ℝ) + y * I)) atTop (𝓝 0) := by
    have hbd : ∀ R : ℝ, 0 ≤ R → ‖∫ y in a..b, f ((-R : ℝ) + y * I)‖ ≤
        |M| * Real.exp (-α * R ^ 2 + β * R) * |b - a| := fun R hR ↦ by
      refine norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [uIoc_of_le hab] at hy
      have h := hM ((-R : ℝ) + y * I) (by simp; linarith) (by simp; linarith [hy.1])
        (by simp; linarith [hy.2])
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
        zero_mul, add_zero, abs_neg, abs_of_nonneg hR, neg_sq] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self M) (Real.exp_pos _).le)
    refine squeeze_zero_norm' (Eventually.mono (eventually_ge_atTop 0) hbd) ?_
    have : Tendsto (fun R : ℝ ↦ Real.exp (-α * R ^ 2 + β * R)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h2 : Tendsto (fun R : ℝ ↦ R * (-α * R + β)) atTop atBot :=
        Tendsto.atTop_mul_atBot₀ tendsto_id (tendsto_atBot_add_const_right _ β
          (tendsto_id.const_mul_atTop_of_neg (by linarith)))
      exact h2.congr fun R ↦ by ring
    simpa using (this.const_mul |M|).mul_const |b - a|
  have hlim : Tendsto (fun R : ℝ ↦ (∫ s in (-R)..0, f (s + b * I)) -
      ((∫ s in (-R)..0, f (s + a * I)) + I * (∫ y in a..b, f ((0 : ℝ) + y * I)) -
        I * (∫ y in a..b, f ((-R : ℝ) + y * I)))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (Eventually.mono (eventually_ge_atTop 0) fun R hR ↦ ?_)
    have := hrect R hR
    simp only [smul_eq_mul] at this
    linear_combination this
  have hlim2 := hlt.sub ((hlb.add (tendsto_const_nhds (x := I * ∫ y in a..b,
    f ((0 : ℝ) + y * I)))).sub (hl.const_mul I))
  rw [mul_zero, sub_zero] at hlim2
  have := tendsto_nhds_unique hlim2 hlim
  linear_combination this

end QSeries.Analytic
