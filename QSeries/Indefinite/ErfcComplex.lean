module

public import QSeries.Indefinite.ErrorFunction
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# The complementary error function on `ℂ`

`erfcC x = 2∫₀^∞ e^{−π(x+t)²} dt` for `x ∈ ℂ` (so `erfcC x = erfc(√π x)`, the complement of
Zwegers' `E`). We prove:

* `hasDerivAt_erfcC`: `erfcC′(x) = −2e^{−πx²}`; `differentiable_erfcC`: `erfcC` is entire;
* `erfcC_ofReal`: `erfcC r = 1 − E(r)` for real `r` (`E = erfE`);
* `erfcC_add_neg`: `erfcC x + erfcC (−x) = 2`;
* `norm_erfcC_le`: `|erfcC x| ≤ 2e^{πM²}e^{−π Re(x²)}` whenever `Re x ≥ −M`, `M ≥ 0`.
-/

@[expose] public section

open Complex Filter Topology Real MeasureTheory Set

noncomputable section

namespace QSeries.Indefinite

/-- The complementary error function `erfcC x = 2∫₀^∞ e^{−π(x+t)²} dt` on `ℂ`. -/
def erfcC (x : ℂ) : ℂ := 2 * ∫ t in Ioi (0 : ℝ), cexp (-(π * (x + t) ^ 2))

lemma norm_cexp_gauss (x : ℂ) (t : ℝ) :
    ‖cexp (-(π * (x + t) ^ 2))‖ = rexp (-π * ((x.re + t) ^ 2 - x.im ^ 2)) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [neg_re, mul_re, ofReal_re, ofReal_im, pow_two, add_re, add_im, mul_im]
  ring

lemma norm_cexp_gauss_le {x : ℂ} {M : ℝ} (hre : -M ≤ x.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖cexp (-(π * (x + t) ^ 2))‖ ≤
      rexp (π * M ^ 2 + π * x.im ^ 2 - π * x.re ^ 2) * rexp (-π * (t - M) ^ 2) := by
  rw [norm_cexp_gauss, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have : -M * t ≤ x.re * t := mul_le_mul_of_nonneg_right hre ht
  nlinarith [Real.pi_pos]

lemma integrable_gauss_shift (M : ℝ) : Integrable fun t : ℝ ↦ rexp (-π * (t - M) ^ 2) :=
  (integrable_exp_neg_mul_sq Real.pi_pos).comp_sub_right M

lemma integral_gauss_shift (M : ℝ) : ∫ t : ℝ, rexp (-π * (t - M) ^ 2) = 1 := by
  rw [integral_sub_right_eq_self (fun t ↦ rexp (-π * t ^ 2)) M, integral_gaussian,
    div_self Real.pi_ne_zero, Real.sqrt_one]

lemma continuous_gaussC (x : ℂ) : Continuous fun t : ℝ ↦ cexp (-(π * (x + t) ^ 2)) := by
  fun_prop

lemma integrableOn_gaussC (x : ℂ) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(π * (x + t) ^ 2))) (Ioi 0) := by
  have hM : -|x.re| ≤ x.re := neg_abs_le _
  refine Integrable.mono' (((integrable_gauss_shift |x.re|).const_mul
    (rexp (π * |x.re| ^ 2 + π * x.im ^ 2 - π * x.re ^ 2))).integrableOn)
    (continuous_gaussC x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_cexp_gauss_le hM (le_of_lt ht)

/-- `|erfcC x| ≤ 2e^{πM²}e^{π((Im x)² − (Re x)²)}` for `Re x ≥ −M`. -/
theorem norm_erfcC_le {x : ℂ} {M : ℝ} (hre : -M ≤ x.re) :
    ‖erfcC x‖ ≤ 2 * rexp (π * M ^ 2 + π * x.im ^ 2 - π * x.re ^ 2) := by
  rw [erfcC, norm_mul, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  set C := rexp (π * M ^ 2 + π * x.im ^ 2 - π * x.re ^ 2)
  have hint : Integrable (fun t : ℝ ↦ C * rexp (-π * (t - M) ^ 2)) :=
    (integrable_gauss_shift M).const_mul C
  calc ‖∫ t in Ioi (0 : ℝ), cexp (-(π * (x + t) ^ 2))‖
      ≤ ∫ t in Ioi (0 : ℝ), C * rexp (-π * (t - M) ^ 2) := by
        refine norm_integral_le_of_norm_le hint.integrableOn ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact norm_cexp_gauss_le hre (le_of_lt ht)
    _ ≤ ∫ t : ℝ, C * rexp (-π * (t - M) ^ 2) :=
        setIntegral_le_integral hint (Eventually.of_forall fun t ↦ by positivity)
    _ = C := by rw [integral_const_mul, integral_gauss_shift, mul_one]

/-- The derivative of the integrand in `x`. -/
lemma hasDerivAt_gaussC (x : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℂ ↦ cexp (-(π * (x + t) ^ 2)))
      (cexp (-(π * (x + t) ^ 2)) * (-(π * (2 * (x + t))))) x := by
  have hp : HasDerivAt (fun x : ℂ ↦ -(π * (x + t) ^ 2)) (-(π * (2 * (x + t)))) x := by
    have := ((((hasDerivAt_id x).add_const (t : ℂ)).pow 2).const_mul (π : ℂ)).neg
    convert this using 1
    · funext y; simp
    · simp
  exact hp.cexp

/-- The integrand as a function of `w` near `w = t`. -/
lemma hasDerivAt_gaussC_w (x w : ℂ) :
    HasDerivAt (fun w : ℂ ↦ cexp (-(π * (x + w) ^ 2)))
      (cexp (-(π * (x + w) ^ 2)) * (-(π * (2 * (x + w))))) w := by
  have hp : HasDerivAt (fun w : ℂ ↦ -(π * (x + w) ^ 2)) (-(π * (2 * (x + w)))) w := by
    have := ((((hasDerivAt_id w).const_add x).pow 2).const_mul (π : ℂ)).neg
    convert this using 1
    · funext y; simp
    · simp
  exact hp.cexp

/-- The integrand as a function of `t` has derivative `−2π(x+t)e^{−π(x+t)²}`. -/
lemma hasDerivAt_gaussC_t (x : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ cexp (-(π * (x + t) ^ 2)))
      (cexp (-(π * (x + t) ^ 2)) * (-(π * (2 * (x + t))))) t :=
  (hasDerivAt_gaussC_w x t).comp_ofReal

lemma tendsto_gaussC (x : ℂ) :
    Tendsto (fun t : ℝ ↦ cexp (-(π * (x + t) ^ 2))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_cexp_gauss]
  have h : Tendsto (fun t : ℝ ↦ (x.re + t) ^ 2 - x.im ^ 2) atTop atTop := by
    apply tendsto_atTop_add_const_right
    exact (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have h2 := tendsto_neg_atTop_atBot.comp (h.const_mul_atTop Real.pi_pos)
  refine (Real.tendsto_exp_atBot.comp h2).congr fun t ↦ ?_
  simp only [Function.comp]
  ring_nf

/-- `erfcC′(x) = −2e^{−πx²}`. -/
theorem hasDerivAt_erfcC (x₀ : ℂ) : HasDerivAt erfcC (-2 * cexp (-(π * x₀ ^ 2))) x₀ := by
  set R := ‖x₀‖ + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  set F' : ℂ → ℝ → ℂ := fun x t ↦ cexp (-(π * (x + t) ^ 2)) * (-(π * (2 * (x + t))))
  set g : ℝ → ℝ := fun t ↦ 2 * π * rexp (2 * π * R ^ 2) *
    ((t - R) * rexp (-π * (t - R) ^ 2) + 2 * R * rexp (-π * (t - R) ^ 2))
  have hg : Integrable g := by
    have h1 := (integrable_mul_exp_neg_mul_sq Real.pi_pos).comp_sub_right R
    have h2 := integrable_gauss_shift R
    exact (h1.add (h2.const_mul (2 * R))).const_mul _
  have hball : Metric.ball x₀ 1 ∈ 𝓝 x₀ := Metric.ball_mem_nhds _ one_pos
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun x t ↦ cexp (-(π * (x + t) ^ 2))) (F' := F') (bound := g) hball
    (Eventually.of_forall fun x ↦ (continuous_gaussC x).aestronglyMeasurable)
    (integrableOn_gaussC x₀)
    ((Continuous.aestronglyMeasurable (by fun_prop)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
      have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
      have hxn : ‖x‖ ≤ R := by
        have := norm_le_norm_add_norm_sub' x x₀
        rw [Metric.mem_ball, dist_eq_norm] at hx
        rw [hR]; linarith [norm_sub_rev x x₀]
      have hre : -R ≤ x.re := by
        have := Complex.abs_re_le_norm x; linarith [neg_abs_le x.re]
      have him : x.im ^ 2 ≤ R ^ 2 := by
        have := Complex.abs_im_le_norm x
        nlinarith [abs_nonneg x.im, sq_abs x.im]
      have hb := norm_cexp_gauss_le hre ht0
      have hxt : ‖x + (t : ℂ)‖ ≤ R + t := by
        calc ‖x + (t : ℂ)‖ ≤ ‖x‖ + ‖(t : ℂ)‖ := norm_add_le _ _
          _ ≤ R + t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0]; linarith
      have hC : rexp (π * R ^ 2 + π * x.im ^ 2 - π * x.re ^ 2) ≤ rexp (2 * π * R ^ 2) :=
        Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, sq_nonneg x.re])
      simp only [F', g, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_ofNat]
      calc ‖cexp (-(π * (x + t) ^ 2))‖ * (π * (2 * ‖x + (t : ℂ)‖))
          ≤ (rexp (2 * π * R ^ 2) * rexp (-π * (t - R) ^ 2)) * (π * (2 * (R + t))) := by
            gcongr
            exact hb.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
        _ = _ := by ring)
    hg.integrableOn (Eventually.of_forall fun t x _ ↦ hasDerivAt_gaussC x t)
  have hI : ∫ t in Ioi (0 : ℝ), F' x₀ t = 0 - cexp (-(π * x₀ ^ 2)) := by
    have := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun t : ℝ ↦ cexp (-(π * (x₀ + t) ^ 2)))
      (f' := F' x₀) (a := 0) (m := 0) ((continuous_gaussC x₀).continuousWithinAt)
      (fun t _ ↦ hasDerivAt_gaussC_t x₀ t) key.1 (tendsto_gaussC x₀)
    simpa using this
  have := key.2.const_mul (2 : ℂ)
  rw [hI] at this
  change HasDerivAt (fun y ↦ 2 * ∫ t in Ioi (0 : ℝ), cexp (-(π * (y + t) ^ 2))) _ x₀
  exact this.congr_deriv (by ring)

theorem differentiable_erfcC : Differentiable ℂ erfcC := fun x ↦
  (hasDerivAt_erfcC x).differentiableAt

theorem erfcC_zero : erfcC 0 = 1 := by
  have h := integral_gaussian_complex_Ioi (b := (π : ℂ)) (by simp [Real.pi_pos])
  simp only [erfcC, zero_add]
  have e : (fun t : ℝ ↦ cexp (-(π * (t : ℂ) ^ 2))) = fun t : ℝ ↦ cexp (-(π : ℂ) * (t : ℂ) ^ 2) := by
    funext t; ring_nf
  rw [e, h, div_self (by exact_mod_cast Real.pi_ne_zero), Complex.one_cpow]
  norm_num

/-- `erfcC x + erfcC (−x) = 2`. -/
theorem erfcC_add_neg (x : ℂ) : erfcC x + erfcC (-x) = 2 := by
  have hd : ∀ z, HasDerivAt (fun z ↦ erfcC z + erfcC (-z)) 0 z := fun z ↦ by
    have h1 := hasDerivAt_erfcC z
    have h2 := (hasDerivAt_erfcC (-z)).comp z (hasDerivAt_neg z)
    convert h1.add h2 using 1
    · rfl
    · rw [neg_sq]; ring
  have hc : erfcC x + erfcC (-x) = erfcC 0 + erfcC (-0) :=
    is_const_of_deriv_eq_zero (fun z ↦ (hd z).differentiableAt) (fun z ↦ (hd z).deriv) x 0
  rw [neg_zero, erfcC_zero] at hc
  rw [hc]; norm_num

/-- `erfcC r = 1 − E(r)` for real `r`. -/
theorem erfcC_ofReal (r : ℝ) : erfcC r = 1 - (erfE r : ℂ) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ erfcC s + (erfE s : ℂ)) 0 s := fun s ↦ by
    have h1 := (hasDerivAt_erfcC (s : ℂ)).comp_ofReal
    have h2 := (hasDerivAt_erfE s).ofReal_comp
    convert h1.add h2 using 1
    simp only [ofReal_mul, ofReal_exp, ofReal_neg, ofReal_pow, ofReal_ofNat]
    ring_nf
  have hc : erfcC r + (erfE r : ℂ) = erfcC ((0 : ℝ) : ℂ) + (erfE 0 : ℂ) :=
    is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) r 0
  rw [ofReal_zero, erfcC_zero] at hc
  have h0 : erfE 0 = 0 := by simp [erfE]
  rw [h0, ofReal_zero, add_zero] at hc
  linear_combination hc

end QSeries.Indefinite
