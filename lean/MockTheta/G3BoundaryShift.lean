module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Tactic

/-!
# Horizontal contour shifts for Gaussian-dominated functions

Tools for the exponential rate in v242 Lemma P327: a function holomorphic on a closed horizontal
strip and dominated there by a Gaussian has the same integral over every horizontal line of the
strip (`g3_strip_shift`).
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real FourierTransform

noncomputable section

namespace MockTheta.G3

/-- A Gaussian bound tends to `0` at `+∞`. -/
lemma g3_gauss_tendsto {a : ℝ} (ha : 0 < a) (x₀ : ℝ) :
    Tendsto (fun R : ℝ ↦ Real.exp (-a * (R - x₀) ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ ↦ (R - x₀) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ (-x₀) tendsto_id)
  exact Real.tendsto_exp_atBot.comp (h1.const_mul_atTop_of_neg (neg_lt_zero.2 ha))

/-- A function continuous on a horizontal line and dominated there by a Gaussian is integrable
along it. -/
lemma g3_line_integrable {f : ℂ → ℂ} {y a K x₀ : ℝ} (ha : 0 < a)
    (hc : ∀ x : ℝ, ContinuousAt f (x + y * I))
    (hb : ∀ x : ℝ, ‖f (x + y * I)‖ ≤ K * Real.exp (-a * (x - x₀) ^ 2)) :
    Integrable (fun x : ℝ ↦ f (x + y * I)) := by
  have hcont : Continuous (fun x : ℝ ↦ f (x + y * I)) :=
    continuous_iff_continuousAt.2 fun x ↦ (hc x).comp (f := fun x : ℝ ↦ (x : ℂ) + y * I)
      (by fun_prop)
  have hg : Integrable (fun x : ℝ ↦ K * Real.exp (-a * (x - x₀) ^ 2)) :=
    ((integrable_exp_neg_mul_sq ha).comp_sub_right x₀).const_mul K
  exact hg.mono' hcont.aestronglyMeasurable (Eventually.of_forall hb)

/-- **Horizontal contour shift.** If `f` is holomorphic on the closed strip between `Im z = 0` and
`Im z = c` and `‖f(x + iy)‖ ≤ K e^{−a(x−x₀)²}` there, then `∫ f(x) dx = ∫ f(x + ic) dx`. -/
lemma g3_strip_shift {f : ℂ → ℂ} {c a K x₀ : ℝ} (ha : 0 < a)
    (hd : ∀ z : ℂ, z.im ∈ uIcc 0 c → DifferentiableAt ℂ f z)
    (hb : ∀ x y : ℝ, y ∈ uIcc 0 c → ‖f (x + y * I)‖ ≤ K * Real.exp (-a * (x - x₀) ^ 2)) :
    ∫ x : ℝ, f x = ∫ x : ℝ, f (x + c * I) := by
  have hcy : ∀ y ∈ uIcc 0 c, ∀ x : ℝ, ContinuousAt f (x + y * I) := fun y hy x ↦
    (hd _ (by simpa using hy)).continuousAt
  have h0 : (0 : ℝ) ∈ uIcc 0 c := left_mem_uIcc
  have hc' : c ∈ uIcc 0 c := right_mem_uIcc
  have hi0 := g3_line_integrable ha (hcy 0 h0) (hb · 0 h0)
  have hic := g3_line_integrable ha (hcy c hc') (hb · c hc')
  simp only [ofReal_zero, zero_mul, add_zero] at hi0
  set V : ℝ → ℂ := fun R ↦ ∫ y : ℝ in (0 : ℝ)..c, f (R + y * I)
  have hV : ∀ R : ℝ, ‖V R‖ ≤ K * Real.exp (-a * (R - x₀) ^ 2) * |c - 0| := fun R ↦
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
      hb R y (uIoc_subset_uIcc hy)
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hb x₀ 0 h0)
    rwa [sub_self, sq, mul_zero, mul_zero, Real.exp_zero, mul_one] at this
  have hVt : ∀ g : ℝ → ℝ, Tendsto (fun R ↦ Real.exp (-a * (g R - x₀) ^ 2)) atTop (𝓝 0) →
      Tendsto (fun R ↦ V (g R)) atTop (𝓝 0) := fun g hg ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ hV (g R)) ?_
    simpa using (hg.const_mul K).mul_const |c - 0|
  have hVp := hVt id (g3_gauss_tendsto ha x₀)
  have hVm := hVt (fun R ↦ -R) (by
    have := g3_gauss_tendsto ha (-x₀)
    refine this.congr fun R ↦ ?_
    congr 2; ring)
  have hrect : ∀ R : ℝ, (∫ x : ℝ in -R..R, f x) - (∫ x : ℝ in -R..R, f (x + c * I)) =
      I • V (-R) - I • V R := fun R ↦ by
    have := integral_boundary_rect_eq_zero_of_differentiableOn f ((-R : ℝ) : ℂ) (R + c * I)
      (fun z hz ↦ (hd z (by
        rw [mem_reProdIm] at hz
        simpa using hz.2)).differentiableWithinAt)
    simp only [ofReal_re, ofReal_im, add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_zero,
      zero_mul, add_zero, mul_zero, sub_zero, mul_one, zero_add] at this
    simp only [V]
    rw [smul_eq_mul, smul_eq_mul] at this ⊢
    linear_combination this
  have hlim : Tendsto (fun R : ℝ ↦ (∫ x : ℝ in -R..R, f x) - ∫ x : ℝ in -R..R, f (x + c * I))
      atTop (𝓝 ((∫ x : ℝ, f x) - ∫ x : ℝ, f (x + c * I))) :=
    (intervalIntegral_tendsto_integral hi0 tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hic tendsto_neg_atTop_atBot tendsto_id)
  have hlim' : Tendsto (fun R : ℝ ↦ (∫ x : ℝ in -R..R, f x) - ∫ x : ℝ in -R..R, f (x + c * I))
      atTop (𝓝 0) := by
    simp_rw [hrect]
    simpa using (hVm.const_smul I).sub (hVp.const_smul I)
  exact sub_eq_zero.1 (tendsto_nhds_unique hlim hlim')

/-- `∫ C e^{−a(x−x₀)²} dx = C √(π/a)`. -/
lemma g3_integral_gauss_shift (C a x₀ : ℝ) :
    ∫ x : ℝ, C * Real.exp (-a * (x - x₀) ^ 2) = C * √(π / a) := by
  rw [integral_const_mul, integral_sub_right_eq_self (fun x ↦ Real.exp (-a * x ^ 2)) x₀,
    integral_gaussian]

/-- **Fourier transform bound by a contour shift.** Under the hypotheses of `g3_strip_shift`, if
moreover `‖f(x + ic)‖ ≤ L e^{−a(x−x₀)²}`, then `‖𝓕f(ν)‖ ≤ e^{2πνc} L √(π/a)`. -/
lemma g3_fourier_shift_le {f : ℂ → ℂ} {c a K L x₀ : ℝ} (ha : 0 < a)
    (hd : ∀ z : ℂ, z.im ∈ uIcc 0 c → DifferentiableAt ℂ f z)
    (hb : ∀ x y : ℝ, y ∈ uIcc 0 c → ‖f (x + y * I)‖ ≤ K * Real.exp (-a * (x - x₀) ^ 2))
    (hL : ∀ x : ℝ, ‖f (x + c * I)‖ ≤ L * Real.exp (-a * (x - x₀) ^ 2)) (ν : ℝ) :
    ‖𝓕 (fun x : ℝ ↦ f x) ν‖ ≤ Real.exp (2 * π * ν * c) * (L * √(π / a)) := by
  set h : ℂ → ℂ := fun z ↦ cexp (-(2 * π * ν) * I * z) * f z
  have hnorm : ∀ x y : ℝ, ‖cexp (-(2 * π * ν) * I * (x + y * I))‖ = Real.exp (2 * π * ν * y) :=
    fun x y ↦ by
      rw [Complex.norm_exp]
      congr 1
      simp only [neg_mul, neg_re, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re,
        I_im, re_ofNat, im_ofNat]
      ring
  have hF : 𝓕 (fun x : ℝ ↦ f x) ν = ∫ x : ℝ, h x := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1 with x
    simp only [h, smul_eq_mul]
    congr 2
    push_cast
    ring
  have hsh : ∫ x : ℝ, h x = ∫ x : ℝ, h (x + c * I) := by
    refine g3_strip_shift (K := Real.exp (2 * π * |ν| * |c|) * K) (x₀ := x₀) ha
      (fun z hz ↦ ((by fun_prop : Differentiable ℂ fun z : ℂ ↦ cexp (-(2 * π * ν) * I * z))
        z).mul (hd z hz)) fun x y hy ↦ ?_
    simp only [h, norm_mul, hnorm]
    have hy' : |y| ≤ |c| := by simpa using abs_sub_left_of_mem_uIcc hy
    have he : 2 * π * ν * y ≤ 2 * π * |ν| * |c| :=
      calc 2 * π * ν * y ≤ |2 * π * ν * y| := le_abs_self _
        _ = 2 * π * |ν| * |y| := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        _ ≤ 2 * π * |ν| * |c| := by gcongr
    calc _ ≤ Real.exp (2 * π * |ν| * |c|) * (K * Real.exp (-a * (x - x₀) ^ 2)) :=
          mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hb x y hy) (norm_nonneg _)
            (Real.exp_pos _).le
      _ = _ := by ring
  rw [hF, hsh, ← g3_integral_gauss_shift, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    (((integrable_exp_neg_mul_sq ha).comp_sub_right x₀).const_mul _ |>.const_mul _)
    (Eventually.of_forall fun x ↦ ?_)
  simp only [h, norm_mul, hnorm]
  exact mul_le_mul_of_nonneg_left (hL x) (Real.exp_pos _).le

/-- A shifted Gaussian is `O(|x|^{−2})` at infinity. -/
lemma g3_gauss_isBigO {a : ℝ} (ha : 0 < a) (x₀ : ℝ) :
    (fun x : ℝ ↦ Real.exp (-a * (x - x₀) ^ 2)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  have h := (cexp_neg_quadratic_isLittleO_abs_rpow_cocompact (a := ((-a : ℝ) : ℂ))
    (by simpa using ha) ((2 * a * x₀ : ℝ) : ℂ) (-2)).isBigO
  refine Asymptotics.IsBigO.trans (Asymptotics.isBigO_of_le' (c := Real.exp (-a * x₀ ^ 2))
    _ fun x ↦ ?_) h
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp, ← Real.exp_add]
  apply le_of_eq
  congr 1
  simp only [add_re, mul_re, ofReal_re, ofReal_im, sq, mul_im, sub_zero, mul_zero, zero_mul]
  ring

/-- **Poisson summation with a bounded Fourier transform.** If `f` is continuous on `ℝ` and
Gaussian-dominated there, and `‖𝓕f(ν)‖ ≤ b ν` with `b` summable over `ℤ`, then `f` is summable
over `ℤ` and `‖Σ_m f(m)‖ ≤ Σ_ν b ν`. -/
lemma g3_poisson_le {f : ℂ → ℂ} {a K x₀ : ℝ} (ha : 0 < a) (hc : ∀ x : ℝ, ContinuousAt f x)
    (hb : ∀ x : ℝ, ‖f x‖ ≤ K * Real.exp (-a * (x - x₀) ^ 2)) {b : ℤ → ℝ} (hbs : Summable b)
    (hF : ∀ ν : ℤ, ‖𝓕 (fun x : ℝ ↦ f x) ν‖ ≤ b ν) :
    Summable (fun m : ℤ ↦ ‖f m‖) ∧ ‖∑' m : ℤ, f m‖ ≤ ∑' ν : ℤ, b ν := by
  have hcont : Continuous (fun x : ℝ ↦ f x) :=
    continuous_iff_continuousAt.2 fun x ↦ (hc x).comp (f := fun x : ℝ ↦ (x : ℂ)) (by fun_prop)
  have hO : (fun x : ℝ ↦ f x) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) :=
    (Asymptotics.isBigO_of_le' (c := K) _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hb x).trans (g3_gauss_isBigO ha x₀)
  have hFs : Summable fun ν : ℤ ↦ 𝓕 (fun x : ℝ ↦ f x) ν :=
    Summable.of_norm_bounded hbs hF
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hcont (by norm_num : (1 : ℝ) < 2)
    hO hFs 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hP
  refine ⟨summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
    (hO.norm_left.comp_tendsto Int.tendsto_coe_cofinite), ?_⟩
  push_cast at hP
  rw [hP]
  exact (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hbs hF |>.norm)).trans
    (Summable.tsum_le_tsum hF (Summable.of_norm_bounded hbs hF |>.norm) hbs)

end MockTheta.G3

end
