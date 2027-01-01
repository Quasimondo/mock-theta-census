module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

/-!
# Fourier expansion of a periodic entire function

Let `g` be entire with `g(w + T) = g(w)`, `T > 0`, and let
`c_m = (1/T)·∫_0^T g(t)·e^{−2πimt/T} dt` (`periodicFourierCoeff`). Then

* `periodicFourierCoeff_shift`: `∫_0^T g(t + iy)·e^{−2πim(t+iy)/T} dt = T·c_m` for every real `y`
  (Cauchy's theorem on the rectangle `[0, T] × [0, y]`; the vertical sides cancel);
* `periodicFourierCoeff_bound`: for every `y` there is `B` with `|c_m| ≤ B·e^{2πmy/T}` for all
  `m ∈ ℤ`; so `c_m = O(e^{−Km})` as `m → +∞` and `c_m = O(e^{Km})` as `m → −∞`, for every `K`;
* `hasSum_periodicFourier`: `g(w) = Σ_{m ∈ ℤ} c_m·e^{2πimw/T}` for every `w ∈ ℂ` (Mathlib's
  pointwise convergence of Fourier series with summable coefficients, on each horizontal line).
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex MeasureTheory intervalIntegral Set
open scoped Real

variable {T : ℝ} {g : ℂ → ℂ}

/-- The Fourier coefficients `c_m = (1/T)·∫_0^T g(t)·e^{−2πimt/T} dt`. -/
def periodicFourierCoeff (T : ℝ) (g : ℂ → ℂ) (m : ℤ) : ℂ :=
  (1 / T : ℂ) * ∫ t in (0 : ℝ)..T, g t * cexp (-2 * π * I * m * t / T)

theorem periodicFourier_integrand_periodic (hT : 0 < T) (hper : ∀ w, g (w + T) = g w) (m : ℤ)
    (w : ℂ) : g (w + T) * cexp (-2 * π * I * m * (w + T) / T) =
      g w * cexp (-2 * π * I * m * w / T) := by
  rw [hper]
  congr 1
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have : -2 * π * I * m * (w + T) / T = -2 * π * I * m * w / T + (-m : ℤ) * (2 * π * I) := by
    field_simp; push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Contour shift**: the coefficient integral along any horizontal line. -/
theorem periodicFourierCoeff_shift (hT : 0 < T) (hg : Differentiable ℂ g)
    (hper : ∀ w, g (w + T) = g w) (m : ℤ) (y : ℝ) :
    ∫ t in (0 : ℝ)..T, g (t + y * I) * cexp (-2 * π * I * m * (t + y * I) / T) =
      T * periodicFourierCoeff T g m := by
  set f : ℂ → ℂ := fun w ↦ g w * cexp (-2 * π * I * m * w / T) with hf
  have hfd : Differentiable ℂ f := hg.mul (by fun_prop)
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f 0 (T + y * I)
    hfd.differentiableOn
  simp only [zero_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_zero, add_zero, zero_im, add_im, mul_im, zero_add, ofReal_zero, zero_mul] at h
  have hv : ∀ s : ℝ, f (T + s * I) = f (s * I) := by
    intro s
    simp only [hf]
    rw [show (T : ℂ) + s * I = s * I + T by ring]
    exact periodicFourier_integrand_periodic hT hper m _
  simp only [hv] at h
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [periodicFourierCoeff, ← mul_assoc, mul_one_div_cancel hT0, one_mul]
  simp only [hf] at h
  linear_combination -h

theorem periodicFourier_exp_norm (m : ℤ) (t y : ℝ) :
    ‖cexp (-2 * π * I * m * (t + y * I) / T)‖ = Real.exp (2 * π * m * y / T) := by
  rw [Complex.norm_exp]
  congr 1
  have : (-2 * π * I * m * (t + y * I) / T : ℂ) =
      ((2 * π * m * y / T : ℝ) : ℂ) + ((-2 * π * m * t / T : ℝ) : ℂ) * I := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [this, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- **The bound**: `|c_m| ≤ B·e^{2πmy/T}` for all `m`, for each `y`. -/
theorem periodicFourierCoeff_bound (hT : 0 < T) (hg : Differentiable ℂ g)
    (hper : ∀ w, g (w + T) = g w) (y : ℝ) :
    ∃ B : ℝ, ∀ m : ℤ, ‖periodicFourierCoeff T g m‖ ≤ B * Real.exp (2 * π * m * y / T) := by
  have hc : ContinuousOn (fun t : ℝ ↦ g (t + y * I)) (Icc 0 T) :=
    (hg.continuous.comp (by fun_prop)).continuousOn
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨B₀, fun m ↦ ?_⟩
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have e := periodicFourierCoeff_shift hT hg hper m y
  have : periodicFourierCoeff T g m = (1 / T : ℂ) *
      ∫ t in (0 : ℝ)..T, g (t + y * I) * cexp (-2 * π * I * m * (t + y * I) / T) := by
    rw [e]; field_simp
  rw [this, norm_mul]
  have hint : ‖∫ t in (0 : ℝ)..T, g (t + y * I) * cexp (-2 * π * I * m * (t + y * I) / T)‖ ≤
      B₀ * Real.exp (2 * π * m * y / T) * |T - 0| := by
    refine norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le hT.le] at ht
    rw [norm_mul, periodicFourier_exp_norm]
    gcongr
    exact hB₀ t (Ioc_subset_Icc_self ht)
  rw [sub_zero, abs_of_pos hT] at hint
  have h1 : ‖(1 / T : ℂ)‖ = 1 / T := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  rw [h1]
  calc 1 / T * ‖_‖ ≤ 1 / T * (B₀ * Real.exp (2 * π * m * y / T) * T) := by gcongr
    _ = B₀ * Real.exp (2 * π * m * y / T) := by field_simp

/-- **Decay**: for every `K`, `|c_m| ≤ B·e^{−Km}` for all `m`. -/
theorem periodicFourierCoeff_decay (hT : 0 < T) (hg : Differentiable ℂ g)
    (hper : ∀ w, g (w + T) = g w) (K : ℝ) :
    ∃ B : ℝ, ∀ m : ℤ, ‖periodicFourierCoeff T g m‖ ≤ B * Real.exp (-K * m) := by
  obtain ⟨B, hB⟩ := periodicFourierCoeff_bound hT hg hper (-K * T / (2 * π))
  refine ⟨B, fun m ↦ ?_⟩
  convert hB m using 3
  field_simp

/-- **The Fourier expansion**: `g(w) = Σ_m c_m·e^{2πimw/T}` for every `w`. -/
theorem hasSum_periodicFourier (hT : 0 < T) (hg : Differentiable ℂ g)
    (hper : ∀ w, g (w + T) = g w) (w : ℂ) :
    HasSum (fun m : ℤ ↦ periodicFourierCoeff T g m * cexp (2 * π * I * m * w / T)) (g w) := by
  have : Fact (0 < T) := ⟨hT⟩
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  set y := w.im
  set fy : ℝ → ℂ := fun t ↦ g (t + y * I) with hfy
  have hp : Function.Periodic fy T := fun t ↦ by
    simp only [hfy]; rw [show ((t + T : ℝ) : ℂ) + y * I = (t + y * I) + T by push_cast; ring]
    exact hper _
  have hcont : Continuous fy := hg.continuous.comp (by fun_prop)
  let F : C(AddCircle T, ℂ) := ⟨hp.lift, continuous_coinduced_dom.mpr hcont⟩
  have hF : ∀ t : ℝ, F t = fy t := fun t ↦ rfl
  have hcoef : ∀ m : ℤ, fourierCoeff F m =
      periodicFourierCoeff T g m * cexp (-2 * π * m * y / T) := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral F m 0, zero_add]
    have e := periodicFourierCoeff_shift hT hg hper m y
    have h2 : ∀ t : ℝ, g (t + y * I) * cexp (-2 * π * I * m * (t + y * I) / T) =
        cexp (2 * π * m * y / T) * (@fourier T (-m) t • F t) := by
      intro t
      rw [fourier_coe_apply, hF, smul_eq_mul, hfy]
      simp only
      rw [← mul_assoc, mul_comm (cexp _) (cexp _), ← Complex.exp_add, mul_comm]
      congr 2
      push_cast; ring_nf; rw [I_sq]; ring
    simp_rw [h2] at e
    rw [intervalIntegral.integral_const_mul] at e
    have hE : cexp (2 * π * m * y / T) * cexp (-2 * π * m * y / T) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    rw [Complex.real_smul]
    push_cast
    calc (1 / (T : ℂ)) * ∫ x in (0 : ℝ)..T, @fourier T (-m) x • F x
        = (1 / T) * ((cexp (2 * π * m * y / T) * cexp (-2 * π * m * y / T)) *
            ∫ x in (0 : ℝ)..T, @fourier T (-m) x • F x) := by rw [hE, one_mul]
      _ = (1 / T) * (cexp (-2 * π * m * y / T) * (T * periodicFourierCoeff T g m)) := by
          rw [← e]; ring
      _ = _ := by field_simp
  -- summability of the coefficients
  have hsum : Summable fun m : ℤ ↦ ‖fourierCoeff F m‖ := by
    obtain ⟨B₁, hB₁⟩ := periodicFourierCoeff_bound hT hg hper (y - T / π)
    obtain ⟨B₂, hB₂⟩ := periodicFourierCoeff_bound hT hg hper (y + T / π)
    have hn : ∀ m : ℤ, ‖fourierCoeff F m‖ =
        ‖periodicFourierCoeff T g m‖ * Real.exp (-2 * π * m * y / T) := by
      intro m
      rw [hcoef, norm_mul, Complex.norm_exp]
      congr 2
      have : (-2 * π * m * y / T : ℂ) = ((-2 * π * m * y / T : ℝ) : ℂ) := by push_cast; ring
      rw [this, ofReal_re]
    have hg2 : Summable fun n : ℕ ↦ (B₁ ⊔ B₂) * Real.exp (-2) ^ n :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr
        (by norm_num))).mul_left _
    refine Summable.of_nat_of_neg (hg2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_)
      (hg2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_)
    · intro n
      rw [hn, ← Real.exp_nat_mul]
      have := hB₁ n
      calc ‖periodicFourierCoeff T g n‖ * Real.exp (-2 * π * (n : ℤ) * y / T)
          ≤ B₁ * Real.exp (2 * π * (n : ℤ) * (y - T / π) / T) *
            Real.exp (-2 * π * (n : ℤ) * y / T) := by gcongr
        _ = B₁ * Real.exp (n * -2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; push_cast; ring
        _ ≤ (B₁ ⊔ B₂) * Real.exp (n * -2) := by gcongr; exact le_sup_left
    · intro n
      rw [hn, ← Real.exp_nat_mul]
      have := hB₂ (-n)
      calc ‖periodicFourierCoeff T g (-n)‖ * Real.exp (-2 * π * ((-n : ℤ) : ℝ) * y / T)
          ≤ B₂ * Real.exp (2 * π * ((-n : ℤ) : ℝ) * (y + T / π) / T) *
            Real.exp (-2 * π * ((-n : ℤ) : ℝ) * y / T) := by gcongr
        _ = B₂ * Real.exp (n * -2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; push_cast; ring
        _ ≤ (B₁ ⊔ B₂) * Real.exp (n * -2) := by gcongr; exact le_sup_right
  have H := has_pointwise_sum_fourier_series_of_summable hsum.of_norm (w.re : AddCircle T)
  rw [hF, hfy] at H
  simp only at H
  have hw : (w.re : ℂ) + y * I = w := re_add_im w
  rw [hw] at H
  convert H using 2 with m
  rw [hcoef, fourier_coe_apply, smul_eq_mul, mul_assoc (periodicFourierCoeff T g m),
    ← Complex.exp_add]
  congr 2
  conv_lhs => rw [← hw]
  ring_nf; rw [I_sq]; ring

end QSeries.Analytic
