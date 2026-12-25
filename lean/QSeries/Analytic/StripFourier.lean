module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

/-!
# Fourier expansion of a periodic holomorphic function on a horizontal strip

Let `g` be holomorphic on the strip `{a < Im w < b}` with `g(w + T) = g(w)` there (`T > 0`), and
let `c_m(y) = (1/T)·∫_0^T g(t + iy)·e^{−2πim(t+iy)/T} dt` (`stripFourierCoeff`). Then

* `stripFourierCoeff_eq`: `c_m(y₁) = c_m(y₂)` for `y₁, y₂ ∈ (a, b)` (Cauchy's theorem on a
  rectangle; the vertical sides cancel by periodicity);
* `stripFourierCoeff_bound`: for each `y ∈ (a, b)` there is `B` with `|c_m(y)| ≤ B·e^{2πmy/T}`;
* `hasSum_stripFourier`: `g(w) = Σ_m c_m(y)·e^{2πimw/T}` for `a < Im w < b` and any `y ∈ (a, b)`;
* `stripFourier_eq_zero`: if all `c_m(y)` vanish, `g = 0` on the strip;
* `stripFourierCoeff_add`, `stripFourierCoeff_const_mul`, `stripFourierCoeff_sum`,
  `stripFourierCoeff_congr`: linearity (for functions continuous on the line).
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex MeasureTheory intervalIntegral Set
open scoped Real Interval

variable {T a b : ℝ} {g : ℂ → ℂ}

/-- The Fourier coefficients at height `y`, `(1/T)·∫_0^T g(t + iy)·e^{−2πim(t+iy)/T} dt`. -/
def stripFourierCoeff (T : ℝ) (g : ℂ → ℂ) (y : ℝ) (m : ℤ) : ℂ :=
  (1 / T : ℂ) * ∫ t in (0 : ℝ)..T, g (t + y * I) * cexp (-2 * π * I * m * (t + y * I) / T)

lemma stripFourier_integrand_periodic (hT : 0 < T) {w : ℂ} (hper : g (w + T) = g w) (m : ℤ) :
    g (w + T) * cexp (-2 * π * I * m * (w + T) / T) = g w * cexp (-2 * π * I * m * w / T) := by
  rw [hper]
  congr 1
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have : -2 * π * I * m * (w + T) / T = -2 * π * I * m * w / T + (-m : ℤ) * (2 * π * I) := by
    field_simp; push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Independence of the height.** -/
theorem stripFourierCoeff_eq (hT : 0 < T) (hg : DifferentiableOn ℂ g {w | a < w.im ∧ w.im < b})
    (hper : ∀ w : ℂ, a < w.im → w.im < b → g (w + T) = g w) (m : ℤ) {y₁ y₂ : ℝ}
    (h₁ : y₁ ∈ Ioo a b) (h₂ : y₂ ∈ Ioo a b) :
    stripFourierCoeff T g y₁ m = stripFourierCoeff T g y₂ m := by
  set f : ℂ → ℂ := fun w ↦ g w * cexp (-2 * π * I * m * w / T) with hf
  have hsub : [[(y₁ * I).re, (T + y₂ * I).re]] ×ℂ [[(y₁ * I).im, (T + y₂ * I).im]] ⊆
      {w | a < w.im ∧ w.im < b} := by
    intro w hw
    simp only [mem_reProdIm] at hw
    have him := hw.2
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, add_im,
      zero_add] at him
    rcases le_total y₁ y₂ with h | h
    · rw [uIcc_of_le h] at him
      exact ⟨by linarith [h₁.1, him.1], by linarith [h₂.2, him.2]⟩
    · rw [uIcc_of_ge h] at him
      exact ⟨by linarith [h₂.1, him.1], by linarith [h₁.2, him.2]⟩
  have hfd : DifferentiableOn ℂ f
      ([[(y₁ * I).re, (T + y₂ * I).re]] ×ℂ [[(y₁ * I).im, (T + y₂ * I).im]]) :=
    (hg.mul (by fun_prop : Differentiable ℂ fun w ↦ cexp (-2 * π * I * m * w / T)).differentiableOn)
      |>.mono hsub
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f (y₁ * I) (T + y₂ * I) hfd
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_re,
    add_zero, mul_im, zero_add, add_im] at h
  have hv : ∀ s ∈ [[y₁, y₂]], f (T + s * I) = f (0 + s * I) := by
    intro s hs
    have hs' : a < s ∧ s < b := by
      rcases le_total y₁ y₂ with h | h
      · rw [uIcc_of_le h] at hs; exact ⟨by linarith [h₁.1, hs.1], by linarith [h₂.2, hs.2]⟩
      · rw [uIcc_of_ge h] at hs; exact ⟨by linarith [h₂.1, hs.1], by linarith [h₁.2, hs.2]⟩
    simp only [hf]
    rw [show (T : ℂ) + s * I = s * I + T by ring, zero_add]
    refine stripFourier_integrand_periodic hT (hper _ ?_ ?_) m
    · simpa using hs'.1
    · simpa using hs'.2
  rw [intervalIntegral.integral_congr (fun s hs ↦ hv s hs)] at h
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  simp only [stripFourierCoeff]
  simp only [hf] at h
  simp only [ofReal_zero, add_sub_cancel_right, sub_eq_zero] at h
  rw [h]

theorem stripFourier_exp_norm (m : ℤ) (t y : ℝ) :
    ‖cexp (-2 * π * I * m * (t + y * I) / T)‖ = Real.exp (2 * π * m * y / T) := by
  rw [Complex.norm_exp]
  congr 1
  have : (-2 * π * I * m * (t + y * I) / T : ℂ) =
      ((2 * π * m * y / T : ℝ) : ℂ) + ((-2 * π * m * t / T : ℝ) : ℂ) * I := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [this, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- A bound on the coefficient by a bound on the line. -/
theorem stripFourierCoeff_norm_le (hT : 0 < T) {y B : ℝ}
    (hB : ∀ t ∈ Icc 0 T, ‖g (t + y * I)‖ ≤ B) (m : ℤ) :
    ‖stripFourierCoeff T g y m‖ ≤ B * Real.exp (2 * π * m * y / T) := by
  rw [stripFourierCoeff, norm_mul]
  have hint : ‖∫ t in (0 : ℝ)..T, g (t + y * I) * cexp (-2 * π * I * m * (t + y * I) / T)‖ ≤
      B * Real.exp (2 * π * m * y / T) * |T - 0| := by
    refine norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le hT.le] at ht
    rw [norm_mul, stripFourier_exp_norm]
    gcongr
    exact hB t (Ioc_subset_Icc_self ht)
  rw [sub_zero, abs_of_pos hT] at hint
  have h1 : ‖(1 / T : ℂ)‖ = 1 / T := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  rw [h1]
  calc 1 / T * ‖_‖ ≤ 1 / T * (B * Real.exp (2 * π * m * y / T) * T) := by gcongr
    _ = B * Real.exp (2 * π * m * y / T) := by field_simp

/-- **The bound**: `|c_m(y)| ≤ B·e^{2πmy/T}` for all `m`. -/
theorem stripFourierCoeff_bound (hT : 0 < T) (hg : DifferentiableOn ℂ g {w | a < w.im ∧ w.im < b})
    {y : ℝ} (hy : y ∈ Ioo a b) :
    ∃ B : ℝ, ∀ m : ℤ, ‖stripFourierCoeff T g y m‖ ≤ B * Real.exp (2 * π * m * y / T) := by
  have hc : ContinuousOn (fun t : ℝ ↦ g (t + y * I)) (Icc 0 T) :=
    hg.continuousOn.comp (by fun_prop) fun t _ ↦ by simpa using hy
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨B₀, stripFourierCoeff_norm_le hT hB₀⟩

/-- **The Fourier expansion** on the strip. -/
theorem hasSum_stripFourier (hT : 0 < T) (hg : DifferentiableOn ℂ g {w | a < w.im ∧ w.im < b})
    (hper : ∀ w : ℂ, a < w.im → w.im < b → g (w + T) = g w) {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo a b)
    {w : ℂ} (hw : a < w.im ∧ w.im < b) :
    HasSum (fun m : ℤ ↦ stripFourierCoeff T g y₀ m * cexp (2 * π * I * m * w / T)) (g w) := by
  have : Fact (0 < T) := ⟨hT⟩
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  set y := w.im
  have hy : y ∈ Ioo a b := hw
  have hc : ∀ m, stripFourierCoeff T g y₀ m = stripFourierCoeff T g y m := fun m ↦
    stripFourierCoeff_eq hT hg hper m hy₀ hy
  simp_rw [hc]
  set fy : ℝ → ℂ := fun t ↦ g (t + y * I) with hfy
  have hp : Function.Periodic fy T := fun t ↦ by
    simp only [hfy]; rw [show ((t + T : ℝ) : ℂ) + y * I = (t + y * I) + T by push_cast; ring]
    exact hper _ (by simpa using hw.1) (by simpa using hw.2)
  have hcont : Continuous fy := by
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    have : ContinuousAt g (t + y * I) :=
      hg.continuousOn.continuousAt ((isOpen_lt continuous_const continuous_im).inter
        (isOpen_lt continuous_im continuous_const) |>.mem_nhds (by simpa using hw))
    exact this.comp (f := fun s : ℝ ↦ (s : ℂ) + y * I) (by fun_prop)
  let F : C(AddCircle T, ℂ) := ⟨hp.lift, continuous_coinduced_dom.mpr hcont⟩
  have hF : ∀ t : ℝ, F t = fy t := fun t ↦ rfl
  have hcoef : ∀ m : ℤ, fourierCoeff F m =
      stripFourierCoeff T g y m * cexp (-2 * π * m * y / T) := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral F m 0, zero_add]
    have h2 : ∀ t : ℝ, g (t + y * I) * cexp (-2 * π * I * m * (t + y * I) / T) =
        cexp (2 * π * m * y / T) * (@fourier T (-m) t • F t) := by
      intro t
      rw [fourier_coe_apply, hF, smul_eq_mul, hfy]
      simp only
      rw [← mul_assoc, mul_comm (cexp _) (cexp _), ← Complex.exp_add, mul_comm]
      congr 2
      push_cast; ring_nf; rw [I_sq]; ring
    have e : ∫ t in (0 : ℝ)..T, g (t + y * I) * cexp (-2 * π * I * m * (t + y * I) / T) =
        T * stripFourierCoeff T g y m := by
      rw [stripFourierCoeff, ← mul_assoc, mul_one_div_cancel hT0, one_mul]
    simp_rw [h2] at e
    rw [intervalIntegral.integral_const_mul] at e
    have hE : cexp (2 * π * m * y / T) * cexp (-2 * π * m * y / T) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    rw [Complex.real_smul]
    push_cast
    calc (1 / (T : ℂ)) * ∫ x in (0 : ℝ)..T, @fourier T (-m) x • F x
        = (1 / T) * ((cexp (2 * π * m * y / T) * cexp (-2 * π * m * y / T)) *
            ∫ x in (0 : ℝ)..T, @fourier T (-m) x • F x) := by rw [hE, one_mul]
      _ = (1 / T) * (cexp (-2 * π * m * y / T) * (T * stripFourierCoeff T g y m)) := by
          rw [← e]; ring
      _ = _ := by field_simp
  -- summability of the coefficients
  set ε : ℝ := min (y - a) (b - y) / 2 with hε
  have hε0 : 0 < ε := by have := hy.1; have := hy.2; simp only [hε]; positivity
  have hε1 : ε ≤ (y - a) / 2 := by simp only [hε]; gcongr; exact min_le_left _ _
  have hε2 : ε ≤ (b - y) / 2 := by simp only [hε]; gcongr; exact min_le_right _ _
  have hyl : y - ε ∈ Ioo a b := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hyr : y + ε ∈ Ioo a b := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨B₁, hB₁⟩ := stripFourierCoeff_bound hT hg hyl
  obtain ⟨B₂, hB₂⟩ := stripFourierCoeff_bound hT hg hyr
  have hcl : ∀ m, stripFourierCoeff T g y m = stripFourierCoeff T g (y - ε) m := fun m ↦
    stripFourierCoeff_eq hT hg hper m hy hyl
  have hcr : ∀ m, stripFourierCoeff T g y m = stripFourierCoeff T g (y + ε) m := fun m ↦
    stripFourierCoeff_eq hT hg hper m hy hyr
  have hn : ∀ m : ℤ, ‖fourierCoeff F m‖ =
      ‖stripFourierCoeff T g y m‖ * Real.exp (-2 * π * m * y / T) := by
    intro m
    rw [hcoef, norm_mul, Complex.norm_exp]
    congr 2
    have : (-2 * π * m * y / T : ℂ) = ((-2 * π * m * y / T : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_re]
  set r : ℝ := Real.exp (-(2 * π * ε / T)) with hr
  have hr1 : r < 1 := by
    have : 0 < 2 * π * ε / T := by have := Real.pi_pos; positivity
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hg2 : Summable fun n : ℕ ↦ (B₁ ⊔ B₂) * r ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left _
  have hsum : Summable fun m : ℤ ↦ ‖fourierCoeff F m‖ := by
    refine Summable.of_nat_of_neg (hg2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_)
      (hg2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_)
    · intro n
      rw [hn, hcl, hr, ← Real.exp_nat_mul]
      have := hB₁ n
      calc ‖stripFourierCoeff T g (y - ε) n‖ * Real.exp (-2 * π * (n : ℤ) * y / T)
          ≤ B₁ * Real.exp (2 * π * (n : ℤ) * (y - ε) / T) *
            Real.exp (-2 * π * (n : ℤ) * y / T) := by gcongr
        _ = B₁ * Real.exp (n * -(2 * π * ε / T)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; push_cast; ring
        _ ≤ (B₁ ⊔ B₂) * Real.exp (n * -(2 * π * ε / T)) := by gcongr; exact le_sup_left
    · intro n
      rw [hn, hcr, hr, ← Real.exp_nat_mul]
      have := hB₂ (-n)
      calc ‖stripFourierCoeff T g (y + ε) (-n)‖ * Real.exp (-2 * π * ((-n : ℤ) : ℝ) * y / T)
          ≤ B₂ * Real.exp (2 * π * ((-n : ℤ) : ℝ) * (y + ε) / T) *
            Real.exp (-2 * π * ((-n : ℤ) : ℝ) * y / T) := by gcongr
        _ = B₂ * Real.exp (n * -(2 * π * ε / T)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; push_cast; ring
        _ ≤ (B₁ ⊔ B₂) * Real.exp (n * -(2 * π * ε / T)) := by gcongr; exact le_sup_right
  have H := has_pointwise_sum_fourier_series_of_summable hsum.of_norm (w.re : AddCircle T)
  rw [hF, hfy] at H
  simp only at H
  have hw' : (w.re : ℂ) + y * I = w := re_add_im w
  rw [hw'] at H
  convert H using 2 with m
  rw [hcoef, fourier_coe_apply, smul_eq_mul, mul_assoc (stripFourierCoeff T g y m),
    ← Complex.exp_add]
  congr 2
  conv_lhs => rw [← hw']
  ring_nf; rw [I_sq]; ring

/-- **Uniqueness**: vanishing coefficients force `g = 0` on the strip. -/
theorem stripFourier_eq_zero (hT : 0 < T) (hg : DifferentiableOn ℂ g {w | a < w.im ∧ w.im < b})
    (hper : ∀ w : ℂ, a < w.im → w.im < b → g (w + T) = g w) {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo a b)
    (h0 : ∀ m : ℤ, stripFourierCoeff T g y₀ m = 0) {w : ℂ} (hw : a < w.im ∧ w.im < b) :
    g w = 0 := by
  have := hasSum_stripFourier hT hg hper hy₀ hw
  simp only [h0, zero_mul] at this
  exact this.unique hasSum_zero

/-! ### Linearity -/

lemma stripFourier_intervalIntegrable {f : ℂ → ℂ} {y : ℝ}
    (hf : Continuous fun t : ℝ ↦ f (t + y * I)) (m : ℤ) : IntervalIntegrable
      (fun t : ℝ ↦ f (t + y * I) * cexp (-2 * π * I * m * (t + y * I) / T)) volume 0 T :=
  (hf.mul (by fun_prop)).intervalIntegrable _ _

theorem stripFourierCoeff_add {f₁ f₂ : ℂ → ℂ} {y : ℝ}
    (h₁ : Continuous fun t : ℝ ↦ f₁ (t + y * I)) (h₂ : Continuous fun t : ℝ ↦ f₂ (t + y * I))
    (m : ℤ) : stripFourierCoeff T (fun w ↦ f₁ w + f₂ w) y m =
      stripFourierCoeff T f₁ y m + stripFourierCoeff T f₂ y m := by
  simp only [stripFourierCoeff, add_mul]
  rw [intervalIntegral.integral_add (stripFourier_intervalIntegrable h₁ m)
    (stripFourier_intervalIntegrable h₂ m), mul_add]

theorem stripFourierCoeff_const_mul (c : ℂ) (f : ℂ → ℂ) (y : ℝ) (m : ℤ) :
    stripFourierCoeff T (fun w ↦ c * f w) y m = c * stripFourierCoeff T f y m := by
  simp only [stripFourierCoeff, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem stripFourierCoeff_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {y : ℝ}
    (h : ∀ i ∈ s, Continuous fun t : ℝ ↦ F i (t + y * I)) (m : ℤ) :
    stripFourierCoeff T (fun w ↦ ∑ i ∈ s, F i w) y m = ∑ i ∈ s, stripFourierCoeff T (F i) y m := by
  simp only [stripFourierCoeff, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun i hi ↦ stripFourier_intervalIntegrable (h i hi) m,
    Finset.mul_sum]

theorem stripFourierCoeff_congr {f₁ f₂ : ℂ → ℂ} {y : ℝ}
    (h : ∀ t : ℝ, f₁ (t + y * I) = f₂ (t + y * I)) (m : ℤ) :
    stripFourierCoeff T f₁ y m = stripFourierCoeff T f₂ y m := by
  simp only [stripFourierCoeff, h]

end QSeries.Analytic
