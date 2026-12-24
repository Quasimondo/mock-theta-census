module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Auxiliary estimates for Dawson-type sums and integrals

* `norm_sum_mul_exp_sq_le`: Abel summation against `x e^{−βx²}`: if the partial sums of `s`
  are bounded by `B`, then `|Σ_{k<K} s_k (k+1) e^{−β(k+1)²}| ≤ C B (1 + |β|/Re β)(Re β)^{−1/2}`
  with an absolute constant `C`;
* `integral_exp_one_sub_sq_eq`: the substitution `u = w/√(1+w²)`:
  `∫₀¹ e^{−c(1−u²)} du = ∫₀^∞ e^{−c/(1+w²)} (1+w²)^{−3/2} dw`, with integrability
  (`integrableOn_exp_div_one_add_sq`).
-/

@[expose] public section

namespace QSeries.Analytic

open MeasureTheory Set
open scoped Real

/-- `Σ_{k<N} e^{−c(k+1)²} ≤ √(π/c)/2` for `c > 0`. -/
lemma sum_exp_neg_mul_succ_sq_le {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∑ k ∈ Finset.range N, Real.exp (-c * ((k : ℝ) + 1) ^ 2) ≤ √(π / c) / 2 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ ↦ Real.exp (-c * x ^ 2)) volume a b :=
    fun a b ↦ (integrable_exp_neg_mul_sq hc).intervalIntegrable
  have hterm : ∀ k : ℕ, Real.exp (-c * ((k : ℝ) + 1) ^ 2) ≤
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-c * x ^ 2) := by
    intro k
    have h := intervalIntegral.integral_mono_on (f := fun _ : ℝ ↦ Real.exp (-c * ((k : ℝ) + 1) ^ 2))
      (g := fun x : ℝ ↦ Real.exp (-c * x ^ 2)) (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
      (by push_cast; linarith) intervalIntegrable_const (hint _ _) (by
        intro x hx
        push_cast at hx
        apply Real.exp_le_exp.mpr
        have h0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg k) hx.1
        have hx2 : x ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := pow_le_pow_left₀ h0 hx.2 2
        nlinarith)
    simpa using h
  calc ∑ k ∈ Finset.range N, Real.exp (-c * ((k : ℝ) + 1) ^ 2)
      ≤ ∑ k ∈ Finset.range N, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-c * x ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ∫ x in ((0 : ℕ) : ℝ)..((N : ℕ) : ℝ), Real.exp (-c * x ^ 2) :=
        intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ))
          fun k _ ↦ hint _ _
    _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ 2) := by
        rw [Nat.cast_zero, intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
        exact setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
          (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le)
          (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
    _ = √(π / c) / 2 := integral_gaussian_Ioi c

/-- `x e^{−bx²} ≤ 1/√b` for `b > 0`. -/
lemma mul_exp_neg_mul_sq_le {b : ℝ} (hb : 0 < b) (x : ℝ) :
    x * Real.exp (-b * x ^ 2) ≤ 1 / √b := by
  have hr := Real.sqrt_pos.2 hb
  have hsq := Real.sq_sqrt hb.le
  have h1 : √b * x ≤ Real.exp (b * x ^ 2) := by
    have := Real.add_one_le_exp (b * x ^ 2)
    have h2 : (√b * x) ^ 2 = b * x ^ 2 := by rw [mul_pow, hsq]
    nlinarith [sq_nonneg (√b * x - 1)]
  rw [le_div_iff₀ hr, neg_mul, Real.exp_neg]
  have hE := Real.exp_pos (b * x ^ 2)
  calc x * (Real.exp (b * x ^ 2))⁻¹ * √b = (√b * x) * (Real.exp (b * x ^ 2))⁻¹ := by ring
    _ ≤ Real.exp (b * x ^ 2) * (Real.exp (b * x ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hE.le)
    _ = 1 := mul_inv_cancel₀ hE.ne'

/-- `x² e^{−bx²} ≤ (2/b) e^{−(b/2)x²}` for `b > 0`. -/
lemma sq_mul_exp_neg_mul_sq_le {b : ℝ} (hb : 0 < b) (x : ℝ) :
    x ^ 2 * Real.exp (-b * x ^ 2) ≤ 2 / b * Real.exp (-(b / 2) * x ^ 2) := by
  have hsplit : Real.exp (-b * x ^ 2) =
      Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * x ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  have hE := Real.exp_pos ((b / 2) * x ^ 2)
  have h1 : x ^ 2 * Real.exp (-(b / 2) * x ^ 2) ≤ 2 / b := by
    have := Real.add_one_le_exp ((b / 2) * x ^ 2)
    rw [neg_mul, Real.exp_neg, le_div_iff₀ hb]
    calc x ^ 2 * (Real.exp (b / 2 * x ^ 2))⁻¹ * b
        = 2 * ((b / 2) * x ^ 2) * (Real.exp (b / 2 * x ^ 2))⁻¹ := by ring
      _ ≤ 2 * Real.exp (b / 2 * x ^ 2) * (Real.exp (b / 2 * x ^ 2))⁻¹ := by
          gcongr; linarith
      _ = 2 := by rw [mul_assoc, mul_inv_cancel₀ hE.ne', mul_one]
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

lemma hasDerivAt_mul_cexp_neg_mul_sq (β : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) * Complex.exp (-β * (x : ℂ) ^ 2))
      ((1 - 2 * β * (x : ℂ) ^ 2) * Complex.exp (-β * (x : ℂ) ^ 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have h2 := ((h1.pow 2).const_mul (-β)).cexp
  convert h1.mul h2 using 1
  simp only [Pi.pow_apply]; push_cast; ring

lemma norm_cexp_neg_mul_sq (β : ℂ) (x : ℝ) :
    ‖Complex.exp (-β * (x : ℂ) ^ 2)‖ = Real.exp (-β.re * x ^ 2) := by
  rw [Complex.norm_exp, ← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.neg_re]

/-- Summation by parts with the boundary term at `K`. -/
lemma sum_mul_eq_abel (s g : ℕ → ℂ) (K : ℕ) :
    ∑ k ∈ Finset.range K, s k * g k =
      (∑ j ∈ Finset.range K, s j) * g K +
        ∑ k ∈ Finset.range K, (∑ j ∈ Finset.range (k + 1), s j) * (g k - g (k + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun k ↦ (∑ j ∈ Finset.range (k + 1), s j) * (g k - g (k + 1))) K,
      Finset.sum_range_succ s K]
    ring

/-- One step of `x e^{−βx²}`: `|g(n+1) − g(n)| ≤ (1 + 2|β|(n+1)²) e^{−bn²}` for `n ≥ 0`. -/
lemma norm_step_le (β : ℂ) (hβ : 0 < β.re) {n : ℝ} (hn : 0 ≤ n) :
    ‖((n + 1 : ℝ) : ℂ) * Complex.exp (-β * ((n + 1 : ℝ) : ℂ) ^ 2) -
        (n : ℂ) * Complex.exp (-β * (n : ℂ) ^ 2)‖ ≤
      (1 + 2 * ‖β‖ * (n + 1) ^ 2) * Real.exp (-β.re * n ^ 2) := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun x : ℝ ↦ (x : ℂ) * Complex.exp (-β * (x : ℂ) ^ 2)) (a := n) (b := n + 1)
    (C := (1 + 2 * ‖β‖ * (n + 1) ^ 2) * Real.exp (-β.re * n ^ 2))
    (fun x _ ↦ (hasDerivAt_mul_cexp_neg_mul_sq β x).hasDerivWithinAt) (by
      intro x hx
      have hx0 : 0 ≤ x := le_trans hn hx.1
      rw [norm_mul, norm_cexp_neg_mul_sq]
      apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
      · calc ‖1 - 2 * β * (x : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖2 * β * (x : ℂ) ^ 2‖ := norm_sub_le _ _
          _ = 1 + 2 * ‖β‖ * x ^ 2 := by
              rw [norm_one, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
                sq_abs, Complex.norm_ofNat]
          _ ≤ 1 + 2 * ‖β‖ * (n + 1) ^ 2 := by
              have : x ^ 2 ≤ (n + 1) ^ 2 := pow_le_pow_left₀ hx0 hx.2.le 2
              have := norm_nonneg β
              nlinarith
      · apply Real.exp_le_exp.mpr
        have : n ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hn hx.1 2
        nlinarith) (n + 1) ⟨by linarith, le_rfl⟩
  simpa using h

/-- Abel summation against `x e^{−βx²}`: bounded partial sums `B` give
`|Σ_{k<K} s_k (k+1) e^{−β(k+1)²}| ≤ C B (1 + |β|/Re β)(Re β)^{−1/2}`, `C` absolute. -/
theorem norm_sum_mul_exp_sq_le : ∃ C : ℝ, ∀ (s : ℕ → ℂ) (B : ℝ),
    (∀ K, ‖∑ k ∈ Finset.range K, s k‖ ≤ B) →
    ∀ β : ℂ, 0 < β.re → ∀ K : ℕ,
      ‖∑ k ∈ Finset.range K, s k * ((k : ℂ) + 1) * Complex.exp (-β * ((k : ℂ) + 1) ^ 2)‖ ≤
        C * B * (1 + ‖β‖ / β.re) / Real.sqrt β.re := by
  refine ⟨24, fun s B hB β hβ K ↦ ?_⟩
  set b := β.re with hb_def
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  have hr : 0 < √b := Real.sqrt_pos.2 hβ
  set g : ℕ → ℂ := fun k ↦ ((k : ℂ) + 1) * Complex.exp (-β * ((k : ℂ) + 1) ^ 2) with hg
  have hsum : ∑ k ∈ Finset.range K, s k * ((k : ℂ) + 1) * Complex.exp (-β * ((k : ℂ) + 1) ^ 2) =
      ∑ k ∈ Finset.range K, s k * g k := by
    simp only [hg, mul_assoc]
  -- bounds on `g`
  have hgK : ‖g K‖ ≤ 1 / √b := by
    have : g K = (((K : ℝ) + 1 : ℝ) : ℂ) * Complex.exp (-β * (((K : ℝ) + 1 : ℝ) : ℂ) ^ 2) := by
      simp [hg]
    rw [this, norm_mul, norm_cexp_neg_mul_sq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact mul_exp_neg_mul_sq_le hβ _
  have hstep : ∀ k : ℕ, ‖g k - g (k + 1)‖ ≤
      Real.exp (-b * ((k : ℝ) + 1) ^ 2) +
        8 * ‖β‖ * (((k : ℝ) + 1) ^ 2 * Real.exp (-b * ((k : ℝ) + 1) ^ 2)) := by
    intro k
    have h := norm_step_le β hβ (n := (k : ℝ) + 1) (by positivity)
    have e : g k - g (k + 1) = -((((k : ℝ) + 1 + 1 : ℝ) : ℂ) *
        Complex.exp (-β * (((k : ℝ) + 1 + 1 : ℝ) : ℂ) ^ 2) -
        (((k : ℝ) + 1 : ℝ) : ℂ) * Complex.exp (-β * (((k : ℝ) + 1 : ℝ) : ℂ) ^ 2)) := by
      simp only [hg]; push_cast; ring
    rw [e, norm_neg]
    refine h.trans ?_
    have hE := (Real.exp_pos (-b * ((k : ℝ) + 1) ^ 2)).le
    have h4 : ((k : ℝ) + 1 + 1) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 2 := by
      have := Nat.cast_nonneg (α := ℝ) k
      nlinarith
    have := norm_nonneg β
    nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg this hE)]
  -- the two Gaussian sums
  have hS1 : ∑ k ∈ Finset.range K, Real.exp (-b * ((k : ℝ) + 1) ^ 2) ≤ 1 / √b := by
    refine (sum_exp_neg_mul_succ_sq_le hβ K).trans ?_
    rw [Real.sqrt_div' _ hβ.le, div_div, div_le_div_iff₀ (by positivity) hr]
    have : √π ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_le_four]
    nlinarith
  have hS2 : ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ 2 * Real.exp (-b * ((k : ℝ) + 1) ^ 2) ≤
      3 / (b * √b) := by
    calc _ ≤ ∑ k ∈ Finset.range K, 2 / b * Real.exp (-(b / 2) * ((k : ℝ) + 1) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ sq_mul_exp_neg_mul_sq_le hβ _
      _ = 2 / b * ∑ k ∈ Finset.range K, Real.exp (-(b / 2) * ((k : ℝ) + 1) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ 2 / b * (√(π / (b / 2)) / 2) := by
          gcongr; exact sum_exp_neg_mul_succ_sq_le (by positivity) K
      _ ≤ 3 / (b * √b) := by
          have e : π / (b / 2) = (2 * π) / b := by field_simp
          rw [e, Real.sqrt_div' _ hβ.le]
          have : √(2 * π) ≤ 3 := by
            rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_le_four]
          rw [show 2 / b * (√(2 * π) / √b / 2) = √(2 * π) / (b * √b) by field_simp]
          exact div_le_div_of_nonneg_right this (by positivity)
  -- assemble
  rw [hsum, sum_mul_eq_abel]
  have hpart : ∀ k, ‖∑ j ∈ Finset.range (k + 1), s j‖ ≤ B := fun k ↦ hB (k + 1)
  calc _ ≤ ‖(∑ j ∈ Finset.range K, s j) * g K‖ +
        ‖∑ k ∈ Finset.range K, (∑ j ∈ Finset.range (k + 1), s j) * (g k - g (k + 1))‖ :=
        norm_add_le _ _
    _ ≤ B * (1 / √b) + ∑ k ∈ Finset.range K, B * (Real.exp (-b * ((k : ℝ) + 1) ^ 2) +
        8 * ‖β‖ * (((k : ℝ) + 1) ^ 2 * Real.exp (-b * ((k : ℝ) + 1) ^ 2))) := by
        gcongr
        · rw [norm_mul]; exact mul_le_mul (hB K) hgK (norm_nonneg _) hB0
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [norm_mul]; exact mul_le_mul (hpart k) (hstep k) (norm_nonneg _) hB0
    _ = B * (1 / √b) + B * (∑ k ∈ Finset.range K, Real.exp (-b * ((k : ℝ) + 1) ^ 2) +
        8 * ‖β‖ * ∑ k ∈ Finset.range K,
          ((k : ℝ) + 1) ^ 2 * Real.exp (-b * ((k : ℝ) + 1) ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ B * (1 / √b) + B * (1 / √b + 8 * ‖β‖ * (3 / (b * √b))) := by gcongr
    _ ≤ 24 * B * (1 + ‖β‖ / b) / √b := by
        have hnb := norm_nonneg β
        have e : B * (1 / √b) + B * (1 / √b + 8 * ‖β‖ * (3 / (b * √b))) =
            (2 * B + 24 * B * (‖β‖ / b)) / √b := by
          field_simp
          ring
        rw [e]
        gcongr
        have : 0 ≤ B * (‖β‖ / b) := by positivity
        nlinarith

/-! ### The substitution `u = w/√(1+w²)` -/

lemma dawsonSubst_hasDerivAt (w : ℝ) :
    HasDerivAt (fun w : ℝ ↦ w * (√(1 + w ^ 2))⁻¹) (((1 + w ^ 2) * √(1 + w ^ 2))⁻¹) w := by
  have hs : 0 < 1 + w ^ 2 := by positivity
  have hr : 0 < √(1 + w ^ 2) := Real.sqrt_pos.2 hs
  have h1 : HasDerivAt (fun w : ℝ ↦ 1 + w ^ 2) (2 * w) w := by
    simpa using ((hasDerivAt_id w).pow 2).const_add 1
  have h3 := (h1.sqrt hs.ne').inv hr.ne'
  refine HasDerivAt.congr_deriv ((hasDerivAt_id' w).mul h3) ?_
  have hsq := Real.sq_sqrt hs.le
  field_simp
  rw [hsq]
  ring

lemma dawsonSubst_tendsto :
    Filter.Tendsto (fun w : ℝ ↦ w * (√(1 + w ^ 2))⁻¹) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun w : ℝ ↦ (1 + w ^ 2)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_left _ _ (Filter.tendsto_pow_atTop two_ne_zero))
  have h1 : Filter.Tendsto (fun w : ℝ ↦ √(1 - (1 + w ^ 2)⁻¹)) Filter.atTop (nhds 1) := by
    have := (Real.continuous_sqrt.tendsto (1 - 0)).comp (tendsto_const_nhds.sub h0)
    simpa [Function.comp_def] using this
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 0] with w hw
  have hs : 0 < 1 + w ^ 2 := by positivity
  rw [show 1 - (1 + w ^ 2)⁻¹ = w ^ 2 / (1 + w ^ 2) by field_simp; ring,
    Real.sqrt_div' _ hs.le, Real.sqrt_sq hw, div_eq_mul_inv]

lemma one_add_sq_mul_sqrt_ne (w : ℝ) : (1 + w ^ 2) * √(1 + w ^ 2) ≠ 0 :=
  (mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity))).ne'

lemma continuous_inv_one_add_sq_mul_sqrt :
    Continuous (fun w : ℝ ↦ ((1 + w ^ 2) * √(1 + w ^ 2))⁻¹) :=
  ((continuous_const.add (continuous_pow 2)).mul
    (continuous_const.add (continuous_pow 2)).sqrt).inv₀ one_add_sq_mul_sqrt_ne

/-- The integrand `e^{−c/(1+w²)} (1+w²)^{−3/2}`. -/
lemma continuous_exp_div_one_add_sq (c : ℂ) :
    Continuous (fun w : ℝ ↦ Complex.exp (-c * (((1 + w ^ 2)⁻¹ : ℝ) : ℂ)) *
      ((((1 + w ^ 2) * √(1 + w ^ 2))⁻¹ : ℝ) : ℂ)) := by
  have h1 : Continuous (fun w : ℝ ↦ (1 + w ^ 2)⁻¹) :=
    (continuous_const.add (continuous_pow 2)).inv₀ fun w ↦ (by positivity : (0 : ℝ) < 1 + w ^ 2).ne'
  have h2 := continuous_inv_one_add_sq_mul_sqrt
  exact (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp h1))).mul (Complex.continuous_ofReal.comp h2)

lemma integrableOn_exp_div_one_add_sq (c : ℂ) :
    IntegrableOn (fun w : ℝ ↦ Complex.exp (-c * (((1 + w ^ 2)⁻¹ : ℝ) : ℂ)) *
      ((((1 + w ^ 2) * √(1 + w ^ 2))⁻¹ : ℝ) : ℂ)) (Ioi 0) := by
  refine Integrable.integrableOn ?_
  refine (integrable_inv_one_add_sq.const_mul (Real.exp ‖c‖)).mono'
    (continuous_exp_div_one_add_sq c).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  have hs : 0 < 1 + w ^ 2 := by positivity
  have hr1 : 1 ≤ √(1 + w ^ 2) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + w ^ 2 by nlinarith)
    rwa [Real.sqrt_one] at this
  have hρ0 : 0 < (1 + w ^ 2)⁻¹ := inv_pos.2 hs
  have hρ1 : (1 + w ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  apply mul_le_mul _ _ (by positivity) (Real.exp_pos _).le
  · apply Real.exp_le_exp.2
    rw [Complex.re_mul_ofReal, Complex.neg_re]
    have := Complex.abs_re_le_norm c
    have h := abs_le.1 this
    nlinarith
  · apply inv_anti₀ hs
    nlinarith

/-- The substitution `u = w/√(1+w²)`: `∫₀^∞ e^{−c/(1+w²)} (1+w²)^{−3/2} dw = ∫₀¹ e^{−c(1−u²)} du`
for every `c ∈ ℂ`. -/
theorem integral_exp_one_sub_sq_eq (c : ℂ) :
    ∫ w in Ioi (0 : ℝ), Complex.exp (-c * (((1 + w ^ 2)⁻¹ : ℝ) : ℂ)) *
      ((((1 + w ^ 2) * √(1 + w ^ 2))⁻¹ : ℝ) : ℂ) =
      ∫ u in (0 : ℝ)..1, Complex.exp (-c * (1 - (u : ℂ) ^ 2)) := by
  set g : ℝ → ℂ := fun u ↦ Complex.exp (-c * (1 - (u : ℂ) ^ 2)) with hg
  have hgc : Continuous g := by fun_prop
  have hcv : ∀ W : ℝ, ∫ w in (0 : ℝ)..W, Complex.exp (-c * (((1 + w ^ 2)⁻¹ : ℝ) : ℂ)) *
      ((((1 + w ^ 2) * √(1 + w ^ 2))⁻¹ : ℝ) : ℂ) =
      ∫ u in (0 : ℝ)..W * (√(1 + W ^ 2))⁻¹, g u := by
    intro W
    have h := intervalIntegral.integral_deriv_smul_comp (a := 0) (b := W) (g := g)
      (fun w _ ↦ dawsonSubst_hasDerivAt w) ?_ hgc
    · rw [show (0 : ℝ) * (√(1 + 0 ^ 2))⁻¹ = 0 by simp] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      have hs : 0 < 1 + w ^ 2 := by positivity
      have hsq := Real.sq_sqrt hs.le
      have hr : √(1 + w ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
      simp only [Function.comp_apply, hg, Complex.real_smul]
      rw [mul_comm]
      congr 2
      push_cast
      have hr' : ((√(1 + w ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
      have hsq' : ((√(1 + w ^ 2) : ℝ) : ℂ) ^ 2 = 1 + (w : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, hsq]; push_cast; ring
      have hs' : (1 + (w : ℂ) ^ 2) ≠ 0 := by
        rw [← hsq']; exact pow_ne_zero 2 hr'
      field_simp
      rw [hsq']
      ring
    · exact continuous_inv_one_add_sq_mul_sqrt.continuousOn
  have hlim1 := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_exp_div_one_add_sq c)
    Filter.tendsto_id
  have hlim2 : Filter.Tendsto (fun W : ℝ ↦ ∫ u in (0 : ℝ)..W * (√(1 + W ^ 2))⁻¹, g u)
      Filter.atTop
      (nhds (∫ u in (0 : ℝ)..1, g u)) :=
    ((intervalIntegral.continuous_primitive (fun a b ↦ hgc.intervalIntegrable a b) 0).tendsto
      1).comp dawsonSubst_tendsto
  simp_rw [hcv] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

end QSeries.Analytic
