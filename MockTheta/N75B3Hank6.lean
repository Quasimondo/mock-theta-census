module

public import MockTheta.N75B1C89
public import MockTheta.N60DP199
import Mathlib.Tactic

/-!
# v221 Theorem 234: the Hankel integral and the Laplace bound at `ζ = e^{iπ/3}`

For `B = −iV/18` (`n75_b3_B6`), `t > 0`, `n·t² = V/36`, `λ = √15`:

* (`n75_b3_hank6`) the integral of `τ^{−1/2}e^{B/τ+nτ}` over the lower half `τ = t(1 + iσ)`,
  `−λ ≤ σ ≤ 0`, of the segment is `𝔅₀(B, n)` up to `O(t^{−1/2}e^{nt + V/(18λt)})`: the rest of
  the contour of `N60.n60d_p199_a` (the ray at `Im τ = −λt`, the upper half of the segment to
  `t + it` and the ray at `Im τ = t`) is bounded by `Re(B/τ) ≤ V/(18λt)` resp. `≤ 0`;
* (`n75_b3_laplace`) `∫_{−λ}^{λ} e^{a|σ|/(1+σ²)}dσ ≤ 2√(32π/a)·e^{a/2}`, from
  `|σ|/(1 + σ²) ≤ ½ − (1 − |σ|)²/32` for `|σ| ≤ √15` and the Gaussian integral;
* (`n75_b3_sqrtB`) `2√(Bn) = x(1 − i)` with `x = √(Vn)/3`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.N60 MockTheta.N71

/-- `B = −iV/18`, the exponent of the sector at `e^{iπ/3}` for `σ ≤ 0`. -/
def n75_b3_B6 : ℂ := -(I * Vcl) / 18

lemma n75_b3_B6_re (x y : ℝ) :
    (n75_b3_B6 / ((x : ℂ) + y * I)).re = -(Vcl * y) / (18 * (x ^ 2 + y ^ 2)) := by
  rw [n75_b3_B6, Complex.div_re]
  simp only [div_re, div_im, neg_re, neg_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
    add_re, add_im, normSq_apply]
  norm_num
  rcases eq_or_ne (x ^ 2 + y ^ 2) 0 with h | h
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    subst hx hy; simp
  · field_simp
    ring

/-! ### The Laplace bound -/

lemma n75_b3_lap_pt {a σ : ℝ} (ha : 0 ≤ a) (hσ : |σ| ≤ √15) :
    a * |σ| / (1 + σ ^ 2) ≤ a / 2 - a / 32 * (|σ| - 1) ^ 2 := by
  have h15 : σ ^ 2 ≤ 15 := by
    have := sq_abs σ ▸ (pow_le_pow_left₀ (abs_nonneg σ) hσ 2)
    rwa [Real.sq_sqrt (by norm_num)] at this
  have hs : |σ| ^ 2 = σ ^ 2 := sq_abs σ
  rw [div_le_iff₀ (by positivity)]
  have key : |σ| * 32 ≤ (16 - (|σ| - 1) ^ 2) * (1 + σ ^ 2) := by
    nlinarith [sq_nonneg (|σ| - 1), mul_nonneg (sq_nonneg (|σ| - 1)) (by linarith : 0 ≤ 15 - σ ^ 2)]
  nlinarith [mul_le_mul_of_nonneg_left key ha]

lemma n75_b3_gauss_half {b : ℝ} (hb : 0 < b) (L : ℝ) (hL : 0 ≤ L) :
    ∫ σ in (0 : ℝ)..L, Real.exp (-b * (σ - 1) ^ 2) ≤ √(π / b) := by
  have hi : Integrable (fun σ : ℝ ↦ Real.exp (-b * (σ - 1) ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).comp_sub_right 1
  rw [intervalIntegral.integral_of_le hL]
  calc ∫ σ in Ioc 0 L, Real.exp (-b * (σ - 1) ^ 2)
      ≤ ∫ σ, Real.exp (-b * (σ - 1) ^ 2) :=
        setIntegral_le_integral hi (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    _ = √(π / b) := by
        rw [integral_sub_right_eq_self (fun σ ↦ Real.exp (-b * σ ^ 2)) 1, integral_gaussian]

/-- **The Laplace bound**: `∫_{−λ}^{λ} e^{a|σ|/(1+σ²)}dσ ≤ 2√(32π/a)·e^{a/2}`, `λ = √15`. -/
theorem n75_b3_laplace {a : ℝ} (ha : 0 < a) :
    ∫ σ in (-√15)..√15, Real.exp (a * |σ| / (1 + σ ^ 2)) ≤
      2 * √(π / (a / 32)) * Real.exp (a / 2) := by
  have hl : (0 : ℝ) ≤ √15 := Real.sqrt_nonneg _
  have hb : 0 < a / 32 := by positivity
  set f : ℝ → ℝ := fun σ ↦ Real.exp (a * |σ| / (1 + σ ^ 2))
  set g : ℝ → ℝ := fun σ ↦ Real.exp (a / 2) * Real.exp (-(a / 32) * (|σ| - 1) ^ 2)
  have hfc : Continuous f := Real.continuous_exp.comp
    (Continuous.div (by fun_prop) (by fun_prop) fun σ ↦ by positivity)
  have hgc : Continuous g := by simp only [g]; fun_prop
  have hfg : ∫ σ in (-√15)..√15, f σ ≤ ∫ σ in (-√15)..√15, g σ := by
    refine intervalIntegral.integral_mono_on (by linarith) (hfc.intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _) fun σ hσ ↦ ?_
    simp only [f, g, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := n75_b3_lap_pt ha.le (abs_le.2 ⟨hσ.1, hσ.2⟩)
    linarith
  have hg : ∫ σ in (-√15)..√15, g σ = 2 * ∫ σ in (0 : ℝ)..√15, g σ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hgc.intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _)]
    have h1 : ∫ σ in (-√15)..0, g σ = ∫ σ in (0 : ℝ)..√15, g σ := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := √15) g
      rw [neg_zero] at this
      rw [← this]
      congr 1; funext σ; simp only [g, abs_neg]
    rw [h1]; ring
  have hg2 : ∫ σ in (0 : ℝ)..√15, g σ = Real.exp (a / 2) *
      ∫ σ in (0 : ℝ)..√15, Real.exp (-(a / 32) * (σ - 1) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le hl] at hσ
    simp only [g, abs_of_nonneg hσ.1]
  calc ∫ σ in (-√15)..√15, Real.exp (a * |σ| / (1 + σ ^ 2)) ≤ ∫ σ in (-√15)..√15, g σ := hfg
    _ ≤ 2 * (Real.exp (a / 2) * √(π / (a / 32))) := by
        rw [hg, hg2]
        gcongr
        exact n75_b3_gauss_half hb _ hl
    _ = _ := by ring

/-! ### `2√(Bn) = x(1 − i)` -/

lemma n75_b3_sqrtB {n : ℝ} (hn : 0 < n) :
    2 * (n75_b3_B6 * n) ^ (1 / 2 : ℂ) = ((√(Vcl * n) / 3 : ℝ) : ℂ) * (1 - I) := by
  have hV := n71_f_Vpos
  have hc : 0 < Vcl * n / 18 := by positivity
  have e : n75_b3_B6 * n = ((Vcl * n / 18 : ℝ) : ℂ) * (-I) := by
    rw [n75_b3_B6]; push_cast; ring
  rw [e, Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hc.ne')
    (neg_ne_zero.2 I_ne_zero)), Complex.log_ofReal_mul hc (neg_ne_zero.2 I_ne_zero),
    Complex.log_neg_I]
  have e2 : (((Real.log (Vcl * n / 18) : ℝ) : ℂ) + -(π / 2) * I) * (1 / 2) =
      ((Real.log (Vcl * n / 18) / 2 : ℝ) : ℂ) + (-(π / 4) : ℝ) * I := by push_cast; ring
  rw [e2, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs : Real.exp (Real.log (Vcl * n / 18) / 2) = √(Vcl * n / 18) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hc]; ring_nf
  rw [hs]
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √(Vcl * n / 18) * √2 = √(Vcl * n) / 3 := by
    rw [← Real.sqrt_mul hc.le, show Vcl * n / 18 * 2 = Vcl * n / 3 ^ 2 by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  have h3' : ((√(Vcl * n / 18) : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = ((√(Vcl * n) / 3 : ℝ) : ℂ) := by
    rw [← h3]; push_cast; ring
  rw [← h3']
  push_cast
  ring

/-! ### The lower half of the Hankel segment -/

lemma n75_b3_norm_g0 {τ : ℂ} (hτ : τ ≠ 0) {t : ℝ} (ht : 0 < t) (h1 : t ≤ ‖τ‖) (n : ℝ) :
    ‖n60d_g n75_b3_B6 n 0 τ‖ ≤ Real.exp ((n75_b3_B6 / τ).re + n * τ.re) / √t := by
  rw [n60d_norm_g _ _ _ hτ]
  have h := n60d_rpow_le 0 ht h1 le_rfl
  rw [pow_zero] at h
  calc Real.exp ((n75_b3_B6 / τ).re + n * τ.re) * ‖τ‖ ^ (((0 : ℕ) : ℝ) - 1 / 2)
      ≤ Real.exp ((n75_b3_B6 / τ).re + n * τ.re) * (1 / √t) := by gcongr
    _ = _ := by ring

/-- **The lower half of the Hankel segment**: for `t > 0`, `n ≥ 1`, `λ = √15`:
`|(t/2π)∫_{−λ}^{0} τ^{−1/2}e^{B/τ+nτ}dσ − 𝔅₀(B, n)| ≤ (2π)⁻¹(2 + t)e^{nt + V/(18λt)}/√t`,
`τ = t(1 + iσ)`. -/
theorem n75_b3_hank6 {t n : ℝ} (ht : 0 < t) (hn : 1 ≤ n) :
    ‖((t / (2 * π) : ℝ) : ℂ) *
        (∫ σ in (-√15 : ℝ)..0, n60d_g n75_b3_B6 n 0 ((t : ℂ) * (1 + σ * I))) -
      n60d_B n75_b3_B6 n 0‖ ≤
      (2 * π)⁻¹ * ((2 + t) * Real.exp (n * t + Vcl / (18 * √15 * t)) / √t) := by
  have hV := n71_f_Vpos
  have hn0 : 0 < n := by linarith
  have hl0 : 0 < √15 := Real.sqrt_pos.2 (by norm_num)
  have hl1 : 1 ≤ √15 := Real.le_sqrt_of_sq_le (by norm_num)
  set Et : ℝ := n * t + Vcl / (18 * √15 * t)
  have hntE : n * t ≤ Et := by
    simp only [Et]; have : 0 ≤ Vcl / (18 * √15 * t) := by positivity
    linarith
  have ha := n60d_p199_a n75_b3_B6 (n := n) hn0 (mul_pos hl0 ht) ht ht 0
  set g : ℂ → ℂ := n60d_g n75_b3_B6 n 0
  have hcv := n60d_continuous_g_vert n75_b3_B6 n 0 ht
  have hvi : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ ↦ g (t + y * I) * I) volume a b :=
    fun a b ↦ (hcv.mul continuous_const).intervalIntegrable a b
  set lo := ∫ x in Iic t, g (x - (√15 * t : ℝ) * I)
  set up := ∫ x in Iic t, g (x + t * I)
  set vp := ∫ y in (0 : ℝ)..t, g (t + y * I) * I
  set S := ∫ σ in (-√15 : ℝ)..0, g ((t : ℂ) * (1 + σ * I))
  have hsub : ∫ y in (-(√15 * t))..0, g (t + y * I) * I = t * I * S := by
    have h := intervalIntegral.integral_comp_mul_left (a := -√15) (b := 0)
      (fun y : ℝ ↦ g (t + y * I) * I) ht.ne'
    rw [mul_zero, mul_neg, mul_comm t (√15)] at h
    have e : ∀ σ : ℝ, g (t + ((t * σ : ℝ) : ℂ) * I) * I = g ((t : ℂ) * (1 + σ * I)) * I :=
      fun σ ↦ by congr 2; push_cast; ring
    simp only [e, intervalIntegral.integral_mul_const] at h
    rw [Complex.real_smul] at h
    push_cast at h
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [intervalIntegral.integral_mul_const]
    have h2 : (∫ y in (-(√15 * t))..0, g (t + y * I)) * I = t * (S * I) := by
      simp only [S]; rw [h, ← mul_assoc, mul_inv_cancel₀ ht', one_mul]
    rw [h2]; ring
  have hH : n60d_H n75_b3_B6 n 0 (√15 * t) t t = lo + (t * I * S + vp) - up := by
    rw [n60d_H, ← intervalIntegral.integral_add_adjacent_intervals (hvi _ 0) (hvi 0 _), hsub]
  have hdiff : ((t / (2 * π) : ℝ) : ℂ) * S - n60d_B n75_b3_B6 n 0 =
      -((2 * π * I)⁻¹ * (lo + vp - up)) := by
    rw [← ha, hH]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp; ring
  have hsq : 0 < √t := Real.sqrt_pos.2 ht
  -- a ray bound
  have hray : ∀ (c : ℝ) (f : ℝ → ℂ), (∀ y ≤ t, ‖f y‖ ≤ Real.exp (c + n * y) / √t) →
      ‖∫ y in Iic t, f y‖ ≤ Real.exp (c + n * t) / √t := by
    intro c f hf
    have hb : ∀ y ≤ t, ‖f y‖ ≤ Real.exp (c + n * t - t) / √t * Real.exp y := by
      intro y hy
      refine (hf y hy).trans ?_
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hsq.le
      nlinarith [mul_nonneg (sub_nonneg.2 hn) (sub_nonneg.2 hy)]
    refine (n60d_ray_le hb).trans (le_of_eq ?_)
    rw [div_mul_eq_mul_div, ← Real.exp_add]; ring_nf
  -- the lower ray
  have hlo : ‖lo‖ ≤ Real.exp Et / √t := by
    refine (hray (Vcl / (18 * √15 * t)) _ fun y hy ↦ ?_).trans
      (le_of_eq (by simp only [Et]; ring_nf))
    have hne : (y : ℂ) - (√15 * t : ℝ) * I ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; nlinarith
    have h1 : t ≤ ‖(y : ℂ) - (√15 * t : ℝ) * I‖ := by
      have := Complex.abs_im_le_norm ((y : ℂ) - (√15 * t : ℝ) * I)
      simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_sub, abs_neg] at this
      rw [abs_of_pos (by positivity)] at this; nlinarith
    refine (n75_b3_norm_g0 hne ht h1 n).trans ?_
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hsq.le
    have e : (y : ℂ) - (√15 * t : ℝ) * I = y + ((-(√15 * t)) : ℝ) * I := by push_cast; ring
    have hre : ((y : ℂ) + ((-(√15 * t)) : ℝ) * I).re = y := by simp
    rw [e, n75_b3_B6_re, hre]
    have hlt : 0 < √15 * t := by positivity
    have : -(Vcl * -(√15 * t)) / (18 * (y ^ 2 + (-(√15 * t)) ^ 2)) ≤ Vcl / (18 * √15 * t) := by
      rw [div_le_div_iff₀ (by nlinarith [sq_nonneg y]) (by positivity)]
      have : 0 ≤ Vcl * (√15 * t) * 18 * y ^ 2 := by positivity
      nlinarith
    linarith
  -- the upper ray
  have hup : ‖up‖ ≤ Real.exp (n * t) / √t := by
    have := hray 0 (fun y ↦ g (y + t * I)) fun y hy ↦ by
      have hne : (y : ℂ) + t * I ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith
      have h1 : t ≤ ‖(y : ℂ) + t * I‖ := by
        have := Complex.abs_im_le_norm ((y : ℂ) + t * I); simp at this
        rwa [abs_of_pos ht] at this
      refine (n75_b3_norm_g0 hne ht h1 n).trans ?_
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hsq.le
      have hre : ((y : ℂ) + (t : ℂ) * I).re = y := by simp
      rw [n75_b3_B6_re, hre]
      have : -(Vcl * t) / (18 * (y ^ 2 + t ^ 2)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
      linarith
    simpa using this
  -- the upper half of the segment
  have hvp : ‖vp‖ ≤ Real.exp (n * t) / √t * t := by
    have hb : ∀ y ∈ Ι 0 t, ‖g (t + y * I) * I‖ ≤ Real.exp (n * t) / √t := by
      intro y hy
      rw [uIoc_of_le ht.le] at hy
      have hne : (t : ℂ) + y * I ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      rw [norm_mul, norm_I, mul_one]
      have h1 : t ≤ ‖(t : ℂ) + y * I‖ := by
        have := Complex.re_le_norm ((t : ℂ) + y * I); simpa using this
      refine (n75_b3_norm_g0 hne ht h1 n).trans ?_
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hsq.le
      have hre : ((t : ℂ) + (y : ℂ) * I).re = t := by simp
      rw [n75_b3_B6_re, hre]
      have : -(Vcl * y) / (18 * (t ^ 2 + y ^ 2)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith [hy.1]) (by positivity)
      linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    rw [sub_zero, abs_of_pos ht]
  -- assembling
  rw [hdiff, norm_neg, norm_mul, norm_inv]
  have h2π : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [h2π]
  gcongr
  have hn1 : ‖lo + vp - up‖ ≤ ‖lo‖ + ‖vp‖ + ‖up‖ := by
    have := norm_sub_le (lo + vp) up; have := norm_add_le lo vp; linarith
  refine hn1.trans ?_
  have h1 : Real.exp (n * t) ≤ Real.exp Et := Real.exp_le_exp.2 hntE
  have h1' : Real.exp (n * t) / √t ≤ Real.exp Et / √t := by gcongr
  have h3 : Real.exp (n * t) / √t * t ≤ Real.exp Et / √t * t := by gcongr
  have e : (2 + t) * Real.exp Et / √t = Real.exp Et / √t + Real.exp Et / √t * t +
      Real.exp Et / √t := by ring
  rw [e]
  have : ‖lo‖ ≤ Real.exp Et / √t := hlo
  linarith

end MockTheta.N75
