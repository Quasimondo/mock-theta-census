module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Laplace's method on a half-line with an exponential amplitude, uniformly in the amplitude

For complex `t → 0` and `f ≈ e^{V(s)/t}e^{ℓs}` near `s = 0⁺`, `V(s) = V₀ + Bs²/2 + A₃s³ + O(s⁴)`,
`Re((V(s) − V₀)|t|/t) ≤ −c·min(s², s)`:
`∫₀^∞ f = e^{V₀/t}(½(π/b)^{1/2} + ℓ/(2b) + (A₃/t)/(2b²)) + O((1 + Λ²)|t|^{3/2}|e^{V₀/t}|)`,
`b = −B/(2t)`, uniformly in `|ℓ| ≤ Λ` with `Λ³|t| ≤ 1` (`laplace_half_unif`). The constant
depends only on `c, r, C₄, Φ₃, C`, not on `ℓ`: the amplitude is expanded only on `s ≤ |t|^{1/3}`.
The three terms are the half-line Gaussian moments of orders `0, 1, 3`
(`integral_gaussian_complex_Ioi`, `integral_mul_cexp_neg_mul_sq`, `lhu_moment3`); for two rays
through a saddle in opposite (or any two descent) directions the odd moments cancel.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-- `x³e^{−bx²}` is integrable on `(0, ∞)` for `Re b > 0`. -/
theorem lhu_integrableOn_cube {b : ℂ} (hb : 0 < b.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ 3 * cexp (-b * (x : ℂ) ^ 2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (s := 3) hb (by norm_num)
  have hc : Continuous fun x : ℝ ↦ (x : ℂ) ^ 3 * cexp (-b * (x : ℂ) ^ 2) := by fun_prop
  refine Integrable.mono' h hc.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x (hx : 0 < x) ↦ ?_))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le, norm_cexp_neg_mul_sq,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- `∫₀^∞ x³e^{−bx²} dx = 1/(2b²)` for `Re b > 0`. -/
theorem lhu_moment3 {b : ℂ} (hb : 0 < b.re) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ 3 * cexp (-b * (x : ℂ) ^ 2) = (2 * b ^ 2)⁻¹ := by
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  set F : ℝ → ℂ := fun x ↦ -((b * (x : ℂ) ^ 2 + 1) * cexp (-b * (x : ℂ) ^ 2)) / (2 * b ^ 2)
  have hd : ∀ x : ℝ, HasDerivAt F ((x : ℂ) ^ 3 * cexp (-b * (x : ℂ) ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := hasDerivAt_id x |>.ofReal_comp
    have h2 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 2) (2 * (x : ℂ)) x := by
      convert h1.pow 2 using 1; simp
    have h3 := ((h2.const_mul (-b)).cexp)
    have h4 := ((h2.const_mul b).add_const 1).mul h3
    convert (h4.neg.div_const (2 * b ^ 2)) using 1
    field_simp
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (b * (x : ℂ) ^ 2 + 1) * cexp (-b * (x : ℂ) ^ 2)) atTop
        (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre := hb
      have hb' : 0 < b.re / 2 := by positivity
      have hk : Tendsto (fun x : ℝ ↦ (‖b‖ * x ^ 2 + 1) * Real.exp (-b.re * x ^ 2)) atTop
          (𝓝 0) := by
        have e1 : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
        have e2 : Tendsto (fun y : ℝ ↦ (‖b‖ * y + 1) * Real.exp (-b.re * y)) atTop (𝓝 0) := by
          have h3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
            (tendsto_id.const_mul_atTop hre)
          have h4 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
            (tendsto_id.const_mul_atTop hre)
          have h5 := (h3.const_mul (‖b‖ / b.re)).add h4
          simp only [mul_zero, add_zero] at h5
          refine h5.congr' (Eventually.of_forall fun y ↦ ?_)
          simp only [Function.comp, id, pow_one, pow_zero, one_mul]
          field_simp
        exact e2.comp e1
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hk
      rw [norm_mul, norm_cexp_neg_mul_sq]
      gcongr
      refine (norm_add_le _ _).trans ?_
      simp [norm_pow, Complex.norm_real, sq_abs]
    simpa [F] using (h1.neg.div_const (2 * b ^ 2))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt
    (fun x _ ↦ hd x) (lhu_integrableOn_cube hb) hlim]
  simp only [F]
  push_cast
  field_simp
  simp

/-- `s^{2m}e^{−cs²/T} ≤ m!(2T/c)^m e^{−cs²/(2T)}`. -/
theorem lhu_gauss_pow_le {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (s : ℝ) (m : ℕ) :
    s ^ (2 * m) * Real.exp (-(c * s ^ 2 / T)) ≤
      m.factorial * (2 * T / c) ^ m * Real.exp (-(c * s ^ 2 / (2 * T))) := by
  set y := c * s ^ 2 / (2 * T) with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 := Real.pow_div_factorial_le_exp (x := y) hy0 m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hf] at h1
  have hs : s ^ (2 * m) = (2 * T / c) ^ m * y ^ m := by
    rw [hy, ← mul_pow, pow_mul]
    congr 1
    field_simp
  have he : Real.exp (-(c * s ^ 2 / T)) = Real.exp (-y) * Real.exp (-y) := by
    rw [← Real.exp_add]; congr 1; rw [hy]; field_simp; ring
  rw [hs, he]
  have hA : 0 ≤ (2 * T / c) ^ m := by positivity
  have hE : 0 ≤ Real.exp (-y) := (Real.exp_pos _).le
  have hy1 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  calc (2 * T / c) ^ m * y ^ m * (Real.exp (-y) * Real.exp (-y))
      ≤ (2 * T / c) ^ m * (Real.exp y * m.factorial) * (Real.exp (-y) * Real.exp (-y)) := by
        gcongr
    _ = m.factorial * (2 * T / c) ^ m * Real.exp (-y) := by
        rw [show (2 * T / c) ^ m * (Real.exp y * m.factorial) * (Real.exp (-y) * Real.exp (-y))
          = m.factorial * (2 * T / c) ^ m * Real.exp (-y) * (Real.exp y * Real.exp (-y)) by ring,
          hy1, mul_one]

/-- `e^{−y} ≤ n!/yⁿ` for `y > 0`. -/
theorem lhu_exp_neg_le {y : ℝ} (hy : 0 < y) (n : ℕ) :
    Real.exp (-y) ≤ n.factorial / y ^ n := by
  have h1 := Real.pow_div_factorial_le_exp (x := y) hy.le n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ hf] at h1
  linarith

/-- `‖e^{z/t}‖ = exp(Re(z|t|/t)/|t|)`. -/
theorem lhu_norm_exp_div {t : ℂ} (ht : t ≠ 0) (z : ℂ) :
    ‖cexp (z / t)‖ = Real.exp ((z * (((‖t‖ : ℝ) : ℂ) / t)).re / ‖t‖) := by
  have hT : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 ht).ne'
  rw [Complex.norm_exp]
  congr 1
  have : z / t = (z * (((‖t‖ : ℝ) : ℂ) / t)) / (‖t‖ : ℝ) := by field_simp
  rw [this, Complex.div_ofReal_re]

/-- `‖e^z e^y − (1 + y + A)‖ ≤ ‖z‖²e^{‖z‖}e^{‖y‖} + ‖z − A‖e^{‖y‖} + ‖A‖‖y‖e^{‖y‖} + ‖y‖²`
for `‖y‖ ≤ 1`. -/
theorem lhu_Q (z y A : ℂ) (hy : ‖y‖ ≤ 1) :
    ‖cexp z * cexp y - (1 + y + A)‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ * Real.exp ‖y‖ +
      ‖z - A‖ * Real.exp ‖y‖ + ‖A‖ * (‖y‖ * Real.exp ‖y‖) + ‖y‖ ^ 2 := by
  have e : cexp z * cexp y - (1 + y + A) = (cexp z - 1 - z) * cexp y + (z - A) * cexp y +
      A * (cexp y - 1) + (cexp y - 1 - y) := by ring
  have h1 : ‖cexp z - 1 - z‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ := by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp z 2
    simpa [Finset.sum_range_succ, sub_sub] using this
  have h2 : ‖cexp y - 1‖ ≤ ‖y‖ * Real.exp ‖y‖ := by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp y 1
    simpa using this
  have h3 := Complex.norm_exp_sub_one_sub_id_le hy
  have h4 : ‖cexp y‖ ≤ Real.exp ‖y‖ := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (re_le_norm y)
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) h3)
  · rw [norm_mul]; gcongr
  · rw [norm_mul]; gcongr
  · rw [norm_mul]; gcongr

set_option maxHeartbeats 800000 in
-- a long chain of elementary estimates
/-- The local pointwise estimate of `laplace_half_unif` (`0 < s ≤ |t|^{1/3}`):
`f = e^{V₀/t}e^{−bs²}e^z·e^y + O(CTe^{Λs}|e^{V/t}|)` against `e^{V₀/t}e^{−bs²}(1 + y + A′)`. -/
theorem lhu_local {c T Λ C C₄ Φ3 E0 s : ℝ} (hc : 0 < c) (hT : 0 < T) (hs : 0 < s)
    (hs3 : s ^ 3 ≤ T) (hs1 : s ≤ 1) (hΛs : Λ * s ≤ 1) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C)
    (hC₄ : 0 ≤ C₄) (hΦ3 : 0 ≤ Φ3) {fs eV e0 eG z y A' : ℂ} (heV : eV = e0 * eG * cexp z)
    (hfl : ‖fs - eV * cexp y‖ ≤ C * T * Real.exp (Λ * s) * ‖eV‖)
    (hVs : ‖eV‖ ≤ E0 * Real.exp (-(c * s ^ 2 / T))) (hG : ‖eG‖ ≤ Real.exp (-(c * s ^ 2 / T)))
    (he0 : ‖e0‖ = E0) (hyn : ‖y‖ ≤ Λ * s) (hzA : ‖z - A'‖ ≤ C₄ * s ^ 4 / T)
    (hAn : ‖A'‖ ≤ Φ3 * s ^ 3 / T) :
    ‖fs - e0 * (eG * (1 + y + A'))‖ ≤ (3 * C + 144 * (Φ3 + C₄) ^ 2 * Real.exp (Φ3 + C₄) / c ^ 3
      + 24 * C₄ / c ^ 2 + 24 * Φ3 / c ^ 2 + 2 / c) * (1 + Λ ^ 2) * T * E0 *
        Real.exp (-(c / (2 * T)) * s ^ 2) := by
  set P := Φ3 + C₄ with hP
  have hP0 : 0 ≤ P := by positivity
  have hE00 : 0 ≤ E0 := he0 ▸ norm_nonneg _
  have hy1 : ‖y‖ ≤ 1 := hyn.trans hΛs
  have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hey : Real.exp ‖y‖ ≤ 3 := (Real.exp_le_exp.2 hy1).trans h3
  have hel : Real.exp (Λ * s) ≤ 3 := (Real.exp_le_exp.2 hΛs).trans h3
  have hzn : ‖z‖ ≤ P * s ^ 3 / T := by
    have h1 : ‖z‖ ≤ ‖z - A'‖ + ‖A'‖ := by
      calc ‖z‖ = ‖(z - A') + A'‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have h4 : s ^ 4 ≤ s ^ 3 := by
      have := pow_pos hs 3
      calc s ^ 4 = s ^ 3 * s := by ring
        _ ≤ s ^ 3 * 1 := by gcongr
        _ = s ^ 3 := mul_one _
    have h2 : C₄ * s ^ 4 / T ≤ C₄ * s ^ 3 / T := by gcongr
    calc ‖z‖ ≤ C₄ * s ^ 4 / T + Φ3 * s ^ 3 / T := h1.trans (add_le_add hzA hAn)
      _ ≤ C₄ * s ^ 3 / T + Φ3 * s ^ 3 / T := by linarith
      _ = P * s ^ 3 / T := by rw [hP]; ring
  have hzP : ‖z‖ ≤ P := by
    refine hzn.trans ?_
    rw [div_le_iff₀ hT]; exact mul_le_mul_of_nonneg_left hs3 hP0
  set g := Real.exp (-(c * s ^ 2 / T)) with hg
  have hg0 : 0 ≤ g := (Real.exp_pos _).le
  have hQ' : ‖cexp z * cexp y - (1 + y + A')‖ ≤
      3 * P ^ 2 * Real.exp P * s ^ 6 / T ^ 2 + 3 * C₄ * s ^ 4 / T +
        3 * Φ3 * Λ * s ^ 4 / T + Λ ^ 2 * s ^ 2 := by
    refine (lhu_Q z y A' hy1).trans ?_
    have e1 : ‖z‖ ^ 2 ≤ P ^ 2 * s ^ 6 / T ^ 2 := by
      calc ‖z‖ ^ 2 ≤ (P * s ^ 3 / T) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzn 2
        _ = P ^ 2 * s ^ 6 / T ^ 2 := by ring
    have e2 : Real.exp ‖z‖ ≤ Real.exp P := Real.exp_le_exp.2 hzP
    have e3 : ‖y‖ ^ 2 ≤ Λ ^ 2 * s ^ 2 := by
      calc ‖y‖ ^ 2 ≤ (Λ * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hyn 2
        _ = _ := by ring
    have t1 : ‖z‖ ^ 2 * Real.exp ‖z‖ * Real.exp ‖y‖ ≤
        P ^ 2 * s ^ 6 / T ^ 2 * Real.exp P * 3 := by gcongr
    have t2 : ‖z - A'‖ * Real.exp ‖y‖ ≤ C₄ * s ^ 4 / T * 3 := by gcongr
    have t3 : ‖A'‖ * (‖y‖ * Real.exp ‖y‖) ≤ Φ3 * s ^ 3 / T * (Λ * s * 3) := by gcongr
    have : P ^ 2 * s ^ 6 / T ^ 2 * Real.exp P * 3 + C₄ * s ^ 4 / T * 3 +
        Φ3 * s ^ 3 / T * (Λ * s * 3) + Λ ^ 2 * s ^ 2 = 3 * P ^ 2 * Real.exp P * s ^ 6 / T ^ 2 +
        3 * C₄ * s ^ 4 / T + 3 * Φ3 * Λ * s ^ 4 / T + Λ ^ 2 * s ^ 2 := by ring
    linarith
  have hsplit : fs - e0 * (eG * (1 + y + A')) = (fs - eV * cexp y) +
      e0 * eG * (cexp z * cexp y - (1 + y + A')) := by rw [heV]; ring
  set Q := 3 * P ^ 2 * Real.exp P * s ^ 6 / T ^ 2 + 3 * C₄ * s ^ 4 / T +
    3 * Φ3 * Λ * s ^ 4 / T + Λ ^ 2 * s ^ 2 with hQdef
  have hloc : ‖fs - e0 * (eG * (1 + y + A'))‖ ≤ E0 * g * (3 * C * T + Q) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, he0]
    have h1' : ‖fs - eV * cexp y‖ ≤ C * T * 3 * (E0 * g) := by
      refine hfl.trans ?_
      gcongr
    have h2 : E0 * ‖eG‖ * ‖cexp z * cexp y - (1 + y + A')‖ ≤ E0 * g * Q := by gcongr
    nlinarith
  set G := Real.exp (-(c * s ^ 2 / (2 * T))) with hGdef
  have m6 := lhu_gauss_pow_le hc hT s 3
  have m4 := lhu_gauss_pow_le hc hT s 2
  have m2 := lhu_gauss_pow_le hc hT s 1
  have m0 : g ≤ G := Real.exp_le_exp.2 (by
    have : c * s ^ 2 / (2 * T) ≤ c * s ^ 2 / T := by
      gcongr; linarith
    linarith)
  norm_num [Nat.factorial] at m6 m4 m2
  rw [← hg, ← hGdef] at m6 m4 m2
  have hG0 : 0 ≤ G := (Real.exp_pos _).le
  have k1 : s ^ 6 * g ≤ 6 * (2 * T / c) ^ 3 * G := by linarith
  have k2 : s ^ 4 * g ≤ 2 * (2 * T / c) ^ 2 * G := by linarith
  have k3 : s ^ 2 * g ≤ 2 * T / c * G := by linarith
  have l1 : 3 * P ^ 2 * Real.exp P * s ^ 6 / T ^ 2 * g ≤
      T * G * (144 * P ^ 2 * Real.exp P / c ^ 3) := by
    have : 3 * P ^ 2 * Real.exp P * s ^ 6 / T ^ 2 * g =
        3 * P ^ 2 * Real.exp P / T ^ 2 * (s ^ 6 * g) := by ring
    rw [this]
    calc 3 * P ^ 2 * Real.exp P / T ^ 2 * (s ^ 6 * g)
        ≤ 3 * P ^ 2 * Real.exp P / T ^ 2 * (6 * (2 * T / c) ^ 3 * G) := by gcongr
      _ = _ := by field_simp; ring
  have l2 : 3 * C₄ * s ^ 4 / T * g ≤ T * G * (24 * C₄ / c ^ 2) := by
    have : 3 * C₄ * s ^ 4 / T * g = 3 * C₄ / T * (s ^ 4 * g) := by ring
    rw [this]
    calc 3 * C₄ / T * (s ^ 4 * g) ≤ 3 * C₄ / T * (2 * (2 * T / c) ^ 2 * G) := by gcongr
      _ = _ := by field_simp; ring
  have l3 : 3 * Φ3 * Λ * s ^ 4 / T * g ≤ T * G * (24 * Φ3 / c ^ 2) * Λ := by
    have : 3 * Φ3 * Λ * s ^ 4 / T * g = 3 * Φ3 * Λ / T * (s ^ 4 * g) := by ring
    rw [this]
    calc 3 * Φ3 * Λ / T * (s ^ 4 * g) ≤ 3 * Φ3 * Λ / T * (2 * (2 * T / c) ^ 2 * G) := by
          gcongr
      _ = _ := by field_simp; ring
  have l4 : Λ ^ 2 * s ^ 2 * g ≤ T * G * (2 / c) * Λ ^ 2 := by
    have : Λ ^ 2 * s ^ 2 * g = Λ ^ 2 * (s ^ 2 * g) := by ring
    rw [this]
    calc Λ ^ 2 * (s ^ 2 * g) ≤ Λ ^ 2 * (2 * T / c * G) := by gcongr
      _ = _ := by field_simp
  have l5 : 3 * C * T * g ≤ T * G * (3 * C) := by
    have : 3 * C * T * g ≤ 3 * C * T * G := by gcongr
    linarith
  have hTG : 0 ≤ T * G := by positivity
  have hΛ1 : Λ ≤ 1 + Λ ^ 2 := by
    have h := sq_nonneg (Λ - 1)
    have e : (Λ - 1) ^ 2 = Λ ^ 2 - 2 * Λ + 1 := by ring
    rw [e] at h
    linarith [sq_nonneg Λ]
  have hL1 : 1 ≤ 1 + Λ ^ 2 := le_add_of_nonneg_right (sq_nonneg Λ)
  have q1 : T * G * (24 * Φ3 / c ^ 2) * Λ ≤ T * G * (24 * Φ3 / c ^ 2) * (1 + Λ ^ 2) := by
    gcongr
  have q2 : T * G * (2 / c) * Λ ^ 2 ≤ T * G * (2 / c) * (1 + Λ ^ 2) := by gcongr; linarith
  have q3 : ∀ X : ℝ, 0 ≤ X → T * G * X ≤ T * G * X * (1 + Λ ^ 2) := fun X hX ↦
    le_mul_of_one_le_right (by positivity) hL1
  have q4 := q3 (144 * P ^ 2 * Real.exp P / c ^ 3) (by positivity)
  have q5 := q3 (24 * C₄ / c ^ 2) (by positivity)
  have q6 := q3 (3 * C) (by positivity)
  have hsum : E0 * g * (3 * C * T + Q) = E0 * (3 * C * T * g +
      3 * P ^ 2 * Real.exp P * s ^ 6 / T ^ 2 * g + 3 * C₄ * s ^ 4 / T * g +
      3 * Φ3 * Λ * s ^ 4 / T * g + Λ ^ 2 * s ^ 2 * g) := by rw [hQdef]; ring
  have hK : (3 * C + 144 * P ^ 2 * Real.exp P / c ^ 3 + 24 * C₄ / c ^ 2 + 24 * Φ3 / c ^ 2 +
      2 / c) * (1 + Λ ^ 2) * T * E0 * Real.exp (-(c / (2 * T)) * s ^ 2) =
      E0 * (T * G * (3 * C) * (1 + Λ ^ 2) +
        T * G * (144 * P ^ 2 * Real.exp P / c ^ 3) * (1 + Λ ^ 2) +
        T * G * (24 * C₄ / c ^ 2) * (1 + Λ ^ 2) +
        T * G * (24 * Φ3 / c ^ 2) * (1 + Λ ^ 2) + T * G * (2 / c) * (1 + Λ ^ 2)) := by
    rw [hGdef, show -(c / (2 * T)) * s ^ 2 = -(c * s ^ 2 / (2 * T)) by ring]; ring
  refine hloc.trans ?_
  rw [hsum, hK]
  gcongr ?_ * ?_
  linarith

/-- The tail pointwise estimate of `laplace_half_unif` (`s > δ = |t|^{1/3}`). -/
theorem lhu_tail {c T δ Λ C Φ3 E0 s : ℝ} (hc : 0 < c) (hT : 0 < T) (hT1 : T ≤ 1)
    (hδ0 : 0 < δ) (hδs : δ < s) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) (hΦ3 : 0 ≤ Φ3) (hE00 : 0 ≤ E0)
    (hrate : C + Λ + 1 ≤ c * δ / (2 * T)) {F M : ℝ}
    (hF : F ≤ C * Real.exp ((C + Λ) * s) * (E0 * Real.exp (-(c * δ / T) * s)))
    (hM : M ≤ E0 * (Real.exp (-(c * δ / T) * s) * (1 + Λ * s + Φ3 * s ^ 3 / T))) :
    F + M ≤ (C + 2 + 6 * Φ3) / T * E0 * Real.exp (-(c * δ / (2 * T) * δ / 2)) *
      Real.exp (-(c * δ / (2 * T) / 2) * s) := by
  have hs : 0 < s := hδ0.trans hδs
  set a := c * δ / (2 * T) with ha
  have hpoly : 1 + Λ * s + Φ3 * s ^ 3 / T ≤ (2 + 6 * Φ3) / T * Real.exp ((Λ + 1) * s) := by
    have e1 : (1 : ℝ) ≤ Real.exp ((Λ + 1) * s) := Real.one_le_exp (by positivity)
    have e2 : Λ * s ≤ Real.exp ((Λ + 1) * s) := by
      have := Real.add_one_le_exp (Λ * s)
      have : Real.exp (Λ * s) ≤ Real.exp ((Λ + 1) * s) := Real.exp_le_exp.2 (by nlinarith)
      linarith
    have e3 : s ^ 3 ≤ 6 * Real.exp ((Λ + 1) * s) := by
      have h := Real.pow_div_factorial_le_exp (x := s) hs.le 3
      norm_num [Nat.factorial] at h
      have : Real.exp s ≤ Real.exp ((Λ + 1) * s) := Real.exp_le_exp.2 (by nlinarith)
      linarith
    have hX := Real.exp_pos ((Λ + 1) * s)
    rw [div_mul_eq_mul_div, le_div_iff₀ hT]
    have : (1 + Λ * s + Φ3 * s ^ 3 / T) * T = T + Λ * s * T + Φ3 * s ^ 3 := by
      field_simp
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left e3 hΦ3]
  have hexp : ∀ X : ℝ, X ≤ C + Λ + 1 →
      Real.exp (X * s) * Real.exp (-(c * δ / T) * s) ≤
        Real.exp (-(a * δ / 2)) * Real.exp (-(a / 2) * s) := by
    intro X hX
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : X * s ≤ a * s := by
      have := hX.trans hrate; nlinarith
    have h2 : a * s - c * δ / T * s = -(a * s) := by rw [ha]; field_simp; ring
    have ha0 : 0 < a := by positivity
    have h3 : a * δ ≤ a * s := by gcongr
    nlinarith
  have hC1 : C ≤ C / T := by rw [le_div_iff₀ hT]; nlinarith
  have hM' : M ≤ E0 * ((2 + 6 * Φ3) / T *
      (Real.exp ((Λ + 1) * s) * Real.exp (-(c * δ / T) * s))) := by
    refine hM.trans ?_
    have := mul_le_mul_of_nonneg_left hpoly (Real.exp_pos (-(c * δ / T) * s)).le
    have e : Real.exp (-(c * δ / T) * s) * ((2 + 6 * Φ3) / T * Real.exp ((Λ + 1) * s)) =
      (2 + 6 * Φ3) / T * (Real.exp ((Λ + 1) * s) * Real.exp (-(c * δ / T) * s)) := by ring
    rw [e] at this
    gcongr
  have hF' : F ≤ E0 * (C * (Real.exp ((C + Λ) * s) * Real.exp (-(c * δ / T) * s))) := by
    refine hF.trans (le_of_eq (by ring))
  have hA := hexp (C + Λ) (by linarith)
  have hB := hexp (Λ + 1) (by linarith)
  have hX0 : 0 ≤ Real.exp (-(a * δ / 2)) * Real.exp (-(a / 2) * s) := by positivity
  have h1 : E0 * (C * (Real.exp ((C + Λ) * s) * Real.exp (-(c * δ / T) * s))) ≤
      E0 * (C * (Real.exp (-(a * δ / 2)) * Real.exp (-(a / 2) * s))) := by gcongr
  have h2 : E0 * ((2 + 6 * Φ3) / T *
      (Real.exp ((Λ + 1) * s) * Real.exp (-(c * δ / T) * s))) ≤
      E0 * ((2 + 6 * Φ3) / T * (Real.exp (-(a * δ / 2)) * Real.exp (-(a / 2) * s))) := by
    gcongr
  calc F + M ≤ E0 * (C * (Real.exp (-(a * δ / 2)) * Real.exp (-(a / 2) * s)) +
        (2 + 6 * Φ3) / T * (Real.exp (-(a * δ / 2)) * Real.exp (-(a / 2) * s))) := by
        rw [mul_add]; linarith
    _ ≤ E0 * (C / T * (Real.exp (-(a * δ / 2)) * Real.exp (-(a / 2) * s)) +
        (2 + 6 * Φ3) / T * (Real.exp (-(a * δ / 2)) * Real.exp (-(a / 2) * s))) := by
      gcongr
    _ = (C + 2 + 6 * Φ3) / T * E0 * Real.exp (-(a * δ / 2)) * Real.exp (-(a / 2) * s) := by
      ring

set_option maxHeartbeats 1000000 in
-- assembling the local and tail estimates
/-- **Laplace's method on a half-line, uniformly in the amplitude `e^{ℓs}`**: see the module
docstring; `b = −B/(2t)`, the bound holds for all `|ℓ| ≤ Λ` with `Λ³|t| ≤ 1`. -/
theorem laplace_half_unif {c r C₄ Φ3 C : ℝ} (hc : 0 < c) (hr : 0 < r) (hC₄ : 0 ≤ C₄)
    (hΦ3 : 0 ≤ Φ3) (hC : 0 ≤ C) :
    ∃ T₀ > 0, ∃ K : ℝ, ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ T₀ → ∀ (Λ : ℝ) (l V0 B A3 : ℂ) (V f : ℝ → ℂ),
      0 ≤ Λ → Λ ^ 3 * ‖t‖ ≤ 1 → ‖l‖ ≤ Λ → ‖A3‖ ≤ Φ3 →
      (B * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(2 * c) →
      AEStronglyMeasurable f (volume.restrict (Ioi 0)) →
      (∀ s : ℝ, 0 < s → s ≤ r → ‖V s - V0 - B / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4) →
      (∀ s : ℝ, 0 < s → ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) s)) →
      (∀ s : ℝ, 0 < s → ‖f s‖ ≤ C * Real.exp ((C + Λ) * s) * ‖cexp (V s / t)‖) →
      (∀ s : ℝ, 0 < s → s ≤ r → ‖f s - cexp (V s / t) * cexp (l * s)‖ ≤
        C * ‖t‖ * Real.exp (Λ * s) * ‖cexp (V s / t)‖) →
      IntegrableOn f (Ioi 0) ∧
      ‖(∫ s in Ioi 0, f s) - cexp (V0 / t) * ((π / (-B / (2 * t))) ^ (1 / 2 : ℂ) / 2 +
          l * (2 * (-B / (2 * t)))⁻¹ + A3 / t * (2 * (-B / (2 * t)) ^ 2)⁻¹)‖ ≤
        K * (1 + Λ ^ 2) * (‖t‖ * √‖t‖) * ‖cexp (V0 / t)‖ := by
  have hpi := Real.pi_pos
  set K₅ := 3 * C + 144 * (Φ3 + C₄) ^ 2 * Real.exp (Φ3 + C₄) / c ^ 3 + 24 * C₄ / c ^ 2 +
    24 * Φ3 / c ^ 2 + 2 / c with hK₅
  set K₄ := C + 2 + 6 * Φ3 with hK₄
  set K₆ := 4 * K₄ / c * 5040 * (4 / c) ^ 7 with hK₆
  set η := min (min 1 r) (c / (2 * (C + 2))) with hη
  have hη0 : 0 < η := lt_min (lt_min one_pos hr) (by positivity)
  refine ⟨η ^ 3, by positivity, K₅ * (√(2 * π / c) / 2) + K₆, ?_⟩
  intro t ht htT Λ l V0 B A3 V f hΛ hΛ3 hl hA3 hB hfm hTay hL1 hfb hfl
  set T := ‖t‖ with hTdef
  have hT : 0 < T := norm_pos_iff.2 ht
  set δ := T ^ (((3 : ℕ) : ℝ)⁻¹) with hδdef
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hT _
  have hδ3 : δ ^ 3 = T := Real.rpow_inv_natCast_pow hT.le (by norm_num)
  have hδη : δ ≤ η := by
    have : δ ^ 3 ≤ η ^ 3 := hδ3 ▸ htT
    exact (pow_le_pow_iff_left₀ hδ0.le hη0.le (by norm_num)).1 this
  have hδ1 : δ ≤ 1 := hδη.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδr : δ ≤ r := hδη.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδc : δ * (2 * (C + 2)) ≤ c := by
    have h := hδη.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h
  have hΛδ : Λ * δ ≤ 1 := by
    have : (Λ * δ) ^ 3 ≤ 1 := by rw [mul_pow, hδ3]; exact hΛ3
    exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 this
  have hT1 : T ≤ 1 := by rw [← hδ3]; exact pow_le_one₀ hδ0.le hδ1
  set u : ℂ := ((T : ℝ) : ℂ) / t with hu
  set E0 := ‖cexp (V0 / t)‖ with hE0
  have hE00 : 0 ≤ E0 := norm_nonneg _
  set b : ℂ := -B / (2 * t) with hb
  have hTc : ((T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hbu : b = -(B * u) / ((2 * T : ℝ) : ℂ) := by
    rw [hb, hu]; push_cast; field_simp
  have hbre : c / T ≤ b.re := by
    rw [hbu, Complex.div_ofReal_re, neg_re, le_div_iff₀ (by positivity)]
    have : c / T * (2 * T) = 2 * c := by field_simp
    linarith
  have hbpos : 0 < b.re := lt_of_lt_of_le (by positivity) hbre
  have hnormV : ∀ s : ℝ, 0 < s →
      ‖cexp (V s / t)‖ ≤ E0 * Real.exp (-(c * min (s ^ 2) s) / T) := by
    intro s hs
    have e : cexp (V s / t) = cexp (V0 / t) * cexp ((V s - V0) / t) := by
      rw [← Complex.exp_add]; congr 1; field_simp; ring
    rw [e, norm_mul, lhu_norm_exp_div ht (V s - V0)]
    gcongr
    exact hL1 s hs
  have hnormB : ∀ s : ℝ, ‖cexp (-b * (s : ℂ) ^ 2)‖ ≤ Real.exp (-(c * s ^ 2 / T)) := by
    intro s
    rw [norm_cexp_neg_mul_sq]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_right hbre (sq_nonneg s)
    have e : c * s ^ 2 / T = c / T * s ^ 2 := by ring
    linarith
  -- the comparison function and its integral
  set m : ℝ → ℂ := fun s ↦ cexp (-b * (s : ℂ) ^ 2) * (1 + l * s + A3 / t * (s : ℂ) ^ 3)
    with hm
  have hi0 : IntegrableOn (fun s : ℝ ↦ cexp (-b * (s : ℂ) ^ 2)) (Ioi 0) :=
    (integrable_cexp_neg_mul_sq hbpos).integrableOn
  have hi1 : IntegrableOn (fun s : ℝ ↦ (s : ℂ) * cexp (-b * (s : ℂ) ^ 2)) (Ioi 0) :=
    (integrable_mul_cexp_neg_mul_sq hbpos).integrableOn
  have hi3 := lhu_integrableOn_cube hbpos
  have hmeq : m = fun s : ℝ ↦ cexp (-b * (s : ℂ) ^ 2) + l * ((s : ℂ) * cexp (-b * (s : ℂ) ^ 2)) +
      A3 / t * ((s : ℂ) ^ 3 * cexp (-b * (s : ℂ) ^ 2)) := by
    funext s; simp only [hm]; ring
  have hmint : IntegrableOn m (Ioi 0) := by
    rw [hmeq]; exact (hi0.add (hi1.const_mul l)).add (hi3.const_mul _)
  have hmval : ∫ s in Ioi 0, m s =
      (π / b) ^ (1 / 2 : ℂ) / 2 + l * (2 * b)⁻¹ + A3 / t * (2 * b ^ 2)⁻¹ := by
    have hA : IntegrableOn (fun s : ℝ ↦ cexp (-b * (s : ℂ) ^ 2) +
        l * ((s : ℂ) * cexp (-b * (s : ℂ) ^ 2))) (Ioi 0) := hi0.add (hi1.const_mul l)
    have e : ∫ s in Ioi 0, m s = ∫ s : ℝ in Ioi 0, ((cexp (-b * (s : ℂ) ^ 2) +
        l * ((s : ℂ) * cexp (-b * (s : ℂ) ^ 2))) +
        A3 / t * ((s : ℂ) ^ 3 * cexp (-b * (s : ℂ) ^ 2))) := by rw [hmeq]
    rw [e, integral_add hA (hi3.const_mul _), integral_add hi0 (hi1.const_mul l),
      integral_const_mul, integral_const_mul, integral_gaussian_complex_Ioi hbpos,
      integral_mul_cexp_neg_mul_sq hbpos, lhu_moment3 hbpos]
  -- the pointwise bound
  set a := c * δ / (2 * T) with ha
  have ha0 : 0 < a := by positivity
  set H : ℝ → ℝ := fun s ↦ K₅ * (1 + Λ ^ 2) * T * E0 * Real.exp (-(c / (2 * T)) * s ^ 2) +
    K₄ / T * E0 * Real.exp (-(a * δ / 2)) * Real.exp (-(a / 2) * s) with hH
  have hK₅0 : 0 ≤ K₅ := by positivity
  have hK₄0 : 0 ≤ K₄ := by positivity
  have hrate : C + Λ + 1 ≤ c * δ / (2 * T) := by
    rw [← hδ3]
    have hΛ' : Λ ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; exact hΛδ
    rw [le_div_iff₀ (by positivity)]
    have h1 : (C + Λ + 1) * (2 * δ ^ 3) ≤ (C + 1 / δ + 1) * (2 * δ ^ 3) := by gcongr
    have e : (C + 1 / δ + 1) * (2 * δ ^ 3) = 2 * (C + 1) * δ ^ 3 + 2 * δ ^ 2 := by
      field_simp; ring
    have h2 : δ ^ 3 ≤ δ := by
      calc δ ^ 3 ≤ δ ^ 1 := pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
        _ = δ := pow_one δ
    have h3 : δ ^ 2 ≤ δ := by
      calc δ ^ 2 ≤ δ ^ 1 := pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
        _ = δ := pow_one δ
    have h4 : 2 * (C + 1) * δ ^ 3 ≤ 2 * (C + 1) * δ := by gcongr
    nlinarith
  have hpt : ∀ s : ℝ, 0 < s → ‖f s - cexp (V0 / t) * m s‖ ≤ H s := by
    intro s hs
    have hH1 : 0 ≤ K₅ * (1 + Λ ^ 2) * T * E0 * Real.exp (-(c / (2 * T)) * s ^ 2) := by
      positivity
    have hH2 : 0 ≤ K₄ / T * E0 * Real.exp (-(a * δ / 2)) * Real.exp (-(a / 2) * s) := by
      positivity
    by_cases hsδ : s ≤ δ
    · refine le_trans ?_ (le_add_of_nonneg_right hH2)
      have hs1 : s ≤ 1 := hsδ.trans hδ1
      have hsr : s ≤ r := hsδ.trans hδr
      have hs3 : s ^ 3 ≤ T := by rw [← hδ3]; exact pow_le_pow_left₀ hs.le hsδ 3
      have hmin : min (s ^ 2) s = s ^ 2 := min_eq_left (by nlinarith)
      have hVs := hnormV s hs
      rw [hmin, neg_div] at hVs
      have hloc := lhu_local (fs := f s) (eV := cexp (V s / t)) (e0 := cexp (V0 / t))
        (eG := cexp (-b * (s : ℂ) ^ 2)) (z := (V s - V0 - B / 2 * s ^ 2) / t) (y := l * s)
        (A' := A3 / t * (s : ℂ) ^ 3) hc hT hs hs3 hs1
        ((mul_le_mul_of_nonneg_left hsδ hΛ).trans hΛδ) hΛ hC hC₄ hΦ3
        (by rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hb]; field_simp; ring)
        (hfl s hs hsr) hVs (hnormB s) rfl
        (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]; gcongr)
        (by
          rw [show (V s - V0 - B / 2 * s ^ 2) / t - A3 / t * (s : ℂ) ^ 3 =
            (V s - V0 - B / 2 * s ^ 2 - A3 * s ^ 3) / t by ring, norm_div]
          gcongr
          exact hTay s hs hsr)
        (by
          rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le,
            mul_comm, mul_div_assoc', mul_comm]
          gcongr)
      simpa only [hm] using hloc
    · refine le_trans ?_ (le_add_of_nonneg_left hH1)
      push_neg at hsδ
      have hmin : δ * s ≤ min (s ^ 2) s := by
        rcases le_total s 1 with h | h
        · rw [min_eq_left (by nlinarith)]; nlinarith
        · rw [min_eq_right (by nlinarith)]; nlinarith
      have hd1 : Real.exp (-(c * min (s ^ 2) s) / T) ≤ Real.exp (-(c * δ / T) * s) := by
        gcongr
        rw [neg_div, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, mul_assoc]
        gcongr
      have hd2 : Real.exp (-(c * s ^ 2 / T)) ≤ Real.exp (-(c * δ / T) * s) := by
        gcongr
        rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, mul_assoc]
        gcongr; nlinarith
      have hf1 : ‖f s‖ ≤ C * Real.exp ((C + Λ) * s) * (E0 * Real.exp (-(c * δ / T) * s)) := by
        refine (hfb s hs).trans ?_
        gcongr
        exact (hnormV s hs).trans (by gcongr)
      have n1 : ‖(1 : ℂ) + l * s + A3 / t * (s : ℂ) ^ 3‖ ≤ 1 + Λ * s + Φ3 * s ^ 3 / T := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (by simp) ?_)) ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]; gcongr
        · rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le,
            div_mul_eq_mul_div, mul_comm (‖A3‖), mul_comm Φ3]
          gcongr
      have hm1 : ‖cexp (V0 / t) * m s‖ ≤
          E0 * (Real.exp (-(c * δ / T) * s) * (1 + Λ * s + Φ3 * s ^ 3 / T)) := by
        rw [norm_mul, hm]; simp only
        rw [norm_mul]
        gcongr
        exact (hnormB s).trans hd2
      exact (norm_sub_le _ _).trans
        (lhu_tail hc hT hT1 hδ0 hsδ hΛ hC hΦ3 hE00 hrate hf1 hm1)
  -- integrate
  have h1i : IntegrableOn (fun s : ℝ ↦ Real.exp (-(c / (2 * T)) * s ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq (by positivity)).integrableOn
  have h2i : IntegrableOn (fun s : ℝ ↦ Real.exp (-(a / 2) * s)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hHi : IntegrableOn H (Ioi 0) := (h1i.const_mul _).add (h2i.const_mul _)
  have hmc : Continuous m := by simp only [hm]; fun_prop
  have hdm : AEStronglyMeasurable (fun s ↦ f s - cexp (V0 / t) * m s)
      (volume.restrict (Ioi 0)) :=
    hfm.sub (hmc.const_mul _).aestronglyMeasurable
  have hae : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ‖f s - cexp (V0 / t) * m s‖ ≤ H s :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs ↦ hpt s hs)
  have hdi : IntegrableOn (fun s ↦ f s - cexp (V0 / t) * m s) (Ioi 0) :=
    Integrable.mono' hHi hdm hae
  have hfi : IntegrableOn f (Ioi 0) := by
    refine (hdi.add (hmint.const_mul (cexp (V0 / t)))).congr_fun (fun s _ ↦ ?_)
      measurableSet_Ioi
    simp only [Pi.add_apply]; ring
  refine ⟨hfi, ?_⟩
  have hint : (∫ s in Ioi 0, f s) - cexp (V0 / t) * ((π / b) ^ (1 / 2 : ℂ) / 2 +
      l * (2 * b)⁻¹ + A3 / t * (2 * b ^ 2)⁻¹) = ∫ s in Ioi 0, (f s - cexp (V0 / t) * m s) := by
    rw [integral_sub hfi (hmint.const_mul _), integral_const_mul, hmval]
  rw [hint]
  refine (norm_integral_le_of_norm_le hHi hae).trans ?_
  have hHval : ∫ s in Ioi 0, H s = K₅ * (1 + Λ ^ 2) * T * E0 * (√(π / (c / (2 * T))) / 2) +
      K₄ / T * E0 * Real.exp (-(a * δ / 2)) * (2 / a) := by
    simp only [hH]
    rw [integral_add (h1i.const_mul _) (h2i.const_mul _), integral_const_mul, integral_const_mul,
      integral_gaussian_Ioi, integral_exp_mul_Ioi (by linarith)]
    congr 1
    simp only [mul_zero, Real.exp_zero]
    field_simp
  rw [hHval]
  have hsq : √(π / (c / (2 * T))) = √(2 * π / c) * √T := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  have hsT : √T ≤ 1 := Real.sqrt_le_one.mpr hT1
  have hsT0 : 0 < √T := Real.sqrt_pos.2 hT
  have hT2 : T * T ≤ T * √T := by
    have : T ≤ √T := by
      calc T = √T * √T := (Real.mul_self_sqrt hT.le).symm
        _ ≤ √T * 1 := by gcongr
        _ = √T := mul_one _
    gcongr
  have htail : K₄ / T * E0 * Real.exp (-(a * δ / 2)) * (2 / a) ≤ K₆ * (T * T) * E0 := by
    have hy : 0 < a * δ / 2 := by positivity
    have he := lhu_exp_neg_le hy 7
    have hay : a * δ / 2 = c / (4 * δ) := by
      rw [ha, ← hδ3]; field_simp; ring
    rw [hay] at he
    norm_num [Nat.factorial] at he
    have hval : K₄ / T * (2 / a) * (5040 / (c / (4 * δ)) ^ 7) = K₆ * (T * T) := by
      rw [ha, hK₆, ← hδ3]; field_simp; ring
    have hk : 0 ≤ K₄ / T * (2 / a) * E0 := by positivity
    calc K₄ / T * E0 * Real.exp (-(a * δ / 2)) * (2 / a)
        = K₄ / T * (2 / a) * E0 * Real.exp (-(c / (4 * δ))) := by rw [hay]; ring
      _ ≤ K₄ / T * (2 / a) * E0 * (5040 / (c / (4 * δ)) ^ 7) := by gcongr
      _ = K₆ * (T * T) * E0 := by rw [← hval]; ring
  have hK60 : 0 ≤ K₆ := by positivity
  have h1L : 1 ≤ 1 + Λ ^ 2 := le_add_of_nonneg_right (sq_nonneg Λ)
  have hTT : K₆ * (T * T) * E0 ≤ K₆ * (1 + Λ ^ 2) * (T * √T) * E0 := by
    have h0 : 0 ≤ T * √T := by positivity
    have : K₆ * (T * T) ≤ K₆ * (1 + Λ ^ 2) * (T * √T) := by
      calc K₆ * (T * T) ≤ K₆ * (T * √T) := by gcongr
        _ ≤ K₆ * (T * √T) * (1 + Λ ^ 2) := le_mul_of_one_le_right (by positivity) h1L
        _ = _ := by ring
    gcongr
  rw [hsq]
  have e : K₅ * (1 + Λ ^ 2) * T * E0 * (√(2 * π / c) * √T / 2) =
      K₅ * (√(2 * π / c) / 2) * (1 + Λ ^ 2) * (T * √T) * E0 := by ring
  rw [e]
  have e2 : (K₅ * (√(2 * π / c) / 2) + K₆) * (1 + Λ ^ 2) * (T * √T) * E0 =
      K₅ * (√(2 * π / c) / 2) * (1 + Λ ^ 2) * (T * √T) * E0 +
        K₆ * (1 + Λ ^ 2) * (T * √T) * E0 := by ring
  rw [e2]
  linarith

/-- **Laplace's method on the line, uniformly in the amplitude `e^{ℓs}`**: the two halves of
`laplace_half_unif` (the odd moments cancel): `∫ f = e^{V₀/t}(π/b)^{1/2} +
O((1 + Λ²)|t|^{3/2}|e^{V₀/t}|)`, `b = −B/(2t)`, for all `|ℓ| ≤ Λ` with `Λ³|t| ≤ 1`. -/
theorem laplace_line_unif {c r C₄ Φ3 C : ℝ} (hc : 0 < c) (hr : 0 < r) (hC₄ : 0 ≤ C₄)
    (hΦ3 : 0 ≤ Φ3) (hC : 0 ≤ C) :
    ∃ T₀ > 0, ∃ K : ℝ, ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ T₀ → ∀ (Λ : ℝ) (l V0 B A3 : ℂ) (V f : ℝ → ℂ),
      0 ≤ Λ → Λ ^ 3 * ‖t‖ ≤ 1 → ‖l‖ ≤ Λ → ‖A3‖ ≤ Φ3 →
      (B * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(2 * c) → AEStronglyMeasurable f →
      (∀ s : ℝ, |s| ≤ r → ‖V s - V0 - B / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4) →
      (∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|)) →
      (∀ s : ℝ, ‖f s‖ ≤ C * Real.exp ((C + Λ) * |s|) * ‖cexp (V s / t)‖) →
      (∀ s : ℝ, |s| ≤ r → ‖f s - cexp (V s / t) * cexp (l * s)‖ ≤
        C * ‖t‖ * Real.exp (Λ * |s|) * ‖cexp (V s / t)‖) →
      Integrable f ∧ ‖(∫ s, f s) - cexp (V0 / t) * (π / (-B / (2 * t))) ^ (1 / 2 : ℂ)‖ ≤
        K * (1 + Λ ^ 2) * (‖t‖ * √‖t‖) * ‖cexp (V0 / t)‖ := by
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_half_unif hc hr hC₄ hΦ3 hC
  refine ⟨T₀, hT₀, 2 * K, fun t ht htT Λ l V0 B A3 V f hΛ hΛ3 hl hA3 hB hfm hTay hL1 hfb hfl ↦ ?_⟩
  have hpos := hK t ht htT Λ l V0 B A3 V f hΛ hΛ3 hl hA3 hB hfm.restrict
    (fun s hs hsr ↦ hTay s (by rwa [abs_of_pos hs]))
    (fun s hs ↦ by simpa [abs_of_pos hs] using hL1 s)
    (fun s hs ↦ by simpa [abs_of_pos hs] using hfb s)
    (fun s hs hsr ↦ by simpa [abs_of_pos hs] using hfl s (by rwa [abs_of_pos hs]))
  have hfm' : AEStronglyMeasurable (fun s ↦ f (-s)) :=
    hfm.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hneg := hK t ht htT Λ (-l) V0 B (-A3) (fun s ↦ V (-s)) (fun s ↦ f (-s)) hΛ hΛ3
    (by rwa [norm_neg]) (by rwa [norm_neg]) hB hfm'.restrict
    (fun s hs hsr ↦ by
      have h := hTay (-s) (by rwa [abs_neg, abs_of_pos hs])
      rw [show (-s : ℝ) ^ 4 = s ^ 4 by ring] at h
      refine (le_of_eq ?_).trans h
      congr 1; push_cast; ring)
    (fun s hs ↦ by simpa [abs_of_pos hs] using hL1 (-s))
    (fun s hs ↦ by simpa [abs_of_pos hs] using hfb (-s))
    (fun s hs hsr ↦ by
      have h := hfl (-s) (by rwa [abs_neg, abs_of_pos hs])
      rw [abs_neg, abs_of_pos hs] at h
      refine (le_of_eq ?_).trans h
      congr 3; push_cast; ring)
  obtain ⟨hi1, hb1⟩ := hpos
  obtain ⟨hi2, hb2⟩ := hneg
  have hi2' : IntegrableOn f (Iic 0) := by
    have hemb : MeasurableEmbedding (fun x : ℝ ↦ -x) :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      hemb (f := f) (s := Iio 0)).1
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iio 0 = Ioi 0 := by ext x; simp
    rw [hpre] at h
    exact (integrableOn_Iic_iff_integrableOn_Iio (by simp)).2 (h hi2)
  have hfi : Integrable f := by
    have := hi2'.union hi1
    rwa [Set.Iic_union_Ioi, integrableOn_univ] at this
  refine ⟨hfi, ?_⟩
  have hsplit : ∫ s, f s = (∫ s in Ioi 0, f s) + ∫ s in Ioi 0, f (-s) := by
    rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hfi, compl_Ioi,
      integral_comp_neg_Ioi, neg_zero]
  set b := -B / (2 * t)
  have e : (∫ s, f s) - cexp (V0 / t) * (π / b) ^ (1 / 2 : ℂ) =
      ((∫ s in Ioi 0, f s) - cexp (V0 / t) * ((π / b) ^ (1 / 2 : ℂ) / 2 + l * (2 * b)⁻¹ +
        A3 / t * (2 * b ^ 2)⁻¹)) + ((∫ s in Ioi 0, f (-s)) - cexp (V0 / t) *
        ((π / b) ^ (1 / 2 : ℂ) / 2 + -l * (2 * b)⁻¹ + -A3 / t * (2 * b ^ 2)⁻¹)) := by
    rw [hsplit]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- For `C₀ ≥ 0`: `(C₀·log(1/T))³·T ≤ 1` for all small `T > 0` (so `|c| ≤ C₀ log(1/|t|)` gives
the hypothesis `Λ³|t| ≤ 1` of `laplace_half_unif`). -/
theorem lhu_log_cube {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ T₁ > 0, ∀ T : ℝ, 0 < T → T ≤ T₁ → (C₀ * Real.log (1 / T)) ^ 3 * T ≤ 1 := by
  set D := 216 * C₀ ^ 3 + 1 with hD
  have hD1 : 1 ≤ D := by have := pow_nonneg hC₀ 3; linarith
  refine ⟨(1 / D) ^ 2, by positivity, fun T hT hT1 ↦ ?_⟩
  have hsT : √T ≤ 1 / D := by
    rw [show (1 / D) = √((1 / D) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hT1
  have hT1' : T ≤ 1 := hT1.trans (by
    rw [div_pow, one_pow]; exact div_le_one_of_le₀ (by nlinarith) (by positivity))
  set y := 1 / T with hy
  have hy1 : 1 ≤ y := by rw [hy, le_div_iff₀ hT]; linarith
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hlog : Real.log y ≤ 6 * y ^ (1 / 6 : ℝ) := by
    have := Real.log_le_rpow_div (x := y) (ε := 1 / 6) (by positivity) (by norm_num)
    linarith [show y ^ (1 / 6 : ℝ) / (1 / 6) = 6 * y ^ (1 / 6 : ℝ) by ring]
  have hcube : (y ^ (1 / 6 : ℝ)) ^ 3 = √y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]; norm_num
  have hsy : √y * T = √T := by
    rw [hy, Real.sqrt_div' 1 hT.le, Real.sqrt_one]
    field_simp
    rw [Real.sq_sqrt hT.le]
  have h1 : (C₀ * Real.log y) ^ 3 ≤ (C₀ * (6 * y ^ (1 / 6 : ℝ))) ^ 3 := by gcongr
  have h2 : (C₀ * (6 * y ^ (1 / 6 : ℝ))) ^ 3 * T = 216 * C₀ ^ 3 * √T := by
    rw [mul_pow, mul_pow, hcube, ← hsy]; ring
  calc (C₀ * Real.log y) ^ 3 * T ≤ (C₀ * (6 * y ^ (1 / 6 : ℝ))) ^ 3 * T := by gcongr
    _ = 216 * C₀ ^ 3 * √T := h2
    _ ≤ 216 * C₀ ^ 3 * (1 / D) := by gcongr
    _ ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith

end QSeries.Analytic
