module

public import MockTheta.N43JBound
public import MockTheta.N33PropE
public import QSeries.Analytic.RaySectorExp
public import QSeries.Analytic.LineStrip
public import QSeries.Analytic.LogisticIntegral
import Mathlib.Tactic

/-!
# v23 Lemma J: the kernel integral at real `x` is bounded

Real `x > 0`, `b = √x`, `J(u) = n29_FJ δ x u` the kernel integral of v12 along `L = e^{−iδ}ℝ`
(`0 < δ < π/2`) with `1/Φ_b = Ψ` given by Faddeev's integral, and `P = n33_P x`.

* `n43_J_real_line`: `J(a/b) = ∫_ℝ e^{−πiy² + 2πay/b}/(Φ_b(y)(1 + e^{2πy/b})) dy`. Each half of
  `L` is rotated onto the real axis (`ray_rotate_of_sector_bound_exp`) with the bounds of
  `MockTheta.N43JBound`; on the closed wedges the integrand decays like `e^{−κ|y|}`.
* `n43_lemmaJ`: in addition `|J(a/b)| ≤ b/(2 sin πa)` (Lemma U: the integrand has modulus
  `e^{2πay/b}/(1 + e^{2πy/b})` on `ℝ`, `QSeries.Analytic.integral_exp_mul_div_one_add_exp_div`)
  and `|P·J(a/b)| ≤ 1/(2√2·sin πa)` (`|P| = 2^{−1/2}/b`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N43

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 QSeries.Analytic QSeries.Modular

lemma n43_e_norm (δ : ℝ) : ‖cexp (-(δ * I))‖ = 1 := by
  rw [show -((δ : ℂ) * I) = ((-δ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

lemma n43_e_re (δ : ℝ) : (cexp (-(δ * I))).re = Real.cos δ := by
  simp [Complex.exp_re, Real.cos_neg]

/-- The kernel integral at real `x` along `e^{−iδ}ℝ` as a line integral of `n43_jF`. -/
lemma n43_FJ_eq {x : ℝ} (δ : ℝ) (u : ℂ) :
    n29_FJ δ x u = ∫ r : ℝ, n43_jF x u (0 + r * cexp (-(δ * I))) * cexp (-(δ * I)) := by
  unfold n29_FJ
  simp only [ofReal_im, lt_irrefl, ite_false]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  simp only [n29_gI, n29_ker, n43_jF, n43_iPhi_real, zero_add]
  ring

/-- **The real-line form of `J(a/b)`** at real `x > 0`. -/
theorem n43_J_real_line {x δ a : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hδ2 : δ < π / 2) (ha0 : 0 < a)
    (ha1 : a < 1) :
    n29_FJ δ x (a / z9_b x) = ∫ y : ℝ, n43_jF x (a / z9_b x) y := by
  set u : ℂ := a / z9_b x
  set e := cexp (-(δ * I))
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ2⟩
  obtain ⟨C, κ, R₀, hκ, hB⟩ := n43_jF_bound hx hδ.le hδ2 ha0 ha1
  have he1 := n43_e_norm δ
  have here := n43_e_re δ
  -- holomorphy on the two closed sectors
  have hre_ne : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → ((p : ℂ) * e + q).re ≠ 0 ∨ (p : ℂ) * e + q = 0 := by
    intro p q hp hq
    by_cases h : p + q = 0
    · right
      have hp0 : p = 0 := by linarith
      have hq0 : q = 0 := by linarith
      rw [hp0, hq0]; simp
    · left
      have : 0 < p + q := lt_of_le_of_ne (by linarith) (Ne.symm h)
      rw [add_re, re_ofReal_mul, here, ofReal_re]
      intro h0
      have : 0 < p * Real.cos δ + q := by
        rcases eq_or_lt_of_le hp with hp0 | hp0
        · rw [← hp0]; linarith
        · nlinarith
      linarith
  have hdR : ∀ p : ℝ, 0 ≤ p → ∀ q : ℝ, 0 ≤ q →
      DifferentiableAt ℂ (n43_jF x u) (0 + p * e + q * 1) := fun p hp q hq ↦ by
    rw [zero_add, mul_one]; exact n43_jF_diff hx u (hre_ne p q hp hq)
  have hdL : ∀ p : ℝ, 0 ≤ p → ∀ q : ℝ, 0 ≤ q →
      DifferentiableAt ℂ (n43_jF x u) (0 + p * (-e) + q * (-1)) := fun p hp q hq ↦ by
    rw [show (0 : ℂ) + p * (-e) + q * (-1) = -((p : ℂ) * e + q) by ring]
    refine n43_jF_diff hx u ?_
    rcases hre_ne p q hp hq with h | h
    · left; rw [neg_re]; exact neg_ne_zero.2 h
    · right; rw [h, neg_zero]
  have rotR := ray_rotate_of_sector_bound_exp hdR hκ (C := C) (R₀ := R₀) fun p q hp hq h ↦ by
    rw [zero_add, mul_one]; exact (hB p q hp hq h).1
  have rotL := ray_rotate_of_sector_bound_exp hdL hκ (C := C) (R₀ := R₀) fun p q hp hq h ↦ by
    rw [show (0 : ℂ) + p * (-e) + q * (-1) = -((p : ℂ) * e + q) by ring]
    exact (hB p q hp hq h).2
  -- integrability of the two lines
  have hlineE : Integrable (fun r : ℝ ↦ n43_jF x u (0 + r * e) * e) := by
    refine integrable_of_bound_exp_abs (C := C) (κ := κ) (R₀ := max R₀ 0) ?_ hκ fun r hr ↦ ?_
    · refine continuous_iff_continuousAt.2 fun r ↦ ?_
      have hd : DifferentiableAt ℂ (n43_jF x u) (0 + r * e) := by
        rcases le_or_gt 0 r with h | h
        · have := hdR r h 0 le_rfl; simpa using this
        · have := hdL (-r) (by linarith) 0 le_rfl; simpa using this
      exact (hd.continuousAt.comp (f := fun r : ℝ ↦ (0 : ℂ) + r * e) (by fun_prop)).mul
        continuousAt_const
    · rw [norm_mul, he1, mul_one]
      have hR := (le_max_left R₀ 0).trans hr
      rcases le_or_gt 0 r with h | h
      · rw [abs_of_nonneg h] at hR ⊢
        have := (hB r 0 h le_rfl (by linarith)).1
        simpa using this
      · rw [abs_of_neg h] at hR ⊢
        have := (hB (-r) 0 (by linarith) le_rfl (by linarith)).2
        simp only [ofReal_neg, ofReal_zero, add_zero, add_zero] at this
        rw [show (0 : ℂ) + r * e = -(-(r : ℂ) * e) by ring]
        simpa using this
  have hline1 : Integrable (fun r : ℝ ↦ n43_jF x u (0 + r * 1) * 1) := by
    refine integrable_of_bound_exp_abs (C := C) (κ := κ) (R₀ := max R₀ 0) ?_ hκ fun r hr ↦ ?_
    · refine continuous_iff_continuousAt.2 fun r ↦ ?_
      have hd : DifferentiableAt ℂ (n43_jF x u) (0 + r * 1) := by
        rcases le_or_gt 0 r with h | h
        · have := hdR 0 le_rfl r h; simpa using this
        · have := hdL 0 le_rfl (-r) (by linarith); simpa using this
      exact (hd.continuousAt.comp (f := fun r : ℝ ↦ (0 : ℂ) + r * 1) (by fun_prop)).mul
        continuousAt_const
    · rw [mul_one]
      have hR := (le_max_left R₀ 0).trans hr
      rcases le_or_gt 0 r with h | h
      · rw [abs_of_nonneg h] at hR ⊢
        have := (hB 0 r le_rfl h (by linarith)).1
        simpa using this
      · rw [abs_of_neg h] at hR ⊢
        have := (hB 0 (-r) le_rfl (by linarith) (by linarith)).2
        rw [show (0 : ℂ) + r * 1 = -(((0 : ℝ) : ℂ) * e + ((-r : ℝ) : ℂ)) by push_cast; ring]
        simpa using this
  rw [n43_FJ_eq, integral_line_eq_rays hlineE, rotR.2.2, rotL.2.2,
    ← integral_line_eq_rays hline1]
  simp

/-- **Lemma J** of v23: for real `x > 0` (`b = √x`), `0 < a < 1` and the kernel integral
`J(a/b)` of v12 along `L = e^{−iδ}ℝ`, `0 < δ < 90°`, with Faddeev's `Φ_b`:
`J(a/b) = ∫_ℝ e^{−πiy² + 2πay/b}/(Φ_b(y)(1 + e^{2πy/b})) dy`, `|J(a/b)| ≤ b/(2 sin πa)` and
`|P·J(a/b)| ≤ 1/(2√2·sin πa)`, `P = 2^{−1/2}e^{π²/(12t) + t/6}/b`, `t = −2πix`.

Scope: every real `x > 0` (the text assumes `x ≤ ¼`, and remarks that `x ≤ 1` suffices);
`J = n29_FJ δ x`, whose integrand uses `Ψ = n29_Psi x c`, the continuation of `1/Φ_b` built
from Faddeev's integral (`n34_e_iPhi x`, the `1/Φ_b` of the cut plane); `P = n33_P x`.
[formalises: v23 Lemma J] -/
theorem n43_lemmaJ {x δ a : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hδ2 : δ < π / 2) (ha0 : 0 < a)
    (ha1 : a < 1) :
    n29_FJ δ x (a / z9_b x) = ∫ y : ℝ, cexp (-(π * I * y ^ 2) + 2 * π * (a / z9_b x) * y) *
      n34_e_iPhi x y / (1 + cexp (2 * π * y / z9_b x)) ∧
    ‖n29_FJ δ x (a / z9_b x)‖ ≤ Real.sqrt x / (2 * Real.sin (π * a)) ∧
    ‖n33_P x * n29_FJ δ x (a / z9_b x)‖ ≤ 1 / (2 * Real.sqrt 2 * Real.sin (π * a)) := by
  have hpi := Real.pi_pos
  set β := Real.sqrt x
  have hβ : 0 < β := Real.sqrt_pos.2 hx
  have hb : z9_b (x : ℂ) = β := n29_b_real hx
  have hsin : 0 < Real.sin (π * a) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hJ := n43_J_real_line hx hδ hδ2 ha0 ha1
  -- the modulus on the real line
  have hnorm : ∀ r : ℝ, ‖n43_jF x (a / z9_b x) r‖ =
      Real.exp (2 * π * a * r / β) / (1 + Real.exp (2 * π * r / β)) := by
    intro r
    have hk : 1 + cexp (2 * π * (r : ℂ) / z9_b x) = ((1 + Real.exp (2 * π * r / β) : ℝ) : ℂ) := by
      rw [hb]; push_cast; ring_nf
    have hu : (a / z9_b (x : ℂ) : ℂ) = ((a / β : ℝ) : ℂ) := by rw [hb]; push_cast; ring
    unfold n43_jF
    rw [norm_div, norm_mul, Complex.norm_exp, hu, n43_re_quad, hk, n43_norm_iPhi hx r,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [ofReal_re, ofReal_im, mul_zero, zero_add, mul_one]
    congr 2; field_simp
  have hbound : ‖n29_FJ δ x (a / z9_b x)‖ ≤ β / (2 * Real.sin (π * a)) := by
    rw [hJ]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [hnorm]
    exact integral_exp_mul_div_one_add_exp_div ha0 ha1 hβ
  refine ⟨hJ, hbound, ?_⟩
  have hP : ‖n33_P x‖ = 1 / (Real.sqrt 2 * β) := by
    rw [n33_P, norm_div, norm_mul, norm_qOf, norm_qOf, norm_mul, hb, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have h1 : (-(x : ℂ) / 6).im = 0 := by simp
    have h2 : (1 / (48 * (x : ℂ))).im = 0 := by
      rw [show (1 / (48 * (x : ℂ))) = ((1 / (48 * x) : ℝ) : ℂ) by push_cast; ring, ofReal_im]
    rw [h1, h2]; simp
  rw [norm_mul, hP]
  have h2 : 0 < Real.sqrt 2 := by positivity
  calc 1 / (Real.sqrt 2 * β) * ‖n29_FJ δ x (a / z9_b x)‖ ≤
      1 / (Real.sqrt 2 * β) * (β / (2 * Real.sin (π * a))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by field_simp

end MockTheta.N43
