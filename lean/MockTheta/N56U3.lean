module

public import MockTheta.N56U2
public import MockTheta.N53L6
import Mathlib.Tactic

/-!
# v258 Lemma P351 (2), and Lemma P351 as a whole

Notation of v258 §2 at real `x > 0`: `b = √x` (`z9_b x`), `t = −2πix`, `I(u) = n29_FI δ x u`,
`W₀ = N46.n46_W a` (`Im W₀ > 0`), `w₀ = Log W₀` (`n53_w0 a`), `V = V_{a−1}` (`n53_V a`).

* `n56_sqrt_neg`: `(−y)^{1/2} = i·y^{1/2}` for `Im y < 0` (principal roots);
* `n56_re_Q_pos`: `Re((1 + W)/(1 + 2W)) > 0` (from `|1 + 2W|² = |1 + 4e^{−2πia}| ≥ 3`), so the
  root `(2πt(1 + W)/(1 + 2W))^{1/2}` of P351 (2) is the principal one and equals
  `−i·(2πt/V″(w₀))^{1/2}` of v22 Theorem 13 (a);
* `n56_lemmaP351_two`: **v258 Lemma P351 (2)** (from `n56_thm13_unif`);
* `n56_lemmaP351`: **v258 Lemma P351**, (1), (2), (3) together (`n53_lemmaP351_three`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N56

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N51 MockTheta.N53

/-- `(−y)^{1/2} = i·y^{1/2}` for `Im y < 0`, principal branches. -/
lemma n56_sqrt_neg {y : ℂ} (hy : y.im < 0) : (-y) ^ (1 / 2 : ℂ) = I * y ^ (1 / 2 : ℂ) := by
  have hy0 : y ≠ 0 := fun h ↦ by rw [h] at hy; simp at hy
  have hny0 : -y ≠ 0 := neg_ne_zero.2 hy0
  rw [cpow_def_of_ne_zero hny0, cpow_def_of_ne_zero hy0]
  have hlog : Complex.log (-y) = Complex.log y + π * I := by
    rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hy]; push_cast; ring
  rw [hlog, show (Complex.log y + π * I) * (1 / 2) = Complex.log y * (1 / 2) + π / 2 * I by ring,
    Complex.exp_add, mul_comm I]
  congr 1
  rw [Complex.exp_mul_I, ← ofReal_ofNat, ← ofReal_div, ← ofReal_cos, ← ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- `Re((1 + W)/(1 + 2W)) > 0` for a root of `W² + W = e^{−2πia}`. -/
lemma n56_re_Q_pos {a : ℝ} {W : ℂ} (hW : W ^ 2 + W = cexp (-(2 * π * a * I))) :
    0 < ((1 + W) / (1 + 2 * W)).re := by
  have hsq : 3 ≤ ‖1 + 2 * W‖ ^ 2 := by
    rw [← norm_pow, show (1 + 2 * W) ^ 2 = 1 + 4 * (W ^ 2 + W) by ring, hW]
    have h1 : ‖cexp (-(2 * π * a * I))‖ = 1 := by
      rw [show -(2 * π * a * I) = ((-(2 * π * a) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have := norm_sub_norm_le (4 * cexp (-(2 * π * a * I))) (-1)
    rw [norm_mul, h1, Complex.norm_ofNat, norm_neg, norm_one, sub_neg_eq_add, add_comm] at this
    linarith
  have hpos : 1 < ‖1 + 2 * W‖ := by nlinarith [norm_nonneg (1 + 2 * W)]
  have h2W : 1 + 2 * W ≠ 0 := fun h ↦ by rw [h, norm_zero] at hpos; linarith
  have e : (1 + W) / (1 + 2 * W) = 1 / 2 + 1 / 2 * (1 + 2 * W)⁻¹ := by
    have := mul_inv_cancel₀ h2W
    rw [div_eq_mul_inv]; linear_combination (1 / 2 : ℂ) * this
  rw [e, add_re, mul_re]
  have hre : -1 < ((1 + 2 * W)⁻¹).re := by
    have h := neg_abs_le ((1 + 2 * W)⁻¹).re
    have h2 := abs_re_le_norm ((1 + 2 * W)⁻¹)
    rw [norm_inv] at h2
    have : ‖1 + 2 * W‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpos
    linarith
  have e1 : ((1 : ℂ) / 2).re = 1 / 2 := by norm_num
  have e2 : ((1 : ℂ) / 2).im = 0 := by norm_num
  rw [e1, e2]
  linarith

/-- [formalises: v258 Lemma P351 (2)]

Scope: the compact set `K` is a closed interval `[a₁, a₂]` with `0 < a₁`, `a₂ < 1` (every
compact `K ⊂ (0, 1)` lies in one, so this is equivalent); real `x` only, as in the text.
`I(u) = n29_FI δ x u` along `e^{−iδ}ℝ`; `x_K`, `C_K` do not depend on `δ ∈ (0, π/2)` either.
`b = z9_b x = √x`, `t = −2πix`, `V = n53_V a` (`α = a − 1`), `W₀ = n46_W a`, `w₀ = n53_w0 a`,
principal square root (`Re((1 + W₀)/(1 + 2W₀)) > 0`, `n56_re_Q_pos`, so it is the root of v22
Theorem 13 (a)), `Li₂ = V189.Li2c`. Proof as in v258 (reading v22 §2 for uniformity): the
fixed-`a` proof (`N51.n51_grow_thm13`) redone with constants given by hypotheses (`n56_core`),
those constants bounded on `[a₁, a₂]` (`n56_thm13_unif`). -/
theorem n56_lemmaP351_two {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) :
    ∃ xK : ℝ, 0 < xK ∧ ∃ CK : ℝ, ∀ a ∈ Icc a₁ a₂, ∀ x : ℝ, 0 < x → x ≤ xK →
      ∀ δ : ℝ, 0 < δ → δ < π / 2 → ∃ r₀ : ℂ, ‖r₀‖ ≤ CK * ‖(-2 * π * I * x : ℂ)‖ ∧
        n29_FI δ x ((a - 1) / z9_b x) = 1 / (2 * π * z9_b x) *
          (2 * π * (-2 * π * I * x) * (1 + n46_W a) / (1 + 2 * n46_W a)) ^ (1 / 2 : ℂ) *
          cexp (n53_V a (n53_w0 a) / (-2 * π * I * x)) * (1 + r₀) := by
  have hpi := Real.pi_pos
  obtain ⟨x₁, hx₁, K, hK⟩ := n56_thm13_unif h0 h1
  refine ⟨x₁, hx₁, |K| / (2 * π), fun a ha x hx hxx δ hδ hδ2 ↦ ?_⟩
  have ha0 : 0 < a := by linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2]
  have hb := hK a ha δ hδ hδ2 x hx hxx
  set W := n46_W a with hWdef
  have hWi : 0 < W.im := n46_W_im_pos ha0 ha1
  have h1W : 1 + W ≠ 0 := n51_gW_one_ne hWi
  have h2W : 1 + 2 * W ≠ 0 := n46_one_add_two_W_ne a
  set t : ℂ := -2 * π * I * x with ht
  set y : ℂ := 2 * π * t * (1 + W) / (1 + 2 * W) with hy
  have hyim : y.im < 0 := by
    have hQ := n56_re_Q_pos (n46_W_eq a)
    have e : y = ((-(4 * π ^ 2 * x)) : ℝ) * I * ((1 + W) / (1 + 2 * W)) := by
      simp only [y, t]; push_cast; field_simp; ring_nf
    rw [← hWdef] at hQ
    rw [e]
    simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_mul,
      sub_zero, add_zero, zero_add]
    have : 0 < 4 * π ^ 2 * x := by positivity
    nlinarith
  have hroot : (-I) * (2 * π * t / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) =
      y ^ (1 / 2 : ℂ) := by
    have e : 2 * π * t / (-(1 + 2 * W) / (1 + W)) = -y := by
      simp only [y]; field_simp
    rw [e, n56_sqrt_neg hyim, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have hV : n51_gV a (Complex.log W) = n53_V a (n53_w0 a) := by
    simp only [n51_gV, n53_V, n53_Va, n53_w0, hWdef]; push_cast; ring
  set M : ℂ := 1 / (2 * π * z9_b x) * y ^ (1 / 2 : ℂ) * cexp (n53_V a (n53_w0 a) / t) with hM
  have hMeq : 1 / (2 * π * z9_b x) * (-I) * (2 * π * t / (-(1 + 2 * W) / (1 + W))) ^
      (1 / 2 : ℂ) * cexp (n51_gV a (Complex.log W) / t) = M := by
    rw [hM, hV, ← hroot]; ring
  rw [hMeq] at hb
  have hb0 : z9_b (x : ℂ) ≠ 0 := by
    rw [n29_b_real hx]; exact_mod_cast (Real.sqrt_pos.2 hx).ne'
  have hy0 : y ≠ 0 := fun h ↦ by rw [h] at hyim; simp at hyim
  have hM0 : M ≠ 0 := by
    simp only [M]
    refine mul_ne_zero (mul_ne_zero (one_div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (by exact_mod_cast hpi.ne')) hb0)) ?_) (Complex.exp_ne_zero _)
    rw [cpow_def_of_ne_zero hy0]; exact Complex.exp_ne_zero _
  have hMn : 0 < ‖M‖ := norm_pos_iff.2 hM0
  refine ⟨(n29_FI δ x ((a - 1) / z9_b x) - M) / M, ?_, ?_⟩
  · rw [norm_div, div_le_iff₀ hMn, n51_dec_norm_t hx]
    refine hb.trans ?_
    have : K * x ≤ |K| / (2 * π) * (2 * π * x) := by
      rw [show |K| / (2 * π) * (2 * π * x) = |K| * x by field_simp]
      exact mul_le_mul_of_nonneg_right (le_abs_self K) hx.le
    exact mul_le_mul_of_nonneg_right this hMn.le
  · change _ = M * _
    field_simp
    ring

/-- [formalises: v258 Lemma P351]

Scope: as in `n56_lemmaP351_two` and `N53.n53_lemmaP351_one`: `K = [a₁, a₂]` with `0 < a₁`,
`a₂ < 1`, real `x`, `I = n29_FI δ x` (any `0 < δ < π/2`), `b = z9_b x`, `t = −2πix`,
`W₀ = n46_W a`, `W₁ = n46_W1 a`, `w₀ = n53_w0 a`, `w₁ = n53_w1 a`, `V(w₁)` with `α = a`
(`n53_Va a`), `V(w₀)` with `α = a − 1` (`n53_V a`), `Vol = n53_Vol a`, principal roots. One
`C_K` serves for (1), (2) and (3), with `|r| ≤ 3C_K|t|` in (3); `r` is real (a quotient of
moduli). Proof: (2) is `n56_lemmaP351_two`, inserted into `N53.n53_lemmaP351_three`. -/
theorem n56_lemmaP351 {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) :
    ∃ xK : ℝ, 0 < xK ∧ ∃ CK : ℝ, ∀ a ∈ Icc a₁ a₂, ∀ x : ℝ, 0 < x → x ≤ xK →
      ∀ δ : ℝ, 0 < δ → δ < π / 2 → ∃ (r₁ r₀ : ℂ) (r : ℝ),
        ‖r₁‖ ≤ CK * ‖(-2 * π * I * x : ℂ)‖ ∧
        n29_FI δ x (a / z9_b x) = 1 / (2 * π * z9_b x) *
          (2 * π * (-2 * π * I * x) * (1 + n46_W1 a) / (1 + 2 * n46_W1 a)) ^ (1 / 2 : ℂ) *
          cexp (n53_Va a (n53_w1 a) / (-2 * π * I * x)) * (1 + r₁) ∧
        ‖r₀‖ ≤ CK * ‖(-2 * π * I * x : ℂ)‖ ∧
        n29_FI δ x ((a - 1) / z9_b x) = 1 / (2 * π * z9_b x) *
          (2 * π * (-2 * π * I * x) * (1 + n46_W a) / (1 + 2 * n46_W a)) ^ (1 / 2 : ℂ) *
          cexp (n53_V a (n53_w0 a) / (-2 * π * I * x)) * (1 + r₀) ∧
        |r| ≤ 3 * CK * ‖(-2 * π * I * x : ℂ)‖ ∧
        ‖n29_FI δ x (a / z9_b x)‖ / ‖n29_FI δ x ((a - 1) / z9_b x)‖ =
          ‖n46_W a‖ * Real.exp (-(n53_Vol a / (π * x))) * (1 + r) :=
  n53_lemmaP351_three h0 h1 (n56_lemmaP351_two h0 h1)

end MockTheta.N56
