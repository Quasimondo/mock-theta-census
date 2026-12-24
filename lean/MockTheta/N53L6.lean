module

public import MockTheta.N53L5
public import MockTheta.N53VVol
import Mathlib.Tactic

/-!
# v258 Lemma P351 (3) given (2): the quotient of the decaying and the growing integral

Notation of v258 §2 at real `x > 0`: `b = √x`, `t = −2πix`, `I(u) = n29_FI δ x u`,
`W₀ = N46.n46_W a` (`Im W₀ > 0`), `W₁ = −1 − W₀`, `w₀ = Log W₀` (`n53_w0 a`),
`w₁ = Log W₁` (`n53_w1 a`), `Vol(a) = −Im V_{a−1}(w₀)` (`n53_Vol a`).

* `n53_l_Li2c_conj`: `Li₂(z̄) = conj Li₂(z)` for `Im z ≠ 0`;
* `n53_l_im_Vw1`: `Im V_a(w₁) = Vol(a)` (from `w₁(a) = conj w₀(1 − a)`, v252 Lemma P342 (1a),
  and `Vol(1 − a) = Vol(a)`); this is the statement `−Im V(w₁) = −Vol(z)` of v19 Theorem 7
  used in the proof of (3);
* `n53_lemmaP351_three`: **v258 Lemma P351 (3)**, with (2) as a hypothesis.
-/

@[expose] public section

open Complex Set MeasureTheory
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N53

open MockTheta.V189 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N51 MockTheta.Z9

/-- `Li₂(z̄) = conj Li₂(z)` off the real axis. -/
lemma n53_l_Li2c_conj {z : ℂ} (hz : z.im ≠ 0) : Li2c (conj z) = conj (Li2c z) := by
  have hzc : (conj z).im ≠ 0 := by simpa using hz
  unfold Li2c
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  have hu : (t : ℂ) * z ≠ 0 := mul_ne_zero ht0 hz0
  have huc : (t : ℂ) * conj z ≠ 0 := mul_ne_zero ht0 ((map_ne_zero _).2 hz0)
  have hmem := n49_mem_Ud_of_im_ne hz t
  have harg : (1 - (t : ℂ) * z).arg ≠ π := fun h ↦ by
    have := (Complex.arg_eq_pi_iff.1 h).2
    have hs : (1 - (t : ℂ) * z) ∈ slitPlane := hmem
    rw [mem_slitPlane_iff] at hs
    rcases hs with h1 | h1
    · linarith [(Complex.arg_eq_pi_iff.1 h).1]
    · exact h1 this
  rw [fL_eq hu, fL_eq huc]
  have e : 1 - (t : ℂ) * conj z = conj (1 - (t : ℂ) * z) := by simp
  rw [e, Complex.log_conj _ harg]
  simp [map_div₀, map_mul, map_neg]

/-- **`Im V_a(w₁) = Vol(a)`** for `0 < a < 1`. -/
theorem n53_l_im_Vw1 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    (n53_Va a (n53_w1 a)).im = n53_Vol a := by
  obtain ⟨⟨-, -, -, -, hlog, -, -⟩, hVol⟩ := n53_vv_lemmaP342_1a h0 h1
  rw [← hVol, n53_Vol]
  have ha0 : 0 < 1 - a := by linarith
  have ha1 : 1 - a < 1 := by linarith
  set w := n53_w0 (1 - a)
  have hw1 : n53_w1 a = conj w := hlog
  have hWim : (cexp w).im ≠ 0 := by
    rw [n53_exp_w0 ha0 ha1]; exact (n46_W_im_pos ha0 ha1).ne'
  have hconj : Li2c (-cexp (conj w)) = conj (Li2c (-cexp w)) := by
    rw [Complex.exp_conj, ← map_neg]
    exact n53_l_Li2c_conj (by simpa using hWim)
  have e : n53_Va a (n53_w1 a) = conj (n53_V (1 - a) w) := by
    rw [hw1, n53_Va, n53_V_eq, hconj]
    simp only [map_add, map_sub, map_neg, map_mul, map_div₀, map_pow, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat, map_one]
    push_cast; ring
  rw [e, Complex.conj_im]

lemma n53_l_re_div_t {x : ℝ} (hx : 0 < x) (V : ℂ) :
    (V / (-2 * π * I * x)).re = -(V.im / (2 * π * x)) := by
  have hpi := Real.pi_pos
  have e : V / (-2 * π * I * x) = V * I / ((2 * π * x : ℝ) : ℂ) := by
    have : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    push_cast
    field_simp
    rw [I_sq]; ring
  rw [e, Complex.div_ofReal_re]
  simp [neg_div]

/-- The modulus of the main term `P_j = (1/(2πb))·(2πt(1 + W)/(1 + 2W))^{1/2}·e^{V/t}`. -/
lemma n53_l_norm_P {x : ℝ} (hx : 0 < x) (W V : ℂ) :
    ‖1 / (2 * π * z9_b x) * (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ) *
        cexp (V / (-2 * π * I * x))‖ =
      1 / (2 * π * Real.sqrt x) *
        Real.sqrt (2 * π * (2 * π * x) * ‖1 + W‖ / ‖1 + 2 * W‖) *
        Real.exp (-(V.im / (2 * π * x))) := by
  have hpi := Real.pi_pos
  rw [norm_mul, norm_mul, QSeries.Analytic.lm_norm_sqrt, Complex.norm_exp, n53_l_re_div_t hx,
    n29_b_real hx]
  congr 2
  · rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hpi.le, Real.norm_of_nonneg (Real.sqrt_nonneg x)]
  · rw [norm_div, norm_mul, norm_mul, norm_mul, n51_dec_norm_t hx, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg hpi.le]

/-- [formalises: v258 Lemma P351 (3 given 2)]

Scope: (2) of P351 (the growing integral `I((a − 1)/b)`, v22 Theorem 13 (a), not in Lean) is a
hypothesis, with `V_{a−1} = n53_V a` and `w₀ = n53_w0 a`; (1) is `n53_lemmaP351_one`. As in
P351, `K = [a₁, a₂] ⊂ (0, 1)`, real `x`, `I = n29_FI δ x` (any `0 < δ < π/2`), `b = z9_b x`,
`t = −2πix`, `W₀ = n46_W a`, `Vol = n53_Vol a`. The conclusion gives one `C_K` for (1), (2)
and (3) together, with `|r| ≤ 3C_K|t|` in (3); `r` is real (a quotient of moduli). The
identity `Re(V(w₁)/t) = −Vol/(2πx)` used in (3) is `n53_l_im_Vw1`. -/
theorem n53_lemmaP351_three {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1)
    (h2 : ∃ xK : ℝ, 0 < xK ∧ ∃ CK : ℝ, ∀ a ∈ Icc a₁ a₂, ∀ x : ℝ, 0 < x → x ≤ xK →
      ∀ δ : ℝ, 0 < δ → δ < π / 2 → ∃ r₀ : ℂ, ‖r₀‖ ≤ CK * ‖(-2 * π * I * x : ℂ)‖ ∧
        n29_FI δ x ((a - 1) / z9_b x) = 1 / (2 * π * z9_b x) *
          (2 * π * (-2 * π * I * x) * (1 + n46_W a) / (1 + 2 * n46_W a)) ^ (1 / 2 : ℂ) *
          cexp (n53_V a (n53_w0 a) / (-2 * π * I * x)) * (1 + r₀)) :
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
          ‖n46_W a‖ * Real.exp (-(n53_Vol a / (π * x))) * (1 + r) := by
  have hpi := Real.pi_pos
  obtain ⟨x₁, hx₁, C₁, hP1⟩ := n53_lemmaP351_one h0 h1
  obtain ⟨x₂, hx₂, C₂, hP2⟩ := h2
  set C : ℝ := max |C₁| |C₂| with hC
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨min (min x₁ x₂) (1 / (6 * π * (C + 1))), lt_min (lt_min hx₁ hx₂) (by positivity), C,
    fun a ha x hx hxx δ hδ hδ2 ↦ ?_⟩
  have hxx1 : x ≤ x₁ := hxx.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxx2 : x ≤ x₂ := hxx.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hxx3 : x ≤ 1 / (6 * π * (C + 1)) := hxx.trans (min_le_right _ _)
  have ha0 : 0 < a := by linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2]
  obtain ⟨r₁, hr₁, hI₁⟩ := hP1 a ha x hx hxx1 δ hδ hδ2
  obtain ⟨r₀, hr₀, hI₀⟩ := hP2 a ha x hx hxx2 δ hδ hδ2
  set T := ‖(-2 * π * I * x : ℂ)‖ with hT
  have hTx : T = 2 * π * x := n51_dec_norm_t hx
  have hr₁' : ‖r₁‖ ≤ C * T :=
    hr₁.trans (by gcongr; exact (le_abs_self _).trans (le_max_left _ _))
  have hr₀' : ‖r₀‖ ≤ C * T :=
    hr₀.trans (by gcongr; exact (le_abs_self _).trans (le_max_right _ _))
  have hε : C * T ≤ 1 / 3 := by
    rw [hTx]
    rw [le_div_iff₀ (by positivity)] at hxx3
    have : C * (2 * π * x) * 3 ≤ (C + 1) * (6 * π * x) := by nlinarith [hx.le]
    nlinarith
  -- the error of the quotient
  have h1r₀ : 2 / 3 ≤ ‖1 + r₀‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-r₀)
    rw [sub_neg_eq_add, norm_one, norm_neg] at this
    linarith
  set r : ℝ := ‖1 + r₁‖ / ‖1 + r₀‖ - 1 with hrdef
  have hr : |r| ≤ 3 * C * T := by
    have hpos : 0 < ‖1 + r₀‖ := by linarith
    have e : r = (‖1 + r₁‖ - ‖1 + r₀‖) / ‖1 + r₀‖ := by
      rw [hrdef]; field_simp
    rw [e, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have h1 : |‖1 + r₁‖ - ‖1 + r₀‖| ≤ ‖r₁‖ + ‖r₀‖ := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [show 1 + r₁ - (1 + r₀) = r₁ - r₀ by ring]; exact norm_sub_le _ _
    have h3 : 0 ≤ C * T := mul_nonneg hC0 (norm_nonneg _)
    nlinarith
  refine ⟨r₁, r₀, r, hr₁', hI₁, hr₀', hI₀, by linarith, ?_⟩
  -- the moduli of the main terms
  set W := n46_W a
  have hWn := n46_norm_W_mul a
  have hW1 : ‖1 + n46_W1 a‖ = ‖W‖ := n53_l_norm_one_add_W1 a
  have h2W1 : ‖1 + 2 * n46_W1 a‖ = ‖1 + 2 * W‖ := by
    rw [show 1 + 2 * n46_W1 a = -(1 + 2 * W) by simp only [n46_W1, W]; ring, norm_neg]
  have hWpos : 0 < ‖W‖ := by linarith [n53_l_norm_W_ge a]
  have h2Wpos : 0 < ‖1 + 2 * W‖ := norm_pos_iff.2 (n46_one_add_two_W_ne a)
  have h1W : ‖1 + W‖ = 1 / ‖W‖ := by field_simp; linarith
  rw [hI₁, hI₀, norm_mul _ (1 + r₁), norm_mul _ (1 + r₀), n53_l_norm_P hx, n53_l_norm_P hx,
    n53_l_im_Vw1 ha0 ha1,
    hW1, h2W1, h1W]
  have hVol : (n53_V a (n53_w0 a)).im = -n53_Vol a := by rw [n53_Vol]; ring
  rw [hVol]
  set q := 2 * π * (2 * π * x) / ‖1 + 2 * W‖ with hq
  have hq0 : 0 < q := by positivity
  have e1 : 2 * π * (2 * π * x) * ‖W‖ / ‖1 + 2 * W‖ = ‖W‖ ^ 2 * (q / ‖W‖) := by
    rw [hq]; field_simp
  have e0 : 2 * π * (2 * π * x) * (1 / ‖W‖) / ‖1 + 2 * W‖ = q / ‖W‖ := by
    rw [hq]; field_simp
  rw [e1, e0, Real.sqrt_mul (by positivity), Real.sqrt_sq hWpos.le]
  have hs : 0 < Real.sqrt (q / ‖W‖) := Real.sqrt_pos.2 (by positivity)
  have hb : 0 < 1 / (2 * π * Real.sqrt x) := by
    have := Real.sqrt_pos.2 hx; positivity
  have hexp : Real.exp (-(n53_Vol a / (2 * π * x))) =
      Real.exp (-(n53_Vol a / (π * x))) * Real.exp (-(-n53_Vol a / (2 * π * x))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [hexp, hrdef]
  have hpos : 0 < ‖1 + r₀‖ := by linarith
  have hE := Real.exp_pos (-(-n53_Vol a / (2 * π * x)))
  field_simp
  ring

end MockTheta.N53
