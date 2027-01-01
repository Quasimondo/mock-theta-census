module

public import MockTheta.N63CMain
public import MockTheta.N56T283
public import MockTheta.N53L6
public import MockTheta.N51T10
import Mathlib.Tactic

/-!
# v255 Theorem 284 (2): the main terms `Π` and `L₀` at `x = 1/X`

Notation of `N53Base`, `N53T284B`: `X ≥ 1` a natural number, `x = 1/X` (`n46_xX X`),
`P = n33_P x`, `z = e^{2πia}`, `Π = n53_Pi a X`, `T_dec = n53_Tdec a X`, `M₁₃ = n51_M13 a W x`
(v22 Theorem 13), `M_dec = n63_c_Mdec a x` (v19 Theorem 7).

* `n63_c_L0 a X = i·P·e^{−πia}·z^X·M_dec`: the saddle-point expression `L₀` of v255 §1 for
  `E₀ = i·P·e^{−πia}·z^X·I(a/b)`;
* `n63_c_L0_norm`: `|L₀| = |Π|·T_dec` (from `|M_dec| = |W|e^{−Vol/(πx)}|M₁₃|`,
  `n63_c_Mdec_norm`, and `|P·M₁₃| = |Π|`);
* `n63_c_rho1_of`: if `|I − M₁₃| ≤ K·x·|M₁₃|` then `|−iPe^{−πia}I − Π| ≤ ((|K| + π)/X)|Π|`
  (from `−iPe^{−πia}M₁₃ = Π·e^{t/6}`, `N51.n51_main15_eq`, `N56.n56_Pi_eq`);
* `n63_c_rho_of`: the same for `|I − M| ≤ K·x·|M|` with `I = M(1 + r)`, `|r| ≤ |K|x`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N49
  MockTheta.N51 MockTheta.N53 MockTheta.N56 QSeries.Analytic

/-- `L₀ = i·P·e^{−πia}·z^X·M_dec` at `x = 1/X`. -/
def n63_c_L0 (a : ℝ) (X : ℕ) : ℂ :=
  I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
    n63_c_Mdec a (n46_xX X)

lemma n63_c_M13_eq56 {a x : ℝ} (hx : 0 < x) :
    n51_M13 a (n46_W a) x = 1 / (2 * π * z9_b x) * (-I) *
      (2 * π * (-2 * π * I * x) / (-(1 + 2 * n46_W a) / (1 + n46_W a))) ^ (1 / 2 : ℂ) *
        cexp (n51_gV a (Complex.log (n46_W a)) / (-2 * π * I * x)) := by
  rw [n51_M13, n29_b_real hx, n51_V13, n51_gV, n51_t]

lemma n63_c_norm_unit (θ : ℝ) : ‖cexp (θ * I)‖ = 1 := norm_exp_ofReal_mul_I θ

lemma n63_c_norm_e (a : ℝ) : ‖cexp (-(π * I * a))‖ = 1 := by
  rw [show -((π : ℂ) * I * a) = ((-(π * a)) : ℝ) * I by push_cast; ring, n63_c_norm_unit]

lemma n63_c_norm_z (a : ℝ) (X : ℕ) : ‖cexp (2 * π * I * a) ^ X‖ = 1 := by
  rw [norm_pow, show (2 * π * I * a : ℂ) = ((2 * π * a : ℝ) : ℂ) * I by push_cast; ring,
    n63_c_norm_unit, one_pow]

lemma n63_c_norm_M13 {a x : ℝ} (hx : 0 < x) :
    ‖n51_M13 a (n46_W a) x‖ = 1 / (2 * π * Real.sqrt x) *
      Real.sqrt (2 * π * (2 * π * x) * ‖1 + n46_W a‖ / ‖1 + 2 * n46_W a‖) *
        Real.exp (n53_Vol a / (2 * π * x)) := by
  have hpi := Real.pi_pos
  have hl := n53_l_norm_P hx (n46_W a) (n53_V a (n53_w0 a))
  have hVol : (n53_V a (n53_w0 a)).im = -n53_Vol a := by rw [n53_Vol]; ring
  rw [hVol, neg_div, neg_neg] at hl
  rw [← hl, n63_c_M13_eq hx, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg,
    Complex.norm_I, mul_one, lm_norm_sqrt, lm_norm_sqrt]
  congr 3
  rw [norm_div, norm_div, norm_div, norm_neg, norm_mul, norm_mul (2 * (π : ℂ) * _),
    norm_mul (2 * (π : ℂ)), div_div_eq_mul_div]

lemma n63_c_norm_Mdec {a x : ℝ} (h0 : 0 < a) (h1 : a < 1) (hx : 0 < x) :
    ‖n63_c_Mdec a x‖ = 1 / (2 * π * Real.sqrt x) *
      Real.sqrt (2 * π * (2 * π * x) * ‖n46_W a‖ / ‖1 + 2 * n46_W a‖) *
        Real.exp (-(n53_Vol a / (2 * π * x))) := by
  have hl := n53_l_norm_P hx (n46_W1 a) (n53_Va a (n53_w1 a))
  have h2W1 : ‖1 + 2 * n46_W1 a‖ = ‖1 + 2 * n46_W a‖ := by
    rw [show 1 + 2 * n46_W1 a = -(1 + 2 * n46_W a) by simp only [n46_W1]; ring, norm_neg]
  rw [n53_l_im_Vw1 h0 h1, n53_l_norm_one_add_W1, h2W1] at hl
  exact hl

/-- `|M_dec| = |W|·e^{−Vol/(πx)}·|M₁₃|`. -/
theorem n63_c_Mdec_norm {a x : ℝ} (h0 : 0 < a) (h1 : a < 1) (hx : 0 < x) :
    ‖n63_c_Mdec a x‖ = ‖n46_W a‖ * Real.exp (-(n53_Vol a / (π * x))) *
      ‖n51_M13 a (n46_W a) x‖ := by
  have hpi := Real.pi_pos
  rw [n63_c_norm_Mdec h0 h1 hx, n63_c_norm_M13 hx]
  set W := n46_W a
  have hWn := n46_norm_W_mul a
  have hWpos : 0 < ‖W‖ := by linarith [n53_l_norm_W_ge a]
  have h2Wpos : 0 < ‖1 + 2 * W‖ := norm_pos_iff.2 (n46_one_add_two_W_ne a)
  have h1W : ‖1 + W‖ = 1 / ‖W‖ := by field_simp; linarith
  rw [h1W]
  set q := 2 * π * (2 * π * x) / ‖1 + 2 * W‖ with hq
  have hq0 : 0 < q := by positivity
  have e1 : 2 * π * (2 * π * x) * ‖W‖ / ‖1 + 2 * W‖ = ‖W‖ ^ 2 * (q / ‖W‖) := by
    rw [hq]; field_simp
  have e0 : 2 * π * (2 * π * x) * (1 / ‖W‖) / ‖1 + 2 * W‖ = q / ‖W‖ := by
    rw [hq]; field_simp
  rw [e1, e0, Real.sqrt_mul (by positivity), Real.sqrt_sq hWpos.le]
  have hexp : Real.exp (-(n53_Vol a / (2 * π * x))) =
      Real.exp (-(n53_Vol a / (π * x))) * Real.exp (n53_Vol a / (2 * π * x)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [hexp]; ring

/-- `|P·M₁₃| = |Π|` at `x = 1/X`, and `−iPe^{−πia}M₁₃ = Π·e^{t/6}`. -/
lemma n63_c_PM13 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {X : ℕ} (hX : 0 < X) :
    -I * n33_P (n46_xX X) * cexp (-(π * I * a)) * n51_M13 a (n46_W a) (n46_xX X) =
      n53_Pi a X * cexp (n51_t (n46_xX X) / 6) ∧
    ‖n33_P (n46_xX X)‖ * ‖n51_M13 a (n46_W a) (n46_xX X)‖ = ‖n53_Pi a X‖ := by
  have hx : 0 < n46_xX X := by unfold n46_xX; positivity
  have hW : n46_W a ^ 2 + n46_W a = cexp (-(2 * π * I * a)) := by
    rw [n46_W_eq]; congr 1; ring
  have hmain := n51_main15_eq h0 h1 hW (n46_W_im_pos h0 h1) hx
  have hPi : n53_Pi a X = n51_Main15 a (n46_W a) (n46_xX X) := by
    rw [n56_Pi_eq h0 h1, n46_xX, one_div]
  rw [← hPi] at hmain
  refine ⟨hmain, ?_⟩
  have := congrArg norm hmain
  rw [norm_mul, norm_mul, norm_mul, norm_mul, n63_c_norm_e, n51_norm_exp_t6, norm_neg,
    Complex.norm_I] at this
  linarith

/-- **`|L₀| = |Π|·T_dec`.** -/
theorem n63_c_L0_norm {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {X : ℕ} (hX : 0 < X) :
    ‖n63_c_L0 a X‖ = ‖n53_Pi a X‖ * n53_Tdec a X := by
  have hx : 0 < n46_xX X := by unfold n46_xX; positivity
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  rw [n63_c_L0, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, n63_c_norm_e,
    n63_c_norm_z, mul_one, mul_one, n63_c_Mdec_norm h0 h1 hx, ← (n63_c_PM13 h0 h1 hX).2,
    n53_Tdec, n53_kappa]
  have e : n53_Vol a / (π * n46_xX X) = 2 * (X * n53_Vol a / (2 * π)) := by
    unfold n46_xX; field_simp
  rw [e]; ring

/-- A relative error from an absolute one. -/
lemma n63_c_rel {I M : ℂ} {e : ℝ} (hM : M ≠ 0) (h : ‖I - M‖ ≤ e * ‖M‖) :
    ∃ r : ℂ, ‖r‖ ≤ e ∧ I = M * (1 + r) := by
  refine ⟨(I - M) / M, ?_, by field_simp; ring⟩
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hM)]; exact h

/-- **`ρ₁` from the estimate of `I((a − 1)/b)`.** -/
theorem n63_c_rho1_of {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {X : ℕ} (hX : 0 < X) {K : ℝ} {I1 : ℂ}
    (h : ‖I1 - n51_M13 a (n46_W a) (n46_xX X)‖ ≤
      K * n46_xX X * ‖n51_M13 a (n46_W a) (n46_xX X)‖) :
    ‖-I * n33_P (n46_xX X) * cexp (-(π * I * a)) * I1 - n53_Pi a X‖ ≤
      (|K| + π) / X * ‖n53_Pi a X‖ := by
  have hx : 0 < n46_xX X := by unfold n46_xX; positivity
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  obtain ⟨hm, hn⟩ := n63_c_PM13 h0 h1 hX
  set P := n33_P (n46_xX X)
  set M := n51_M13 a (n46_W a) (n46_xX X)
  set E := cexp (-(π * I * a))
  set c6 := cexp (n51_t (n46_xX X) / 6)
  have e : -I * P * E * I1 - n53_Pi a X = -I * P * E * (I1 - M) + n53_Pi a X * (c6 - 1) := by
    linear_combination hm
  rw [e]
  have hc6 : ‖c6 - 1‖ ≤ π * n46_xX X := by
    refine (n51_norm_exp_t6_sub _).trans ?_
    rw [abs_of_pos hx]; nlinarith [Real.pi_pos]
  have hxX : n46_xX X = 1 / X := by rw [n46_xX, one_div]
  calc ‖-I * P * E * (I1 - M) + n53_Pi a X * (c6 - 1)‖
      ≤ ‖-I * P * E * (I1 - M)‖ + ‖n53_Pi a X * (c6 - 1)‖ := norm_add_le _ _
    _ = ‖P‖ * ‖I1 - M‖ + ‖n53_Pi a X‖ * ‖c6 - 1‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, n63_c_norm_e]
        ring
    _ ≤ ‖P‖ * (|K| * n46_xX X * ‖M‖) + ‖n53_Pi a X‖ * (π * n46_xX X) := by
        gcongr
        exact h.trans (by gcongr; exact le_abs_self K)
    _ = (|K| + π) / X * ‖n53_Pi a X‖ := by
        rw [show ‖P‖ * (|K| * n46_xX X * ‖M‖) = |K| * n46_xX X * (‖P‖ * ‖M‖) by ring, hn, hxX]
        field_simp

end MockTheta.N63
