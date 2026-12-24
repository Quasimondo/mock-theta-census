module

public import MockTheta.N63CCore
public import MockTheta.N53VVol
public import MockTheta.N53L1
public import MockTheta.N51DecV
import Mathlib.Tactic

/-!
# v252 Theorem 279, Step 1: the four saddles near `a = 0` and `a = 1`

Notation of `N46P342`, `N53Base`, `N63CLine`: `W = n46_W a` (`Im W > 0`), `W₁ = −1 − W`,
`w₀ = Log W`, `w₁ = Log W₁`, `φ = (1 + √5)/2`, `V_eff = n63_c_Veff`, `V1 = n63_c_V1`,
`V2 = n63_c_V2`. A pair `(α, w)` is admissible (`n63_c_adm`) if it satisfies the hypotheses of
`n63_c_core`.

* `n63_c_W_near0`, `n63_c_W_near1`: `|W(a) + φ| ≤ 0.03` for `0 < a ≤ 0.01` (bootstrap from
  `(W + φ)(W − φ + 1) = e^{−2πia} − 1` and `|W| ≥ 1`), `|W(a) − (φ − 1)| ≤ 0.03` for
  `0.99 ≤ a < 1` (from `W(a) = −1 − conj W(1 − a)`);
* `n63_c_boxL`, `n63_c_boxR`: the logarithms of points within `0.03` of `φ − 1`, of `−φ`;
* the four cases of v252 Step 1 (`a₀ = 0.01`), each with admissibility, the value of `V_eff` and
  of `V2` at the saddle:
  `n63_c_caseA` (`0 < a ≤ a₀`, `α = a + 1`, `w = w₀ − 2πi`, `V_eff = V_{a−1}(w₀) − 4π²a`),
  `n63_c_caseB` (`1 − a₀ ≤ a < 1`, `α = a`, `w = w₁`), `n63_c_caseC` (`1 − a₀ ≤ a < 1`,
  `α = a − 1`, `w = w₀`), `n63_c_caseD` (`0 < a ≤ a₀`, `α = a`, `w = w₁`); in all four
  `V2 = −(1 + 2e^w)/(1 + e^w)`.
-/

@[expose] public section

open Complex Set
open scoped Real goldenRatio ComplexConjugate

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.N46 MockTheta.N49 MockTheta.N51 MockTheta.N53

lemma n63_c_gold : φ ^ 2 = φ + 1 ∧ 1.618 < φ ∧ φ < 1.6181 := by
  refine ⟨Real.goldenRatio_sq, ?_, ?_⟩
  · have : (2.236 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    show 1.618 < (1 + √5) / 2
    linarith
  · have : √5 < 2.2362 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    show (1 + √5) / 2 < 1.6181
    linarith

lemma n63_c_round {x y ε L : ℝ} (hx : 0 ≤ x) (hxy : x * y ≤ ε) (hy : L ≤ y) (hL : 0 < L) :
    x ≤ ε / L := by
  rw [le_div_iff₀ hL]; nlinarith

/-- `|W(a) + φ| ≤ 0.03` for `0 < a ≤ 0.01`. -/
theorem n63_c_W_near0 {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 0.01) : ‖n46_W a + (φ : ℂ)‖ ≤ 0.03 := by
  obtain ⟨hg2, hg1, hg3⟩ := n63_c_gold
  set W := n46_W a
  have hW : W ^ 2 + W = cexp (-(2 * π * a * I)) := n46_W_eq a
  have he : ‖cexp (-(2 * π * a * I)) - 1‖ ≤ 0.0629 := by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(2 * π * a))
    rw [show I * ((-(2 * π * a) : ℝ) : ℂ) = -(2 * π * a * I) by push_cast; ring] at this
    refine this.trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    nlinarith [Real.pi_lt_d4]
  have hprod : (W + φ) * (W - ((φ - 1 : ℝ) : ℂ)) = cexp (-(2 * π * a * I)) - 1 := by
    have : ((φ : ℝ) : ℂ) ^ 2 = φ + 1 := by exact_mod_cast hg2
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination hW - this
  have hn : ‖W + φ‖ * ‖W - ((φ - 1 : ℝ) : ℂ)‖ ≤ 0.0629 := by rw [← norm_mul, hprod]; exact he
  have hc : ‖((φ - 1 : ℝ) : ℂ)‖ = φ - 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hc2 : ‖((2 * φ - 1 : ℝ) : ℂ)‖ = 2 * φ - 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hW1 : 1 ≤ ‖W‖ := by
    have := n53_vv_r0_nonneg h0 (by linarith)
    rw [n46_r0] at this
    exact (Real.log_nonneg_iff (norm_pos_iff.2 (n46_W_ne h0 (by linarith)))).1 this
  have hsplit : ∀ y : ℝ, ‖W + φ‖ ≤ y → 2 * φ - 1 - y ≤ ‖W - ((φ - 1 : ℝ) : ℂ)‖ := by
    intro y hy
    have e : W - ((φ - 1 : ℝ) : ℂ) = (W + φ) - ((2 * φ - 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
        Complex.ofReal_ofNat]; ring
    rw [e]
    have := norm_sub_norm_le ((2 * φ - 1 : ℝ) : ℂ) (W + φ)
    rw [norm_sub_rev, hc2] at this
    linarith
  have h0n := norm_nonneg (W + φ)
  have r1 : ‖W + φ‖ ≤ 0.165 := by
    have hy : 0.3819 ≤ ‖W - ((φ - 1 : ℝ) : ℂ)‖ := by
      have := norm_sub_norm_le W ((φ - 1 : ℝ) : ℂ)
      rw [hc] at this; linarith
    exact (n63_c_round h0n hn hy (by norm_num)).trans (by norm_num)
  have r2 : ‖W + φ‖ ≤ 0.0304 := by
    have hy := hsplit _ r1
    exact (n63_c_round h0n hn (le_trans (by linarith) hy) (by norm_num : (0 : ℝ) < 2.071)).trans
      (by norm_num)
  have hy := hsplit _ r2
  exact (n63_c_round h0n hn (le_trans (by linarith) hy) (by norm_num : (0 : ℝ) < 2.2056)).trans
    (by norm_num)

/-- `|W(a) − (φ − 1)| ≤ 0.03` for `0.99 ≤ a < 1`. -/
theorem n63_c_W_near1 {a : ℝ} (h0 : 0.99 ≤ a) (h1 : a < 1) :
    ‖n46_W a - ((φ - 1 : ℝ) : ℂ)‖ ≤ 0.03 := by
  have h0' : 0 < 1 - a := by linarith
  have h1' : 1 - a < 1 := by linarith
  have hA := (n46_lemmaP342_1a h0' h1').1
  rw [sub_sub_cancel] at hA
  have hB := n63_c_W_near0 h0' (by linarith)
  have e : n46_W a - ((φ - 1 : ℝ) : ℂ) = -conj (n46_W (1 - a) + (φ : ℂ)) := by
    rw [hA, map_add, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [e, norm_neg, Complex.norm_conj]; exact hB

/-- `|arg Z| ≤ (π/2)·|Im Z|/|Z|` for `Re Z > 0` (Jordan's inequality). -/
lemma n63_c_arg_le {Z : ℂ} (hZ : 0 < Z.re) : |arg Z| ≤ π / 2 * (|Z.im| / ‖Z‖) := by
  have hpi := Real.pi_pos
  have hθ : |arg Z| ≤ π / 2 := abs_arg_le_pi_div_two_iff.2 hZ.le
  have hs := Complex.sin_arg Z
  have hZn : 0 < ‖Z‖ := by
    have := Complex.abs_re_le_norm Z; rw [abs_of_pos hZ] at this; linarith
  have key : 2 / π * |arg Z| ≤ |Z.im| / ‖Z‖ := by
    rcases le_total 0 (arg Z) with h | h
    · rw [abs_of_nonneg h] at hθ ⊢
      refine (Real.mul_le_sin h hθ).trans ?_
      rw [hs]; exact div_le_div_of_nonneg_right (le_abs_self _) hZn.le
    · rw [abs_of_nonpos h] at hθ ⊢
      refine (Real.mul_le_sin (by linarith) hθ).trans ?_
      rw [Real.sin_neg, hs, ← neg_div]
      exact div_le_div_of_nonneg_right (neg_le_abs _) hZn.le
  have : |arg Z| = π / 2 * (2 / π * |arg Z|) := by field_simp
  rw [this]; gcongr

lemma n63_c_exp_le_inv {x : ℝ} (h1 : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  rw [le_div_iff₀ (by linarith)]
  have := Real.exp_pos x
  have h2 : (1 - x) * Real.exp x ≤ (Real.exp x)⁻¹ * Real.exp x :=
    mul_le_mul_of_nonneg_right (by linarith) this.le
  rwa [inv_mul_cancel₀ this.ne', mul_comm] at h2

lemma n63_c_exp38 : Real.exp 0.38 ≤ 1.491 := by
  have h := n63_c_exp_le_inv (by norm_num : (0.095 : ℝ) < 1)
  have e : Real.exp 0.38 = Real.exp 0.095 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc Real.exp 0.095 ^ 4 ≤ (1 / (1 - 0.095)) ^ 4 := by gcongr
    _ ≤ 1.491 := by norm_num

lemma n63_c_exp44 : Real.exp 0.44 ≤ 1.575 := by
  have h := n63_c_exp_le_inv (by norm_num : (0.055 : ℝ) < 1)
  have e : Real.exp 0.44 = Real.exp 0.055 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc Real.exp 0.055 ^ 8 ≤ (1 / (1 - 0.055)) ^ 8 := by gcongr
    _ ≤ 1.575 := by norm_num

/-- Logarithms of points near `φ − 1`. -/
theorem n63_c_boxL {Z : ℂ} (hZ : ‖Z - ((φ - 1 : ℝ) : ℂ)‖ ≤ 0.03) :
    -0.6 ≤ (Complex.log Z).re ∧ (Complex.log Z).re ≤ -0.38 ∧ |(Complex.log Z).im| ≤ 0.1 := by
  obtain ⟨-, hg1, hg3⟩ := n63_c_gold
  have hpi := Real.pi_lt_d4
  have hc : ‖((φ - 1 : ℝ) : ℂ)‖ = φ - 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hn := abs_norm_sub_norm_le Z ((φ - 1 : ℝ) : ℂ)
  rw [hc] at hn
  have hn1 : 0.587 ≤ ‖Z‖ := by linarith [neg_abs_le (‖Z‖ - (φ - 1))]
  have hn2 : ‖Z‖ ≤ 0.6482 := by linarith [le_abs_self (‖Z‖ - (φ - 1))]
  have hZ0 : 0 < ‖Z‖ := by linarith
  have hre := Complex.abs_re_le_norm (Z - ((φ - 1 : ℝ) : ℂ))
  have him := Complex.abs_im_le_norm (Z - ((φ - 1 : ℝ) : ℂ))
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero] at hre him
  rw [Complex.log_re, Complex.log_im]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le hZ0]
    have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.6)
    have h6 : Real.exp (-0.6) * Real.exp 0.6 = 1 := by rw [← Real.exp_add]; norm_num
    have := Real.exp_pos (-0.6)
    nlinarith
  · rw [Real.log_le_iff_le_exp hZ0]
    have h6 : Real.exp (-0.38) * Real.exp 0.38 = 1 := by rw [← Real.exp_add]; norm_num
    have := Real.exp_pos (-0.38)
    have := n63_c_exp38
    nlinarith
  · have hr : 0 < Z.re := by linarith [neg_abs_le (Z.re - (φ - 1))]
    refine (n63_c_arg_le hr).trans ?_
    have h1 : |Z.im| / ‖Z‖ ≤ 0.03 / 0.587 := by
      rw [div_le_div_iff₀ hZ0 (by norm_num)]; nlinarith [abs_nonneg Z.im]
    have h2 : π / 2 * (|Z.im| / ‖Z‖) ≤ 3.1416 / 2 * (0.03 / 0.587) := by
      gcongr
    linarith [show (3.1416 : ℝ) / 2 * (0.03 / 0.587) ≤ 0.1 by norm_num]

/-- Logarithms of points near `−φ`. -/
theorem n63_c_boxR {Z : ℂ} (hZ : ‖Z + (φ : ℂ)‖ ≤ 0.03) :
    0.44 ≤ (Complex.log Z).re ∧ (Complex.log Z).re ≤ 0.6 ∧
    (0 < Z.im → π - 0.03 ≤ (Complex.log Z).im) ∧ (Z.im < 0 → (Complex.log Z).im ≤ -π + 0.03) := by
  obtain ⟨-, hg1, hg3⟩ := n63_c_gold
  have hpi := Real.pi_lt_d4
  have hc : ‖((φ : ℝ) : ℂ)‖ = φ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hn := abs_norm_sub_norm_le Z (-((φ : ℝ) : ℂ))
  rw [norm_neg, hc, sub_neg_eq_add] at hn
  have hn1 : 1.588 ≤ ‖Z‖ := by linarith [neg_abs_le (‖Z‖ - φ)]
  have hn2 : ‖Z‖ ≤ 1.6481 := by linarith [le_abs_self (‖Z‖ - φ)]
  have hZ0 : 0 < ‖Z‖ := by linarith
  have hre := Complex.abs_re_le_norm (Z + (φ : ℂ))
  have him := Complex.abs_im_le_norm (Z + (φ : ℂ))
  simp only [add_re, add_im, ofReal_re, ofReal_im, add_zero] at hre him
  rw [Complex.log_re, Complex.log_im]
  have hr : 0 < (-Z).re := by
    rw [neg_re]; linarith [le_abs_self (Z.re + φ)]
  have hargn : |arg (-Z)| ≤ 0.03 := by
    refine (n63_c_arg_le hr).trans ?_
    rw [neg_im, abs_neg, norm_neg]
    have h1 : |Z.im| / ‖Z‖ ≤ 0.03 / 1.588 := by
      rw [div_le_div_iff₀ hZ0 (by norm_num)]; nlinarith [abs_nonneg Z.im]
    have h2 : π / 2 * (|Z.im| / ‖Z‖) ≤ 3.1416 / 2 * (0.03 / 1.588) := by
      gcongr
    linarith [show (3.1416 : ℝ) / 2 * (0.03 / 1.588) ≤ 0.03 by norm_num]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le hZ0]; linarith [n63_c_exp44]
  · rw [Real.log_le_iff_le_exp hZ0]
    linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.6)]
  · intro h
    have := arg_neg_eq_arg_sub_pi_of_im_pos h
    linarith [neg_abs_le (arg (-Z))]
  · intro h
    have := arg_neg_eq_arg_add_pi_of_im_neg h
    linarith [le_abs_self (arg (-Z))]

/-! ### Admissibility -/

/-- The hypotheses of `n63_c_core` on `(α, w)`. -/
def n63_c_adm (α : ℝ) (w : ℂ) : Prop :=
  |α| ≤ 2 ∧ -2.75 ≤ w.re + w.im ∧ w.re + w.im ≤ -1 / 4 ∧ ‖w‖ ≤ 4 ∧ 0.38 ≤ |w.re| ∧
    |w.im| ≤ 3.3 ∧ n63_c_V1 α w = 0

lemma n63_c_adm_L {α : ℝ} {w : ℂ} (hα : |α| ≤ 2) (h1 : -0.6 ≤ w.re) (h2 : w.re ≤ -0.38)
    (h3 : |w.im| ≤ 0.1) (hV : n63_c_V1 α w = 0) : n63_c_adm α w := by
  have hn := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_neg (by linarith : w.re < 0)] at hn
  refine ⟨hα, ?_, ?_, ?_, ?_, ?_, hV⟩
  · linarith [neg_abs_le w.im]
  · linarith [le_abs_self w.im]
  · linarith
  · rw [abs_of_neg (by linarith)]; linarith
  · linarith

lemma n63_c_adm_R {α : ℝ} {w : ℂ} (hα : |α| ≤ 2) (h1 : 0.44 ≤ w.re) (h2 : w.re ≤ 0.6)
    (h3 : -π - 0.03 ≤ w.im) (h4 : w.im ≤ -π + 0.03) (hV : n63_c_V1 α w = 0) :
    n63_c_adm α w := by
  have hpi := Real.pi_lt_d4
  have hpi' := Real.pi_gt_d4
  have hn := Complex.norm_le_abs_re_add_abs_im w
  have him : |w.im| ≤ 3.1716 := by rw [abs_le]; constructor <;> linarith
  rw [abs_of_pos (by linarith : 0 < w.re)] at hn
  refine ⟨hα, ?_, ?_, ?_, ?_, him.trans (by norm_num), hV⟩
  · linarith
  · linarith
  · linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-! ### The values at the saddles -/

lemma n63_c_V2_exp {w : ℂ} (h : 1 + cexp w ≠ 0) :
    n63_c_V2 w = -((1 + 2 * cexp w) / (1 + cexp w)) := by
  have he := Complex.exp_ne_zero w
  unfold n63_c_V2
  split_ifs
  · field_simp; ring
  · rw [Complex.exp_neg]
    have h2 : 1 + (cexp w)⁻¹ ≠ 0 := by
      rw [show 1 + (cexp w)⁻¹ = (1 + cexp w) / cexp w by field_simp; ring]
      exact div_ne_zero h he
    have k : (cexp w)⁻¹ / (1 + (cexp w)⁻¹) = 1 / (1 + cexp w) := by
      rw [div_eq_div_iff h2 h]; field_simp; ring
    rw [k]; field_simp; ring

lemma n63_c_exp_sub_two_pi (w : ℂ) : cexp (w - 2 * π * I) = cexp w := by
  rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

lemma n63_c_W1_sq (a : ℝ) : n46_W1 a ^ 2 + n46_W1 a = cexp (-(2 * π * I * a)) := by
  have h := n46_W_eq a
  rw [show -(2 * π * I * (a : ℂ)) = -(2 * π * a * I) by ring, ← h, n46_W1]; ring

lemma n63_c_im_lt_of_im_pos {Z : ℂ} (h : 0 < Z.im) : |(Complex.log Z).im| < π := by
  rw [Complex.log_im, abs_lt]
  exact ⟨neg_pi_lt_arg Z, lt_of_le_of_ne (arg_le_pi Z) fun e ↦ by
    have := (arg_eq_pi_iff.1 e).2; linarith⟩

lemma n63_c_im_lt_of_im_neg {Z : ℂ} (h : Z.im < 0) : |(Complex.log Z).im| < π := by
  rw [Complex.log_im, abs_lt]
  exact ⟨neg_pi_lt_arg Z, (arg_neg_iff.2 h).trans Real.pi_pos⟩

/-- `V_L′_a(w₁) = 0`. -/
lemma n63_c_VL1_w1 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : n63_c_VL1 a (n53_w1 a) = 0 := by
  have hc := n51_dw_crit h0 h1 (n63_c_W1_sq a) (n53_l_W1_im_neg h0 h1)
  unfold n63_c_VL1 n53_w1
  rw [Complex.exp_log (n53_l_W1_ne h0 h1)]
  linear_combination -hc

/-- `V_L′_{a−1}(w₀) = 0`. -/
lemma n63_c_VL1_w0 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : n63_c_VL1 (a - 1) (n53_w0 a) = 0 := by
  have hc := n53_vv_crit h0 h1
  unfold n63_c_VL1
  push_cast
  exact hc

/-- **Case A** (`0 < a ≤ 0.01`): `α = a + 1`, `w = w₀ − 2πi`. -/
theorem n63_c_caseA {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 0.01) :
    n63_c_adm (a + 1) (n53_w0 a - 2 * π * I) ∧
    n63_c_Veff (a + 1) (n53_w0 a - 2 * π * I) = n53_V a (n53_w0 a) - 4 * π ^ 2 * a ∧
    n63_c_V2 (n53_w0 a - 2 * π * I) = -((1 + 2 * n46_W a) / (1 + n46_W a)) := by
  have ha1 : a < 1 := by linarith
  have hW := n63_c_W_near0 h0 h1
  have hWi := n46_W_im_pos h0 ha1
  obtain ⟨b1, b2, b3, -⟩ := n63_c_boxR hW
  have hb3 := b3 hWi
  have hpi := Real.pi_pos
  set w := n53_w0 a with hw
  have hew : cexp w = n46_W a := n53_exp_w0 h0 ha1
  have hlog : w = Complex.log (n46_W a) := rfl
  have hre : (w - 2 * π * I).re = w.re := by simp
  have him : (w - 2 * π * I).im = w.im - 2 * π := by simp
  have hwi : |w.im| < π := by rw [hlog]; exact n63_c_im_lt_of_im_pos hWi
  have hwle : w.im ≤ π := (abs_le.1 hwi.le).2
  rw [← hlog] at b1 b2 hb3
  have hpos : ¬ (w - 2 * π * I).re ≤ 0 := by rw [hre]; linarith
  have hV1 : n63_c_V1 (a + 1) (w - 2 * π * I) = 0 := by
    rw [n63_c_V1, if_neg hpos]
    have e : n63_c_VR1 (a + 1) (w - 2 * π * I) = n63_c_VR1 (a - 1) w := by
      unfold n63_c_VR1
      rw [show -(w - 2 * π * I) = -w + 2 * π * I by ring, Complex.exp_add,
        Complex.exp_two_pi_mul_I, mul_one]
      push_cast; ring
    rw [e, ← n63_c_VL1_eq_VR1 _ hwi]; exact n63_c_VL1_w0 h0 ha1
  refine ⟨n63_c_adm_R (by rw [abs_le]; constructor <;> linarith) (by rw [hre]; exact b1)
    (by rw [hre]; exact b2) (by rw [him]; linarith) (by rw [him]; linarith) hV1, ?_, ?_⟩
  · rw [n63_c_Veff, if_neg hpos, n53_V, n63_c_VL_eq_VR _ hwi]
    unfold n63_c_VR
    rw [show -(w - 2 * π * I) = -w + 2 * π * I by ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
    push_cast
    linear_combination (4 * π ^ 2 * a) * Complex.I_sq
  · rw [n63_c_V2_exp (by rw [n63_c_exp_sub_two_pi, hew]; exact n51_gW_one_ne hWi),
      n63_c_exp_sub_two_pi, hew]

/-- **Case B** (`0.99 ≤ a < 1`): `α = a`, `w = w₁`. -/
theorem n63_c_caseB {a : ℝ} (h0 : 0.99 ≤ a) (h1 : a < 1) :
    n63_c_adm a (n53_w1 a) ∧ n63_c_Veff a (n53_w1 a) = n53_Va a (n53_w1 a) ∧
    n63_c_V2 (n53_w1 a) = -((1 + 2 * n46_W1 a) / (1 + n46_W1 a)) := by
  have ha0 : 0 < a := by linarith
  have hW := n63_c_W_near1 h0 h1
  have hW1i := n53_l_W1_im_neg ha0 h1
  have hW1 : ‖n46_W1 a + (φ : ℂ)‖ ≤ 0.03 := by
    have e : n46_W1 a + (φ : ℂ) = -(n46_W a - ((φ - 1 : ℝ) : ℂ)) := by
      rw [n46_W1, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [e, norm_neg]; exact hW
  obtain ⟨b1, b2, -, b4⟩ := n63_c_boxR hW1
  have hb4 := b4 hW1i
  set w := n53_w1 a with hw
  have hlog : w = Complex.log (n46_W1 a) := rfl
  have hwi : |w.im| < π := by rw [hlog]; exact n63_c_im_lt_of_im_neg hW1i
  rw [← hlog] at b1 b2 hb4
  have hpos : ¬ w.re ≤ 0 := by linarith
  have hV1 : n63_c_V1 a w = 0 := by
    rw [n63_c_V1, if_neg hpos, ← n63_c_VL1_eq_VR1 _ hwi]; exact n63_c_VL1_w1 ha0 h1
  refine ⟨n63_c_adm_R (by rw [abs_le]; constructor <;> linarith) b1 b2
    (by linarith [neg_abs_le w.im, (abs_lt.1 hwi).1]) hb4 hV1, ?_, ?_⟩
  · rw [n63_c_Veff, if_neg hpos, n63_c_VL_eq_VR _ hwi]
  · have hew : cexp w = n46_W1 a := Complex.exp_log (n53_l_W1_ne ha0 h1)
    have hne : 1 + n46_W1 a ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    rw [n63_c_V2_exp (by rw [hew]; exact hne), hew]

/-- **Case C** (`0.99 ≤ a < 1`): `α = a − 1`, `w = w₀`. -/
theorem n63_c_caseC {a : ℝ} (h0 : 0.99 ≤ a) (h1 : a < 1) :
    n63_c_adm (a - 1) (n53_w0 a) ∧ n63_c_Veff (a - 1) (n53_w0 a) = n53_V a (n53_w0 a) ∧
    n63_c_V2 (n53_w0 a) = -((1 + 2 * n46_W a) / (1 + n46_W a)) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨b1, b2, b3⟩ := n63_c_boxL (n63_c_W_near1 h0 h1)
  have hlog : n53_w0 a = Complex.log (n46_W a) := rfl
  rw [← hlog] at b1 b2 b3
  have hneg : (n53_w0 a).re ≤ 0 := by linarith
  have hV1 : n63_c_V1 (a - 1) (n53_w0 a) = 0 := by
    rw [n63_c_V1, if_pos hneg]; exact n63_c_VL1_w0 ha0 h1
  refine ⟨n63_c_adm_L (by rw [abs_le]; constructor <;> linarith) b1 b2 b3 hV1, ?_, ?_⟩
  · rw [n63_c_Veff, if_pos hneg, n53_V]
  · have hew := n53_exp_w0 ha0 h1
    rw [n63_c_V2_exp (by rw [hew]; exact n51_gW_one_ne (n46_W_im_pos ha0 h1)), hew]

/-- **Case D** (`0 < a ≤ 0.01`): `α = a`, `w = w₁`. -/
theorem n63_c_caseD {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 0.01) :
    n63_c_adm a (n53_w1 a) ∧ n63_c_Veff a (n53_w1 a) = n53_Va a (n53_w1 a) ∧
    n63_c_V2 (n53_w1 a) = -((1 + 2 * n46_W1 a) / (1 + n46_W1 a)) := by
  have ha1 : a < 1 := by linarith
  have hW := n63_c_W_near0 h0 h1
  have hW1 : ‖n46_W1 a - ((φ - 1 : ℝ) : ℂ)‖ ≤ 0.03 := by
    have e : n46_W1 a - ((φ - 1 : ℝ) : ℂ) = -(n46_W a + (φ : ℂ)) := by
      rw [n46_W1, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [e, norm_neg]; exact hW
  obtain ⟨b1, b2, b3⟩ := n63_c_boxL hW1
  have hlog : n53_w1 a = Complex.log (n46_W1 a) := rfl
  rw [← hlog] at b1 b2 b3
  have hneg : (n53_w1 a).re ≤ 0 := by linarith
  have hV1 : n63_c_V1 a (n53_w1 a) = 0 := by
    rw [n63_c_V1, if_pos hneg]; exact n63_c_VL1_w1 h0 ha1
  refine ⟨n63_c_adm_L (by rw [abs_le]; constructor <;> linarith) b1 b2 b3 hV1, ?_, ?_⟩
  · rw [n63_c_Veff, if_pos hneg]
  · have hew : cexp (n53_w1 a) = n46_W1 a := Complex.exp_log (n53_l_W1_ne h0 ha1)
    have hne : 1 + n46_W1 a ≠ 0 := by
      intro h; have := congrArg Complex.im h
      simp at this; linarith [n53_l_W1_im_neg h0 ha1]
    rw [n63_c_V2_exp (by rw [hew]; exact hne), hew]

end MockTheta.N63
