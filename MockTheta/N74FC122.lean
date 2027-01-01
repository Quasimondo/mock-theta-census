module

public import MockTheta.N74FC122a
public import MockTheta.N74FL1
public import MockTheta.N74DC12
public import MockTheta.N51GrowMain
public import QSeries.Analytic.LaplaceAmp
import Mathlib.Tactic

/-!
# v118 Theorem 122

Notation of v118 (`MockTheta.V118C`, `MockTheta.N74DC12`): `t = −2πix`, `M_c = cM x c`,
`κ = 2^{1/2}3^{−1/4}`, `Cl₂ = Cl₂(π/3)`, `exp(i·Cl₂/t) = n74_d_eC x`.

* `n74_f_thm122` (tagged): `n74_d_thm122`, i.e. for every real `c`, uniformly for
  `0 < arg x ≤ arctan ½`, `M_c = κ·e^{−iπc/3}·exp(i·Cl₂/t)·(1 + O(|t|))`.

Proof as in the text: Lemma P99 (ii) (`MockTheta.Z9.z9_lemmaP99_ii`) on the contour of
`MockTheta.N74FC122a`, Lemma L with an amplitude (`QSeries.Analytic.laplace_amp_rel`, the
amplitude `e^{cs}`) with (L1) from `MockTheta.N74FL1`, (L2) from Lemma S of v16 on the line
(`n74_f_fad_line`) and from Step 4 (b) on the ray (`n74_f_P_ray_le`), and the Taylor expansion
`n74_f_taylor` at `w* = 2πi/3`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N51

variable {x : ℂ}

/-! ### The integrand in the variable `w` -/

/-- `F(w/(2πb)) = Φ_b(w/(2πb))·e^{−w²/(4t)}·e^{cw}` at `u = ct/(2πb)`. -/
lemma n74_f_F_eq (hx : 0 < x.im) (c : ℝ) (w : ℂ) :
    z9_F x (c * z7_t x / (2 * π * z9_b x)) (w / (2 * π * z9_b x)) =
      n74_f_P x w * cexp (-(w ^ 2 / (4 * (-2 * π * I * x)))) * cexp (c * w) := by
  have hb := z9_b_ne_zero hx
  have hb2 := z9_b_sq hx
  have hx0 := z9_ne_zero hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [z9_F, n74_f_P, z9_gauss, mul_assoc (z9_Phi _ _), ← Complex.exp_add]
  congr 2
  have hbb : (2 * π * z9_b x) * (2 * π * z9_b x) = 4 * π ^ 2 * x := by
    linear_combination (4 * (π : ℂ) ^ 2) * hb2
  have hbb0 : (2 * π * z9_b x) ≠ 0 := n74_f_two_pi_b_ne hx
  rw [div_pow, sq (2 * π * z9_b x), hbb, mul_assoc (2 * π * I : ℂ), div_mul_div_comm, hbb, z7_t]
  field_simp
  ring_nf
  simp only [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring, I_sq]
  ring

/-! ### The sector `0 < arg x ≤ arctan ½` -/

lemma n74_f_sqrt5 : √5 ≤ 2.2361 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- The facts used about `x` with `0 < arg x ≤ arctan ½`. -/
lemma n74_f_sector (hx0 : x ≠ 0) (h0 : 0 < arg x) (h1 : arg x ≤ Real.arctan (1 / 2)) :
    0 < x.im ∧ 0 < x.re ∧ 0.89 ≤ x.re / ‖x‖ ∧ 0 < x.im / ‖x‖ ∧
      x.im / ‖x‖ ≤ x.re / ‖x‖ / 2 ∧ (x.re / ‖x‖) ^ 2 + (x.im / ‖x‖) ^ 2 = 1 ∧
      |arg x| ≤ π / 3 ∧ 0.89 * ‖x‖ ≤ x.re ∧ ‖x‖ ≤ 2 * x.re := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hpi := Real.pi_pos
  have hat := Real.arctan_lt_pi_div_two (1 / 2)
  have hcos := Complex.cos_arg hx0
  have hsin := Complex.sin_arg x
  have hc1 : 2 / √5 ≤ Real.cos (arg x) := by
    have hca : Real.cos (Real.arctan (1 / 2)) = 2 / √5 := by
      rw [Real.cos_arctan, show (1 : ℝ) + (1 / 2) ^ 2 = 5 / 4 by norm_num, Real.sqrt_div' _
        (by norm_num : (0:ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      field_simp
    rw [← hca]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) h1
  have h5 := n74_f_sqrt5
  have h5' : 0 < √5 := by positivity
  have hc2 : 0.89 ≤ Real.cos (arg x) := by
    refine le_trans ?_ hc1
    rw [le_div_iff₀ h5']; nlinarith
  have hs0 : 0 < Real.sin (arg x) := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hcpos : 0 < Real.cos (arg x) := by linarith
  have htan : Real.tan (arg x) ≤ 1 / 2 := by
    rw [← Real.tan_arctan (1 / 2)]
    exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.arctan_pos.2 (show (0 : ℝ) < 1 / 2 by norm_num)], hat⟩ h1
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcpos] at htan
  rw [hcos] at hc2 hcpos htan
  rw [hsin] at hs0 htan
  have hre : 0 < x.re := by
    have := mul_pos hcpos hxn; rwa [div_mul_cancel₀ _ hxn.ne'] at this
  have him : 0 < x.im := by
    have := mul_pos hs0 hxn; rwa [div_mul_cancel₀ _ hxn.ne'] at this
  have hsq : (x.re / ‖x‖) ^ 2 + (x.im / ‖x‖) ^ 2 = 1 := by
    rw [← hcos, ← hsin]; exact Real.cos_sq_add_sin_sq _
  have harg : |arg x| ≤ π / 3 := by
    rw [abs_of_pos h0]
    by_contra h
    push Not at h
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (Complex.arg_le_pi x) h
    rw [Real.cos_pi_div_three, hcos] at this
    linarith
  have h89 : 0.89 * ‖x‖ ≤ x.re := by
    have := mul_le_mul_of_nonneg_right hc2 hxn.le
    rwa [div_mul_cancel₀ _ hxn.ne'] at this
  exact ⟨him, hre, hc2, hs0, by linarith, hsq, harg, h89, by linarith⟩

/-- `|t|/t = b + ia` for `t = −2πix`, `a + ib = x/|x|`. -/
lemma n74_f_t_ratio (hx0 : x ≠ 0) :
    ((‖-2 * π * I * x‖ : ℝ) : ℂ) / (-2 * π * I * x) =
      ((x.im / ‖x‖ : ℝ) : ℂ) + ((x.re / ‖x‖ : ℝ) : ℂ) * I := by
  have hxn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hx0).ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn : ‖-2 * π * I * x‖ = 2 * π * ‖x‖ := by
    simp [abs_of_pos Real.pi_pos]
  have hxr : (‖x‖ : ℝ) ≠ 0 := (norm_pos_iff.2 hx0).ne'
  have hc : ((x.im / ‖x‖ : ℝ) : ℂ) + ((x.re / ‖x‖ : ℝ) : ℂ) * I =
      I * (starRingEnd ℂ x) / (‖x‖ : ℂ) := by
    apply Complex.ext <;> simp [div_re, div_im, Complex.normSq_ofReal]
  have hm : (starRingEnd ℂ x) * x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hn, hc, div_eq_div_iff (by simp [hx0, Real.pi_ne_zero]) hxn]
  have : I * (starRingEnd ℂ x) * (-2 * π * I * x) = 2 * π * ((starRingEnd ℂ x) * x) := by
    ring_nf; rw [I_sq]; ring
  rw [this, hm]
  push_cast
  ring

/-! ### The constant of Laplace's method -/

lemma n74_f_kappa_sq : (2 * π * n74_d_κ) ^ 2 = 8 * π ^ 2 / √3 := by
  have h3 : ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = 1 / √3 := by
    rw [show ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (3 : ℝ) ^ (-(1 / 2 : ℝ)) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num,
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]
  rw [n74_d_κ, mul_pow, mul_pow, mul_pow, h3, Real.sq_sqrt (by norm_num)]
  ring

/-- `(2πt/(−V″(w*)))^{1/2} = 2πκ·b`, `V″(w*) = i√3/2`. -/
lemma n74_f_root (hx : 0 < x.im) :
    (2 * π * (-2 * π * I * x) / -(I * ((√3 / 2 : ℝ) : ℂ))) ^ (1 / 2 : ℂ) =
      (2 * π * n74_d_κ : ℝ) * z9_b x := by
  have hx0 := z9_ne_zero hx
  have h3 : (0 : ℝ) < √3 := by positivity
  set r : ℝ := 8 * π ^ 2 / √3 with hr
  have hrpos : 0 < r := by positivity
  have e : 2 * π * (-2 * π * I * x) / -(I * ((√3 / 2 : ℝ) : ℂ)) = (r : ℂ) * x := by
    rw [hr]
    have h3' : (√3 : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
    push_cast
    field_simp
    ring_nf
  rw [e, cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hrpos.ne') hx0),
    log_ofReal_mul hrpos hx0, z9_b, Complex.sqrt, cpow_def_of_ne_zero hx0]
  have hk : 0 ≤ 2 * π * n74_d_κ := by have := n74_d_κ_pos; positivity
  have hsq : √r = 2 * π * n74_d_κ := by
    rw [hr, ← n74_f_kappa_sq, Real.sqrt_sq hk]
  rw [← hsq, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hrpos, ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring


/-! ### The phase function and the modified integrand on the contour -/

/-- The phase `V` along the contour: `V(w* + s)` for `s ≤ 2`, `V₊(w* + 2 + (s − 2)e)` for
`s > 2` (the `max` only makes the second branch globally continuous). -/
def n74_f_Vc (x : ℂ) (s : ℝ) : ℂ :=
  if s ≤ 2 then n74_f_V (n74_f_ws + s)
  else n74_f_Vp (n74_f_ws + 2 + ((max s 2 - 2 : ℝ) : ℂ) * n74_f_e x)

/-- `e^{−cw*}·F̂(s)` at `u = ct/(2πb)`, replaced by `e^{V(w* + s)/t}e^{cs}` at the (countably
many) points of the line where `D(w/(2πb)) = 0`, where Lean's `Φ_b = N/D` is `0`. -/
def n74_f_fc (x : ℂ) (c s : ℝ) : ℂ :=
  if s ≤ 2 ∧ fadD x (n74_f_ws + s) = 0 then
    cexp (n74_f_V (n74_f_ws + s) / (-2 * π * I * x)) * cexp (c * s)
  else cexp (-(c * n74_f_ws)) * n74_f_Fhat x (c * z7_t x / (2 * π * z9_b x)) s

lemma n74_f_ws_ofReal_im (s : ℝ) : (n74_f_ws + s).im = 2 * π / 3 := by
  simp [n74_f_ws_im]

lemma n74_f_ws_ofReal_re (s : ℝ) : (n74_f_ws + s).re = s := by
  simp [n74_f_ws_re]

/-- On the line, off the zeros of `D`: `e^{−cw*}F̂ = e^{V/t}·e^{δ}·e^{cs}`. -/
lemma n74_f_fc_line (hxi : 0 < x.im) (hx4 : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re) (c : ℝ)
    {s : ℝ} (hs : s ≤ 2) (hD : fadD x (n74_f_ws + s) ≠ 0) :
    n74_f_fc x c s = cexp (n74_f_Vc x s / (-2 * π * I * x)) *
      cexp (fadInt x (n74_f_ws + s) (1 / 2) + Li2c (-cexp (n74_f_ws + s)) / (-2 * π * I * x)) *
      cexp (c * s) := by
  have hx0 := z9_ne_zero hxi
  have hw : |(n74_f_ws + s).im| ≤ π := by
    rw [n74_f_ws_ofReal_im, abs_of_pos (by positivity)]; linarith [Real.pi_pos]
  have hP := n74_f_P_eq_exp hxi hx4 hcone hw (by rw [n74_f_D_eq hxi]; exact hD)
  have ht : (-2 * π * I * x) ≠ 0 := by simp [hx0, Real.pi_ne_zero]
  simp only [n74_f_fc, n74_f_Vc, n74_f_Fhat, hs, hD, and_false, ↓reduceIte]
  rw [n74_f_F_eq hxi, hP, n74_f_V]
  simp only [← Complex.exp_add]
  congr 1
  field_simp
  ring

/-- The zeros of `D` on the line form a null set. -/
lemma n74_f_exc_null (hxi : 0 < x.im) (hxr : 0 < x.re) :
    volume {s : ℝ | fadD x (n74_f_ws + s) = 0} = 0 := by
  refine Set.Countable.measure_zero ((Set.countable_range (fun n : ℕ ↦
    (2 * π * x.im * (n + 1 / 2) - 2 * π / 3 * x.im) / x.re)).mono ?_) _
  intro s hs
  simp only [Set.mem_ofPred_eq] at hs
  rw [← n74_f_D_eq hxi, n74_f_D, ← z9_pt_coord hxi ((n74_f_ws + s) / (2 * π * z9_b x))] at hs
  obtain ⟨n, k, hn, -⟩ := z9_D_eq_zero hxi hs
  rw [n74_f_cN_eq hxi, n74_f_ws_ofReal_re, n74_f_ws_ofReal_im] at hn
  refine ⟨n, ?_⟩
  have hpi := Real.pi_pos
  rw [div_eq_iff (by positivity)] at hn
  simp only
  rw [div_eq_iff hxr.ne']
  linarith

lemma n74_f_measurable_F (hxi : 0 < x.im) (u : ℂ) : Measurable (z9_F x u) := by
  unfold z9_F z9_Phi
  exact ((z9_differentiable_N hxi).continuous.measurable.div
    (z9_differentiable_D hxi).continuous.measurable).mul
    (z9_differentiable_gauss u).continuous.measurable

lemma n74_f_measurable_Fhat (hxi : 0 < x.im) (u : ℂ) : Measurable (n74_f_Fhat x u) := by
  unfold n74_f_Fhat
  refine Measurable.ite measurableSet_Iic ?_ ?_
  · exact (n74_f_measurable_F hxi u).comp (by fun_prop)
  · exact ((n74_f_measurable_F hxi u).comp (by fun_prop)).mul_const _

lemma n74_f_measurable_Vc (hxr : 0 ≤ x.re) : Measurable (n74_f_Vc x) := by
  unfold n74_f_Vc
  refine Measurable.ite measurableSet_Iic ?_ ?_
  · refine Continuous.measurable (continuous_iff_continuousAt.2 fun s ↦ ?_)
    have h := (n74_f_hasDerivAt_V (n74_f_strip_line (s : ℂ) (ofReal_im s))).continuousAt
    exact ContinuousAt.comp (g := n74_f_V) (f := fun s : ℝ ↦ n74_f_ws + (s : ℂ)) h
      (by fun_prop)
  · refine Continuous.measurable (continuous_iff_continuousAt.2 fun s ↦ ?_)
    have hre : 0 < (n74_f_ws + 2 + ((max s 2 - 2 : ℝ) : ℂ) * n74_f_e x).re := by
      have h1 : 0 ≤ max s 2 - 2 := by linarith [le_max_right s 2]
      have h2 : 0 ≤ (n74_f_e x).re := by
        rw [n74_f_e]; simp only [div_ofReal_re]; positivity
      simp only [add_re, n74_f_ws_re, re_ofNat, mul_re, ofReal_re, ofReal_im, zero_mul,
        sub_zero]
      positivity
    have h := (n74_f_hasDerivAt_Vp hre).continuousAt
    exact ContinuousAt.comp (g := n74_f_Vp)
      (f := fun s : ℝ ↦ n74_f_ws + 2 + ((max s 2 - 2 : ℝ) : ℂ) * n74_f_e x) h (by fun_prop)

/-! ### The bounds on the modified integrand -/

lemma n74_f_norm_exp_real_mul (c s : ℝ) : ‖cexp (c * s)‖ ≤ Real.exp (|c| * |s|) := by
  rw [show (c : ℂ) * s = ((c * s : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (abs_mul c s).le)

lemma n74_f_e_re_im (hx0 : x ≠ 0) :
    (n74_f_e x).re = x.re / ‖x‖ ∧ (n74_f_e x).im = x.im / ‖x‖ := by
  rw [n74_f_e_eq hx0]; simp

/-- On the ray: `|e^{−cw*}F̂(s)| ≤ e^{21π+4}e^{(1+|c|)s}|e^{V₊/t}|` (Step 4 (b)). -/
lemma n74_f_fc_ray (hxi : 0 < x.im) (hx4 : ‖x‖ ≤ 1 / 4) (h89 : 0.89 * ‖x‖ ≤ x.re)
    (harg : |arg x| ≤ π / 3) (c : ℝ) {s : ℝ} (hs : 2 < s) :
    ‖n74_f_fc x c s‖ ≤ Real.exp (21 * π + 4) * Real.exp ((1 + |c|) * s) *
      ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ := by
  have hx0 := z9_ne_zero hxi
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxr : 0 < x.re := by nlinarith
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hs' : ¬ s ≤ 2 := not_le.2 hs
  have hm : max s 2 = s := max_eq_left hs.le
  simp only [n74_f_fc, n74_f_Vc, n74_f_Fhat, hs', false_and, ↓reduceIte, hm]
  obtain ⟨hre, him⟩ := n74_f_e_re_im hx0
  have ha1 : x.re / ‖x‖ ≤ 1 := (div_le_one hxn).2 ((le_abs_self _).trans (abs_re_le_norm x))
  have hb1 : x.im / ‖x‖ ≤ 1 := (div_le_one hxn).2 ((le_abs_self _).trans (abs_im_le_norm x))
  have ha0 : 0 ≤ x.re / ‖x‖ := by positivity
  have hb0 : 0 ≤ x.im / ‖x‖ := by positivity
  set e := n74_f_e x with he_def
  set w := n74_f_ws + 2 + ((s - 2 : ℝ) : ℂ) * e with hw
  have he : ‖e‖ = 1 := by
    rw [he_def, n74_f_e, norm_div, Complex.norm_real, Real.norm_of_nonneg hxn.le,
      div_self hxn.ne']
  have hwre : w.re = 2 + (s - 2) * (x.re / ‖x‖) := by
    simp [hw, n74_f_ws_re, hre]
  have hwim : w.im = 2 * π / 3 + (s - 2) * (x.im / ‖x‖) := by
    simp [hw, n74_f_ws_im, him]
  have hP := n74_f_P_ray_le hxi hx4 h89 harg (w := w) (by rw [hwre]; nlinarith)
    (by rw [hwim]; nlinarith)
  rw [n74_f_F_eq hxi]
  have hcomb : ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-w))) / (-2 * π * I * x))‖ *
      ‖cexp (-(w ^ 2 / (4 * (-2 * π * I * x))))‖ =
      ‖cexp (n74_f_Vp w / (-2 * π * I * x))‖ := by
    have ht : (-2 * π * I * x) ≠ 0 := by simp [hx0, Real.pi_ne_zero]
    rw [← norm_mul, ← Complex.exp_add, n74_f_Vp]
    congr 2
    field_simp
    ring
  have hE2 : ‖cexp (-(c * n74_f_ws))‖ * ‖cexp (c * w)‖ ≤ Real.exp (|c| * s) := by
    rw [← norm_mul, ← Complex.exp_add, Complex.norm_exp]
    apply Real.exp_le_exp.2
    have : (-(c * n74_f_ws) + c * w).re = c * (2 + (s - 2) * (x.re / ‖x‖)) := by
      rw [← hwre]; simp [n74_f_ws_re]
    rw [this]
    have hX0 : 0 ≤ 2 + (s - 2) * (x.re / ‖x‖) := by nlinarith
    have hXs : 2 + (s - 2) * (x.re / ‖x‖) ≤ s := by nlinarith
    calc c * (2 + (s - 2) * (x.re / ‖x‖)) ≤ |c| * (2 + (s - 2) * (x.re / ‖x‖)) :=
          mul_le_mul_of_nonneg_right (le_abs_self c) hX0
      _ ≤ |c| * s := mul_le_mul_of_nonneg_left hXs (abs_nonneg c)
  have hwim3 : w.im ≤ 3 + s := by rw [hwim]; nlinarith
  calc ‖cexp (-(c * n74_f_ws)) * (n74_f_P x w * cexp (-(w ^ 2 / (4 * (-2 * π * I * x)))) *
        cexp (c * w) * e)‖
      = ‖n74_f_P x w‖ * ‖cexp (-(w ^ 2 / (4 * (-2 * π * I * x))))‖ *
          (‖cexp (-(c * n74_f_ws))‖ * ‖cexp (c * w)‖) := by
        simp only [norm_mul, he]; ring
    _ ≤ (Real.exp (21 * π + 1) * Real.exp w.im *
          ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-w))) / (-2 * π * I * x))‖) *
          ‖cexp (-(w ^ 2 / (4 * (-2 * π * I * x))))‖ * Real.exp (|c| * s) := by
        gcongr
    _ = Real.exp (21 * π + 1 + w.im + |c| * s) * ‖cexp (n74_f_Vp w / (-2 * π * I * x))‖ := by
        rw [mul_assoc (Real.exp (21 * π + 1) * Real.exp w.im), hcomb]
        simp only [Real.exp_add]
        ring
    _ ≤ Real.exp (21 * π + 4 + (1 + |c|) * s) * ‖cexp (n74_f_Vp w / (-2 * π * I * x))‖ := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        have : (1 + |c|) * s = s + |c| * s := by ring
        linarith
    _ = _ := by rw [Real.exp_add]

/-- On the line, with `δ` as in Lemma S: the global bound and the bound near `s = 0`. -/
lemma n74_f_fc_line_bound (hxi : 0 < x.im) (hx4 : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re)
    {CS : ℝ} (hCS : ∀ r : ℝ, ‖fadInt x (n74_f_ws + r) (1 / 2) +
      Li2c (-cexp (n74_f_ws + r)) / (-2 * π * I * x)‖ ≤ CS * ‖-2 * π * I * x‖)
    (htC : CS * ‖-2 * π * I * x‖ ≤ 1) (c : ℝ) {s : ℝ} (hs : s ≤ 2) :
    ‖n74_f_fc x c s‖ ≤ 3 * Real.exp (|c| * |s|) * ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ ∧
    ‖n74_f_fc x c s - cexp (n74_f_Vc x s / (-2 * π * I * x)) * cexp (c * s)‖ ≤
      2 * CS * ‖-2 * π * I * x‖ * Real.exp (|c| * |s|) *
        ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ := by
  have hg := n74_f_norm_exp_real_mul c s
  have hE0 : 0 ≤ ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ := norm_nonneg _
  have hexp0 : 0 ≤ Real.exp (|c| * |s|) := (Real.exp_pos _).le
  have hCS0 : 0 ≤ CS * ‖-2 * π * I * x‖ := (norm_nonneg _).trans (hCS 0)
  by_cases hD : fadD x (n74_f_ws + s) = 0
  · have hfc : n74_f_fc x c s = cexp (n74_f_Vc x s / (-2 * π * I * x)) * cexp (c * s) := by
      simp only [n74_f_fc, n74_f_Vc, hs, hD, and_self, ↓reduceIte]
    rw [hfc, sub_self, norm_zero, norm_mul]
    refine ⟨?_, ?_⟩
    swap
    · have := mul_nonneg (mul_nonneg hCS0 hexp0) hE0
      linarith
    calc ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ * ‖cexp (c * s)‖
        ≤ ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ * Real.exp (|c| * |s|) := by gcongr
      _ ≤ _ := by nlinarith
  · rw [n74_f_fc_line hxi hx4 hcone c hs hD]
    set δ := fadInt x (n74_f_ws + s) (1 / 2) + Li2c (-cexp (n74_f_ws + s)) / (-2 * π * I * x)
    have hδ : ‖δ‖ ≤ CS * ‖-2 * π * I * x‖ := hCS s
    have hδ1 : ‖δ‖ ≤ 1 := hδ.trans htC
    have h1 : ‖cexp δ‖ ≤ 3 := by
      refine (Complex.norm_exp_le_exp_norm δ).trans ?_
      calc Real.exp ‖δ‖ ≤ Real.exp 1 := Real.exp_le_exp.2 hδ1
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : ‖cexp δ - 1‖ ≤ 2 * (CS * ‖-2 * π * I * x‖) :=
      (Complex.norm_exp_sub_one_le hδ1).trans (by linarith)
    constructor
    · rw [norm_mul, norm_mul]
      calc ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ * ‖cexp δ‖ * ‖cexp (c * s)‖
          ≤ ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ * 3 * Real.exp (|c| * |s|) := by gcongr
        _ = _ := by ring
    · rw [show cexp (n74_f_Vc x s / (-2 * π * I * x)) * cexp δ * cexp (c * s) -
          cexp (n74_f_Vc x s / (-2 * π * I * x)) * cexp (c * s) =
          cexp (n74_f_Vc x s / (-2 * π * I * x)) * (cexp δ - 1) * cexp (c * s) by ring,
        norm_mul, norm_mul]
      calc ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ * ‖cexp δ - 1‖ * ‖cexp (c * s)‖
          ≤ ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ * (2 * (CS * ‖-2 * π * I * x‖)) *
            Real.exp (|c| * |s|) := by gcongr
        _ = _ := by ring

/-- (L1) along the whole contour, with constant `1/22`. -/
lemma n74_f_L1 (hx0 : x ≠ 0) (ha : 0.89 ≤ x.re / ‖x‖) (hb : 0 ≤ x.im / ‖x‖)
    (hba : x.im / ‖x‖ ≤ x.re / ‖x‖ / 2)
    (hab : (x.re / ‖x‖) ^ 2 + (x.im / ‖x‖) ^ 2 = 1) (s : ℝ) :
    ((n74_f_Vc x s - n74_f_V n74_f_ws) *
      (((‖-2 * π * I * x‖ : ℝ) : ℂ) / (-2 * π * I * x))).re ≤ -(1 / 22 * min (s ^ 2) |s|) := by
  rw [n74_f_t_ratio hx0]
  by_cases hs : s ≤ 2
  · have h := n74_f_L1_line ha hb hba hs
    simp only [n74_f_phiL] at h
    simp only [n74_f_Vc, hs, ↓reduceIte]
    linarith
  · have hs2 : 2 < s := not_le.1 hs
    have h := n74_f_L1_ray ha hb hba hab (u := s - 2) (by linarith)
    simp only [n74_f_phiR] at h
    simp only [n74_f_Vc, hs, ↓reduceIte, max_eq_left hs2.le, n74_f_e_eq hx0]
    have hm := min_le_right (s ^ 2) |s|
    rw [abs_of_pos (by linarith)] at hm
    have : -((2 + (s - 2)) / 22) ≤ -(1 / 22 * min (s ^ 2) |s|) := by
      rw [abs_of_pos (by linarith : (0 : ℝ) < s)]; linarith
    linarith

/-! ### Assembly -/

/-- The identity `M_c = e^{−A}(2πb)^{−1}e^{cw*}∫ f`, `A = π²/(12t) + iπc − t(1/48 + c/2)`,
from Lemma P99 (ii) on the contour of `MockTheta.N74FC122a` (the modified integrand agrees with
`e^{−cw*}F̂` off a null set). -/
lemma n74_f_cM_eq (hxi : 0 < x.im) (hxr : 0 < x.re) (c : ℝ)
    (hfi : Integrable (n74_f_fc x c)) :
    cM x c = cexp (-(π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2))) *
      (2 * π * z9_b x)⁻¹ * cexp (c * n74_f_ws) * ∫ s, n74_f_fc x c s := by
  set u : ℂ := c * z7_t x / (2 * π * z9_b x) with hu
  have hae : n74_f_fc x c =ᵐ[volume] fun s ↦ cexp (-(c * n74_f_ws)) * n74_f_Fhat x u s := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun s hs ↦ ?_) (n74_f_exc_null hxi hxr)
    simp only [Set.mem_ofPred_eq] at hs ⊢
    by_contra hD
    apply hs
    simp only [n74_f_fc, hD, and_false, ↓reduceIte, hu]
  have hFi : Integrable (n74_f_Fhat x u) := by
    refine (hfi.const_mul (cexp (c * n74_f_ws))).congr (hae.mono fun s h ↦ ?_)
    simp only [h, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hint : ∫ s, n74_f_fc x c s = cexp (-(c * n74_f_ws)) * ∫ s, n74_f_Fhat x u s := by
    rw [integral_congr_ae hae, integral_const_mul]
  have hβ := n74_f_beta hxi hxr
  have hP99 := (z9_lemmaP99_ii hxi c).2 ((n74_f_ws + 2) / (2 * π * z9_b x))
    (π - arg (z9_b x)) (arg (z9_b x)) (by linarith) (by linarith) hβ.1 (by linarith)
    (n74_f_poles hxi hxr)
  rw [n74_f_IC_eq hxi u hFi] at hP99
  set A := π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2)
  have hF : ∫ s, n74_f_Fhat x u s = cexp (c * n74_f_ws) * ∫ s, n74_f_fc x c s := by
    rw [hint, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  calc cM x c = cexp (-A) * (cexp A * cM x c) := by
        rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    _ = _ := by rw [← hP99, hF]; ring

/-- The leading term: `e^{−A}(2πb)^{−1}e^{cw*}·2πκb·e^{V(w*)/t} = κe^{−iπc/3}e^{iCl₂/t}e^{tq}`. -/
lemma n74_f_main_term (hxi : 0 < x.im) (c : ℝ) :
    cexp (-(π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2))) *
      (2 * π * z9_b x)⁻¹ * cexp (c * n74_f_ws) *
      (((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x * cexp (n74_f_V n74_f_ws / (-2 * π * I * x))) =
    n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x *
      cexp (-2 * π * I * x * (1 / 48 + c / 2)) := by
  have hx0 := z9_ne_zero hxi
  have hb := n74_f_two_pi_b_ne hxi
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ht : (-2 * π * I * x) ≠ 0 := by simp [hx0, Real.pi_ne_zero]
  have hb' := z9_b_ne_zero hxi
  have h1 : (2 * π * z9_b x)⁻¹ * ((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x = n74_d_κ := by
    push_cast; field_simp
  rw [n74_d_eC, n74_d_t, n74_f_V_ws]
  calc _ = ((2 * π * z9_b x)⁻¹ * ((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x) *
        (cexp (-(π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2))) *
          cexp (c * n74_f_ws) *
          cexp (((π : ℂ) ^ 2 / 12 + Cl2 (π / 3) * I) / (-2 * π * I * x))) := by ring
    _ = n74_d_κ * cexp (-(π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2)) +
          c * n74_f_ws + ((π : ℂ) ^ 2 / 12 + Cl2 (π / 3) * I) / (-2 * π * I * x)) := by
        rw [h1, Complex.exp_add, Complex.exp_add]
    _ = n74_d_κ * cexp (-(π * I * c / 3) + I * (Cl2 (π / 3) : ℂ) / (-2 * π * I * x) +
          -2 * π * I * x * (1 / 48 + c / 2)) := by
        congr 2
        rw [z7_t, n74_f_ws]
        field_simp
        ring
    _ = _ := by rw [Complex.exp_add, Complex.exp_add]; ring

/-- **v118 Theorem 122**: for every real `c`, uniformly for `0 < arg x ≤ arctan ½`,
`M_c = κ·e^{−iπc/3}·exp(i·Cl₂(π/3)/t)·(1 + O(|t|))`, `t = −2πix`, `κ = 2^{1/2}3^{−1/4}`;
in the form `n74_d_thm122` of `MockTheta.N74DC12`.
[formalises: v118 Theorem 122] -/
theorem n74_f_thm122 : n74_d_thm122 := by
  intro c
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  obtain ⟨r₁, hr₁, C₄, hC₄, A3, hTay⟩ := n74_f_taylor (w₀ := n74_f_ws) (d := 1)
    (by rw [n74_f_ws_im, abs_of_pos (by positivity)]; linarith) (by simp) n74_f_V1_ws
  obtain ⟨CS, hCS0, hCS⟩ := n74_f_fad_line
  set r := min r₁ (1 / (|c| + 1)) with hr
  have hr0 : 0 < r := lt_min hr₁ (by positivity)
  have hrc : |c| * r ≤ 1 := by
    have : r ≤ 1 / (|c| + 1) := min_le_right _ _
    calc |c| * r ≤ |c| * (1 / (|c| + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hr1 : r ≤ 1 := (min_le_right _ _).trans
    (by rw [div_le_one (by positivity)]; linarith [abs_nonneg c])
  set C : ℝ := 3 * Real.exp (21 * π + 4) + |c| + 1 + 6 * (CS + 1) with hC
  have hexp4 : 1 ≤ Real.exp (21 * π + 4) := Real.one_le_exp (by positivity)
  have hC0 : 0 ≤ C := by positivity
  have hc0 := abs_nonneg c
  have hC3 : 3 ≤ C := by linarith
  have hCc : 1 + |c| ≤ C := by linarith
  have hCe : Real.exp (21 * π + 4) ≤ C := by linarith
  have hCS6 : 6 * CS ≤ C := by linarith
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_amp_rel (c := 1 / 22) (r := r) (C₄ := C₄) (Φ3 := ‖A3‖)
    (C := C) (G0 := 1) (G1 := |c|) (L := c ^ 2) (A := √3 / 2) (γ := 1) (by norm_num) hr0 hC₄
    (norm_nonneg _) hC0 zero_le_one (abs_nonneg _) (sq_nonneg _) (by positivity) one_pos
  set Qb : ℝ := 1 / 48 + |c| / 2 with hQb
  have hQb0 : 0 ≤ Qb := by positivity
  set ρ : ℝ := min (min T₀ (1 / (CS + 1))) (min (π / 2) (1 / (Qb + 1))) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hT₀ (by positivity)) (lt_min (by positivity) (by positivity))
  refine ⟨3 * |K| * n74_d_κ + 2 * n74_d_κ * Qb, ρ / (2 * π), by positivity,
    fun x hx0 h0 h1 hxρ ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h89, hcone⟩ := n74_f_sector hx0 h0 h1
  have htn : ‖-2 * π * I * x‖ = 2 * π * ‖x‖ := n74_d_t_norm x
  have htρ : ‖-2 * π * I * x‖ ≤ ρ := by
    rw [htn]; rwa [le_div_iff₀ (by positivity), mul_comm] at hxρ
  have htT : ‖-2 * π * I * x‖ ≤ T₀ := htρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htCS : ‖-2 * π * I * x‖ ≤ 1 / (CS + 1) :=
    htρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htpi : ‖-2 * π * I * x‖ ≤ π / 2 := htρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htQ : ‖-2 * π * I * x‖ ≤ 1 / (Qb + 1) :=
    htρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hx4 : ‖x‖ ≤ 1 / 4 := by rw [htn] at htpi; nlinarith
  have htC : CS * ‖-2 * π * I * x‖ ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at htCS; nlinarith [norm_nonneg (-2 * π * I * x)]
  have htq : Qb * ‖-2 * π * I * x‖ ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at htQ; nlinarith [norm_nonneg (-2 * π * I * x)]
  have ht0 : (-2 * π * I * x) ≠ 0 := by simp [hx0, Real.pi_ne_zero]
  have hCSx := hCS x hx0 hx4 harg
  have h3 : (0 : ℝ) < √3 := by positivity
  -- the hypotheses of Laplace's method
  have hfae : AEStronglyMeasurable (n74_f_fc x c) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold n74_f_fc
    refine Measurable.ite ?_ ?_ ?_
    · refine measurableSet_Iic.inter (isClosed_eq ?_ continuous_const).measurableSet
      rw [show (fun s : ℝ ↦ fadD x (n74_f_ws + s)) = fun s : ℝ ↦ n74_f_D x (n74_f_ws + s) by
        funext s; rw [n74_f_D_eq hxi]]
      unfold n74_f_D
      exact (z9_differentiable_D hxi).continuous.comp (by fun_prop)
    · refine Measurable.mul ?_ (by fun_prop)
      refine Measurable.cexp (Measurable.div_const ?_ _)
      have := n74_f_measurable_Vc hxr.le
      refine (Continuous.measurable (continuous_iff_continuousAt.2 fun s ↦ ?_))
      have h := (n74_f_hasDerivAt_V (n74_f_strip_line (s : ℂ) (ofReal_im s))).continuousAt
      exact ContinuousAt.comp (g := n74_f_V) (f := fun s : ℝ ↦ n74_f_ws + (s : ℂ)) h
        (by fun_prop)
    · exact (n74_f_measurable_Fhat hxi _).const_mul _
  have hTay' : ∀ s : ℝ, |s| ≤ r → ‖n74_f_Vc x s - n74_f_V n74_f_ws -
      I * ((√3 / 2 : ℝ) : ℂ) / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4 := by
    intro s hs
    have hs2 : s ≤ 2 := by linarith [le_abs_self s]
    have h := hTay s (hs.trans (min_le_left _ _))
    simp only [mul_one, one_pow, n74_f_V2_ws] at h
    simpa only [n74_f_Vc, hs2, ↓reduceIte] using h
  have hgT : ∀ s : ℝ, |s| ≤ r → ‖cexp (c * s) - 1 - c * s‖ ≤ c ^ 2 * s ^ 2 := by
    intro s hs
    have hn : ‖(c : ℂ) * s‖ = |c| * |s| := by simp
    have h := Complex.norm_exp_sub_one_sub_id_le (x := (c : ℂ) * s)
      (by rw [hn]; exact (mul_le_mul_of_nonneg_left hs (abs_nonneg c)).trans hrc)
    rw [hn, mul_pow, sq_abs, sq_abs] at h
    exact h
  have hgb : ∀ s : ℝ, ‖cexp (c * s)‖ ≤ C * Real.exp (C * |s|) := by
    intro s
    refine (n74_f_norm_exp_real_mul c s).trans ?_
    calc Real.exp (|c| * |s|) ≤ Real.exp (C * |s|) := by
          gcongr; linarith
      _ ≤ C * Real.exp (C * |s|) := le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)
  have hfb : ∀ s : ℝ, ‖n74_f_fc x c s‖ ≤
      C * Real.exp (C * |s|) * ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ := by
    intro s
    have hE := norm_nonneg (cexp (n74_f_Vc x s / (-2 * π * I * x)))
    rcases le_or_gt s 2 with hs | hs
    · refine (n74_f_fc_line_bound hxi hx4 hcone hCSx htC c hs).1.trans ?_
      gcongr
      linarith
    · refine (n74_f_fc_ray hxi hx4 h89 harg c hs).trans ?_
      gcongr
      rw [abs_of_pos (by linarith)]
  have hfl : ∀ s : ℝ, |s| ≤ r → ‖n74_f_fc x c s -
      cexp (n74_f_Vc x s / (-2 * π * I * x)) * cexp (c * s)‖ ≤
      C * ‖-2 * π * I * x‖ * ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ := by
    intro s hs
    have hs2 : s ≤ 2 := by linarith [le_abs_self s]
    refine (n74_f_fc_line_bound hxi hx4 hcone hCSx htC c hs2).2.trans ?_
    have hE := norm_nonneg (cexp (n74_f_Vc x s / (-2 * π * I * x)))
    have htn0 := norm_nonneg (-2 * π * I * x)
    have hex : Real.exp (|c| * |s|) ≤ 3 := by
      calc Real.exp (|c| * |s|) ≤ Real.exp 1 := by
            gcongr; exact (mul_le_mul_of_nonneg_left hs (abs_nonneg c)).trans hrc
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hex0 := Real.exp_pos (|c| * |s|)
    calc 2 * CS * ‖-2 * π * I * x‖ * Real.exp (|c| * |s|) *
          ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖
        ≤ 2 * CS * ‖-2 * π * I * x‖ * 3 * ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex
            (mul_nonneg (mul_nonneg two_pos.le hCS0) htn0)) hE
      _ ≤ C * ‖-2 * π * I * x‖ * ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ := by
          have : 2 * CS * 3 ≤ C := by linarith
          have := mul_le_mul_of_nonneg_right this (mul_nonneg htn0 hE)
          linarith
  obtain ⟨hfi, hbd⟩ := hK (-2 * π * I * x) ht0 htT (n74_f_V n74_f_ws) (I * ((√3 / 2 : ℝ) : ℂ))
    A3 1 c (n74_f_Vc x) (n74_f_fc x c) (fun s ↦ cexp (c * s))
    (by simp [h3.ne']) (by simp [abs_of_pos h3]) (by simp) le_rfl (by simp) (by simp)
    (n74_f_measurable_Vc hxr.le) (by fun_prop) hfae hTay' (n74_f_L1 hx0 ha hb.le hba hab)
    hgT hgb hfb hfl
  -- the final estimate
  rw [n74_f_root hxi, mul_one] at hbd
  have hcM := n74_f_cM_eq hxi hxr c hfi
  have hmain := n74_f_main_term hxi c
  set Q := cexp (-(π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2))) *
    (2 * π * z9_b x)⁻¹ * cexp (c * n74_f_ws) with hQ
  set Mm := ((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x * cexp (n74_f_V n74_f_ws / (-2 * π * I * x))
  set q : ℂ := 1 / 48 + c / 2 with hq
  set E := n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x
  have hqn : ‖q‖ ≤ Qb := by
    refine (norm_add_le _ _).trans ?_
    simp [hQb]
  have htn0 := norm_nonneg (-2 * π * I * x)
  have htq' : ‖-2 * π * I * x * q‖ ≤ Qb * ‖-2 * π * I * x‖ := by
    rw [norm_mul, mul_comm Qb]; exact mul_le_mul_of_nonneg_left hqn htn0
  have htqn : ‖-2 * π * I * x * q‖ ≤ 1 := htq'.trans htq
  have hE1 : ‖cexp (-2 * π * I * x * q)‖ ≤ 3 :=
    (Complex.norm_exp_le_exp_norm _).trans
      ((Real.exp_le_exp.2 htqn).trans (by linarith [Real.exp_one_lt_d9]))
  have hE2 : ‖cexp (-2 * π * I * x * q) - 1‖ ≤ 2 * (Qb * ‖-2 * π * I * x‖) := by
    refine (Complex.norm_exp_sub_one_le htqn).trans ?_
    linarith
  have hEn : ‖E‖ = n74_d_κ * ‖n74_d_eC x‖ := by
    have : ‖cexp (-(π * I * c / 3))‖ = 1 := by rw [Complex.norm_exp]; simp
    rw [norm_mul, norm_mul, this, Complex.norm_real, Real.norm_of_nonneg hκ.le, mul_one]
  have hsplit : cM x c - E = Q * ((∫ s, n74_f_fc x c s) - Mm) +
      E * (cexp (-2 * π * I * x * q) - 1) := by
    rw [hcM, mul_sub, hmain]; ring
  have hQM : ‖Q‖ * ‖Mm‖ ≤ 3 * (n74_d_κ * ‖n74_d_eC x‖) := by
    rw [← norm_mul, hmain, norm_mul, hEn]
    have := mul_le_mul_of_nonneg_left hE1
      (mul_nonneg hκ.le (norm_nonneg (n74_d_eC x)))
    linarith
  have heC := norm_nonneg (n74_d_eC x)
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul Q, norm_mul E, hEn]
  have hK' : K * ‖-2 * π * I * x‖ * ‖Mm‖ ≤ |K| * ‖-2 * π * I * x‖ * ‖Mm‖ := by
    gcongr; exact le_abs_self K
  calc ‖Q‖ * ‖(∫ s, n74_f_fc x c s) - Mm‖ + n74_d_κ * ‖n74_d_eC x‖ *
        ‖cexp (-2 * π * I * x * q) - 1‖
      ≤ ‖Q‖ * (|K| * ‖-2 * π * I * x‖ * ‖Mm‖) + n74_d_κ * ‖n74_d_eC x‖ *
          (2 * (Qb * ‖-2 * π * I * x‖)) := by
        gcongr
        exact hbd.trans hK'
    _ = |K| * ‖-2 * π * I * x‖ * (‖Q‖ * ‖Mm‖) + n74_d_κ * ‖n74_d_eC x‖ *
          (2 * (Qb * ‖-2 * π * I * x‖)) := by ring
    _ ≤ |K| * ‖-2 * π * I * x‖ * (3 * (n74_d_κ * ‖n74_d_eC x‖)) + n74_d_κ * ‖n74_d_eC x‖ *
          (2 * (Qb * ‖-2 * π * I * x‖)) := by gcongr
    _ = (3 * |K| * n74_d_κ + 2 * n74_d_κ * Qb) * ‖n74_d_t x‖ * ‖n74_d_eC x‖ := by
        rw [n74_d_t]; ring

/-- **v118 Corollary 12.** Let `n` be an integer. (i) On every sector
`ε₁ ≤ arg x ≤ arctan ½`: `max(|B_n|, |B_{n+1}|) ≥ κ⁻¹·exp(Cl₂·cos ε/|t|)·(1 + O(|t|))`, and the
sum of the moduli of `ω₀(±p^{n+1})`, `ω₀(±p^{n+2})` at `p = −e^{−t/2}` is at least
`(2√2/κ)·exp(Cl₂·cos ε/|t|)·(1 + O(|t|))`. (ii) At `p = −p₀`:
`|B_n| ≤ (|ω₀(p^{n+1})| + |ω₀(−p^{n+1})|)/√2`. (iii) The four functions `ω₀(±p^{n+1})`,
`ω₀(±p^{n+2})` of `x` (`p = −e^{πix}`) do not all have modular growth at the cusp `p = −1`.

Scope: `MockTheta.N74.n74_d_cor12` with its hypothesis Theorem 122 discharged by
`n74_f_thm122`; conventions as there (`t = −2πix`, `B_n = cB x ((n + 1)/2)`, `ω₀ = cω p`,
modular growth `n74_d_modGrowth`; the bounds of (i) uniform on `ε₁ ≤ arg x ≤ arctan ½` for each
`ε₁ > 0`). Not formalised: the conclusion of (iii) about the classes of functions, which needs
the Lemma of v28 (those classes have modular growth at every rational cusp).
[formalises: v118 Corollary 12 (i, ii and the growth statement of iii)] -/
theorem n74_f_cor12 (n : ℤ) :
    (∀ ε₁ : ℝ, 0 < ε₁ → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      n74_d_κ⁻¹ * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖) *
          (1 - C * ‖n74_d_t x‖) ≤
        max ‖cB x (((n : ℝ) + 1) / 2)‖ ‖cB x (((n : ℝ) + 2) / 2)‖ ∧
      2 * √2 * n74_d_κ⁻¹ * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖) *
          (1 - C * ‖n74_d_t x‖) ≤
        ‖cω (n74_d_p x) (n74_d_p x ^ (n + 1))‖ + ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))‖ +
          ‖cω (n74_d_p x) (n74_d_p x ^ (n + 2))‖ + ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 2)))‖) ∧
    (∀ x : ℂ, 0 < x.im → ‖cB x (((n : ℝ) + 1) / 2)‖ ≤
      (‖cω (n74_d_p x) (n74_d_p x ^ (n + 1))‖ +
        ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))‖) / √2) ∧
    ¬ (n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 1))) ∧
      n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))) ∧
      n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 2))) ∧
      n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 2))))) :=
  n74_d_cor12 n74_f_thm122 n

end MockTheta.N74
