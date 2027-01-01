module

public import MockTheta.N74FC122
public import QSeries.Analytic.QPochMidDilog
public import QSeries.Analytic.QPochhammerExpLower
import Mathlib.Tactic

/-!
# v281 Theorem 320 (1): pointwise bounds for Faddeev's integrand on the radius

At `x = iT/(2π)` (`n77_s10_x T`, so `t = −2πix = T`), `0 < T ≤ 1`, in the coordinate
`w = 2πby`:

* `n77_s10_D_bounds`: `½ ≤ |D(w)| ≤ 2` for `Im w ≤ 2π/3`;
* `n77_s10_P_left`: `|Φ_b(w/(2πb))| ≤ 2e^{5/4}·e^{−Re Li₂(−e^w)/T}` for `Re w ≤ 0`, `Im w ≤ 2π/3`
  (the uniform midpoint estimate `abs_log_norm_qPochhammerInf_mid_add_li2_le` for `N`);
* `n77_s10_P_right`: `|Φ_b(w/(2πb))| ≤ 2e^{5/4}e^{π²/(6T)}·e^{(Re w²/2 + Re Li₂(−e^{−w}))/T}` for
  `Re w ≥ 0`, `Im w ≥ 2π/3` (the inversion relation `z9_inversion`);
* `n77_s10_F_left`, `n77_s10_F_right`: the same for the integrand `F` of Theorem 120 with
  `u = ct/(2πb)`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic MockTheta.V189 MockTheta.N74 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C

/-- The point `x = iT/(2π)` of the radius (`t = −2πix = T`, `p = −e^{−T/2}`). -/
def n77_s10_x (T : ℝ) : ℂ := I * T / (2 * π)

lemma n77_s10_x_eq (T : ℝ) : n77_s10_x T = ((T / (2 * π) : ℝ) : ℂ) * I := by
  rw [n77_s10_x]; push_cast; ring

lemma n77_s10_x_im (T : ℝ) : (n77_s10_x T).im = T / (2 * π) := by
  rw [n77_s10_x_eq, mul_I_im, ofReal_re]

lemma n77_s10_x_im_pos {T : ℝ} (hT : 0 < T) : 0 < (n77_s10_x T).im := by
  rw [n77_s10_x_im]; positivity

lemma n77_s10_t (T : ℝ) : -2 * π * I * n77_s10_x T = T := by
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [n77_s10_x]; field_simp; ring_nf; rw [I_sq]; ring

lemma n77_s10_z7t (T : ℝ) : z7_t (n77_s10_x T) = T := n77_s10_t T

lemma n77_s10_exp_half (T : ℝ) : cexp (π * I * n77_s10_x T) = (Real.exp (-(T / 2)) : ℂ) := by
  rw [ofReal_exp]; congr 1
  have := n77_s10_t T
  push_cast; linear_combination (-1 / 2 : ℂ) * this

lemma n77_s10_exp_Q (T : ℝ) : cexp (2 * π * I * n77_s10_x T) = (Real.exp (-T) : ℂ) := by
  rw [ofReal_exp]; congr 1
  have := n77_s10_t T
  push_cast; linear_combination (-1 : ℂ) * this

lemma n77_s10_inv_x {T : ℝ} (hT : 0 < T) : (n77_s10_x T)⁻¹ = -(2 * π * I / T) := by
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [n77_s10_x]; field_simp; ring_nf; rw [I_sq]; ring

lemma n77_s10_div_re {T : ℝ} (hT : 0 < T) (z : ℂ) :
    (z / n77_s10_x T).re = 2 * π * z.im / T := by
  rw [div_eq_mul_inv, n77_s10_inv_x hT,
    show -(2 * π * I / (T : ℂ)) = ((-(2 * π / T) : ℝ) : ℂ) * I by push_cast; ring]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

lemma n77_s10_norm_aD {T : ℝ} (hT : 0 < T) (w : ℂ) :
    ‖n74_f_aD (n77_s10_x T) w‖ = Real.exp (2 * π * (w.im - π) / T) := by
  rw [n74_f_norm_aD, n77_s10_div_re hT]
  simp

lemma n77_s10_norm_Qt {T : ℝ} (hT : 0 < T) :
    ‖z9_Qt (n77_s10_x T)‖ = Real.exp (-(4 * π ^ 2 / T)) := by
  rw [z9_Qt, Complex.norm_exp, neg_re, n77_s10_div_re hT]
  simp; ring_nf

lemma n77_s10_exp_six_le : (8 : ℝ) ≤ Real.exp 3 := by
  have h := Real.add_one_le_exp 1
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have := pow_le_pow_left₀ (by norm_num) h 3
  norm_num at this ⊢; linarith

lemma n77_s10_exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

lemma n77_s10_small {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {A : ℝ} (hA : 3 ≤ A) :
    Real.exp (-(A / T)) ≤ 1 / 8 := by
  have h1 : A ≤ A / T := by rw [le_div_iff₀ hT]; nlinarith
  have h2 : Real.exp (-(A / T)) ≤ (Real.exp 3)⁻¹ := by
    rw [← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)
  have h3 := n77_s10_exp_six_le
  calc _ ≤ (Real.exp 3)⁻¹ := h2
    _ ≤ 1 / 8 := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3

/-- `½ ≤ |D(w)| ≤ 2` for `Im w ≤ 2π/3`, `0 < T ≤ 1`. -/
lemma n77_s10_D_bounds {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {w : ℂ} (hw : w.im ≤ 2 * π / 3) :
    1 / 2 ≤ ‖fadD (n77_s10_x T) w‖ ∧ ‖fadD (n77_s10_x T) w‖ ≤ 2 := by
  have hpi := Real.pi_gt_three
  have ha : ‖n74_f_aD (n77_s10_x T) w‖ ≤ 1 / 8 := by
    rw [n77_s10_norm_aD hT]
    refine le_trans (Real.exp_le_exp.2 ?_) (n77_s10_small hT hT1 (A := 2 * π ^ 2 / 3) ?_)
    · rw [div_le_iff₀ hT, neg_mul, div_mul_cancel₀ _ hT.ne']; nlinarith
    · nlinarith
  have hq : ‖z9_Qt (n77_s10_x T)‖ ≤ 1 / 2 := by
    rw [n77_s10_norm_Qt hT]
    exact (n77_s10_small hT hT1 (A := 4 * π ^ 2) (by nlinarith)).trans (by norm_num)
  rw [n74_f_fadD_eq]
  constructor
  · refine le_trans ?_ (norm_qPochhammerInf_ge_exp_of_le ha (by norm_num) hq (by norm_num))
    have h := n77_s10_exp_half_lt_two
    have h2 : Real.exp (2 / 7) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by norm_num)
    have e : Real.exp (-((1 / 8 : ℝ) / ((1 - 1 / 8) * (1 - 1 / 2)))) = (Real.exp (2 / 7))⁻¹ := by
      rw [← Real.exp_neg]; norm_num
    rw [e]
    rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos _)]
    linarith
  · refine (norm_qPochhammerInf_le_exp_of_le ha hq (by norm_num)).trans ?_
    have h := n77_s10_exp_half_lt_two
    have h2 : Real.exp ((1 / 8 : ℝ) / (1 - 1 / 2)) ≤ Real.exp (1 / 2) :=
      Real.exp_le_exp.2 (by norm_num)
    linarith

lemma n77_s10_fadN_eq (T : ℝ) (w : ℂ) :
    fadN (n77_s10_x T) w =
      qPochhammerInf (-cexp w * (Real.exp (-(T / 2)) : ℂ)) (Real.exp (-T) : ℂ) := by
  rw [fadN, n77_s10_exp_half, n77_s10_exp_Q]; ring_nf

lemma n77_s10_norm_neg_exp (w : ℂ) : ‖-cexp w‖ = Real.exp w.re := by
  rw [norm_neg, Complex.norm_exp]

/-- Upper bound for `N` from the midpoint estimate. -/
lemma n77_s10_N_le {T : ℝ} (hT : 0 < T) {w : ℂ} (hw : w.re ≤ 0) :
    ‖fadN (n77_s10_x T) w‖ ≤ Real.exp (5 / 4) * Real.exp (-((li2 (-cexp w)).re / T)) := by
  have hz : ‖-cexp w‖ ≤ 1 := by rw [n77_s10_norm_neg_exp]; exact Real.exp_le_one_iff.2 hw
  have h := abs_log_norm_qPochhammerInf_mid_add_li2_le hT hz
  rw [← n77_s10_fadN_eq] at h
  rw [← Real.exp_add]
  rcases (norm_nonneg (fadN (n77_s10_x T) w)).lt_or_eq with hp | hp
  · rw [← Real.exp_log hp]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h).2])
  · rw [← hp]; positivity

/-- Lower bound for `N` from the midpoint estimate. -/
lemma n77_s10_N_ge {T : ℝ} (hT : 0 < T) {w : ℂ} (hw : w.re ≤ 0) :
    Real.exp (-(5 / 4)) * Real.exp (-((li2 (-cexp w)).re / T)) ≤ ‖fadN (n77_s10_x T) w‖ := by
  have hz : ‖-cexp w‖ ≤ 1 := by rw [n77_s10_norm_neg_exp]; exact Real.exp_le_one_iff.2 hw
  have h := abs_log_norm_qPochhammerInf_mid_add_li2_le hT hz
  rw [← n77_s10_fadN_eq] at h
  rw [← Real.exp_add]
  rcases (norm_nonneg (fadN (n77_s10_x T) w)).lt_or_eq with hp | hp
  · rw [← Real.exp_log hp]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h).1])
  · exfalso
    have hq : ‖((Real.exp (-T) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      linarith
    have hne : fadN (n77_s10_x T) w ≠ 0 := by
      rw [n77_s10_fadN_eq]
      refine qPochhammerInf_ne_zero _ hq fun i hi ↦ ?_
      have h1 := congrArg norm hi
      rw [norm_one, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      have h2 : Real.exp (-(T / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      have h3 : Real.exp (-T) ^ i ≤ 1 := pow_le_one₀ (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 (by linarith))
      have h4 := Real.exp_pos (-(T / 2))
      have h5 : ‖-cexp w‖ * Real.exp (-(T / 2)) * Real.exp (-T) ^ i ≤
          1 * Real.exp (-(T / 2)) * 1 := by gcongr
      linarith
    exact hne (norm_eq_zero.1 hp.symm)

/-- **Left of the poles**: `|Φ_b(w/(2πb))| ≤ 2e^{5/4}·e^{−Re Li₂(−e^w)/T}`. -/
theorem n77_s10_P_left {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {w : ℂ} (hre : w.re ≤ 0)
    (him : w.im ≤ 2 * π / 3) :
    ‖n74_f_P (n77_s10_x T) w‖ ≤
      2 * Real.exp (5 / 4) * Real.exp (-((li2 (-cexp w)).re / T)) := by
  have hx := n77_s10_x_im_pos hT
  obtain ⟨hD1, -⟩ := n77_s10_D_bounds hT hT1 him
  have hN := n77_s10_N_le hT hre
  rw [n74_f_P_eq hx, norm_div, div_le_iff₀ (by linarith)]
  calc _ ≤ Real.exp (5 / 4) * Real.exp (-((li2 (-cexp w)).re / T)) := hN
    _ ≤ _ := by
      have := Real.exp_pos (5 / 4)
      have := Real.exp_pos (-((li2 (-cexp w)).re / T))
      nlinarith [mul_pos (Real.exp_pos (5 / 4)) (Real.exp_pos (-((li2 (-cexp w)).re / T)))]

/-- **Right of the poles**:
`|Φ_b(w/(2πb))| ≤ 2e^{5/4}e^{π²/(6T)}·e^{(Re w²/2 + Re Li₂(−e^{−w}))/T}`. -/
theorem n77_s10_P_right {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {w : ℂ} (hre : 0 ≤ w.re)
    (him : 2 * π / 3 ≤ w.im) :
    ‖n74_f_P (n77_s10_x T) w‖ ≤ 2 * Real.exp (5 / 4) * Real.exp (π ^ 2 / (6 * T)) *
      Real.exp (((w ^ 2).re / 2 + (li2 (-cexp (-w))).re) / T) := by
  set x := n77_s10_x T with hxdef
  have hxi := n77_s10_x_im_pos hT
  have hpi := Real.pi_pos
  by_cases hD : fadD x w = 0
  · rw [n74_f_P_eq hxi, hD, div_zero, norm_zero]; positivity
  obtain ⟨hDm1, hDm2⟩ := n77_s10_D_bounds hT hT1 (w := -w) (by simp; linarith)
  have hDm : fadD x (-w) ≠ 0 := fun h ↦ by rw [h, norm_zero] at hDm1; linarith
  set y := w / (2 * π * z9_b x) with hy
  have hinv := z9_inversion hxi y
  have hy' : -y = (-w) / (2 * π * z9_b x) := by rw [hy]; ring
  have hDy : z9_D x y ≠ 0 := by rw [← n74_f_D, n74_f_D_eq hxi]; exact hD
  have hDy' : z9_D x (-y) ≠ 0 := by rw [hy', ← n74_f_D, n74_f_D_eq hxi]; exact hDm
  have hprod : n74_f_P x w * n74_f_P x (-w) = z9_K0 x * cexp (π * I * y ^ 2) := by
    rw [n74_f_P, n74_f_P, ← hy, ← hy', z9_Phi, z9_Phi, div_mul_div_comm,
      div_eq_iff (mul_ne_zero hDy hDy'), hinv]
  have hgauss : π * I * y ^ 2 = w ^ 2 / (2 * T) := by
    rw [← n77_s10_t T, hy, div_pow, mul_pow, mul_pow, z9_b_sq hxi]
    have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hx0 := z9_ne_zero hxi
    field_simp
    ring_nf
    rw [I_sq]; ring
  have hK := n74_f_norm_K0_le hxi
  rw [n77_s10_t, ← ofReal_pow, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_div, Complex.norm_exp,
    ofReal_re] at hK
  have hN := n77_s10_N_ge hT (w := -w) (by simp; linarith)
  have hPm : Real.exp (-(5 / 4)) * Real.exp (-((li2 (-cexp (-w))).re / T)) / 2 ≤
      ‖n74_f_P x (-w)‖ := by
    rw [n74_f_P_eq hxi, norm_div]
    calc _ ≤ ‖fadN x (-w)‖ / 2 := by gcongr
      _ ≤ _ := div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) hDm2
  have hmain : ‖n74_f_P x w‖ * ‖n74_f_P x (-w)‖ ≤
      Real.exp (π ^ 2 / (6 * T)) * Real.exp ((w ^ 2).re / (2 * T)) := by
    rw [← norm_mul, hprod, norm_mul, hgauss, Complex.norm_exp]
    have : (w ^ 2 / (2 * (T : ℂ))).re = (w ^ 2).re / (2 * T) := by
      rw [show (2 * (T : ℂ)) = ((2 * T : ℝ) : ℂ) by push_cast; ring, div_ofReal_re]
    rw [this]
    exact mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
  set L := (li2 (-cexp (-w))).re
  have hpos : 0 < Real.exp (-(5 / 4)) * Real.exp (-(L / T)) / 2 := by positivity
  have h3 : ‖n74_f_P x w‖ ≤
      Real.exp (π ^ 2 / (6 * T)) * Real.exp ((w ^ 2).re / (2 * T)) /
        (Real.exp (-(5 / 4)) * Real.exp (-(L / T)) / 2) := by
    rw [le_div_iff₀ hpos]
    exact (mul_le_mul_of_nonneg_left hPm (norm_nonneg _)).trans hmain
  refine h3.trans (le_of_eq ?_)
  rw [Real.exp_neg, Real.exp_neg]
  have e : ((w ^ 2).re / 2 + L) / T = (w ^ 2).re / (2 * T) + L / T := by
    field_simp
  rw [e, Real.exp_add]
  field_simp

/-- The integrand of Theorem 120 in the coordinate `w`. -/
lemma n77_s10_F_eq {T : ℝ} (hT : 0 < T) (c : ℝ) (w : ℂ) :
    z9_F (n77_s10_x T) (c * z7_t (n77_s10_x T) / (2 * π * z9_b (n77_s10_x T)))
        (w / (2 * π * z9_b (n77_s10_x T))) =
      n74_f_P (n77_s10_x T) w * cexp (-(w ^ 2 / (4 * T))) * cexp (c * w) := by
  rw [n74_f_F_eq (n77_s10_x_im_pos hT), n77_s10_t]

lemma n77_s10_norm_gauss (T : ℝ) (w : ℂ) :
    ‖cexp (-(w ^ 2 / (4 * T)))‖ = Real.exp (-((w ^ 2).re / (4 * T))) := by
  rw [Complex.norm_exp, neg_re,
    show (4 * (T : ℂ)) = ((4 * T : ℝ) : ℂ) by push_cast; ring, div_ofReal_re]

lemma n77_s10_norm_cexp_mul (c : ℝ) (w : ℂ) : ‖cexp (c * w)‖ = Real.exp (c * w.re) := by
  rw [Complex.norm_exp, re_ofReal_mul]

/-- The integrand left of the poles. -/
theorem n77_s10_F_left {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (c : ℝ) {w : ℂ} (hre : w.re ≤ 0)
    (him : w.im ≤ 2 * π / 3) :
    ‖z9_F (n77_s10_x T) (c * z7_t (n77_s10_x T) / (2 * π * z9_b (n77_s10_x T)))
        (w / (2 * π * z9_b (n77_s10_x T)))‖ ≤
      2 * Real.exp (5 / 4) *
        Real.exp ((-(w ^ 2).re / 4 - (li2 (-cexp w)).re) / T + c * w.re) := by
  rw [n77_s10_F_eq hT, norm_mul, norm_mul, n77_s10_norm_gauss, n77_s10_norm_cexp_mul]
  have hP := n77_s10_P_left hT hT1 hre him
  have e : (-(w ^ 2).re / 4 - (li2 (-cexp w)).re) / T + c * w.re =
      -((li2 (-cexp w)).re / T) + -((w ^ 2).re / (4 * T)) + c * w.re := by
    field_simp; ring
  rw [e, Real.exp_add, Real.exp_add, ← mul_assoc, ← mul_assoc]
  gcongr

/-- The integrand right of the poles (`c ≤ 0`). -/
theorem n77_s10_F_right {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {c : ℝ} (hc : c ≤ 0) {w : ℂ}
    (hre : 0 ≤ w.re) (him : 2 * π / 3 ≤ w.im) :
    ‖z9_F (n77_s10_x T) (c * z7_t (n77_s10_x T) / (2 * π * z9_b (n77_s10_x T)))
        (w / (2 * π * z9_b (n77_s10_x T)))‖ ≤
      2 * Real.exp (5 / 4) *
        Real.exp ((π ^ 2 / 6 + (w ^ 2).re / 4 + (li2 (-cexp (-w))).re) / T) := by
  rw [n77_s10_F_eq hT, norm_mul, norm_mul, n77_s10_norm_gauss, n77_s10_norm_cexp_mul]
  have hP := n77_s10_P_right hT hT1 hre him
  have hcw : Real.exp (c * w.re) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hc hre)
  have e : Real.exp ((π ^ 2 / 6 + (w ^ 2).re / 4 + (li2 (-cexp (-w))).re) / T) =
      Real.exp (π ^ 2 / (6 * T)) * Real.exp (((w ^ 2).re / 2 + (li2 (-cexp (-w))).re) / T) *
        Real.exp (-((w ^ 2).re / (4 * T))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  rw [e]
  calc _ ≤ 2 * Real.exp (5 / 4) * Real.exp (π ^ 2 / (6 * T)) *
        Real.exp (((w ^ 2).re / 2 + (li2 (-cexp (-w))).re) / T) *
        Real.exp (-((w ^ 2).re / (4 * T))) * 1 := by gcongr
    _ = _ := by ring

end MockTheta.N77
