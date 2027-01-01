module

public import MockTheta.N62VBound
public import MockTheta.N62GContour
import Mathlib.Tactic

/-!
# The integrand of the growing integral on certified contours at complex `x`

Notation of v267: `x ≠ 0` with `0 ≤ arg x ≤ 60°`, `|x| ≤ ¼`, `b = √x`, `t = −2πix`,
`F(w) = n54_s_F x ((a−1)/b) w` the integrand of `I((a−1)/b)` in the variable `w = 2πby`,
`V = n51_gV a` (`V(w) = −w²/2 − 2πi(a−1)w + Li₂(−e^w)`, principal `Li₂ = Li2c`).

* `n76_h_F_up`: `|F(w)| ≤ 2e^{63π}|e^{V(w)/t}|` for `π ≤ Im w < 3π`, `Re w ≤ 0`,
  `Re((w − iπ)/x) ≤ 0` (one step of the functional equation, v266 Lemma P361 (i));
* `n76_h_lam`: `Re(e^{−iε_m}(w − iπ)) ≤ 0`, `Re w ≤ 0`, `Im w ≥ π` and `0 ≤ arg x ≤ ε_m ≤ 90°`
  give `Re((w − iπ)/x) ≤ 0` (the wedge condition of v266 for all smaller angles);
* `n76_h_F_L2`: condition (L2) on every point of a contour of the kind of v267 Lemma P362 (ii);
* `n76_h_F_left`, `n76_h_F_right`: for fixed `x` with `Im x > 0`, exponential bounds on the far
  left of the strip `0 ≤ Im w < 3π` and the far right of `−π < Im w ≤ 0` (used to move the
  contour, `QSeries.Analytic.integral_eq_polyline`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N51
  MockTheta.N54 MockTheta.N62 QSeries.Analytic

/-- **(L2) above the strip up to `3π`**: for `π ≤ Im w < 3π`, `Re w ≤ 0`, `Re((w − iπ)/x) ≤ 0`:
`|F(w)| ≤ 2e^{63π}·|e^{V(w)/t}|`. -/
theorem n76_h_F_up {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3)
    (hxi : 0 ≤ x.im) (a : ℝ) {w : ℂ} (h1 : π ≤ w.im) (h2 : w.im < 3 * π) (hwre : w.re ≤ 0)
    (hc : ((w - π * I) / x).re ≤ 0) :
    ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) w‖ ≤
      2 * Real.exp (63 * π) * ‖cexp (n51_gV a w / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  have hcone := n49_cone_of_arg harg
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx hcone
  obtain ⟨hP, hN0, hN⟩ := n62_g_Psi_up hx0 hx harg hxi hwre (by linarith) hc
  have h2N : (2 : ℝ) ^ (n29_N w).toNat ≤ 2 := by
    have hN1 : n29_N w ≤ 1 := by
      have : (n29_N w : ℝ) < 2 := by
        have : w.im / (2 * π) < 3 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
        linarith
      have h := Int.lt_iff_add_one_le.1 (show n29_N w < 2 by exact_mod_cast this)
      omega
    have : (n29_N w).toNat ≤ 1 := by omega
    calc (2 : ℝ) ^ (n29_N w).toNat ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) this
      _ = 2 := by norm_num
  rw [n62_g_F_eq hxr hcx _ (by linarith), ← n62_v_expV, norm_mul, norm_mul]
  calc _ ≤ ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * ((a : ℂ) - 1) * w) / (-2 * π * I * x))‖ *
        (Real.exp (63 * π) * 2 * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) := by
        gcongr
        refine hP.trans ?_
        gcongr
    _ = _ := by ring

/-- The wedge condition at the angle `ε_m` gives it at every angle `0 ≤ arg x ≤ ε_m`. -/
lemma n76_h_lam {x w : ℂ} {εm : ℝ} (hx0 : x ≠ 0) (h0 : 0 ≤ arg x) (hm : arg x ≤ εm)
    (hm2 : εm ≤ π / 2) (hwre : w.re ≤ 0) (him : π ≤ w.im)
    (hl : (cexp (-((εm : ℂ) * I)) * (w - π * I)).re ≤ 0) : ((w - π * I) / x).re ≤ 0 := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set θ := arg x
  set X := w.re
  set Y := w.im - π
  have hY : 0 ≤ Y := by simp only [Y]; linarith
  have hl' : Real.cos εm * X + Real.sin εm * Y ≤ 0 := by
    have e : (cexp (-((εm : ℂ) * I)) * (w - π * I)).re = Real.cos εm * X + Real.sin εm * Y := by
      rw [show -((εm : ℂ) * I) = ((-εm : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
      simp only [mul_re, add_re, add_im, sub_re, sub_im, ← ofReal_cos, ← ofReal_sin, ofReal_re,
        ofReal_im, mul_im, I_re, I_im, Real.cos_neg, Real.sin_neg]
      simp [X, Y]
    rw [e] at hl; exact hl
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = εm - θ := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδdef]; linarith
  have hδ1 : δ ≤ π / 2 := by rw [hδdef]; linarith
  have hcd : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hδ1⟩
  have hsd : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith)
  have hεm0 : 0 ≤ εm := h0.trans hm
  have hcm : 0 ≤ Real.cos εm := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hm2⟩
  have hsm : 0 ≤ Real.sin εm := Real.sin_nonneg_of_nonneg_of_le_pi hεm0 (by linarith)
  have hθ : θ = εm - δ := by rw [hδdef]; ring
  have key : Real.cos θ * X + Real.sin θ * Y ≤ 0 := by
    rw [hθ, Real.cos_sub, Real.sin_sub]
    have e : (Real.cos εm * Real.cos δ + Real.sin εm * Real.sin δ) * X +
        (Real.sin εm * Real.cos δ - Real.cos εm * Real.sin δ) * Y =
        Real.cos δ * (Real.cos εm * X + Real.sin εm * Y) +
          Real.sin δ * (Real.sin εm * X - Real.cos εm * Y) := by ring
    rw [e]
    have a1 : Real.cos δ * (Real.cos εm * X + Real.sin εm * Y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcd hl'
    have a2 : Real.sin εm * X - Real.cos εm * Y ≤ 0 := by nlinarith
    have a3 : Real.sin δ * (Real.sin εm * X - Real.cos εm * Y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hsd a2
    linarith
  rw [Complex.cos_arg hx0, Complex.sin_arg] at key
  rw [div_re]
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, zero_add]
  rw [← add_div]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (normSq_nonneg _)
  have : x.re * X + x.im * Y ≤ 0 := by
    have := mul_le_mul_of_nonneg_left key hn.le
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hn.ne',
      mul_div_cancel₀ _ hn.ne'] at this
    linarith
  simp only [X, Y] at this
  nlinarith

/-- **(L2) on a contour point** of the kind of Lemma P362 (ii): `−π < Im w < 3π`, and above the
strip `Re w ≤ 0` and `Re((w − iπ)/x) ≤ 0`. -/
theorem n76_h_F_L2 {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3)
    (hxi : 0 ≤ x.im) (a : ℝ) {w : ℂ} (h1 : -π < w.im) (h2 : w.im < 3 * π)
    (h3 : π ≤ w.im → w.re ≤ 0 ∧ ((w - π * I) / x).re ≤ 0) :
    ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) w‖ ≤
      2 * Real.exp (63 * π) * ‖cexp (n51_gV a w / (-2 * π * I * x))‖ := by
  rcases le_or_gt w.im π with h | h
  · refine (n62_v_F_strip hx0 hx (n49_cone_of_arg harg) a h1 h).trans ?_
    have := norm_nonneg (cexp (n51_gV a w / (-2 * π * I * x)))
    have := Real.exp_pos (63 * π)
    nlinarith
  · obtain ⟨h4, h5⟩ := h3 h.le
    exact n76_h_F_up hx0 hx harg hxi a h.le h2 h4 h5

/-- `|Li₂(−e^w)| ≤ π²/6` for `Re w ≤ 0`. -/
lemma n76_h_Li2_left {w : ℂ} (hw : w.re ≤ 0) : ‖Li2c (-cexp w)‖ ≤ π ^ 2 / 6 := by
  have hneg : ‖-cexp w‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hw
  rw [n49_Li2c_eq_Li2_disc hneg]
  exact n46_norm_Li2_le hneg

/-- **Exponential bound on the far left** (fixed `x`, `Im x > 0`): `|F(w)| ≤ C·e^{κ Re w}` for
`Re w ≤ −X₀`, `0 ≤ Im w < 3π`, with `κ = 1/(2π|x|²)`. -/
theorem n76_h_F_left {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3)
    (hxi : 0 < x.im) {a : ℝ} (ha1 : a ≤ 1) (ha0 : 0 ≤ a) :
    ∃ C X₀ : ℝ, ∀ w : ℂ, w.re ≤ -X₀ → 0 ≤ w.im → w.im < 3 * π →
      ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) w‖ ≤
        C * Real.exp (1 / (2 * π * ‖x‖ ^ 2) * w.re) := by
  have hpi := Real.pi_pos
  have hcone := n49_cone_of_arg harg
  have hxr := n49_re_pos hx0 hcone
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxin : x.im ≤ ‖x‖ := (le_abs_self _).trans (abs_im_le_norm x)
  have hxrn : x.re ≤ ‖x‖ := re_le_norm x
  set X₀ : ℝ := 4 * π + 2 * (2 * π * ‖x‖ + 1) / x.im
  refine ⟨2 * Real.exp (63 * π) * Real.exp (5 * π ^ 2 / (2 * π * ‖x‖)), X₀, fun w hw h0 h3 ↦ ?_⟩
  have hX4 : 4 * π ≤ X₀ := by
    have : 0 ≤ 2 * (2 * π * ‖x‖ + 1) / x.im := by positivity
    simp only [X₀]; linarith
  set R := w.re
  set v := w.im
  have hR : R ≤ 0 := by linarith
  have hup : π ≤ w.im → w.re ≤ 0 ∧ ((w - π * I) / x).re ≤ 0 := fun h ↦ by
    refine ⟨hR, ?_⟩
    rw [div_re]
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      mul_one, sub_zero, zero_add]
    rw [← add_div]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (normSq_nonneg _)
    have e1 : w.re * x.re ≤ -(4 * π) * x.re := by nlinarith
    have e2 : (w.im - π) * x.im ≤ 2 * π * (2 * x.re) := by
      have : x.im ≤ 2 * x.re := hxin.trans hcone
      have : w.im - π ≤ 2 * π := by linarith
      nlinarith
    linarith
  refine (n76_h_F_L2 hx0 hx harg hxi.le a (by linarith) h3 hup).trans ?_
  rw [Complex.norm_exp, n54_s_re_div _ hx0]
  -- the numerator
  set L := Li2c (-cexp w)
  have hL := n76_h_Li2_left (w := w) hR
  obtain ⟨hLr, hLi⟩ := n54_s_abs_re_im_le hL
  rw [abs_le] at hLr hLi
  have hVre : (n51_gV a w).re = -(R ^ 2 - v ^ 2) / 2 + 2 * π * (a - 1) * v + L.re := by
    simp only [n51_gV, L, R, v]; simp [sq]; ring
  have hVim : (n51_gV a w).im = -(R * v) - 2 * π * (a - 1) * R + L.im := by
    simp only [n51_gV, L, R, v]; simp [sq]; ring
  have hX : X₀ ≤ |R| := by rw [abs_of_nonpos hR]; linarith
  have hRbig : 2 * (2 * π * ‖x‖ + 1) ≤ x.im * |R| := by
    have h' : 2 * (2 * π * ‖x‖ + 1) / x.im ≤ |R| := by
      have : 0 ≤ 4 * π := by positivity
      simp only [X₀] at hX; linarith
    rw [div_le_iff₀ hxi] at h'; linarith
  have hnum : x.im * (n51_gV a w).re - x.re * (n51_gV a w).im ≤ R + 5 * π ^ 2 * ‖x‖ := by
    rw [hVre, hVim]
    have e1 : x.im * v ^ 2 ≤ ‖x‖ * (9 * π ^ 2) := by
      have : v ^ 2 ≤ 9 * π ^ 2 := by nlinarith
      calc x.im * v ^ 2 ≤ ‖x‖ * v ^ 2 := by gcongr
        _ ≤ _ := by gcongr
    have e2 : x.im * (2 * π * (a - 1) * v) ≤ 0 := by
      have : 2 * π * (a - 1) * v ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (by linarith)) h0
      exact mul_nonpos_of_nonneg_of_nonpos hxi.le this
    have e3 : x.im * L.re ≤ ‖x‖ * (π ^ 2 / 6) := by
      calc x.im * L.re ≤ x.im * (π ^ 2 / 6) := by gcongr; linarith
        _ ≤ _ := by gcongr
    have e4 : x.re * (R * v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hxr.le (mul_nonpos_of_nonpos_of_nonneg hR h0)
    have e5 : x.re * (2 * π * (a - 1) * R) ≤ 2 * π * ‖x‖ * |R| := by
      rw [abs_of_nonpos hR]
      have e : x.re * (2 * π * (a - 1) * R) = 2 * π * (x.re * (-R)) * (1 - a) := by ring
      have h1 : 0 ≤ 2 * π * (x.re * (-R)) := by
        have := mul_nonneg hxr.le (neg_nonneg.2 hR); positivity
      have h2 : 2 * π * (x.re * (-R)) * (1 - a) ≤ 2 * π * (x.re * (-R)) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) h1
      have h3 : x.re * (-R) ≤ ‖x‖ * (-R) := mul_le_mul_of_nonneg_right hxrn (by linarith)
      rw [e]; nlinarith
    have e6 : -(x.re * L.im) ≤ ‖x‖ * (π ^ 2 / 6) := by
      have h1 := mul_le_mul_of_nonneg_left (show -L.im ≤ π ^ 2 / 6 by linarith) hxr.le
      have h2 : x.re * (π ^ 2 / 6) ≤ ‖x‖ * (π ^ 2 / 6) := by gcongr
      linarith
    have e7 : -(x.im * R ^ 2 / 2) + 2 * π * ‖x‖ * |R| ≤ R := by
      obtain ⟨A, hA⟩ : ∃ A, A = |R| := ⟨_, rfl⟩
      have hRA : R = -A := by rw [hA, abs_of_nonpos hR]; ring
      rw [← hA] at hRbig ⊢
      have hA0 : 0 ≤ A := by rw [hA]; exact abs_nonneg R
      rw [hRA]
      have : 0 ≤ x.im * A / 2 - 2 * π * ‖x‖ - 1 := by linarith
      nlinarith [mul_nonneg hA0 this]
    nlinarith
  have hden : 0 < 2 * π * ‖x‖ ^ 2 := by positivity
  calc 2 * Real.exp (63 * π) * Real.exp ((x.im * (n51_gV a w).re - x.re * (n51_gV a w).im) /
        (2 * π * ‖x‖ ^ 2)) ≤ 2 * Real.exp (63 * π) *
        Real.exp ((R + 5 * π ^ 2 * ‖x‖) / (2 * π * ‖x‖ ^ 2)) := by
        gcongr
    _ = _ := by
        rw [mul_assoc (2 * Real.exp (63 * π)), ← Real.exp_add]
        congr 2
        field_simp
        ring

/-- **Exponential bound on the far right** (fixed `x`, `Im x > 0`): `|F(w)| ≤ C·e^{−κ Re w}` for
`Re w ≥ X₀`, `−π < Im w ≤ 0`, with `κ = 1/(2π|x|²)`. -/
theorem n76_h_F_right {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3)
    (hxi : 0 < x.im) {a : ℝ} (ha1 : a ≤ 1) (ha0 : 0 ≤ a) :
    ∃ C X₀ : ℝ, ∀ w : ℂ, X₀ ≤ w.re → -π < w.im → w.im ≤ 0 →
      ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) w‖ ≤
        C * Real.exp (-(1 / (2 * π * ‖x‖ ^ 2) * w.re)) := by
  have hpi := Real.pi_pos
  have hcone := n49_cone_of_arg harg
  have hxr := n49_re_pos hx0 hcone
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxin : x.im ≤ ‖x‖ := (le_abs_self _).trans (abs_im_le_norm x)
  have hxrn : x.re ≤ ‖x‖ := re_le_norm x
  set X₀ : ℝ := 1 + 1 / x.im
  refine ⟨Real.exp (63 * π) * Real.exp (4 * π ^ 2 / (2 * π * ‖x‖)), X₀, fun w hw h1 h0 ↦ ?_⟩
  have hX1 : 1 ≤ X₀ := by have : 0 ≤ 1 / x.im := by positivity
                          simp only [X₀]; linarith
  set R := w.re
  set v := w.im
  have hR : 0 ≤ R := by linarith
  refine (n62_v_F_strip hx0 hx hcone a h1 (by linarith)).trans ?_
  rw [Complex.norm_exp, n54_s_re_div _ hx0]
  have hG : Li2c (-cexp w) = n49_G w := (n49_G_eq hR (abs_lt.2 ⟨h1, by linarith⟩)).symm
  set M := V210.Li2 (-cexp (-w))
  have hmem := n49_mem_ball_neg hR
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hM := n46_norm_Li2_le hmem
  obtain ⟨hMr, hMi⟩ := n54_s_abs_re_im_le hM
  rw [abs_le] at hMr hMi
  have hVre : (n51_gV a w).re = -(R ^ 2 - v ^ 2) + 2 * π * (a - 1) * v - π ^ 2 / 6 - M.re := by
    simp only [n51_gV, hG, n49_G, M, R, v]
    have : ((π : ℂ) ^ 2 / 6).re = π ^ 2 / 6 := by
      rw [show (π : ℂ) ^ 2 / 6 = ((π ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
    simp only [sub_re, neg_re, add_re, this]
    simp [sq]; ring
  have hVim : (n51_gV a w).im = -(2 * R * v) - 2 * π * (a - 1) * R - M.im := by
    simp only [n51_gV, hG, n49_G, M, R, v]
    have : ((π : ℂ) ^ 2 / 6).im = 0 := by
      rw [show (π : ℂ) ^ 2 / 6 = ((π ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring, ofReal_im]
    simp only [sub_im, neg_im, add_im, this]
    simp [sq]; ring
  have hRbig : 1 ≤ x.im * R := by
    have h' : 1 / x.im ≤ R := by simp only [X₀] at hw; linarith
    rw [div_le_iff₀ hxi] at h'; linarith
  have hnum : x.im * (n51_gV a w).re - x.re * (n51_gV a w).im ≤ -R + 4 * π ^ 2 * ‖x‖ := by
    rw [hVre, hVim]
    have hv2 : v ^ 2 ≤ π ^ 2 := by nlinarith
    have e1 : x.im * v ^ 2 ≤ ‖x‖ * π ^ 2 := by
      calc x.im * v ^ 2 ≤ ‖x‖ * v ^ 2 := by gcongr
        _ ≤ _ := by gcongr
    have e2 : x.im * (2 * π * (a - 1) * v) ≤ ‖x‖ * (2 * π ^ 2) := by
      have h2 : 2 * π * (a - 1) * v ≤ 2 * π ^ 2 := by
        have : 0 ≤ (1 - a) := by linarith
        have : (1 - a) ≤ 1 := by linarith
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π) (neg_nonneg.2 h0)]
      have h3 : 0 ≤ 2 * π * (a - 1) * v := by
        have : a - 1 ≤ 0 := by linarith
        have := mul_nonneg_of_nonpos_of_nonpos this h0
        nlinarith [Real.pi_pos]
      calc x.im * (2 * π * (a - 1) * v) ≤ ‖x‖ * (2 * π * (a - 1) * v) := by gcongr
        _ ≤ _ := by gcongr
    have e3 : -(x.im * M.re) ≤ ‖x‖ * (π ^ 2 / 6) := by
      calc -(x.im * M.re) ≤ x.im * (π ^ 2 / 6) := by nlinarith
        _ ≤ _ := by gcongr
    have e4 : x.re * (2 * R * v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hxr.le (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0)
    have e5 : x.re * (2 * π * (a - 1) * R) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hxr.le
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (by linarith)) hR)
    have e6 : x.re * M.im ≤ ‖x‖ * (π ^ 2 / 6) := by
      calc x.re * M.im ≤ x.re * (π ^ 2 / 6) := by gcongr; linarith
        _ ≤ _ := by gcongr
    have e7 : 0 ≤ x.im * (π ^ 2 / 6) := by positivity
    have e8 : x.im * R ^ 2 ≥ R := by nlinarith
    nlinarith
  have hden : 0 < 2 * π * ‖x‖ ^ 2 := by positivity
  calc Real.exp (63 * π) * Real.exp ((x.im * (n51_gV a w).re - x.re * (n51_gV a w).im) /
        (2 * π * ‖x‖ ^ 2)) ≤ Real.exp (63 * π) *
        Real.exp ((-R + 4 * π ^ 2 * ‖x‖) / (2 * π * ‖x‖ ^ 2)) := by
        gcongr
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        field_simp
        ring

end MockTheta.N76
