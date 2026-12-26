module

public import MockTheta.N76HLap
public import MockTheta.N77P9P382
import Mathlib.Tactic

/-!
# The N76 engine on `|arg x| ≤ ε_max < 90°`: the point bounds

The bounds of `N76HBound` with v19 Lemma B replaced by v279 Lemma P382 (3) (i)–(iii)
(`N77P9P382`), on `|arg x| ≤ ε_max`, `|x| ≤ min(¼, ½cos ε_max)`, with the constant
`E = 2e^{(30κ+3)π}` (`κ = n77_p9_kap ε_max`) in place of `2e^{63π}`; the far-right bound holds on
`−π < Im w < π` (not only `Im w ≤ 0`), and the line shift `n77_p9_e_line` needs only `Re x > 0`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N34
  MockTheta.N46 MockTheta.N49 MockTheta.N51 MockTheta.N54 MockTheta.N62 MockTheta.N76
  QSeries.Analytic

/-- The constant `E = 2e^{(30κ+3)π}`. -/
def n77_p9_E (εm : ℝ) : ℝ := 2 * Real.exp ((30 * n77_p9_kap εm + 3) * π)

lemma n77_p9_E_pos (εm : ℝ) : 0 < n77_p9_E εm := by unfold n77_p9_E; positivity

/-- `Re x > 0` and `Re(1/x) > ½` on the sector. -/
lemma n77_p9_e_sec {εm : ℝ} (hεm : εm < π / 2) {x : ℂ} (hx0 : x ≠ 0) (harg : |arg x| ≤ εm)
    (hxs : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) :
    0 < x.re ∧ (1 / 2 : ℝ) < (x⁻¹).re ∧ ‖x‖ ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := n77_p9_sector hεm harg hxs
  exact ⟨re_pos_sector hx0 (n77_p9_kap_ge εm) h2,
    half_lt_inv_re_sector hx0 (n77_p9_kap_ge εm) h1 h2, hxs.trans (min_le_left _ _)⟩

/-- **(L2) on the closed strip.** -/
theorem n77_p9_e_strip {εm : ℝ} (hεm : εm < π / 2) {x : ℂ} (hx0 : x ≠ 0)
    (harg : |arg x| ≤ εm) (hxs : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) (a : ℝ) {w : ℂ}
    (h1 : -π < w.im) (h2 : w.im ≤ π) :
    ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) w‖ ≤
      n77_p9_E εm * ‖cexp (n51_gV a w / (-2 * π * I * x))‖ := by
  obtain ⟨hxr, hcx, -⟩ := n77_p9_e_sec hεm hx0 harg hxs
  rw [n62_v_F_strip_eq hxr hcx a h1 h2, ← n62_v_expV, norm_mul, norm_mul]
  have hB := n77_p9_lemmaP382_3i hεm hx0 harg hxs (w := w) (abs_le.2 ⟨h1.le, h2⟩)
  have h0 := norm_nonneg (cexp ((-(w ^ 2 / 2) - 2 * π * I * ((a : ℂ) - 1) * w) /
    (-2 * π * I * x)))
  have hL := norm_nonneg (cexp (Li2c (-cexp w) / (-2 * π * I * x)))
  have he := Real.exp_pos ((30 * n77_p9_kap εm + 3) * π)
  unfold n77_p9_E
  calc _ ≤ ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * ((a : ℂ) - 1) * w) / (-2 * π * I * x))‖ *
        (Real.exp ((30 * n77_p9_kap εm + 3) * π) *
          ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg h0 hL]

/-- `|p·e^{w/x}| ≤ 1` when `Re((w − iπ)/x) ≤ 0`. -/
lemma n77_p9_e_pexp {x w : ℂ} (hx0 : x ≠ 0) (hc : ((w - π * I) / x).re ≤ 0) :
    Real.exp ((cexp (-((arg x : ℂ) * I)) * (w - π * I)).re / ‖x‖) ≤ 1 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have e : cexp (-((arg x : ℂ) * I)) = ((‖x‖ : ℝ) : ℂ) / x := by
    rw [eq_div_iff hx0]
    calc cexp (-((arg x : ℂ) * I)) * x =
        cexp (-((arg x : ℂ) * I)) * (‖x‖ * cexp (arg x * I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I x]
      _ = ‖x‖ := by
          rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [e, show ((‖x‖ : ℝ) : ℂ) / x * (w - π * I) = ((‖x‖ : ℝ) : ℂ) * ((w - π * I) / x) by ring,
    re_ofReal_mul, mul_div_cancel_left₀ _ hn.ne']
  exact Real.exp_le_one_iff.2 hc

/-- **(L2) above the strip up to `3π`.** -/
theorem n77_p9_e_up {εm : ℝ} (hεm : εm < π / 2) {x : ℂ} (hx0 : x ≠ 0)
    (harg : |arg x| ≤ εm) (hxs : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) (a : ℝ) {w : ℂ}
    (h1 : π ≤ w.im) (h2 : w.im < 3 * π) (hc : ((w - π * I) / x).re ≤ 0) :
    ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) w‖ ≤
      n77_p9_E εm * ‖cexp (n51_gV a w / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hxr, hcx, -⟩ := n77_p9_e_sec hεm hx0 harg hxs
  obtain ⟨hP, hpe⟩ := n77_p9_lemmaP382_3iii hεm hx0 harg hxs h1 h2.le
  rw [hpe] at hP
  have hp1 := n77_p9_e_pexp hx0 hc
  rw [n62_g_F_eq hxr hcx _ (by linarith), ← n62_v_expV, norm_mul, norm_mul]
  have h0 := norm_nonneg (cexp ((-(w ^ 2 / 2) - 2 * π * I * ((a : ℂ) - 1) * w) /
    (-2 * π * I * x)))
  have hL := norm_nonneg (cexp (Li2c (-cexp w) / (-2 * π * I * x)))
  have he := Real.exp_pos ((30 * n77_p9_kap εm + 3) * π)
  have hP' : ‖n29_Psi x (1 / 2) (w / (2 * π * z9_b x))‖ ≤
      2 * Real.exp ((30 * n77_p9_kap εm + 3) * π) *
        ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ := by
    refine hP.trans ?_
    have : 1 + Real.exp ((cexp (-((arg x : ℂ) * I)) * (w - π * I)).re / ‖x‖) ≤ 2 := by linarith
    have := mul_le_mul_of_nonneg_left this he.le
    nlinarith
  unfold n77_p9_E
  calc _ ≤ ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * ((a : ℂ) - 1) * w) / (-2 * π * I * x))‖ *
        (2 * Real.exp ((30 * n77_p9_kap εm + 3) * π) *
          ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) := by gcongr
    _ = _ := by ring

/-- **(L2) on a contour point**: `−π < Im w < 3π`, and above the strip `Re w ≤ 0` and
`Re((w − iπ)/x) ≤ 0`. -/
theorem n77_p9_e_L2 {εm : ℝ} (hεm : εm < π / 2) {x : ℂ} (hx0 : x ≠ 0)
    (harg : |arg x| ≤ εm) (hxs : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) (a : ℝ) {w : ℂ}
    (h1 : -π < w.im) (h2 : w.im < 3 * π)
    (h3 : π ≤ w.im → w.re ≤ 0 ∧ ((w - π * I) / x).re ≤ 0) :
    ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) w‖ ≤
      n77_p9_E εm * ‖cexp (n51_gV a w / (-2 * π * I * x))‖ := by
  rcases le_or_gt w.im π with h | h
  · exact n77_p9_e_strip hεm hx0 harg hxs a h1 h
  · exact n77_p9_e_up hεm hx0 harg hxs a h.le h2 (h3 h.le).2

/-- **Lemma B (ii) near the saddle**, on the sector. -/
theorem n77_p9_e_near {εm : ℝ} (hεm : εm < π / 2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C > 0, ∀ x : ℂ, x ≠ 0 → |arg x| ≤ εm → ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) →
      ∀ (a : ℝ) (w : ℂ), |w.im| ≤ π - ρ →
      ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) w - cexp (n51_gV a w / (-2 * π * I * x))‖ ≤
        C * ‖(-2 * π * I * x : ℂ)‖ * ‖cexp (n51_gV a w / (-2 * π * I * x))‖ := by
  obtain ⟨C, hC, hB⟩ := n77_p9_lemmaP382_3ii hεm hρ
  refine ⟨C, hC, fun x hx0 harg hxs a w hw ↦ ?_⟩
  obtain ⟨hxr, hcx, -⟩ := n77_p9_e_sec hεm hx0 harg hxs
  have hw1 : -π < w.im := by linarith [(abs_le.1 hw).1]
  have hw2 : w.im ≤ π := by linarith [(abs_le.1 hw).2]
  set t : ℂ := -2 * π * I * x
  rw [n62_v_F_strip_eq hxr hcx a hw1 hw2, ← n62_v_expV, ← mul_sub, norm_mul,
    norm_mul (cexp _)]
  have := hB x hx0 harg hxs w hw
  calc _ ≤ ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * ((a : ℂ) - 1) * w) / t)‖ *
        (C * ‖t‖ * ‖cexp (Li2c (-cexp w) / t)‖) := by gcongr
    _ = _ := by ring

/-- The shift of `I(u)` to the real line, for `Im x > 0`, `Re x > 0`. -/
theorem n77_p9_e_line {x : ℂ} (hxi : 0 < x.im) (hxr : 0 < x.re)
    (u : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg (z9_b x)|) :
    n29_FI δ x u = 1 / (2 * π * z9_b x) * ∫ s : ℝ, n54_s_F x u s := by
  have hpi := Real.pi_pos
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  have hslit : x ∈ slitPlane := Or.inl hxr
  have hbe' : z9_b x * cexp (-(arg (z9_b x) * I)) = ‖z9_b x‖ := by
    have h := norm_mul_exp_arg_mul_I (z9_b x)
    have : z9_b x * cexp (-(arg (z9_b x) * I)) =
        ‖z9_b x‖ * (cexp (arg (z9_b x) * I) * cexp (-(arg (z9_b x) * I))) := by
      rw [← mul_assoc, h]
    rw [this, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  set b := z9_b x with hbdef
  have hb0 : b ≠ 0 := z9_b_ne_zero hxi
  set β := arg b with hβdef
  have hβx : β = arg x / 2 := n54_s_arg_b hx0
  have hβ0 : 0 < β := (z9_arg_b hxi).1
  have hargx : |arg x| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hxr)
  have hβ' : β < π / 2 - |β| := by
    rw [abs_of_pos hβ0, hβx]; rw [abs_lt] at hargx; linarith
  set e : ℂ := cexp (-(β * I)) with he
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  set ρ := ‖b‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hb0
  have hbe : b * e = ρ := hbe'
  have h1 : n29_FI δ x u = n29_FI β x u := (n33_indep hslit hδ hδ' hβ0 hβ' u).1
  have h2 : n29_FI β x u = ∫ r : ℝ, n21_g x u (r * e) * e := by
    simp only [n29_FI, ite_eq_left hxi, n21_I, e]
  set F := n54_s_F x u with hF
  have hpt : ∀ r : ℝ, (((2 * π * ρ * r : ℝ)) : ℂ) / (2 * π * b) = r * e := by
    intro r
    have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    rw [div_eq_iff (by simp [hpi0, hb0])]; push_cast; rw [← hbe]; ring
  have h3 : ∫ r : ℝ, n21_g x u (r * e) * e = ∫ r : ℝ, F (((2 * π * ρ) * r : ℝ)) * e := by
    refine integral_congr_ae ?_
    filter_upwards [n29_ae_N_ne_zero hxi he0] with r hr
    simp only [hF, n54_s_F, hpt, n21_g, n34_e_iPhi_upper hxi hr, div_eq_mul_inv, ← hbdef]
  have h4 : ∫ r : ℝ, F (((2 * π * ρ) * r : ℝ)) * e =
      e * (2 * π * ρ : ℝ)⁻¹ * ∫ s : ℝ, F s := by
    rw [integral_mul_const, Measure.integral_comp_mul_left (fun s : ℝ ↦ F s),
      abs_of_pos (by positivity), Complex.real_smul]
    push_cast; ring
  rw [h1, h2, h3, h4]
  congr 1
  have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ0.ne'
  push_cast; rw [← hbe]; field_simp

/-- **Exponential bound on the far left.** -/
theorem n77_p9_e_left {εm : ℝ} (hεm : εm < π / 2) {x : ℂ} (hx0 : x ≠ 0)
    (harg : |arg x| ≤ εm) (hxs : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) (hxi : 0 < x.im) {a : ℝ}
    (ha1 : a ≤ 1) (ha0 : 0 ≤ a) :
    ∃ C X₀ : ℝ, ∀ w : ℂ, w.re ≤ -X₀ → 0 ≤ w.im → w.im < 3 * π →
      ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) w‖ ≤
        C * Real.exp (1 / (2 * π * ‖x‖ ^ 2) * w.re) := by
  have hpi := Real.pi_pos
  obtain ⟨-, hcone⟩ := n77_p9_sector hεm harg hxs
  have hk2 := n77_p9_kap_ge εm
  have hxr := re_pos_sector hx0 hk2 hcone
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxin : x.im ≤ ‖x‖ := (le_abs_self _).trans (abs_im_le_norm x)
  have hxrn : x.re ≤ ‖x‖ := re_le_norm x
  set X₀ : ℝ := 2 * π * n77_p9_kap εm + 4 * π + 2 * (2 * π * ‖x‖ + 1) / x.im
  refine ⟨n77_p9_E εm * Real.exp (5 * π ^ 2 / (2 * π * ‖x‖)), X₀, fun w hw h0 h3 ↦ ?_⟩
  have hX4 : 4 * π ≤ X₀ := by
    have : 0 ≤ 2 * (2 * π * ‖x‖ + 1) / x.im := by positivity
    have : 0 ≤ 2 * π * n77_p9_kap εm := by positivity
    simp only [X₀]; linarith
  have hXk : 2 * π * n77_p9_kap εm ≤ X₀ := by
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
    have e1 : w.re * x.re ≤ -(2 * π * n77_p9_kap εm) * x.re := by nlinarith
    have e2 : (w.im - π) * x.im ≤ 2 * π * (n77_p9_kap εm * x.re) := by
      have : x.im ≤ n77_p9_kap εm * x.re := hxin.trans hcone
      have : w.im - π ≤ 2 * π := by linarith
      nlinarith
    linarith
  refine (n77_p9_e_L2 hεm hx0 harg hxs a (by linarith) h3 hup).trans ?_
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
      have : 0 ≤ 2 * π * n77_p9_kap εm := by positivity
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
    have key : x.im * (-(R ^ 2 - v ^ 2) / 2 + 2 * π * (a - 1) * v + L.re) -
        x.re * (-(R * v) - 2 * π * (a - 1) * R + L.im) =
        -(x.im * R ^ 2 / 2) + x.im * v ^ 2 / 2 + x.im * (2 * π * (a - 1) * v) + x.im * L.re +
          x.re * (R * v) + x.re * (2 * π * (a - 1) * R) - x.re * L.im := by ring
    rw [key]
    have hpx : 0 ≤ π ^ 2 * ‖x‖ := by positivity
    linarith
  have hden : 0 < 2 * π * ‖x‖ ^ 2 := by positivity
  calc n77_p9_E εm * Real.exp ((x.im * (n51_gV a w).re - x.re * (n51_gV a w).im) /
        (2 * π * ‖x‖ ^ 2)) ≤ n77_p9_E εm *
        Real.exp ((R + 5 * π ^ 2 * ‖x‖) / (2 * π * ‖x‖ ^ 2)) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (div_le_div_of_nonneg_right hnum hden.le)) (n77_p9_E_pos εm).le
    _ = _ := by
        rw [mul_assoc (n77_p9_E εm), ← Real.exp_add]
        congr 2
        field_simp
        ring

/-- **Exponential bound on the far right**, `−π < Im w < π`. -/
theorem n77_p9_e_right {εm : ℝ} (hεm : εm < π / 2) {x : ℂ} (hx0 : x ≠ 0)
    (harg : |arg x| ≤ εm) (hxs : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) (hxi : 0 < x.im) {a : ℝ}
    (ha1 : a ≤ 1) (ha0 : 0 ≤ a) :
    ∃ C X₀ : ℝ, ∀ w : ℂ, X₀ ≤ w.re → -π < w.im → w.im < π →
      ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) w‖ ≤
        C * Real.exp (-(1 / (2 * π * ‖x‖ ^ 2) * w.re)) := by
  have hpi := Real.pi_pos
  obtain ⟨-, hcone⟩ := n77_p9_sector hεm harg hxs
  have hk2 := n77_p9_kap_ge εm
  have hxr := re_pos_sector hx0 hk2 hcone
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxin : x.im ≤ ‖x‖ := (le_abs_self _).trans (abs_im_le_norm x)
  have hxrn : x.re ≤ ‖x‖ := re_le_norm x
  set X₀ : ℝ := 1 + (1 + 2 * π * ‖x‖) / x.im
  refine ⟨n77_p9_E εm * Real.exp (4 * π ^ 2 / (2 * π * ‖x‖)), X₀, fun w hw h1 h0 ↦ ?_⟩
  have hX1 : 1 ≤ X₀ := by
    have : 0 ≤ (1 + 2 * π * ‖x‖) / x.im := by positivity
    simp only [X₀]; linarith
  set R := w.re
  set v := w.im
  have hR : 0 ≤ R := by linarith
  refine (n77_p9_e_strip hεm hx0 harg hxs a h1 h0.le).trans ?_
  rw [Complex.norm_exp, n54_s_re_div _ hx0]
  have hG : Li2c (-cexp w) = n49_G w := (n49_G_eq hR (abs_lt.2 ⟨h1, h0⟩)).symm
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
  have hRbig : 1 + 2 * π * ‖x‖ ≤ x.im * R := by
    have h' : (1 + 2 * π * ‖x‖) / x.im ≤ R := by simp only [X₀] at hw; linarith
    rw [div_le_iff₀ hxi] at h'; linarith
  have hnum : x.im * (n51_gV a w).re - x.re * (n51_gV a w).im ≤ -R + 4 * π ^ 2 * ‖x‖ := by
    rw [hVre, hVim]
    have hv2 : v ^ 2 ≤ π ^ 2 := by nlinarith
    have e1 : x.im * v ^ 2 ≤ ‖x‖ * π ^ 2 := by
      calc x.im * v ^ 2 ≤ ‖x‖ * v ^ 2 := by gcongr
        _ ≤ _ := by gcongr
    have e2 : x.im * (2 * π * (a - 1) * v) ≤ ‖x‖ * (2 * π ^ 2) := by
      have hav : |2 * π * (a - 1) * v| ≤ 2 * π ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
          abs_of_nonpos (by linarith : a - 1 ≤ 0)]
        have : |v| ≤ π := abs_le.2 ⟨h1.le, h0.le⟩
        have : 1 - a ≤ 1 := by linarith
        have : 0 ≤ 1 - a := by linarith
        calc 2 * π * -(a - 1) * |v| ≤ 2 * π * 1 * π := by gcongr; linarith
          _ = 2 * π ^ 2 := by ring
      have h2 := le_abs_self (2 * π * (a - 1) * v)
      have h3 := neg_abs_le (2 * π * (a - 1) * v)
      have hxi' : x.im * (2 * π * (a - 1) * v) ≤ x.im * |2 * π * (a - 1) * v| :=
        mul_le_mul_of_nonneg_left h2 hxi.le
      calc x.im * (2 * π * (a - 1) * v) ≤ x.im * (2 * π ^ 2) := by
            refine hxi'.trans (mul_le_mul_of_nonneg_left hav hxi.le)
        _ ≤ ‖x‖ * (2 * π ^ 2) := by gcongr
    have e3 : -(x.im * M.re) ≤ ‖x‖ * (π ^ 2 / 6) := by
      calc -(x.im * M.re) ≤ x.im * (π ^ 2 / 6) := by nlinarith
        _ ≤ _ := by gcongr
    have e4 : x.re * (2 * R * v) ≤ 2 * π * ‖x‖ * R := by
      have : 2 * R * v ≤ 2 * R * π := by nlinarith
      have : x.re * (2 * R * v) ≤ x.re * (2 * R * π) := mul_le_mul_of_nonneg_left this hxr.le
      have : x.re * (2 * R * π) ≤ ‖x‖ * (2 * R * π) :=
        mul_le_mul_of_nonneg_right hxrn (by positivity)
      linarith
    have e5 : x.re * (2 * π * (a - 1) * R) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hxr.le
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (by linarith)) hR)
    have e6 : x.re * M.im ≤ ‖x‖ * (π ^ 2 / 6) := by
      calc x.re * M.im ≤ x.re * (π ^ 2 / 6) := by gcongr; linarith
        _ ≤ _ := by gcongr
    have e7 : 0 ≤ x.im * (π ^ 2 / 6) := by positivity
    have e8 : x.im * R ^ 2 ≥ R + 2 * π * ‖x‖ * R := by
      have := mul_le_mul_of_nonneg_right hRbig hR
      nlinarith
    have key : x.im * (-(R ^ 2 - v ^ 2) + 2 * π * (a - 1) * v - π ^ 2 / 6 - M.re) -
        x.re * (-(2 * R * v) - 2 * π * (a - 1) * R - M.im) =
        -(x.im * R ^ 2) + x.im * v ^ 2 + x.im * (2 * π * (a - 1) * v) - x.im * (π ^ 2 / 6) -
          x.im * M.re + x.re * (2 * R * v) + x.re * (2 * π * (a - 1) * R) + x.re * M.im := by
      ring
    rw [key]
    have hpx : 0 ≤ π ^ 2 * ‖x‖ := by positivity
    linarith
  have hden : 0 < 2 * π * ‖x‖ ^ 2 := by positivity
  calc (n77_p9_E εm) * Real.exp ((x.im * (n51_gV a w).re - x.re * (n51_gV a w).im) /
        (2 * π * ‖x‖ ^ 2)) ≤ (n77_p9_E εm) *
        Real.exp ((-R + 4 * π ^ 2 * ‖x‖) / (2 * π * ‖x‖ ^ 2)) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (div_le_div_of_nonneg_right hnum hden.le)) (n77_p9_E_pos εm).le
    _ = _ := by
        rw [mul_assoc (n77_p9_E εm), ← Real.exp_add]
        congr 2
        field_simp
        ring


end MockTheta.N77
