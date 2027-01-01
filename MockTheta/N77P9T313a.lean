module

public import MockTheta.N54SThm
public import MockTheta.N77P9B
import Mathlib.Tactic

/-!
# v279 Theorem 313 (1): the saddle formula of the kernel integral up to `90°`

v26 Theorem 7′ (`N54SThm`, `0 ≤ arg x ≤ 60°`) on every sector `0 ≤ arg x ≤ ε_max < 90°`: the
proof of `N54SThm` with v19 Lemma B replaced by Lemma P382 (3) (i), (ii) (`N77P9B`) and the cone
`|x| ≤ 2 Re x` by `|x| ≤ κ Re x`, `κ = max(2, 1/cos ε_max)`.

* `n77_p9_sbound`, `n77_p9_sshift`: the Gaussian bound on the strip below the real axis and the
  shift of the line to `Im w = η₁`;
* `n77_p9_L1`: (L1) for complex `t` (constant `c/κ`);
* `n77_p9_upper`: the asymptotics for `Im x > 0`;
* `n77_p9_thm313_1` (tagged).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N39
  MockTheta.N46 MockTheta.N49 MockTheta.N51 MockTheta.N54 MockTheta.V189 QSeries.Analytic

/-- The Gaussian bound on the strip `max(−π, −2πa) ≤ Im w ≤ 0` (`n54_s_bound` on the sector). -/
theorem n77_p9_sbound {x : ℂ} {κ : ℝ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re)
    (hxi : 0 ≤ x.im) {a : ℝ} (ha : 0 ≤ a) {w : ℂ} (h0 : w.im ≤ 0) (h1 : -(2 * π * a) ≤ w.im)
    (h2 : -π ≤ w.im) :
    ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * a * w) / (-2 * π * I * x)) *
        cexp (-fadInt x w (1 / 2))‖ ≤
      Real.exp ((30 * κ + 3) * π) * Real.exp ((-(x.im * w.re ^ 2 / 2) + 2 * π * a * x.re * |w.re| +
        3 * π ^ 2 * ‖x‖) / (2 * π * ‖x‖ ^ 2)) := by
  have hpi := Real.pi_pos
  have hxr := re_pos_sector hx0 hκ hcone
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxr1 : x.re ≤ ‖x‖ := re_le_norm x
  have hxi1 : x.im ≤ ‖x‖ := (le_abs_self _).trans (abs_im_le_norm x)
  have him : |w.im| ≤ π := abs_le.2 ⟨h2, by linarith⟩
  set Q : ℂ := -(w ^ 2 / 2) - 2 * π * I * a * w with hQ
  set t : ℂ := -2 * π * I * x with ht
  set R := w.re
  set v := w.im
  have hv2 : v ^ 2 ≤ π ^ 2 := by nlinarith
  have hav : 2 * π * a * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
  have hden : 0 < 2 * π * ‖x‖ ^ 2 := by positivity
  -- the final step shared by both halves
  have fin : ∀ (Y : ℂ) (E : ℝ), ‖cexp (-fadInt x w (1 / 2))‖ ≤ Real.exp E * ‖cexp (Y / t)‖ →
      E ≤ (30 * κ + 3) * π →
      x.im * (Q + Y).re - x.re * (Q + Y).im ≤
        -(x.im * R ^ 2 / 2) + 2 * π * a * x.re * |R| + 3 * π ^ 2 * ‖x‖ →
      ‖cexp (Q / t) * cexp (-fadInt x w (1 / 2))‖ ≤ Real.exp ((30 * κ + 3) * π) *
        Real.exp ((-(x.im * R ^ 2 / 2) + 2 * π * a * x.re * |R| + 3 * π ^ 2 * ‖x‖) /
          (2 * π * ‖x‖ ^ 2)) := by
    intro Y E hB hE hnum
    rw [norm_mul]
    calc ‖cexp (Q / t)‖ * ‖cexp (-fadInt x w (1 / 2))‖
        ≤ ‖cexp (Q / t)‖ * (Real.exp E * ‖cexp (Y / t)‖) := by gcongr
      _ = Real.exp E * Real.exp (((Q + Y) / t).re) := by
          rw [Complex.norm_exp, Complex.norm_exp, add_div, add_re, Real.exp_add]; ring
      _ ≤ _ := by
          gcongr
          rw [ht, n54_s_re_div _ hx0]
          exact div_le_div_of_nonneg_right hnum hden.le
  rcases le_total R 0 with hR | hR
  · -- the left half: `|Li₂(−e^w)| ≤ π²/6`
    have hneg : ‖-cexp w‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hR
    have hY := n46_norm_Li2_le hneg
    rw [← n49_Li2c_eq_Li2_disc hneg] at hY
    obtain ⟨hYr, hYi⟩ := n54_s_abs_re_im_le hY
    rw [abs_le] at hYr hYi
    refine fin (Li2c (-cexp w)) ((10 * κ + 1) * π) (n77_p9_B_left hx0 hκ hx hcone hR him)
      (by nlinarith) ?_
    rw [add_re, add_im, hQ, n54_s_Q_re, n54_s_Q_im]
    have e1 : x.re * (R * (v + 2 * π * a)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hxr.le (mul_nonpos_of_nonpos_of_nonneg hR (by linarith))
    have e2 : x.im * v ^ 2 ≤ ‖x‖ * π ^ 2 := by
      calc x.im * v ^ 2 ≤ ‖x‖ * v ^ 2 := by gcongr
        _ ≤ ‖x‖ * π ^ 2 := by gcongr
    have e3 : x.im * (2 * π * a * v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxi hav
    have e4 : x.im * (Li2c (-cexp w)).re ≤ ‖x‖ * (π ^ 2 / 6) := by
      calc x.im * (Li2c (-cexp w)).re ≤ x.im * (π ^ 2 / 6) := by gcongr; linarith
        _ ≤ ‖x‖ * (π ^ 2 / 6) := by gcongr
    have e5 : -(x.re * (Li2c (-cexp w)).im) ≤ ‖x‖ * (π ^ 2 / 6) := by
      calc -(x.re * (Li2c (-cexp w)).im) ≤ x.re * (π ^ 2 / 6) := by nlinarith
        _ ≤ ‖x‖ * (π ^ 2 / 6) := by gcongr
    have e6 : 0 ≤ 2 * π * a * x.re * |R| := by positivity
    nlinarith
  · -- the right half: the reflected dilogarithm `n49_G`
    have hmem := n49_mem_ball_neg hR
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hL := n46_norm_Li2_le hmem
    obtain ⟨hLr, hLi⟩ := n54_s_abs_re_im_le hL
    rw [abs_le] at hLr hLi
    refine fin (n49_G w) ((30 * κ + 3) * π) (n77_p9_B_right hx0 hκ hx hcone hR him) le_rfl ?_
    have hGre : (Q + n49_G w).re = -(R ^ 2 - v ^ 2) + 2 * π * a * v -
        (V210.Li2 (-cexp (-w))).re - π ^ 2 / 6 := by
      rw [add_re, hQ, n54_s_Q_re, n49_G]
      have : ((π : ℂ) ^ 2 / 6).re = π ^ 2 / 6 := by
        rw [show (π : ℂ) ^ 2 / 6 = ((π ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
      simp only [sub_re, neg_re, div_re, sq, mul_re, mul_im]
      simp; ring
    have hGim : (Q + n49_G w).im = -(2 * R * v) - 2 * π * a * R -
        (V210.Li2 (-cexp (-w))).im := by
      rw [add_im, hQ, n54_s_Q_im, n49_G]
      have : ((π : ℂ) ^ 2 / 6).im = 0 := by
        rw [show (π : ℂ) ^ 2 / 6 = ((π ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring, ofReal_im]
      simp only [sub_im, neg_im, this]
      simp [sq]; ring
    rw [hGre, hGim, abs_of_nonneg hR]
    have e1 : x.re * (R * v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hxr.le (mul_nonpos_of_nonneg_of_nonpos hR h0)
    have e2 : x.im * v ^ 2 ≤ ‖x‖ * π ^ 2 := by
      calc x.im * v ^ 2 ≤ ‖x‖ * v ^ 2 := by gcongr
        _ ≤ ‖x‖ * π ^ 2 := by gcongr
    have e3 : x.im * (2 * π * a * v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxi hav
    have e4 : -(x.im * (V210.Li2 (-cexp (-w))).re) ≤ ‖x‖ * (π ^ 2 / 6) := by
      calc -(x.im * (V210.Li2 (-cexp (-w))).re) ≤ x.im * (π ^ 2 / 6) := by nlinarith
        _ ≤ ‖x‖ * (π ^ 2 / 6) := by gcongr
    have e5 : x.re * (V210.Li2 (-cexp (-w))).im ≤ ‖x‖ * (π ^ 2 / 6) := by
      calc x.re * (V210.Li2 (-cexp (-w))).im ≤ x.re * (π ^ 2 / 6) := by gcongr; linarith
        _ ≤ ‖x‖ * (π ^ 2 / 6) := by gcongr
    have e6 : 0 ≤ x.im * R ^ 2 := by positivity
    have e7 : 0 ≤ x.im * (π ^ 2 / 6) := by positivity
    nlinarith

/-- The contour shift `I(a/b) = (1/(2πb))·∫ F(s + iη) ds` (`n54_s_shift` on the sector). -/
theorem n77_p9_sshift {x : ℂ} (hxi : 0 < x.im) {κ : ℝ} (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re)
    {a : ℝ} (ha : 0 ≤ a) {η : ℝ} (hη0 : η ≤ 0) (hη1 : -(2 * π * a) ≤ η) (hηπ : -π < η)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg (z9_b x)|) :
    Integrable (fun s : ℝ ↦ n54_s_F x (a / z9_b x) (s + η * I)) ∧
    n29_FI δ x (a / z9_b x) =
      1 / (2 * π * z9_b x) * ∫ s : ℝ, n54_s_F x (a / z9_b x) (s + η * I) := by
  have hpi := Real.pi_pos
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  have hxr := re_pos_sector hx0 hκ hcone
  have hcx := half_lt_inv_re_sector hx0 hκ hx hcone
  have hslit : x ∈ slitPlane := Or.inl hxr
  have hbe' : z9_b x * cexp (-(arg (z9_b x) * I)) = ‖z9_b x‖ := by
    have h := norm_mul_exp_arg_mul_I (z9_b x)
    have : z9_b x * cexp (-(arg (z9_b x) * I)) =
        ‖z9_b x‖ * (cexp (arg (z9_b x) * I) * cexp (-(arg (z9_b x) * I))) := by
      rw [← mul_assoc, h]
    rw [this, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  set u : ℂ := (a : ℂ) / z9_b x with hu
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
  -- `δ` → `β`
  have h1 : n29_FI δ x u = n29_FI β x u := (n33_indep hslit hδ hδ' hβ0 hβ' u).1
  have h2 : n29_FI β x u = ∫ r : ℝ, n21_g x u (r * e) * e := by
    simp only [n29_FI, if_pos hxi, n21_I, e]
  -- the integrand along the line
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
  -- the strip
  set C : ℝ := Real.exp ((30 * κ + 3) * π) * Real.exp (3 * π ^ 2 * ‖x‖ / (2 * π * ‖x‖ ^ 2))
  set κg : ℝ := x.im / (4 * π * ‖x‖ ^ 2)
  set L : ℝ := a * x.re / ‖x‖ ^ 2
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hκg : 0 < κg := by positivity
  obtain ⟨-, hi1, hstrip⟩ := integral_line_eq_strip (f := F) (g := 0) (e := 1) (w := -I)
    (T := -η) (C := C) (κ := κg) (L := L) (R₀ := 0) (by linarith) hκg
    (fun r t ht ↦ by
      refine n54_s_F_diff hxr u ?_
      simp only [zero_add, add_im, mul_im, ofReal_re, ofReal_im, one_re, one_im, neg_re, neg_im,
        I_re, I_im]
      rw [abs_lt]; constructor <;> nlinarith [ht.1, ht.2])
    (fun r _ t ht ↦ by
      set w : ℂ := 0 + r * 1 + t * -I with hw
      have hwre : w.re = r := by simp [hw]
      have hwim : w.im = -t := by simp [hw]
      have hw1 : |w.im| < π := by rw [hwim, abs_lt]; constructor <;> linarith [ht.1, ht.2]
      rw [hF, hu, n54_s_F_strip hxr hcx a hw1]
      refine (n77_p9_sbound hx0 hκ hx hcone hxi.le ha (by rw [hwim]; linarith [ht.1])
        (by rw [hwim]; linarith [ht.2]) (by rw [hwim]; linarith [ht.2])).trans (le_of_eq ?_)
      rw [hwre]
      have hX : (-(x.im * r ^ 2 / 2) + 2 * π * a * x.re * |r| + 3 * π ^ 2 * ‖x‖) /
          (2 * π * ‖x‖ ^ 2) = 3 * π ^ 2 * ‖x‖ / (2 * π * ‖x‖ ^ 2) + (-(κg * r ^ 2) + L * |r|) := by
        simp only [κg, L]; field_simp; ring
      rw [hX, Real.exp_add]
      simp only [C]; ring)
  refine ⟨hi1.congr (Eventually.of_forall fun s ↦ ?_), ?_⟩
  · simp only [mul_one]; congr 1; push_cast; ring
  rw [h1, h2, h3, h4]
  have e1 : ∫ s : ℝ, F s = ∫ r : ℝ, F (0 + r * 1) * 1 := by simp
  have e2 : ∫ r : ℝ, F (0 + ((-η : ℝ) : ℂ) * -I + r * 1) * 1 = ∫ s : ℝ, F (s + η * I) := by
    congr 1; funext s; rw [mul_one]; congr 1; push_cast; ring
  rw [e1, hstrip, e2]
  congr 1
  have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ0.ne'
  push_cast; rw [← hbe]; field_simp

/-- (L1) for complex `t` on the line `Im w = η₁` (`n54_s_L1` on the sector). -/
theorem n77_p9_L1 {κ : ℝ} (hκ : 2 ≤ κ) {a : ℝ} {W : ℂ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0) :
    ∃ c > 0, ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ κ * x.re → 0 ≤ x.im → ∀ s : ℝ,
      ((n51_dV a (Complex.log W + s) - n51_dV a (Complex.log W)) *
        (((‖(-2 * π * I * x : ℂ)‖ : ℝ) : ℂ) / (-2 * π * I * x))).re ≤
        -(c * min (s ^ 2) |s|) := by
  obtain ⟨c, hc, hL⟩ := n51_dv_L1 ha0 ha1 hW hWi
  obtain ⟨-, -, hV⟩ := n54_a_lemmaV hW hWi
  refine ⟨c / κ, div_pos hc (by linarith), fun x hx0 hcone hxi s ↦ ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set z := n51_dV a (Complex.log W + s) - n51_dV a (Complex.log W) with hz
  have hre : z.re ≤ 0 := by
    rcases eq_or_ne s 0 with h | h
    · simp [hz, h]
    · have e : Complex.log W + s = (((Complex.log W).re + s : ℝ) : ℂ) +
          (Complex.log W).im * I := by
        apply Complex.ext <;> simp
      have := hV ((Complex.log W).re + s) (by intro h'; apply h; linarith)
      rw [hz, sub_re, e]; linarith
  have him := hL s
  rw [n54_s_u hx0]
  have e2 : (z * ((x.im + x.re * I) / ((‖x‖ : ℝ) : ℂ))).re =
      (x.im * z.re - x.re * z.im) / ‖x‖ := by
    rw [mul_div_assoc', Complex.div_ofReal_re]
    simp only [mul_re, add_re, add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im]
    ring
  rw [e2, div_le_iff₀ hn]
  have hm : 0 ≤ min (s ^ 2) |s| := le_min (sq_nonneg s) (abs_nonneg s)
  have h1 : x.im * z.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxi hre
  have hxr0 : 0 ≤ x.re := by
    by_contra h; push Not at h
    nlinarith [norm_nonneg x, mul_neg_of_pos_of_neg (by linarith : (0 : ℝ) < κ) h]
  have h2 : x.re * (c * min (s ^ 2) |s|) ≤ x.re * z.im :=
    mul_le_mul_of_nonneg_left (by simpa [hz] using him) hxr0
  have h3 : ‖x‖ * (c * min (s ^ 2) |s|) ≤ κ * x.re * (c * min (s ^ 2) |s|) :=
    mul_le_mul_of_nonneg_right hcone (by positivity)
  have h4 : c / κ * min (s ^ 2) |s| * ‖x‖ ≤ x.re * (c * min (s ^ 2) |s|) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  nlinarith


set_option maxHeartbeats 1000000 in -- the assembly of the Laplace hypotheses is long
/-- v19 Theorem 7 for `Im x > 0` on the sector `‖x‖ ≤ κ Re x` (`n54_s_upper`). -/
theorem n77_p9_upper {κ : ℝ} (hκ : 2 ≤ κ) {a : ℝ} {W : ℂ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, 0 < x.im → ‖x‖ ≤ κ * x.re → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ →
      δ < π / 2 - |arg (z9_b x)| →
      ‖n29_FI δ x (a / z9_b x) - n54_s_M a W x‖ ≤ C * ‖x‖ * ‖n54_s_M a W x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hη0, hη1, hη2⟩ := n51_dw_eta ha0 ha1 hW hWi
  have hηn := (n51_dw_arg hWi).2
  set η := arg W with hηdef
  set w₁ := Complex.log W with hw₁
  obtain ⟨c, hc, hL1⟩ := n77_p9_L1 hκ ha0 ha1 hW hWi
  obtain ⟨r, hr, C₄, hC₄, A3, hTay⟩ := n51_dv_taylor ha0 ha1 hW hWi
  set A2 : ℂ := -(1 + 2 * W) / (1 + W) with hA2
  have h1W := n51_dw_one_ne hWi
  have h2W : 1 + 2 * W ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hA2ne : A2 ≠ 0 := div_ne_zero (neg_ne_zero.2 h2W) h1W
  obtain ⟨C₂, hC₂, hB2⟩ := n77_p9_lemmaB_ii_sector hκ (ε := π + η) (by linarith)
  set C : ℝ := Real.exp ((30 * κ + 3) * π) + C₂ + 1 with hCdef
  have hE1 := Real.exp_pos ((30 * κ + 3) * π)
  have hC1 : 1 ≤ C := by simp only [C]; linarith
  have hCe : Real.exp ((30 * κ + 3) * π) ≤ C := by simp only [C]; linarith
  have hCC : C₂ ≤ C := by simp only [C]; linarith
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_amp_rel (c := c) (r := r) (C₄ := C₄) (Φ3 := ‖A3‖)
    (C := C) (G0 := 1) (G1 := 0) (L := 0) (A := ‖A2‖) (γ := 1) hc hr hC₄
    (norm_nonneg _) (by linarith) zero_le_one le_rfl le_rfl (norm_pos_iff.2 hA2ne) one_pos
  refine ⟨K * (2 * π), min (1 / (2 * κ)) (T₀ / (2 * π)),
    lt_min (div_pos one_pos (by linarith)) (by positivity),
    fun x hxi hcone hx₁ δ hδ hδ' ↦ ?_⟩
  have hx4 : 2 * κ * ‖x‖ ≤ 1 := by
    have := hx₁.trans (min_le_left _ _)
    rw [le_div_iff₀ (by linarith)] at this; linarith
  have hxT : ‖x‖ ≤ T₀ / (2 * π) := hx₁.trans (min_le_right _ _)
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  have hxr := re_pos_sector hx0 hκ hcone
  have hcx := half_lt_inv_re_sector hx0 hκ hx4 hcone
  obtain ⟨hGi, hshift⟩ := n77_p9_sshift hxi hκ hx4 hcone ha0.le (η := η) hηn.le hη1.le hη0 hδ hδ'
  set F := n54_s_F x ((a : ℂ) / z9_b x) with hF
  set f : ℝ → ℂ := fun s ↦ F (w₁ + s) with hf
  set r₁ := w₁.re
  have hw : w₁ = (r₁ : ℂ) + η * I := by
    rw [hηdef, ← Complex.log_im]; exact (Complex.re_add_im w₁).symm
  have hfG : ∀ s : ℝ, f s = F (((r₁ + s : ℝ) : ℂ) + η * I) := by
    intro s; simp only [f]; congr 1; rw [hw]; push_cast; ring
  have hfi : Integrable f := by
    refine (hGi.comp_add_left r₁).congr (Eventually.of_forall fun s ↦ ?_)
    simp only [hfG]
  have hint : ∫ s : ℝ, F (s + η * I) = ∫ s, f s := by
    simp_rw [hfG]
    exact (integral_add_left_eq_self (fun s : ℝ ↦ F ((s : ℂ) + η * I)) r₁).symm
  -- the integrand
  set t : ℂ := -2 * π * I * x with ht
  have ht0 : t ≠ 0 := by simp [t, hpi.ne', hx0, I_ne_zero]
  have hnt : ‖t‖ = 2 * π * ‖x‖ := n54_s_norm_t x
  set V : ℝ → ℂ := fun s ↦ n51_dV a (w₁ + s) with hV
  have hstrip := n51_dw_strip hWi
  have hfe : ∀ s : ℝ, f s =
      cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
        cexp (-fadInt x (w₁ + s) (1 / 2)) := fun s ↦ n54_s_F_strip hxr hcx a (hstrip s)
  have hVe : ∀ s : ℝ, cexp (V s / t) =
      cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
        cexp (Li2c (-cexp (w₁ + s)) / t) := by
    intro s; rw [← Complex.exp_add]; congr 1; simp only [V, n51_dV]; ring
  have hT : ‖t‖ ≤ T₀ := by
    rw [hnt]; rw [le_div_iff₀ (by positivity)] at hxT; linarith
  have hEx : ∀ s : ℝ, 1 ≤ Real.exp (C * |s|) := fun s ↦
    Real.one_le_exp (by positivity)
  obtain ⟨-, hmain⟩ := hK t ht0 hT (n51_dV a w₁) A2 A3 1 0 V f (fun _ ↦ 1) hA2ne le_rfl
    (by simp) le_rfl (by simp) (by simp)
    (by
      refine Continuous.measurable (continuous_iff_continuousAt.2 fun s ↦ ?_)
      exact (n51_dv_hasDeriv a (hstrip s)).continuousAt.comp
        (f := fun s : ℝ ↦ w₁ + s) (by fun_prop))
    measurable_const hfi.aestronglyMeasurable
    (fun s hs ↦ hTay s hs)
    (fun s ↦ hL1 x hx0 hcone hxi.le s)
    (fun s _ ↦ by simp)
    (fun s ↦ by
      rw [norm_one]; nlinarith [hEx s])
    (fun s ↦ by
      rw [hfe, norm_mul, hVe, norm_mul]
      have hB := n77_p9_lemmaB_i_sector hx0 hκ hx4 hcone (w := w₁ + s) (hstrip s).le
      calc ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            ‖cexp (-fadInt x (w₁ + s) (1 / 2))‖
          ≤ ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            (Real.exp ((30 * κ + 3) * π) * ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by gcongr
        _ = Real.exp ((30 * κ + 3) * π) * 1 *
            (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
              ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by ring
        _ ≤ C * Real.exp (C * |s|) *
            (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
              ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by
            gcongr
            exact hEx s)
    (fun s _ ↦ by
      rw [hfe, hVe, mul_one]
      have e : cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
          cexp (-fadInt x (w₁ + s) (1 / 2)) -
          cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
            cexp (Li2c (-cexp (w₁ + s)) / t) =
          cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
            (cexp (-fadInt x (w₁ + s) (1 / 2)) - cexp (Li2c (-cexp (w₁ + s)) / t)) := by ring
      rw [e]
      have hB := hB2 x hx0 hx4 hcone (w₁ + s) (by
        rw [add_im, ofReal_im, add_zero, log_im, abs_of_neg hηn]; linarith)
      calc ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
            (cexp (-fadInt x (w₁ + s) (1 / 2)) - cexp (Li2c (-cexp (w₁ + s)) / t))‖
          = ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            ‖cexp (-fadInt x (w₁ + s) (1 / 2)) - cexp (Li2c (-cexp (w₁ + s)) / t)‖ :=
            norm_mul _ _
        _ ≤ ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            (C₂ * ‖t‖ * ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by gcongr
        _ = C₂ * ‖t‖ * (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by ring
        _ ≤ C * ‖t‖ * (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by gcongr
        _ = C * ‖t‖ * ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
            cexp (Li2c (-cexp (w₁ + s)) / t)‖ := by rw [norm_mul (cexp _)])
  -- assemble
  have hroot : 2 * π * t / -A2 = 2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W) := by
    simp only [A2, t]; field_simp
  rw [hroot, mul_one] at hmain
  set M' : ℂ := (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ) *
    cexp (n51_dV a w₁ / t) with hM'
  have hM : n54_s_M a W x = 1 / (2 * π * z9_b x) * M' := by
    simp only [n54_s_M, M', t]; ring
  rw [hshift, hint, hM, ← mul_sub, norm_mul, norm_mul]
  calc ‖1 / (2 * π * z9_b x)‖ * ‖(∫ s, f s) - M'‖ ≤
      ‖1 / (2 * π * z9_b x)‖ * (K * ‖t‖ * ‖M'‖) := by gcongr
    _ = K * (2 * π) * ‖x‖ * (‖1 / (2 * π * z9_b x)‖ * ‖M'‖) := by rw [hnt]; ring


/-- **v279 Theorem 313 (1)** (saddle formula of the kernel integral up to `90°`): let
`0 ≤ ε_max < 90°`, `0 < a < 1`, `W² + W = e^{−2πia}` with `Im W < 0`, `w₁ = Log W`,
`V(w) = −w²/2 − 2πiaw + Li₂(−e^w)`, `0 < δ < 90° − ε_max/2`. There are `C`, `x₁ > 0` with
`|I(a/b) − M(x)| ≤ C·|x|·|M(x)|` for all `x ≠ 0`, `|x| ≤ x₁`, `0 ≤ arg x ≤ ε_max`, where
`M(x) = (1/(2πb))·(2πt(1 + W)/(1 + 2W))^{1/2}·e^{V(w₁)/t}`; multiplied by `i·P·e^{−πia}` this is
`K = T_ker·(1 + O(|x|))`.

Scope: as v26 Theorem 7′ (`n54_s_thm7`): `I = n29_FI δ x`, the second form `I(a/b) = M(1 + O(x))`
(`K` and `T_ker` carry the same factor `i·P·e^{−πia}`); constants depending on `a`, `W`, `δ`,
`ε_max` — for each `a`, not uniformly on compact sets `[a₀, a₂]` as in the text.
[formalises: v279 Theorem 313 (1, for each a)] -/
theorem n77_p9_thm313_1 {εm : ℝ} (hεm0 : 0 ≤ εm) (hεm : εm < π / 2) {a : ℝ} {W : ℂ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ < π / 2 - εm / 2) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x → arg x ≤ εm →
      ‖n29_FI δ x (a / z9_b x) - 1 / (2 * π * z9_b x) *
          (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ) *
          cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * a * Complex.log W +
            Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ ≤
        C * ‖x‖ * ‖1 / (2 * π * z9_b x) *
          (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ) *
          cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * a * Complex.log W +
            Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  have hκ := n77_p9_kap_ge εm
  have hcos : 0 < Real.cos εm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεm⟩
  obtain ⟨C₁, x₁, hx₁, h1⟩ := n77_p9_upper hκ ha0 ha1 hW hWi
  obtain ⟨C₂, x₂, hx₂, h2⟩ := n51_dec_thm7 ha0 ha1 hW hWi hδ (by linarith)
  refine ⟨max C₁ C₂, min (min x₁ x₂) (min (1 / 4) (Real.cos εm / 2)),
    lt_min (lt_min hx₁ hx₂) (lt_min (by norm_num) (by positivity)),
    fun x hx0 hxx harg0 harg1 ↦ ?_⟩
  have hxs : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) := hxx.trans (min_le_right _ _)
  have hxx' : ‖x‖ ≤ min x₁ x₂ := hxx.trans (min_le_left _ _)
  rcases (arg_nonneg_iff.1 harg0).lt_or_eq with hxi | hxi
  · have hcone := (n77_p9_sector hεm (abs_le.2 ⟨by linarith, harg1⟩) hxs).2
    have hb : |arg (z9_b x)| = arg x / 2 := by
      rw [n54_s_arg_b hx0, abs_of_nonneg (by linarith)]
    have := h1 x hxi hcone (hxx'.trans (min_le_left _ _)) δ hδ (by rw [hb]; linarith)
    exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _)) (norm_nonneg _))
  · have hre : 0 < x.re := by
      rcases lt_trichotomy x.re 0 with h | h | h
      · have := arg_eq_pi_iff.2 ⟨h, hxi.symm⟩; linarith
      · exact absurd (Complex.ext h hxi.symm) hx0
      · exact h
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, x = r := ⟨x.re, Complex.ext (by simp) (by simp [hxi.symm])⟩
    rw [ofReal_re] at hre
    have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hre.le]
    rw [hn] at hxx' ⊢
    refine (h2 r hre (hxx'.trans (min_le_right _ _))).trans ?_
    gcongr
    exact le_max_right _ _

end MockTheta.N77
