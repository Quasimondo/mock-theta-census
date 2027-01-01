module

public import MockTheta.N77P9P384b
public import MockTheta.N53V280B
import Mathlib.Tactic

/-!
# v279 Lemma P383, part 1: the saddle for `0 < a ≤ 0.14`, and `Ṽ`

* `n77_p9_w0_small`: for `0 < a ≤ 0.14`, `r₀ ≥ 0.445`, `π − η₀ ≤ ¼`, `r₀ ≤ log φ`, hence
  `r_top = r₀ − √3(π − η₀) ≥ 0.011` and `r_bot = r₀ + √3η₀ > 5.4`
  (from `|W₀(0.14)|² ≥ 2.44`, through `cos(0.28π) ≥ 0.637` by a ball, and the monotonicity of
  `r₀`, `η₀`);
* `n77_p9_Vt`: `Ṽ(w) = −w² − 2πi(a − 1)w − π²/6 − Li₂(−e^{−w})`, holomorphic on `Re w > 0`, equal
  to `V` on `{Re w ≥ 0, 0 ≤ Im w ≤ π}` (inversion of `Li₂`, with the boundary value on the cut);
* `n77_p9_C4_V2`: `Im(Ṽ″d²) ≥ ½` and `Re(Ṽ″d²) ≤ −½` (`d = e^{i·150°}`) on the part of the
  strip right of the line through `w_top` in direction `d`; this gives the bound on `C₄`
  (`n77_p9_C4` in `N77P9Q2`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N46 MockTheta.N49 MockTheta.N52 MockTheta.N53 QSeries.Ball
  QSeries.Ball.CBall

/-! ### The saddle for `0 < a ≤ 0.14` -/

lemma n77_p9_cb_mem_real_lo {a : ℝ} {x : CBall} (h : Mem (a : ℂ) x) :
    (x.re - x.rad : ℝ) / S ≤ a := by
  have h2 := n52_cb_mem_reB h
  unfold Mem at h2
  have e : ((((a : ℂ)).re : ℝ) : ℂ) - (n52_cb_reB x).c = ((a - x.re / S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [n52_cb_reB, c]
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le] at h2
  simp only [n52_cb_reB] at h2
  rw [sub_div]; linarith [h2.1]

lemma n77_p9_cos028_ge : 637 / 1000 ≤ Real.cos (π * (7 / 25)) := by
  have hP : Mem ((π * (7 / 25) : ℝ) : ℂ) (n52_cb_mul piB (ofRat 7 25)) := by
    have := n52_cb_mem_mul mem_pi (n52_cb_mem_rat 7 (q := 25) (by norm_num))
    convert this using 2; push_cast; ring
  have hC := n77_p9_cb_mem_real_lo (n52_cb_mem_cos hP (by decide +kernel)).1
  have hd : 637 * S ≤ (1000 : ℤ) * ((n52_cb_cosB (n52_cb_mul piB (ofRat 7 25))).re -
      (n52_cb_cosB (n52_cb_mul piB (ofRat 7 25))).rad) := by decide +kernel
  have hS : (0 : ℝ) < S := by norm_num [S]
  have hd' : 637 * (S : ℝ) ≤ (1000 : ℝ) * (((n52_cb_cosB (n52_cb_mul piB (ofRat 7 25))).re : ℝ) -
      (n52_cb_cosB (n52_cb_mul piB (ofRat 7 25))).rad) := by exact_mod_cast hd
  rw [div_le_iff₀ hS] at hC
  nlinarith

/-- `|W₀(0.14)|² ≥ 2.44`. -/
lemma n77_p9_x014_ge : 244 / 100 ≤ ‖n46_W (7 / 50)‖ ^ 2 := by
  have ha : (0 : ℝ) < 7 / 50 := by norm_num
  set W := n46_W (7 / 50)
  have hlink := n77_p9_W_link (a := 7 / 50) ha (by norm_num)
  set x := ‖W‖ ^ 2
  have hx0 : 0 < x := n77_p9_x_pos hlink.1
  have hx1 : 1 ≤ x := by
    have hr := n53_vv_r0_nonneg (a := 7 / 50) ha (by norm_num)
    have : ‖W‖ = Real.exp (n46_r0 (7 / 50)) := n53_vc_norm_W (7 / 50) (h0 := ha)
      (h1 := by norm_num)
    have h1 : 1 ≤ ‖W‖ := by rw [this]; exact Real.one_le_exp hr
    simp only [x]; nlinarith
  have hux := n77_p9_ux hx0
  have heq := congrArg Complex.re (n46_W_eq (7 / 50))
  rw [n46_e_re, show 2 * π * (7 / 50 : ℝ) = π * (7 / 25) by ring] at heq
  have hre : (W ^ 2 + W).re = 2 * W.re ^ 2 + W.re - x := by
    have : x = W.re ^ 2 + W.im ^ 2 := by
      simp only [x]; rw [Complex.sq_norm, normSq_apply]; ring
    rw [this]; simp [sq]; ring
  have hWre : W.re = n77_p9_u x := by
    have := congrArg Complex.re hlink.2
    rw [n77_p9_W] at this; simpa using this.symm
  rw [hre, hWre] at heq
  have hc := n77_p9_cos028_ge
  by_contra hcon
  push Not at hcon
  set u := n77_p9_u x
  have hpoly : 2 * x ^ 2 * (2 * u ^ 2 + u - x) = x ^ 4 - x ^ 3 - 2 * x ^ 2 - x + 1 := by
    have : 2 * x ^ 2 * (2 * u ^ 2 + u - x) = (2 * u * x) ^ 2 + x * (2 * u * x) - 2 * x ^ 3 := by
      ring
    rw [this, hux]; ring
  have hge : 2 * x ^ 2 * (637 / 1000) ≤ x ^ 4 - x ^ 3 - 2 * x ^ 2 - x + 1 := by
    rw [← hpoly]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hcon.le),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hcon.le)) hx0.le,
    mul_nonneg (mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hcon.le)) (sq_nonneg x)]

/-- `π − η₀(0.14) ≤ ¼` and `r₀(0.14) ≥ 0.445`. -/
lemma n77_p9_w0_014 : π - n46_eta0 (7 / 50) ≤ 1 / 4 ∧ 0.445 ≤ n46_r0 (7 / 50) := by
  have hpi3 := Real.pi_gt_three
  have ha : (0 : ℝ) < 7 / 50 := by norm_num
  obtain ⟨hq, hW⟩ := n77_p9_W_link (a := 7 / 50) ha (by norm_num)
  have hxle := n77_p9_x_le (a := 7 / 50) le_rfl (by norm_num)
  have hxge := n77_p9_x014_ge
  set x := ‖n46_W (7 / 50)‖ ^ 2 with hxdef
  have hx0 : 0 < x := n77_p9_x_pos hq
  constructor
  · unfold n46_eta0
    rw [← hW]
    set u := n77_p9_u x
    set v := n77_p9_v x
    have hre : (n77_p9_W x).re = u := by simp [n77_p9_W, u]
    have him : (n77_p9_W x).im = v := by simp [n77_p9_W, v]
    have hv : 0 < v := Real.sqrt_pos.2 hq
    have hv2 : v ^ 2 = x - u ^ 2 := Real.sq_sqrt hq.le
    have hux := n77_p9_ux hx0
    have hu : u < 0 := by nlinarith
    rw [Complex.arg_of_re_neg_of_im_nonneg (by rw [hre]; exact hu) (by rw [him]; exact hv.le),
      neg_im, him, neg_div, Real.arcsin_neg]
    have hWn : ‖n77_p9_W x‖ ^ 2 = x := n77_p9_W_norm hq
    have hWp : 0 < ‖n77_p9_W x‖ :=
      norm_pos_iff.2 fun h ↦ by rw [h, norm_zero] at hWn; linarith
    -- `v²/x ≤ 0.0605`
    have hpoly : 9395 / 10000 * (4 * x ^ 3) ≤ (x ^ 2 + x - 1) ^ 2 := by
      set y := x - 244 / 100 with hy
      have hy0 : 0 ≤ y := by linarith
      have hxy : x = y + 244 / 100 := by linarith
      rw [hxy]
      nlinarith [sq_nonneg y, mul_nonneg hy0 (sq_nonneg y), pow_nonneg hy0 4]
    have hv2' : v ^ 2 ≤ 605 / 10000 * x := by
      have h4 : 4 * u ^ 2 * x ^ 2 = (x ^ 2 + x - 1) ^ 2 := by nlinarith
      have : 9395 / 10000 * x ≤ u ^ 2 := by
        have hx2 : 0 < 4 * x ^ 2 := by positivity
        nlinarith
      linarith
    have hs : v / ‖n77_p9_W x‖ ≤ 246 / 1000 := by
      rw [div_le_iff₀ hWp]
      nlinarith [sq_nonneg (v - 246 / 1000 * ‖n77_p9_W x‖)]
    have hsin : 246 / 1000 ≤ Real.sin (1 / 4) := by
      have := Real.sin_gt_sub_cube (x := 1 / 4) (by norm_num)
      norm_num at this ⊢; linarith
    have h1 : Real.arcsin (Real.sin (1 / 4)) = 1 / 4 :=
      Real.arcsin_sin (by linarith) (by linarith)
    have := Real.monotone_arcsin (hs.trans hsin)
    rw [h1] at this
    linarith
  · have hn : ‖n46_W (7 / 50)‖ = Real.exp (n46_r0 (7 / 50)) := n53_vc_norm_W (7 / 50)
      (h0 := ha) (h1 := by norm_num)
    have hx : x = Real.exp (2 * n46_r0 (7 / 50)) := by
      rw [hxdef, hn, ← Real.exp_nat_mul]; push_cast; ring_nf
    have he : Real.exp (0.89 : ℝ) ≤ 244 / 100 := by
      have h := Real.exp_bound' (x := 0.89) (by norm_num) (by norm_num) (n := 8) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    by_contra hc
    push Not at hc
    have : Real.exp (2 * n46_r0 (7 / 50)) < Real.exp 0.89 := Real.exp_lt_exp.2 (by linarith)
    linarith

/-- The saddle for `0 < a ≤ 0.14`. -/
lemma n77_p9_w0_small {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 7 / 50) :
    0.445 ≤ n46_r0 a ∧ n46_r0 a ≤ 0.48133 ∧ π - 1 / 4 ≤ n46_eta0 a ∧ n46_eta0 a < π ∧
      0.011 ≤ n46_r0 a - Real.sqrt 3 * (π - n46_eta0 a) ∧
      5.4 < n46_r0 a + Real.sqrt 3 * n46_eta0 a := by
  have F := n53_vc_facts h0 (by linarith)
  obtain ⟨he, hr⟩ := n77_p9_w0_014
  have hP := n46_lemmaP342_1b
  have hr' : n46_r0 (7 / 50) ≤ n46_r0 a :=
    hP.2.2.1.antitoneOn ⟨h0, by linarith⟩ ⟨by norm_num, by norm_num⟩ h1
  have he' : n46_eta0 (7 / 50) ≤ n46_eta0 a :=
    hP.2.2.2.1.antitoneOn ⟨h0, by linarith⟩ ⟨by norm_num, by norm_num⟩ h1
  have hs3 : Real.sqrt 3 ≤ 1.7321 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs3' : 1.732 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hπη : 0 ≤ π - n46_eta0 a := by linarith [F.e1]
  have hm1 : Real.sqrt 3 * (π - n46_eta0 a) ≤ 1.7321 * (1 / 4) :=
    mul_le_mul hs3 (by linarith) hπη (by norm_num)
  have hm2 : 1.732 * (π - 1 / 4) ≤ Real.sqrt 3 * n46_eta0 a :=
    mul_le_mul hs3' (by linarith) (by linarith [F.pi0]) (by positivity)
  refine ⟨by linarith, by linarith [F.r0b, F.L1], by linarith, F.e1, ?_, ?_⟩
  · linarith
  · linarith [F.pi0]

/-! ### `Ṽ` and the identity `V = Ṽ` -/

/-- `Ṽ(w) = −w² − 2πi(a − 1)w − π²/6 − Li₂(−e^{−w})`. -/
def n77_p9_Vt (a : ℝ) (w : ℂ) : ℂ :=
  -w ^ 2 - 2 * π * I * (a - 1) * w - (π : ℂ) ^ 2 / 6 - Li2c (-cexp (-w))

/-- `Ṽ′(w) = −2w − 2πi(a − 1) − log(1 + e^{−w})`. -/
def n77_p9_Vtp (a : ℝ) (w : ℂ) : ℂ :=
  -2 * w - 2 * π * I * (a - 1) - Complex.log (1 + cexp (-w))

/-- `Ṽ″(w) = −2 + e^{−w}/(1 + e^{−w})`. -/
def n77_p9_Vt2 (w : ℂ) : ℂ := -2 + cexp (-w) / (1 + cexp (-w))

lemma n77_p9_slit {w : ℂ} (hw : 0 < w.re) : 1 + cexp (-w) ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left
  have h1 : (cexp (-w)).re ≥ -‖cexp (-w)‖ := by
    have := abs_re_le_norm (cexp (-w)); linarith [neg_abs_le (cexp (-w)).re]
  have h2 : ‖cexp (-w)‖ < 1 := by
    rw [Complex.norm_exp, neg_re]; exact Real.exp_lt_one_iff.2 (by linarith)
  simp only [add_re, one_re]; linarith

lemma n77_p9_Vt_deriv (a : ℝ) {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (n77_p9_Vt a) (n77_p9_Vtp a w) w := by
  have hs := n77_p9_slit hw
  have hL : HasDerivAt (fun w ↦ Li2c (-cexp (-w))) (-Complex.log (1 + cexp (-w)) * -1) w := by
    have h := n53_vl_hasDerivAt_Li2exp hs
    exact h.comp w (hasDerivAt_neg w)
  have hq : HasDerivAt (fun w : ℂ ↦ -w ^ 2 - 2 * π * I * (a - 1) * w - (π : ℂ) ^ 2 / 6)
      (-(2 * w) - 2 * π * I * (a - 1)) w := by
    have h1 := (hasDerivAt_pow 2 w).fun_neg
    have h2 := (hasDerivAt_id' w).const_mul (2 * π * I * (a - 1))
    convert (h1.fun_sub h2).sub_const ((π : ℂ) ^ 2 / 6) using 1
    simp
  convert hq.fun_sub hL using 1
  · funext w; simp only [n77_p9_Vt]
  · unfold n77_p9_Vtp; ring

lemma n77_p9_Vtp_deriv (a : ℝ) {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (n77_p9_Vtp a) (n77_p9_Vt2 w) w := by
  have hs := n77_p9_slit hw
  have he : HasDerivAt (fun w : ℂ ↦ 1 + cexp (-w)) (cexp (-w) * -1) w :=
    ((Complex.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w)).const_add 1
  have hl := he.clog hs
  have h := (((hasDerivAt_id' w).const_mul (-2)).sub_const (2 * π * I * (a - 1))).fun_sub hl
  convert h using 1
  · funext w; simp only [n77_p9_Vtp]
  · simp only [n77_p9_Vt2]
    have : 1 + cexp (-w) ≠ 0 := slitPlane_ne_zero hs
    field_simp
    ring

/-- `V = Ṽ` on `{Re w ≥ 0, 0 ≤ Im w ≤ π}`. -/
lemma n77_p9_V_eq_Vt (a : ℝ) {w : ℂ} (hr : 0 ≤ w.re) (h0 : 0 ≤ w.im) (h1 : w.im ≤ π) :
    n53_V a w = n77_p9_Vt a w := by
  rw [n53_V_eq, n77_p9_Vt]
  rcases h1.lt_or_eq with h1 | h1
  · have hw : |w.im| < π := by rw [abs_of_nonneg h0]; exact h1
    have := n49_Li2c_reflect hw
    linear_combination this
  · obtain ⟨r, hr', rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ w = (r : ℂ) + π * I :=
      ⟨w.re, hr, by apply Complex.ext <;> simp [h1]⟩
    have h2 : -cexp (-((r : ℂ) + π * I)) = ((Real.exp (-r) : ℝ) : ℂ) := by
      rw [show -((r : ℂ) + π * I) = ((-r : ℝ) : ℂ) + π * I - 2 * π * I by
        push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, n53_vl_neg_exp_pi]
    rw [h2, n53_vl_neg_exp_pi r, n53_vl_cut_eq hr']
    linear_combination ((π : ℂ) ^ 2 / 2) * I_sq

/-! ### `C₄` -/

/-- `d = e^{i·150°} = −√3/2 + i/2`. -/
def n77_p9_dd : ℂ := ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I

lemma n77_p9_dd_sq : n77_p9_dd ^ 2 = 1 / 2 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  simp only [n77_p9_dd]
  push_cast
  linear_combination (1 / 4 : ℂ) * h3 + (1 / 4 : ℂ) * I_sq

/-- The key inequality on `C₄`: with `A = (1 + 2ζ)/(1 + ζ)`, `ζ = e^w`,
`Im(−A d²) ≥ ½` and `Re(−A d²) ≤ −½` when `Re w ≥ √3(π − Im w)`, `0 ≤ Im w ≤ π`. -/
lemma n77_p9_C4_V2 {w : ℂ} (h0 : 0 ≤ w.im) (h1 : w.im ≤ π)
    (hu : Real.sqrt 3 * (π - w.im) ≤ w.re) (hr : 0 < w.re) :
    1 / 2 ≤ (n77_p9_Vt2 w * n77_p9_dd ^ 2).im ∧ (n77_p9_Vt2 w * n77_p9_dd ^ 2).re ≤ -(1 / 2) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3p : 0 < Real.sqrt 3 := by positivity
  set R := Real.exp w.re
  set p := R * Real.cos w.im
  set q := R * Real.sin w.im
  have hR1 : 1 + w.re ≤ R := by have := Real.add_one_le_exp w.re; linarith
  have hsin0 : 0 ≤ Real.sin w.im := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  have hsinle : Real.sin w.im ≤ π - w.im := by
    rw [← Real.sin_pi_sub]; exact Real.sin_le (by linarith)
  have hcos : -1 ≤ Real.cos w.im := Real.neg_one_le_cos _
  have hRp : 0 < R := Real.exp_pos _
  have hR1' : 1 < R := by linarith
  have hpq : p ^ 2 + q ^ 2 = R ^ 2 := by
    simp only [p, q]
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  have hq0 : 0 ≤ q := by positivity
  have hpR : -R ≤ p := by
    have := mul_le_mul_of_nonneg_left hcos hRp.le
    simp only [p]; linarith
  -- `√3 q ≤ R(R − 1)`
  have hq : Real.sqrt 3 * q ≤ R * (R - 1) := by
    have h1' : Real.sqrt 3 * Real.sin w.im ≤ R - 1 := by
      have := mul_le_mul_of_nonneg_left hsinle hs3p.le
      linarith
    have := mul_le_mul_of_nonneg_left h1' hRp.le
    simp only [q]; linarith
  set K := 1 + 3 * p + 2 * (p ^ 2 + q ^ 2) with hKdef
  set N := (1 + p) ^ 2 + q ^ 2 with hNdef
  have hK : R * (R - 1) ≤ K := by simp only [K]; nlinarith
  have hKN : N ≤ K := by simp only [K, N]; nlinarith
  have hN : 0 < N := by simp only [N]; nlinarith
  have hK0 : 0 ≤ K := by linarith
  -- the formula for `Ṽ″`
  have hz : cexp w = (p : ℂ) + (q : ℂ) * I := by
    rw [← Complex.re_add_im w, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [p, q, R]; push_cast; ring
  have hne : 1 + cexp w ≠ 0 := by
    intro h
    have hre : (1 + cexp w).re = 0 := by rw [h]; rfl
    have him : (1 + cexp w).im = 0 := by rw [h]; rfl
    rw [hz] at hre him
    simp at hre him
    have : N = 0 := by simp only [N]; rw [him]; nlinarith
    linarith
  have hE : cexp w ≠ 0 := Complex.exp_ne_zero w
  have hV2 : n77_p9_Vt2 w = -((1 + 2 * cexp w) / (1 + cexp w)) := by
    have e1 : cexp (-w) / (1 + cexp (-w)) = 1 / (1 + cexp w) := by
      rw [Complex.exp_neg, div_eq_div_iff _ hne]
      · field_simp; ring
      · rw [inv_eq_one_div, one_add_div hE]
        exact div_ne_zero (by rwa [add_comm]) hE
    rw [n77_p9_Vt2, e1]
    field_simp
    ring
  have hA : (1 + 2 * cexp w) / (1 + cexp w) = ((K / N : ℝ) : ℂ) + ((q / N : ℝ) : ℂ) * I := by
    rw [div_eq_iff hne, hz]
    apply Complex.ext
    · simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, add_im, one_im,
        mul_im, re_ofNat, im_ofNat]
      field_simp
      simp only [K, N]; ring
    · simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, add_im, one_im,
        mul_im, re_ofNat, im_ofNat]
      field_simp
      simp only [K, N]; ring
  have h3q : 3 * q ≤ Real.sqrt 3 * K := by
    have := mul_le_mul_of_nonneg_left (hq.trans hK) hs3p.le
    nlinarith
  have hs15 : 1.5 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have key1 : q + N ≤ Real.sqrt 3 * K := by
    nlinarith [mul_le_mul_of_nonneg_left hs15 hK0]
  have key2 : N ≤ K + Real.sqrt 3 * q := by nlinarith [mul_nonneg hs3p.le hq0]
  have hiq : ((1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I) =
      (((1 / 2 : ℝ)) : ℂ) + ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) * I := by push_cast; ring
  set α := K / N with hαd
  set β := q / N with hβd
  have hα : K = α * N := by simp only [α]; field_simp
  have hβ : q = β * N := by simp only [β]; field_simp
  have k1 : β + 1 ≤ Real.sqrt 3 * α := by
    have : (β + 1) * N ≤ (Real.sqrt 3 * α) * N := by
      rw [show (β + 1) * N = q + N by rw [hβ]; ring,
        show Real.sqrt 3 * α * N = Real.sqrt 3 * K by rw [hα]; ring]
      exact key1
    exact le_of_mul_le_mul_right this hN
  have k2 : 1 ≤ α + Real.sqrt 3 * β := by
    have : 1 * N ≤ (α + Real.sqrt 3 * β) * N := by
      rw [show (α + Real.sqrt 3 * β) * N = K + Real.sqrt 3 * q by rw [hα, hβ]; ring, one_mul]
      exact key2
    exact le_of_mul_le_mul_right this hN
  rw [hV2, hA, n77_p9_dd_sq, hiq]
  simp only [neg_mul, neg_re, neg_im, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im,
    I_re, I_im]
  norm_num
  constructor <;> linarith

end MockTheta.N77
