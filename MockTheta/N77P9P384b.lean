module

public import MockTheta.N77P9P384a
public import MockTheta.N77P9P384
import Mathlib.Tactic

/-!
# v279 Lemma P384: the endpoint `60°`, the window, and the whole lemma

* `n77_p9_cos028`: `cos(0.28π) ≤ 0.6378` (a ball);
* `n77_p9_W_link`: `W₀(a) = W(x)` with `x = |W₀(a)|²`; `n77_p9_x_le`: `x ≤ 2559575/2²⁰` for
  `a ≥ 0.14`;
* `n77_p9_line_deriv`: `d/ds Im(e^{−iπ/3}D(r₀ + s + iη₀)) = f(x, e^s)`;
* `n77_p9_g_pos`, `n77_p9_g_neg`: `f(x, e^s) ≥ min(s, 1/64)/70` for `s ≥ 0` and
  `f(x, e^s) ≤ −min(−s, 1/64)/70` for `s ≤ 0`;
* `n77_p9_P384_60`: the bound at `60°` with `c₀ = 1/8960`; `n77_p9_lemmaP384`: the whole lemma
  with `c₀ = 1/12000` on `[60°, 90°]`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N52 MockTheta.N53 QSeries.Ball QSeries.Ball.CBall

/-! ### The value `x(0.14)` -/

lemma n77_p9_cos028 : Real.cos (π * (7 / 25)) ≤ 6378 / 10000 := by
  have hP : Mem ((π * (7 / 25) : ℝ) : ℂ) (n52_cb_mul piB (ofRat 7 25)) := by
    have := n52_cb_mem_mul mem_pi (n52_cb_mem_rat 7 (q := 25) (by norm_num))
    convert this using 2; push_cast; ring
  have hC := n77_p9_cb_mem_real_up (n52_cb_mem_cos hP (by decide +kernel)).1
  have hd : (10000 : ℤ) * ((n52_cb_cosB (n52_cb_mul piB (ofRat 7 25))).re +
      (n52_cb_cosB (n52_cb_mul piB (ofRat 7 25))).rad) ≤ 6378 * S := by decide +kernel
  have hS : (0 : ℝ) < S := by norm_num [S]
  have hd' : (10000 : ℝ) * (((n52_cb_cosB (n52_cb_mul piB (ofRat 7 25))).re : ℝ) +
      (n52_cb_cosB (n52_cb_mul piB (ofRat 7 25))).rad) ≤ 6378 * S := by exact_mod_cast hd
  rw [le_div_iff₀ hS] at hC
  by_contra hn
  push Not at hn
  nlinarith

/-- `W₀(a) = W(x)` for `x = |W₀(a)|²`. -/
lemma n77_p9_W_link {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    0 < ‖n46_W a‖ ^ 2 - n77_p9_u (‖n46_W a‖ ^ 2) ^ 2 ∧
      n77_p9_W (‖n46_W a‖ ^ 2) = n46_W a := by
  set W := n46_W a
  have hq := n46_W_im_pos h0 h1
  have hm := n46_norm_W_mul a
  have hx : ‖W‖ ^ 2 = W.re ^ 2 + W.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; ring
  have h1x : ‖1 + W‖ ^ 2 = 1 + 2 * W.re + ‖W‖ ^ 2 := by
    rw [hx, Complex.sq_norm, normSq_apply]; simp; ring
  have hx0 : 0 < ‖W‖ ^ 2 := by rw [hx]; positivity
  have hrel : ‖W‖ ^ 2 * (1 + 2 * W.re + ‖W‖ ^ 2) = 1 := by
    rw [← h1x, ← mul_pow, hm]; norm_num
  have hu : n77_p9_u (‖W‖ ^ 2) = W.re := by
    simp only [n77_p9_u]; rw [inv_eq_of_mul_eq_one_right hrel]; ring
  have hv2 : ‖W‖ ^ 2 - n77_p9_u (‖W‖ ^ 2) ^ 2 = W.im ^ 2 := by rw [hu, hx]; ring
  refine ⟨by rw [hv2]; positivity, ?_⟩
  have hv : n77_p9_v (‖W‖ ^ 2) = W.im := by
    rw [n77_p9_v, hv2, Real.sqrt_sq hq.le]
  rw [n77_p9_W, hu, hv]; exact (Complex.re_add_im W)

/-- `|W₀(a)|² ≤ 2559575/2²⁰` for `0.14 ≤ a < 1`. -/
lemma n77_p9_x_le {a : ℝ} (h0 : 7 / 50 ≤ a) (h1 : a < 1) :
    ‖n46_W a‖ ^ 2 ≤ 2559575 / 1048576 := by
  have ha : (0 : ℝ) < 7 / 50 := by norm_num
  have hmono : ‖n46_W a‖ ^ 2 ≤ ‖n46_W (7 / 50)‖ ^ 2 := by
    have hA := n46_lemmaP342_1b.2.2.1
    have hr : n46_r0 a ≤ n46_r0 (7 / 50) :=
      hA.antitoneOn ⟨ha, by norm_num⟩ ⟨by linarith, h1⟩ h0
    rw [n53_vc_norm_W a (h0 := by linarith) (h1 := h1),
      n53_vc_norm_W (7 / 50) (h0 := ha) (h1 := by norm_num), ← Real.exp_nat_mul,
      ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  refine hmono.trans ?_
  set W := n46_W (7 / 50)
  have hlink := n77_p9_W_link (a := 7 / 50) ha (by norm_num)
  set x := ‖W‖ ^ 2
  have hx0 : 0 < x := n77_p9_x_pos hlink.1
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
  have hc := n77_p9_cos028
  by_contra hcon
  push Not at hcon
  set u := n77_p9_u x
  -- `2x²(2u² + u − x) = x⁴ − x³ − 2x² − x + 1`
  have hpoly : 2 * x ^ 2 * (2 * u ^ 2 + u - x) = x ^ 4 - x ^ 3 - 2 * x ^ 2 - x + 1 := by
    have : 2 * x ^ 2 * (2 * u ^ 2 + u - x) = (2 * u * x) ^ 2 + x * (2 * u * x) - 2 * x ^ 3 := by
      ring
    rw [this, hux]; ring
  have hle : x ^ 4 - x ^ 3 - 2 * x ^ 2 - x + 1 ≤ 2 * x ^ 2 * (6378 / 10000) := by
    rw [← hpoly]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  set y := x - 2559575 / 1048576 with hy
  have hy0 : 0 < y := by linarith
  have hxy : x = y + 2559575 / 1048576 := by linarith
  rw [hxy] at hle
  nlinarith [pow_pos hy0 2, pow_pos hy0 3, pow_pos hy0 4]

/-! ### The derivative along the line -/

lemma n77_p9_e60 : cexp (-((π / 3 : ℝ) * I)) = 1 / 2 - (Real.sqrt 3 / 2 : ℝ) * I := by
  rw [show -((π / 3 : ℝ) * I) = ((-(π / 3) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

/-- `d/ds Im(e^{−iπ/3}(V(r₀ + s + iη₀) − V(w₀))) = f(x, e^s)` with `x = |W₀|²`. -/
theorem n77_p9_line_deriv {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (cexp (-((π / 3 : ℝ) * I)) *
        (n53_V a (n53_vc_vt (n46_r0 a + s) (n46_eta0 a)) - n53_V a (n53_w0 a))).im)
      (n77_p9_f (‖n46_W a‖ ^ 2) (Real.exp s)) s := by
  set r0 := n46_r0 a
  set η := n46_eta0 a
  set W := n46_W a
  have hη0 : 0 < η := n53_vv_eta0_pos h0 h1
  have hWi := n46_W_im_pos h0 h1
  have hηπ : η < π := Complex.arg_lt_pi_iff.2 (Or.inr hWi.ne')
  have hexp : ∀ s : ℝ, cexp (n53_vc_vt s η) = ((Real.exp (s - r0) : ℝ) : ℂ) * W := by
    intro s
    rw [show W = cexp (n53_vc_vt r0 η) by rw [n53_vc_vt_w0]; exact (n53_exp_w0 h0 h1).symm,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; simp only [n53_vc_vt]; push_cast; ring
  have hl : HasDerivAt (fun s : ℝ ↦ n53_vc_vt (r0 + s) η) 1 s := by
    have := (((hasDerivAt_id s).const_add r0).ofReal_comp).add_const ((η : ℂ) * I)
    unfold n53_vc_vt; convert this using 1; simp
  have hV := (n53_vl_hasDerivAt_V a (n53_vc_slit (r := r0 + s) hη0 hηπ)).comp s hl
  have hd := n46_hasDerivAt_im ((hV.sub_const (n53_V a (n53_w0 a))).const_mul
    (cexp (-((π / 3 : ℝ) * I))))
  refine hd.congr_deriv ?_
  have eVp : ∀ w : ℂ, (-w - 2 * π * I * (a - 1) - Complex.log (1 + cexp w)) = n53_vc_Vp a w :=
    fun w ↦ rfl
  have him60 : ∀ Z : ℂ, (cexp (-((π / 3 : ℝ) * I)) * Z).im =
      1 / 2 * Z.im - Real.sqrt 3 / 2 * Z.re := by
    intro Z; rw [n77_p9_e60]; simp [mul_im]; ring
  have hVim : ∀ w : ℂ, (n53_vc_Vp a w).im = -w.im - 2 * π * (a - 1) - arg (1 + cexp w) := by
    intro w; simp [n53_vc_Vp, log_im, mul_im]
  have hVp0 := n53_vc_Vp_w0 h0 h1
  rw [← n53_vc_vt_w0] at hVp0
  have hre0 := congrArg Complex.re hVp0
  have him0 := congrArg Complex.im hVp0
  have hw0e : cexp (n53_vc_vt r0 η) = W := by rw [hexp]; simp
  rw [n53_vc_Vp_re, n53_vc_vt_re, hw0e, zero_re] at hre0
  rw [hVim, n53_vc_vt_im, hw0e, zero_im] at him0
  rw [mul_one, eVp, him60, n53_vc_Vp_re, hVim, n53_vc_vt_re, n53_vc_vt_im, hexp,
    add_sub_cancel_left]
  have hlink : n77_p9_W (‖W‖ ^ 2) = W := (n77_p9_W_link h0 h1).2
  simp only [n77_p9_f, hlink, Real.log_exp]
  have hre0' : -r0 - Real.log ‖1 + W‖ = 0 := hre0
  have him0' : -η - 2 * π * (a - 1) - (1 + W).arg = 0 := him0
  linear_combination (1 / 2 : ℝ) * him0' - (Real.sqrt 3 / 2) * hre0'

/-! ### The bounds on `g(s) = f(x, e^s)` -/

section bounds

variable {x : ℝ}

lemma n77_p9_W_im_pos (hq : 0 < x - n77_p9_u x ^ 2) : 0 < (n77_p9_W x).im := by
  simp [n77_p9_W, n77_p9_v, Real.sqrt_pos.2 hq]

lemma n77_p9_N_pos (hq : 0 < x - n77_p9_u x ^ 2) {l : ℝ} (hl : 0 < l) :
    0 < ‖1 + (l : ℂ) * n77_p9_W x‖ := by
  have him : (1 + (l : ℂ) * n77_p9_W x).im = l * (n77_p9_W x).im := by simp
  refine norm_pos_iff.2 fun h ↦ ?_
  rw [h, zero_im] at him
  nlinarith [mul_pos hl (n77_p9_W_im_pos hq)]

lemma n77_p9_W_norm (hq : 0 < x - n77_p9_u x ^ 2) : ‖n77_p9_W x‖ ^ 2 = x := by
  rw [Complex.sq_norm, normSq_apply]
  simp only [n77_p9_W, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, add_im, mul_im]
  have := Real.sq_sqrt hq.le
  simp only [n77_p9_v]; nlinarith

lemma n77_p9_N_le (hq : 0 < x - n77_p9_u x ^ 2) (hx : x ≤ 4) {l : ℝ} (hl : 0 ≤ l) :
    ‖1 + (l : ℂ) * n77_p9_W x‖ ^ 2 ≤ (1 + 2 * l) ^ 2 := by
  have hW : ‖n77_p9_W x‖ ≤ 2 := by
    have := n77_p9_W_norm hq
    nlinarith [norm_nonneg (n77_p9_W x)]
  have : ‖1 + (l : ℂ) * n77_p9_W x‖ ≤ 1 + 2 * l := by
    calc ‖1 + (l : ℂ) * n77_p9_W x‖ ≤ 1 + l * ‖n77_p9_W x‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
      _ ≤ 1 + 2 * l := by nlinarith
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

/-- `h(λ) ≥ h(1) + h′(1)(λ − 1)`. -/
lemma n77_p9_h_tan (hx : 0 ≤ x) (l : ℝ) :
    n77_p9_h x 1 + (4 * x + (3 * n77_p9_u x - n77_p9_v x / Real.sqrt 3)) * (l - 1) ≤
      n77_p9_h x l := by
  have : n77_p9_h x l - (n77_p9_h x 1 + (4 * x + (3 * n77_p9_u x - n77_p9_v x / Real.sqrt 3)) *
      (l - 1)) = 2 * x * (l - 1) ^ 2 := by simp only [n77_p9_h]; ring
  nlinarith [mul_nonneg hx (sq_nonneg (l - 1))]

/-- The derivative of `g(s) = f(x, e^s)`. -/
lemma n77_p9_g_deriv (hq : 0 < x - n77_p9_u x ^ 2) (s : ℝ) :
    HasDerivAt (fun s ↦ n77_p9_f x (Real.exp s))
      (Real.sqrt 3 / 2 * n77_p9_h x (Real.exp s) /
        ‖1 + ((Real.exp s : ℝ) : ℂ) * n77_p9_W x‖ ^ 2) s := by
  have he := Real.exp_pos s
  have := (n77_p9_f_deriv hq he).comp s (Real.hasDerivAt_exp s)
  refine this.congr_deriv ?_
  have hN := n77_p9_N_pos hq he
  field_simp

end bounds


/-- For `s ≥ 0`: `g(s) ≥ min(s, 1/64)/70`. -/
theorem n77_p9_g_pos {x : ℝ} (hq : 0 < x - n77_p9_u x ^ 2) (hx : x ≤ 4) {s : ℝ} (hs : 0 ≤ s) :
    min s (1 / 64) / 70 ≤ n77_p9_f x (Real.exp s) := by
  have hx0 := n77_p9_x_pos hq
  set g := fun s ↦ n77_p9_f x (Real.exp s)
  set g' := fun s ↦ Real.sqrt 3 / 2 * n77_p9_h x (Real.exp s) /
    ‖1 + ((Real.exp s : ℝ) : ℂ) * n77_p9_W x‖ ^ 2
  have hd : ∀ s, HasDerivAt g (g' s) s := n77_p9_g_deriv hq
  have hg0 : g 0 = 0 := by simp [g, n77_p9_f]
  have hs3 : (17 : ℝ) / 10 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  -- `g′ ≥ 1/70 ⋅ (λ ≤ 2)`, `g′ ≥ 0` on `[0, ∞)`
  have hlow : ∀ t, 0 ≤ t → 0 ≤ g' t ∧ (Real.exp t ≤ 2 → 1 / 70 ≤ g' t) := by
    intro t ht
    set l := Real.exp t
    have hl1 : 1 ≤ l := Real.one_le_exp ht
    have hh : l / 2 ≤ n77_p9_h x l := by
      have := n77_p9_h_tan hx0.le l
      have := n77_p9_h1 hq
      have := n77_p9_hd1 hq
      nlinarith
    have hN := n77_p9_N_le hq hx (l := l) (by linarith)
    have hN0 := n77_p9_N_pos hq (l := l) (by linarith)
    have hN0' : 0 < ‖1 + (l : ℂ) * n77_p9_W x‖ ^ 2 := by positivity
    refine ⟨by simp only [g']; apply div_nonneg _ hN0'.le; nlinarith, fun h2 ↦ ?_⟩
    simp only [g']
    rw [le_div_iff₀ hN0']
    nlinarith
  rcases le_total s (1 / 64) with h | h
  · rw [min_eq_left h]
    -- `g − t/70` is monotone on `[0, 1/64]`
    have hm : MonotoneOn (fun t ↦ g t - t / 70) (Icc 0 (1 / 64)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun t _ ↦ ((hd t).sub ((hasDerivAt_id t).div_const 70)).continuousAt.continuousWithinAt)
        (fun t _ ↦ ((hd t).sub ((hasDerivAt_id t).div_const 70)).hasDerivWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      have := (hlow t ht.1.le).2 (by
        have : Real.exp t ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.2 (by linarith [ht.2, Real.log_two_gt_d9])
        rwa [Real.exp_log two_pos] at this)
      linarith
    have := hm ⟨le_rfl, by norm_num⟩ ⟨hs, h⟩ hs
    simp only [hg0] at this; simp only [g] at this ⊢; linarith
  · rw [min_eq_right h]
    have hm0 : MonotoneOn (fun t ↦ g t - t / 70) (Icc 0 (1 / 64)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun t _ ↦ ((hd t).sub ((hasDerivAt_id t).div_const 70)).continuousAt.continuousWithinAt)
        (fun t _ ↦ ((hd t).sub ((hasDerivAt_id t).div_const 70)).hasDerivWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      have := (hlow t ht.1.le).2 (by
        have : Real.exp t ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.2 (by linarith [ht.2, Real.log_two_gt_d9])
        rwa [Real.exp_log two_pos] at this)
      linarith
    have h1 := hm0 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (0 : ℝ) ≤ 1 / 64)
    simp only [hg0] at h1
    have hm : MonotoneOn g (Ici (1 / 64)) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hd t).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici] at ht
          exact (hlow t (by linarith [mem_Ioi.1 ht])).1)
    have h2 := hm (show (1 / 64 : ℝ) ∈ Ici (1 / 64) from le_rfl) (mem_Ici.2 h) h
    simp only [g] at h1 h2 ⊢; linarith

/-- For `s ≤ 0` and `x ≤ 2559575/2²⁰`: `g(s) ≤ −min(−s, 1/64)/70`. -/
theorem n77_p9_g_neg {x : ℝ} (hq : 0 < x - n77_p9_u x ^ 2) (hx : x ≤ 2559575 / 1048576)
    {s : ℝ} (hs : s ≤ 0) : n77_p9_f x (Real.exp s) ≤ -(min (-s) (1 / 64) / 70) := by
  have hx0 := n77_p9_x_pos hq
  have hx4 : x ≤ 4 := by linarith
  set g := fun s ↦ n77_p9_f x (Real.exp s)
  set g' := fun s ↦ Real.sqrt 3 / 2 * n77_p9_h x (Real.exp s) /
    ‖1 + ((Real.exp s : ℝ) : ℂ) * n77_p9_W x‖ ^ 2
  have hd : ∀ s, HasDerivAt g (g' s) s := n77_p9_g_deriv hq
  have hg0 : g 0 = 0 := by simp [g, n77_p9_f]
  have hs3 : (17 : ℝ) / 10 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs3' : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  -- near `0`: `g′ ≥ 1/70` on `[−1/64, 0]`
  have hnear : ∀ t ∈ Icc (-(1 / 64) : ℝ) 0, 1 / 70 ≤ g' t := by
    intro t ht
    set l := Real.exp t
    have hl0 : 0 < l := Real.exp_pos t
    have hl1 : l ≤ 1 := Real.exp_le_one_iff.2 ht.2
    have hl2 : 1 - 1 / 64 ≤ l := by
      have := Real.add_one_le_exp t; linarith [ht.1]
    have hh : 1 / 4 ≤ n77_p9_h x l := by
      have := n77_p9_h_tan hx0.le l
      have := n77_p9_h1 hq
      have := n77_p9_hd1 hq
      have := n77_p9_hd1_le hq (by linarith)
      nlinarith
    have hN := n77_p9_N_le hq hx4 (l := l) hl0.le
    have hN0 := n77_p9_N_pos hq hl0
    have hN0' : 0 < ‖1 + (l : ℂ) * n77_p9_W x‖ ^ 2 := by positivity
    simp only [g']
    rw [le_div_iff₀ hN0']
    nlinarith
  have hmn : MonotoneOn (fun t ↦ g t - t / 70) (Icc (-(1 / 64)) 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ ↦ ((hd t).sub ((hasDerivAt_id t).div_const 70)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hd t).sub ((hasDerivAt_id t).div_const 70)).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have := hnear t ⟨ht.1.le, ht.2.le⟩
    linarith
  have hclose : ∀ t ∈ Icc (-(1 / 64) : ℝ) 0, g t ≤ t / 70 := by
    intro t ht
    have := hmn ht ⟨by norm_num, le_rfl⟩ ht.2
    simp only [hg0] at this; linarith
  -- far: `g ≤ √3 s/4 + π/2` for `s ≤ 0`
  have hfar : ∀ t ≤ (0 : ℝ), g t ≤ Real.sqrt 3 / 4 * t + π / 2 := by
    intro t ht
    set l := Real.exp t
    have hl0 : 0 < l := Real.exp_pos t
    have hl1 : l ≤ 1 := Real.exp_le_one_iff.2 ht
    have hrel : ‖n77_p9_W x‖ ^ 2 * ‖1 + n77_p9_W x‖ ^ 2 = 1 := by
      have hW := n77_p9_W_norm hq
      rw [hW, Complex.sq_norm, normSq_apply]
      simp only [add_re, one_re, add_im, one_im, zero_add]
      have hre : (n77_p9_W x).re = n77_p9_u x := by simp [n77_p9_W]
      have him : (n77_p9_W x).im ^ 2 = x - n77_p9_u x ^ 2 := by
        simp [n77_p9_W, n77_p9_v, Real.sq_sqrt hq.le]
      rw [hre]
      have hux := n77_p9_ux hx0
      nlinarith [him]
    have hB := n77_p9_norm_le hrel hl0.le hl1
    have hN0 := n77_p9_N_pos hq hl0
    have hN1 := n77_p9_N_pos hq (l := 1) one_pos
    simp only [Complex.ofReal_one, one_mul] at hN1
    have hlog := Real.log_le_log (by positivity) hB
    rw [Real.log_mul hl0.ne' (by positivity), Real.log_pow, Real.log_pow] at hlog
    have ha1 := Complex.arg_le_pi (1 + (l : ℂ) * n77_p9_W x)
    have ha2 : 0 ≤ arg (1 + n77_p9_W x) := by
      rw [Complex.arg_nonneg_iff]
      have := n77_p9_W_im_pos hq
      simp; linarith
    have ha3 : 0 ≤ arg (1 + (l : ℂ) * n77_p9_W x) := by
      rw [Complex.arg_nonneg_iff]
      have := mul_pos hl0 (n77_p9_W_im_pos hq)
      simp; linarith
    have ha4 := Complex.arg_le_pi (1 + n77_p9_W x)
    simp only [g, n77_p9_f]
    rw [Real.log_exp] at hlog ⊢
    push_cast at hlog
    nlinarith
  -- the middle range by the extreme value theorem
  have hmid : ∀ t ∈ Icc (-6 : ℝ) (-(1 / 64)), g t ≤ -(1 / 4480) := by
    obtain ⟨c, hc, hmax⟩ := (isCompact_Icc (a := (-6 : ℝ)) (b := -(1 / 64))).exists_isMaxOn
      (nonempty_Icc.2 (by norm_num))
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    intro t ht
    refine (hmax ht).trans ?_
    rcases eq_or_lt_of_le hc.1 with h6 | h6
    · rw [← h6]
      have := hfar (-6) (by norm_num)
      have := Real.pi_lt_d2
      linarith
    rcases eq_or_lt_of_le hc.2 with hδ | hδ
    · rw [hδ]
      have := hclose (-(1 / 64)) ⟨le_rfl, by norm_num⟩
      linarith
    · -- interior maximum: `g′(c) = 0`, so `h(e^c) = 0`
      have hloc : IsLocalMax g c :=
        hmax.isLocalMax (Icc_mem_nhds h6 hδ)
      have hz := hloc.hasDerivAt_eq_zero (hd c)
      have hN0 := n77_p9_N_pos hq (Real.exp_pos c)
      have hh : n77_p9_h x (Real.exp c) = 0 := by
        simp only [g'] at hz
        rcases div_eq_zero_iff.1 hz with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exfalso; have : 0 < Real.sqrt 3 / 2 := by positivity
            linarith
          · exact h
        · exfalso; have : 0 < ‖1 + ((Real.exp c : ℝ) : ℂ) * n77_p9_W x‖ ^ 2 := by positivity
          linarith
      rcases n77_p9_key hq hx (Real.exp_pos c)
          (Real.exp_le_one_iff.2 (by linarith)) with h | h
      · rw [hh] at h; exact absurd h (lt_irrefl 0)
      · simp only [g]; linarith
  -- assemble
  rcases le_total (-(1 / 64)) s with h | h
  · rw [min_eq_left (by linarith)]
    have := hclose s ⟨h, hs⟩
    simp only [g] at this; linarith
  · rw [min_eq_right (by linarith)]
    rcases le_total (-6) s with h6 | h6
    · have := hmid s ⟨h6, h⟩
      simp only [g] at this; linarith
    · have hf := hfar s (by linarith)
      have hpi := Real.pi_lt_d2
      simp only [g] at hf ⊢
      nlinarith

/-! ### Integration -/

/-- One side of the integration step. -/
lemma n77_p9_int1 {Φ g : ℝ → ℝ} (hd : ∀ s, HasDerivAt Φ (g s) s) (h0 : Φ 0 = 0) {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hpos : ∀ s, 0 ≤ s → m * min s δ ≤ g s) {s : ℝ}
    (hs : 0 ≤ s) : m * δ / 2 * min (s ^ 2) s ≤ Φ s := by
  have hA : MonotoneOn (fun t ↦ Φ t - m * t ^ 2 / 2) (Icc 0 δ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ ↦ ((hd t).sub (((hasDerivAt_pow 2 t).const_mul m).div_const 2)).continuousAt
        |>.continuousWithinAt)
      (fun t _ ↦ ((hd t).sub (((hasDerivAt_pow 2 t).const_mul m).div_const 2)).hasDerivWithinAt)
      ?_
    intro t ht
    rw [interior_Icc] at ht
    have := hpos t ht.1.le
    rw [min_eq_left ht.2.le] at this
    push_cast; nlinarith
  have hB : MonotoneOn (fun t ↦ Φ t - m * δ * t) (Ici δ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun t _ ↦ ((hd t).sub ((hasDerivAt_id t).const_mul (m * δ))).continuousAt
        |>.continuousWithinAt)
      (fun t _ ↦ ((hd t).sub ((hasDerivAt_id t).const_mul (m * δ))).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    have := hpos t (by linarith [mem_Ioi.1 ht])
    rw [min_eq_right (mem_Ioi.1 ht).le] at this
    linarith
  rcases le_total s δ with h | h
  · have := hA ⟨le_rfl, hδ.le⟩ ⟨hs, h⟩ hs
    simp only [h0] at this
    have hmin : min (s ^ 2) s ≤ s ^ 2 := min_le_left _ _
    have e1 := mul_le_mul_of_nonneg_left hmin (by positivity : (0 : ℝ) ≤ m * δ / 2)
    have e2 : m * δ / 2 * s ^ 2 ≤ m / 2 * s ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg s)
    linarith
  · have h1 := hA ⟨le_rfl, hδ.le⟩ ⟨hδ.le, le_rfl⟩ hδ.le
    simp only [h0] at h1
    have h2 := hB (mem_Ici.2 le_rfl) (mem_Ici.2 h) h
    have hmin : min (s ^ 2) s ≤ s := min_le_right _ _
    have : m * δ / 2 * min (s ^ 2) s ≤ m * δ / 2 * s :=
      mul_le_mul_of_nonneg_left hmin (by positivity)
    simp only at h2
    nlinarith [mul_nonneg (mul_pos hm hδ).le (sub_nonneg.2 h)]

/-- **v279 Lemma P384 at `ε = 60°`**: for `0.14 ≤ a < 1` and every real `r`,
`Im(e^{−iπ/3}D(r + iη₀)) ≥ min(|w − w₀|², |w − w₀|)/8960`. -/
theorem n77_p9_P384_60 {a : ℝ} (h0 : 7 / 50 ≤ a) (h1 : a < 1) (r : ℝ) :
    1 / 8960 * min (‖n53_vc_vt r (n46_eta0 a) - n53_w0 a‖ ^ 2)
        ‖n53_vc_vt r (n46_eta0 a) - n53_w0 a‖ ≤
      (cexp (-((π / 3 : ℝ) * I)) *
        (n53_V a (n53_vc_vt r (n46_eta0 a)) - n53_V a (n53_w0 a))).im := by
  have ha0 : 0 < a := by linarith
  have hd : ‖n53_vc_vt r (n46_eta0 a) - n53_w0 a‖ = |r - n46_r0 a| := by
    rw [← n53_vc_vt_w0, n53_vc_vt, n53_vc_vt,
      show (r : ℂ) + (n46_eta0 a : ℂ) * I - ((n46_r0 a : ℂ) + (n46_eta0 a : ℂ) * I) =
        ((r - n46_r0 a : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
  rw [hd]
  obtain ⟨hq, -⟩ := n77_p9_W_link ha0 h1
  have hx := n77_p9_x_le h0 h1
  set x := ‖n46_W a‖ ^ 2
  set Φ : ℝ → ℝ := fun s ↦ (cexp (-((π / 3 : ℝ) * I)) *
    (n53_V a (n53_vc_vt (n46_r0 a + s) (n46_eta0 a)) - n53_V a (n53_w0 a))).im
  have hΦd : ∀ s, HasDerivAt Φ (n77_p9_f x (Real.exp s)) s := n77_p9_line_deriv ha0 h1
  have hΦ0 : Φ 0 = 0 := by simp [Φ, n53_vc_vt_w0]
  have key : ∀ σ, 1 / 8960 * min (σ ^ 2) |σ| ≤ Φ σ := by
    intro σ
    rcases le_total 0 σ with hσ | hσ
    · rw [abs_of_nonneg hσ]
      have := n77_p9_int1 hΦd hΦ0 (m := 1 / 70) (δ := 1 / 64) (by norm_num) (by norm_num)
        (by norm_num) (fun s hs ↦ by
          have := n77_p9_g_pos hq (by linarith) hs; linarith) hσ
      convert this using 1; norm_num
    · rw [abs_of_nonpos hσ]
      have hΨd : ∀ s, HasDerivAt (fun s ↦ Φ (-s)) (-n77_p9_f x (Real.exp (-s))) s := by
        intro s
        have := (hΦd (-s)).comp s (hasDerivAt_neg s)
        exact (this.congr_deriv (by ring :
          n77_p9_f x (Real.exp (-s)) * -1 = -n77_p9_f x (Real.exp (-s))) :)
      have := n77_p9_int1 hΨd (by simp [hΦ0]) (m := 1 / 70) (δ := 1 / 64) (by norm_num)
        (by norm_num) (by norm_num) (fun s hs ↦ by
          have := n77_p9_g_neg hq hx (s := -s) (by linarith)
          rw [neg_neg] at this; linarith) (s := -σ) (by linarith)
      simp only [neg_neg] at this
      convert this using 2; · norm_num
      · rw [neg_sq]
  have := key (r - n46_r0 a)
  simp only [Φ, add_sub_cancel] at this
  rw [← sq_abs] at this
  simpa [sq_abs] using this

/-! ### The window `[60°, 90°]` -/

lemma n77_p9_rot_im (θ : ℝ) (D : ℂ) :
    (cexp (-((θ : ℂ) * I)) * D).im = Real.cos θ * D.im - Real.sin θ * D.re := by
  rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  simp only [mul_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, I_re, I_im, Complex.ofReal_neg,
    neg_re, neg_im]
  ring

/-- **v279 Lemma P384.** For every `a ∈ [0.14, 1)`, every `ε ∈ [60°, 90°]` and every
`w = r + iη₀(a)` on the horizontal line `H_a` through the growing saddle,
`Im(e^{−iε}D(w)) ≥ c₀·min(|w − w₀|², |w − w₀|)` with `c₀ = 1/12000`.

Scope: `D(w) = n53_V a w − n53_V a w₀`, `w₀ = n53_w0 a`, `H_a = {n53_vc_vt r η₀}`, angles in
radians (`π/3 ≤ ε ≤ π/2`); `a < 1` (the text includes `a = 1`, where `n46_W` is not the
continued root). The constant is explicit (`1/4` at `90°`, `1/8960` at `60°`; the text's
`c₀ = 0.2388` is the optimal one). Proof differs from the text at `60°`: in place of the roots
`λ₁ < λ_*` and the monotonicity of `f₆₀(λ₁(a))`, seven ball-arithmetic certificates
(`N77P9CBT1`–`N77P9CBT7`) show `h₆₀ > 0` or `f₆₀ ≤ −1/200` on `x ∈ [1/2, 2.441]`,
`λ ∈ [1/6, 1]`, with `x = |W₀(a)|² ≤ 2.441` for `a ≥ 0.14` from a ball of `cos(0.28π)`; an
interior maximum of `f₆₀` on `s ∈ [−6, −1/64]` has `h₆₀ = 0`. The window step is the explicit
decomposition `e^{−iε} = 2cos ε·e^{−iπ/3} + 2sin(ε − π/3)·e^{−iπ/2}` (in place of v269 Lemma
P364 (a)).
[formalises: v279 Lemma P384] -/
theorem n77_p9_lemmaP384 {a : ℝ} (h0 : 7 / 50 ≤ a) (h1 : a < 1) {ε : ℝ} (hε1 : π / 3 ≤ ε)
    (hε2 : ε ≤ π / 2) (r : ℝ) :
    1 / 12000 * min (‖n53_vc_vt r (n46_eta0 a) - n53_w0 a‖ ^ 2)
        ‖n53_vc_vt r (n46_eta0 a) - n53_w0 a‖ ≤
      (cexp (-((ε : ℂ) * I)) *
        (n53_V a (n53_vc_vt r (n46_eta0 a)) - n53_V a (n53_w0 a))).im := by
  have h60 := n77_p9_P384_60 h0 h1 r
  have h90 := n77_p9_lemmaP384_90 (by linarith) h1 r
  set D := n53_V a (n53_vc_vt r (n46_eta0 a)) - n53_V a (n53_w0 a)
  set M := min (‖n53_vc_vt r (n46_eta0 a) - n53_w0 a‖ ^ 2)
    ‖n53_vc_vt r (n46_eta0 a) - n53_w0 a‖
  have hM : 0 ≤ M := le_min (by positivity) (norm_nonneg _)
  rw [n77_p9_rot_im, Real.cos_pi_div_three, Real.sin_pi_div_three] at h60
  rw [n77_p9_rot_im, Real.cos_pi_div_two, Real.sin_pi_div_two] at h90
  rw [n77_p9_rot_im]
  have hpi := Real.pi_pos
  have hc : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hε2⟩
  have hb : 0 ≤ Real.sin (ε - π / 3) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsub := Real.sin_sub ε (π / 3)
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three] at hsub
  have hs : Real.sin (π / 3) ≤ Real.sin ε :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hε2 hε1
  rw [Real.sin_pi_div_three] at hs
  have hs3 : (3 : ℝ) / 2 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs3' : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  -- `Im_ε = α·Im₆₀ + β·Im₉₀`
  have hdec : Real.cos ε * D.im - Real.sin ε * D.re =
      2 * Real.cos ε * (1 / 2 * D.im - Real.sqrt 3 / 2 * D.re) +
        2 * Real.sin (ε - π / 3) * (0 * D.im - 1 * D.re) := by
    rw [hsub]; ring
  rw [hdec]
  have e1 := mul_le_mul_of_nonneg_left h60 (by positivity : (0 : ℝ) ≤ 2 * Real.cos ε)
  have e2 := mul_le_mul_of_nonneg_left h90 (by positivity : (0 : ℝ) ≤ 2 * Real.sin (ε - π / 3))
  have hab : 3 / 4 ≤ 2 * Real.cos ε + 2 * Real.sin (ε - π / 3) := by
    rw [hsub]; nlinarith
  have e3 : 2 * Real.sin (ε - π / 3) * (1 / 8960 * M) ≤ 2 * Real.sin (ε - π / 3) * (1 / 4 * M) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  nlinarith

end MockTheta.N77
