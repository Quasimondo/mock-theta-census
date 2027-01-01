module

public import MockTheta.N77P9T313d
import Mathlib.Tactic

/-!
# Corollary 147, analytic pieces: `a_c < 0.11`, and the size of the kernel terms

* `n77_p9_Rk011`: `R_k(0.11) < 0`, hence `a_c < 0.11` (`n77_p9_ac_lt`): with `s = 1 − a`,
  `R_g′ = 2πη₀`, `η₀′ = −2π·g(|W₀|²)` with `g(x) = (x² − x + 3)/(2(2x² − x + 2)) ≥ 0.7` for
  `x ≤ 0.45`, and `|W₀(s)|² < 0.45` on `[0.89, 1)` (from `Re(W² + W) = cos 2πs ≥ √2/2` and
  `|W₀| ≤ 1`), so `η₀(s) ≥ 1.4π(1 − s)` and `R_g(0.89) ≤ π²/60 − 1.4π²·0.11² < 0`;
* `n77_p9_rk_le`: `r_k(a, ε) ≤ sin ε₀·R_k(a₁)` for `a ≥ a₁`, `ε ≥ ε₀`;
* `n77_p9_K_le`: `|i·P·e^{−πia}·I(a/b)| ≤ A·|x|^{−1/2}·e^{r_k(a, ε)/(2π|x|)}` from Theorem 313 (1);
* `n77_p9_exp_gev`: `A·|x|^{−1/2}·e^{−c/|x|} ≤ A(1 + 2/c)·K!·(|t|/(πc))ᴷ` for every `K`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N51
  MockTheta.N53 MockTheta.N54 MockTheta.N76 MockTheta.V189 QSeries.Analytic QSeries.Modular

/-- `|W₀(s)|² < 0.45` for `0.89 ≤ s < 1`. -/
lemma n77_p9_Wsq_small {s : ℝ} (h0 : 89 / 100 ≤ s) (h1 : s < 1) : ‖n46_W s‖ ^ 2 < 45 / 100 := by
  have hpi := Real.pi_pos
  have hs0 : 0 < s := by linarith
  set W := n46_W s
  set x := ‖W‖ ^ 2 with hx
  have hW0 : W ≠ 0 := n46_W_ne hs0 h1
  have hn : 0 < ‖W‖ := norm_pos_iff.2 hW0
  have hx0 : 0 < x := by positivity
  -- `|W| ≤ 1`
  have hr : n46_r0 s ≤ 0 := by
    have h := (n46_lemmaP342_1b).2.2.1
    rcases (show (1 : ℝ) / 2 ≤ s by linarith).lt_or_eq with hlt | heq
    · have := h ⟨by norm_num, by norm_num⟩ ⟨hs0, h1⟩ hlt
      rw [(n46_lemmaP342_1b).2.2.2.2.2.2.2.2.1] at this; linarith
    · rw [← heq, (n46_lemmaP342_1b).2.2.2.2.2.2.2.2.1]
  have hW1 : ‖W‖ ≤ 1 := by
    have : Real.log ‖W‖ ≤ 0 := hr
    exact (Real.log_nonpos_iff hn.le).1 this
  have hx1 : x ≤ 1 := by rw [hx]; nlinarith [norm_nonneg W]
  -- `Re W = (1/x − 1 − x)/2`
  have hmul : ‖W‖ * ‖1 + W‖ = 1 := n46_norm_W_mul s
  have h1W : ‖1 + W‖ ^ 2 = 1 + 2 * W.re + x := by
    rw [hx, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add]; ring
  have hu : x * (1 + 2 * W.re + x) = 1 := by
    rw [← h1W, hx, ← mul_pow, hmul, one_pow]
  -- `Re(W² + W) = cos 2πs`
  have hq : 2 * W.re ^ 2 + W.re - x = Real.cos (2 * π * s) := by
    have hWe := n46_W_eq s
    have hre := congrArg Complex.re hWe
    have hx' : x = W.re ^ 2 + W.im ^ 2 := by
      rw [hx, Complex.sq_norm, normSq_apply]; ring
    rw [show -(2 * (π : ℂ) * (s : ℂ) * I) = ((-(2 * π * s) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I] at hre
    simp only [add_re, pow_two, mul_re] at hre
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre
    simp only [ofReal_re, I_re, I_im, ofReal_im, mul_zero, sub_zero, zero_mul,
      Real.cos_neg] at hre
    rw [hx']; linarith
  -- `cos 2πs ≥ √2/2 > 0.7`
  have hcos : 7 / 10 < Real.cos (2 * π * s) := by
    have e : Real.cos (2 * π * s) = Real.cos (2 * π * (1 - s)) := by
      rw [show 2 * π * (1 - s) = -(2 * π * s) + 2 * π by ring, Real.cos_add_two_pi,
        Real.cos_neg]
    rw [e]
    have hle : Real.cos (π / 4) ≤ Real.cos (2 * π * (1 - s)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by linarith) (by nlinarith)
    rw [Real.cos_pi_div_four] at hle
    have h2 : (7 / 5 : ℝ) < Real.sqrt 2 := by
      rw [show (7 / 5 : ℝ) = Real.sqrt ((7 / 5) ^ 2) by rw [Real.sqrt_sq]; norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  by_contra hcon
  push Not at hcon
  have hul : W.re ≤ 3862 / 10000 := by nlinarith
  have hug : -(1 / 2) ≤ W.re := by nlinarith
  nlinarith

/-- `η₀′(s) ≤ −1.4π` on `[0.89, 1)`. -/
lemma n77_p9_eta_deriv {s : ℝ} (h0 : 89 / 100 ≤ s) (h1 : s < 1) :
    -(2 * π) * (3 / 2 * ‖n46_W s‖⁻¹ ^ 2 + ‖n46_W s‖ ^ 2 / 2 - 1 / 2) / ‖1 + 2 * n46_W s‖ ^ 2 ≤
      -(14 / 10 * π) := by
  have hpi := Real.pi_pos
  have hs0 : 0 < s := by linarith
  set W := n46_W s
  set x := ‖W‖ ^ 2 with hx
  have hW0 : W ≠ 0 := n46_W_ne hs0 h1
  have hn : 0 < ‖W‖ := norm_pos_iff.2 hW0
  have hx0 : 0 < x := by positivity
  have hxs := n77_p9_Wsq_small h0 h1
  have hmul : ‖W‖ * ‖1 + W‖ = 1 := n46_norm_W_mul s
  have h1W : ‖1 + W‖ ^ 2 = 1 + 2 * W.re + x := by
    rw [hx, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add]; ring
  have hu : x * (1 + 2 * W.re + x) = 1 := by
    rw [← h1W, hx, ← mul_pow, hmul, one_pow]
  have h2W : ‖1 + 2 * W‖ ^ 2 = 1 + 4 * W.re + 4 * x := by
    rw [hx, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add, mul_re, mul_im]; norm_num; ring
  have hD : 0 < ‖1 + 2 * W‖ ^ 2 := by
    have := (n46_lemmaP342_1b.1 s).1
    have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
    nlinarith
  have hinv : ‖W‖⁻¹ ^ 2 = 1 / x := by rw [hx, inv_pow, one_div]
  rw [hinv, div_le_iff₀ hD]
  -- `x·(3/(2x) + x/2 − 1/2) ≥ 0.7·x·|1 + 2W|²`
  have key : 7 / 10 * (1 + 4 * W.re + 4 * x) ≤ 3 / 2 * (1 / x) + x / 2 - 1 / 2 := by
    have e1 : 1 + 4 * W.re + 4 * x = 2 / x - 1 + 2 * x := by
      field_simp; nlinarith
    rw [e1]
    have : 0 ≤ 1 / 10 + 2 / 10 * x - 9 / 10 * x ^ 2 := by nlinarith
    have e2 : 3 / 2 * (1 / x) + x / 2 - 1 / 2 - 7 / 10 * (2 / x - 1 + 2 * x) =
        (1 / 10 + 2 / 10 * x - 9 / 10 * x ^ 2) / x := by field_simp; ring
    have : 0 ≤ (1 / 10 + 2 / 10 * x - 9 / 10 * x ^ 2) / x := div_nonneg this hx0.le
    linarith
  rw [h2W]
  nlinarith

/-- **`R_g(0.89) < 0`**. -/
theorem n77_p9_Rg089 : n77_p9_Rg (89 / 100) < 0 := by
  have hpi := Real.pi_pos
  have hd : ∀ s ∈ Ioo (89 / 100) 1, HasDerivAt n46_eta0
      (-(2 * π) * (3 / 2 * ‖n46_W s‖⁻¹ ^ 2 + ‖n46_W s‖ ^ 2 / 2 - 1 / 2) /
        ‖1 + 2 * n46_W s‖ ^ 2) s :=
    fun s hs ↦ ((n46_lemmaP342_1b).2.1 s (by linarith [hs.1]) hs.2).2.2.1
  have hdc : ∀ s ∈ Ico (89 / 100) 1, HasDerivAt n46_eta0
      (-(2 * π) * (3 / 2 * ‖n46_W s‖⁻¹ ^ 2 + ‖n46_W s‖ ^ 2 / 2 - 1 / 2) /
        ‖1 + 2 * n46_W s‖ ^ 2) s :=
    fun s hs ↦ ((n46_lemmaP342_1b).2.1 s (by linarith [hs.1]) hs.2).2.2.1
  -- `ψ(s) = η₀(s) − 1.4π(1 − s)` is antitone on `[s₀, 1)`
  set ψ : ℝ → ℝ := fun s ↦ n46_eta0 s - 14 / 10 * π * (1 - s) with hψ
  have hψd : ∀ s ∈ Ico (89 / 100) 1, HasDerivAt ψ
      (-(2 * π) * (3 / 2 * ‖n46_W s‖⁻¹ ^ 2 + ‖n46_W s‖ ^ 2 / 2 - 1 / 2) /
        ‖1 + 2 * n46_W s‖ ^ 2 + 14 / 10 * π) s := fun s hs ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ 14 / 10 * π * (1 - s)) (-(14 / 10 * π)) s := by
      simpa using ((hasDerivAt_id s).const_sub 1).const_mul (14 / 10 * π)
    exact ((hdc s hs).sub h2).congr_deriv (by ring)
  have hψa : AntitoneOn ψ (Ico (89 / 100) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico _ _)
      (fun s hs ↦ (hψd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hψd s (Ioo_subset_Ico_self (by rwa [interior_Ico] at hs))).differentiableAt
        |>.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ico] at hs
    rw [(hψd s (Ioo_subset_Ico_self hs)).deriv]
    have := n77_p9_eta_deriv hs.1.le hs.2
    linarith
  have hψlim : Tendsto ψ (𝓝[<] 1) (𝓝 0) := by
    have h1 := (n46_lemmaP342_1b).2.2.2.2.2.2.2.1
    have h2 : Tendsto (fun s : ℝ ↦ 14 / 10 * π * (1 - s)) (𝓝[<] 1) (𝓝 0) := by
      have : Tendsto (fun s : ℝ ↦ 14 / 10 * π * (1 - s)) (𝓝 1) (𝓝 (14 / 10 * π * (1 - 1))) :=
        (continuous_const.mul (continuous_const.sub continuous_id)).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    simpa using h1.sub h2
  have hη : ∀ s ∈ Ico (89 / 100) 1, 14 / 10 * π * (1 - s) ≤ n46_eta0 s := by
    intro s hs
    have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), ψ t ≤ ψ s := by
      filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
      exact hψa hs ⟨by linarith [hs.1, ht.1], ht.2⟩ ht.1.le
    have := le_of_tendsto hψlim hev
    simp only [ψ] at this; linarith
  -- `χ(s) = R_g(s) + 1.4π²(1 − s)²` is monotone on `[s₀, 1)`
  set χ : ℝ → ℝ := fun s ↦ n77_p9_Rg s + 14 / 10 * π ^ 2 * (1 - s) ^ 2 with hχ
  have hχd : ∀ s ∈ Ico (89 / 100) 1, HasDerivAt χ
      (2 * π * n46_eta0 s - 28 / 10 * π ^ 2 * (1 - s)) s := fun s hs ↦ by
    have hg := n77_p9_hasDerivAt_Rg (a := s) (by linarith [hs.1]) hs.2
    have h2 : HasDerivAt (fun s : ℝ ↦ 14 / 10 * π ^ 2 * (1 - s) ^ 2)
        (-(28 / 10 * π ^ 2 * (1 - s))) s := by
      have h := (((hasDerivAt_id' s).const_sub 1).pow 2).const_mul (14 / 10 * π ^ 2)
      refine h.congr_deriv ?_; push_cast; ring
    exact (hg.add h2).congr_deriv (by ring)
  have hχm : MonotoneOn χ (Ico (89 / 100) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun s hs ↦ (hχd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hχd s (Ioo_subset_Ico_self (by rwa [interior_Ico] at hs))).differentiableAt
        |>.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ico] at hs
    rw [(hχd s (Ioo_subset_Ico_self hs)).deriv]
    have := hη s (Ioo_subset_Ico_self hs)
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 * π by positivity)
    nlinarith
  have hχlim : Tendsto χ (𝓝[<] 1) (𝓝 (π ^ 2 / 60)) := by
    have h1 := n77_p9_Rg_lim1
    have h2 : Tendsto (fun s : ℝ ↦ 14 / 10 * π ^ 2 * (1 - s) ^ 2) (𝓝[<] 1) (𝓝 0) := by
      have : Tendsto (fun s : ℝ ↦ 14 / 10 * π ^ 2 * (1 - s) ^ 2) (𝓝 1)
          (𝓝 (14 / 10 * π ^ 2 * (1 - 1) ^ 2)) :=
        (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    simpa using h1.add h2
  have hs0m : (89 / 100 : ℝ) ∈ Ico (89 / 100) 1 := ⟨le_rfl, by norm_num⟩
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), χ (89 / 100) ≤ χ t := by
    filter_upwards [Ioo_mem_nhdsLT (show (89 / 100 : ℝ) < 1 by norm_num)] with t ht
    exact hχm hs0m ⟨ht.1.le, ht.2⟩ ht.1.le
  have := ge_of_tendsto hχlim hev
  simp only [χ] at this
  nlinarith [Real.pi_gt_three]

/-- **`R_k(0.11) < 0`**. -/
theorem n77_p9_Rk011 : n77_p9_Rk (11 / 100) < 0 := by
  rw [n77_p9_Rk_eq (by norm_num) (by norm_num)]
  have : (1 : ℝ) - 11 / 100 = 89 / 100 := by norm_num
  rw [this]; exact n77_p9_Rg089

/-- `r_k(a, ε) ≤ sin ε₀·R_k(a₁)` for `a₁ ≤ a < 1`, `ε₀ ≤ ε ≤ 90°`, when `R_k(a₁) < 0`. -/
lemma n77_p9_rk_le {a1 a ε0 ε : ℝ} (h0 : 0 < a1) (h1 : a1 ≤ a) (ha : a < 1)
    (hR : n77_p9_Rk a1 < 0) (hε0 : 0 ≤ ε0) (hε : ε0 ≤ ε) (hε1 : ε ≤ π / 2) :
    n77_p9_rk a ε ≤ Real.sin ε0 * n77_p9_Rk a1 := by
  have hpi := Real.pi_pos
  have hRa : n77_p9_Rk a ≤ n77_p9_Rk a1 :=
    n77_p9_Rk_strictAntiOn.antitoneOn ⟨h0, by linarith⟩ ⟨by linarith, ha⟩ h1
  have hVol : 0 ≤ n53_Vol a := (n53_vv_Vol_pos (by linarith) ha).le
  have hc : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hε1⟩
  have hs : Real.sin ε0 ≤ Real.sin ε :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hε1 hε
  have hs0 : 0 ≤ Real.sin ε0 := Real.sin_nonneg_of_nonneg_of_le_pi hε0 (by linarith)
  unfold n77_p9_rk
  have h1' : Real.sin ε * n77_p9_Rk a ≤ Real.sin ε * n77_p9_Rk a1 :=
    mul_le_mul_of_nonneg_left hRa (hs0.trans hs)
  have h2' : Real.sin ε * n77_p9_Rk a1 ≤ Real.sin ε0 * n77_p9_Rk a1 :=
    mul_le_mul_of_nonpos_right hs hR.le
  nlinarith [mul_nonneg hc hVol]

/-- The size of the kernel term: if `|I(a/b) − M| ≤ C|x||M|`, then
`|i·P·e^{−πia}·I(a/b)| ≤ e^{π/12}(1 + C)·√2/√|x|·e^{r_k(a, ε)/(2π|x|)}`. -/
lemma n77_p9_K_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {x : ℂ} (hx0 : x ≠ 0)
    (hxi : 0 < x.im) (hxr : 0 < x.re) (hx4 : ‖x‖ ≤ 1 / 4) {δ C : ℝ} (hC : 0 ≤ C)
    (hI : ‖n29_FI δ x (a / z9_b x) - n54_s_M a (n46_W1 a) x‖ ≤
      C * ‖x‖ * ‖n54_s_M a (n46_W1 a) x‖) :
    ‖I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x (a / z9_b x)‖ ≤
      Real.exp (π / 12) * (1 + C) * 2 / Real.sqrt 2 / Real.sqrt ‖x‖ *
        Real.exp (n77_p9_rk a (arg x) / (2 * π * ‖x‖)) := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hb := n29_b_ne hxr
  have hbn : ‖z9_b x‖ ^ 2 = ‖x‖ := by rw [← norm_pow, n29_b_sq hxr]
  have hbn0 : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
  have hbs : ‖z9_b x‖ = Real.sqrt ‖x‖ := by rw [← hbn, Real.sqrt_sq hbn0.le]
  set M := n54_s_M a (n46_W1 a) x
  set V := n51_dV a (Complex.log (n46_W1 a))
  have hFI : ‖n29_FI δ x (a / z9_b x)‖ ≤ (1 + C) * ‖M‖ := by
    have h1 : ‖n29_FI δ x (a / z9_b x)‖ ≤ ‖M‖ + ‖n29_FI δ x (a / z9_b x) - M‖ := by
      have := norm_add_le M (n29_FI δ x (a / z9_b x) - M)
      rwa [add_sub_cancel] at this
    have : C * ‖x‖ * ‖M‖ ≤ C * ‖M‖ := by
      have := norm_nonneg M
      have : ‖x‖ ≤ 1 := by linarith
      have : C * ‖x‖ ≤ C := by nlinarith
      nlinarith
    linarith
  have hM := n77_p9_M_le a hxr
  have hP : ‖n33_P x‖ = Real.exp (π * x.im / 3) *
      Real.exp (π * x.im / (24 * ‖x‖ ^ 2)) / (Real.sqrt 2 * ‖z9_b x‖) := by
    rw [n33_P, norm_div, norm_mul, norm_qOf, norm_qOf, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    congr 3
    · simp; ring
    · rw [one_div, Complex.inv_im, Complex.normSq_eq_norm_sq, norm_mul]
      simp
      field_simp
      ring
  have hea : ‖cexp (-(π * I * a))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hE13 : Real.exp (π * x.im / 3) ≤ Real.exp (π / 12) := by
    have : x.im ≤ ‖x‖ := (le_abs_self _).trans (abs_im_le_norm x)
    exact Real.exp_le_exp.2 (by nlinarith)
  have hVe : ‖cexp (V / (-2 * π * I * x))‖ =
      Real.exp ((x.im * V.re - x.re * V.im) / (2 * π * ‖x‖ ^ 2)) := by
    rw [Complex.norm_exp, n54_s_re_div V hx0]
  -- the exponent is `r_k/(2π|x|)`
  have hVim : V.im = n53_Vol a := by
    have e : V = n53_Va a (n53_w1 a) := rfl
    rw [e, n77_p9_Va_w1_im ha0 ha1]
  have hRk : n77_p9_Rk a = V.re + π ^ 2 / 12 := rfl
  have hsin : x.im = ‖x‖ * Real.sin (arg x) := by
    rw [Complex.sin_arg]; field_simp
  have hcos : x.re = ‖x‖ * Real.cos (arg x) := by
    rw [Complex.cos_arg hx0]; field_simp
  have hexp : π * x.im / (24 * ‖x‖ ^ 2) + (x.im * V.re - x.re * V.im) / (2 * π * ‖x‖ ^ 2) =
      n77_p9_rk a (arg x) / (2 * π * ‖x‖) := by
    unfold n77_p9_rk
    rw [hRk, ← hVim, hsin, hcos]
    field_simp
    ring
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, hea, one_mul, mul_one, hP]
  set E2 := Real.exp (π * x.im / (24 * ‖x‖ ^ 2))
  set E3 := ‖cexp (V / (-2 * π * I * x))‖
  have hE : E2 * E3 = Real.exp (n77_p9_rk a (arg x) / (2 * π * ‖x‖)) := by
    rw [hVe]; simp only [E2]; rw [← Real.exp_add, hexp]
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hs : 0 < Real.sqrt ‖x‖ := Real.sqrt_pos.2 hn
  have hE20 : 0 ≤ E2 := (Real.exp_pos _).le
  calc Real.exp (π * x.im / 3) * E2 / (Real.sqrt 2 * ‖z9_b x‖) * ‖n29_FI δ x (a / z9_b x)‖
      ≤ Real.exp (π / 12) * E2 / (Real.sqrt 2 * ‖z9_b x‖) * ((1 + C) * (2 * E3)) := by
        gcongr
        exact hFI.trans (mul_le_mul_of_nonneg_left hM (by linarith))
    _ = Real.exp (π / 12) * (1 + C) * 2 / Real.sqrt 2 / Real.sqrt ‖x‖ * (E2 * E3) := by
        rw [hbs]; field_simp
    _ = _ := by rw [hE]

/-- `A·|x|^{−1/2}·e^{−c/|x|} ≤ A(1 + 2/c)·K!·((2π|x|)/(πc))ᴷ`. -/
lemma n77_p9_exp_gev {A c y : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hy : 0 < y) (K : ℕ) :
    A / Real.sqrt y * Real.exp (-(c / y)) ≤
      A * (1 + 2 / c) * K ! * (1 / (π * c) * (2 * π * y)) ^ K := by
  have hpi := Real.pi_pos
  set Y := 1 / y with hY
  have hY0 : 0 < Y := by positivity
  clear_value Y
  have h1 : 1 / Real.sqrt y = Real.sqrt Y := by rw [hY, Real.sqrt_div' 1 hy.le]; simp
  have h2 := n77_p9_sqrt_exp hc hY0.le
  have h3 : Real.exp (-(c / 2 * Y)) ≤ K ! * (2 * y / c) ^ K := by
    have hp := Real.pow_div_factorial_le_exp (c / 2 * Y) (by positivity) K
    have hK : (0 : ℝ) < K ! := by positivity
    have hz : 0 < (c / 2 * Y) ^ K := by positivity
    have e : 2 * y / c = 1 / (c / 2 * Y) := by rw [hY]; field_simp
    rw [e, one_div_pow, Real.exp_neg, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (Real.exp_pos _) hz]
    rw [div_le_iff₀ hK] at hp
    linarith
  have e2 : 1 / (π * c) * (2 * π * y) = 2 * y / c := by field_simp
  rw [e2, div_eq_mul_one_div A, h1, show c / y = c * Y by rw [hY]; ring]
  calc A * Real.sqrt Y * Real.exp (-(c * Y)) = A * (Real.sqrt Y * Real.exp (-(c * Y))) := by
        ring
    _ ≤ A * ((1 + 2 / c) * Real.exp (-(c / 2 * Y))) := by gcongr
    _ ≤ A * ((1 + 2 / c) * (K ! * (2 * y / c) ^ K)) := by gcongr
    _ = _ := by ring

end MockTheta.N77
