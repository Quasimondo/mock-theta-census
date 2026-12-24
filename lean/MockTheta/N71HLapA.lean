module

public import MockTheta.N71HNum
public import MockTheta.MinusLaplaceB
import Mathlib.Tactic

/-!
# v212, Lemma P250 (b): the pieces of the path

The proof of Lemma P250 (b) of v212 along the path of `N71HNum` (real points `x₀ ± 0.68`), with
the Morse coordinate `u = n71_b_M.u` of Lemma P248 (b) (`ρ_G = 0.3855`, helper B), in the
variable `û = u + π/2` (`n71_h_uh`) of the soft proof (`MinusLaplaceB`):

* the primitive: `Q` with `Q′ = g(𝗌) = e^{−𝗌²/(2τ)}a(𝗌)(1 + ∫₀^{1/2} e^{−s/τ}E(û(𝗌), s) ds)` on
  the disc `|𝗌| < R` (Morera, `n71_h_exists_Q`), and `Pm(û) = e^{A₁/τ}Q(𝗌(û − π/2))`, a primitive
  of the model `𝔪` on the points of `G_i + π/2` where `|f_i| < 0.3855` (`n71_h_hasDerivAt_Pm`:
  `𝗌 ∘ u = id` and `u ∘ 𝗌 = id` there); no convexity of the `û`-region is needed;
* the rectangle `K = [π/3 − 0.68, π/3 + 0.68] × [0, 0.01]` (in `û`), which contains the near part
  of the line `Im û = t/2` and the vertical pieces (`n71_h_Kr_E`), and the bounds there;
* the far part (`n71_h_line_split`, the bound (★) of v189 with the factor `11/32`), the near part
  against the model (`n71_h_near_model`), the vertical pieces (`n71_h_u_vert`) and the segments of
  the `𝗌`-plane (`n71_h_s_seg`), copied from `MinusLaplaceB` with this data.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N71

open V211 (A1 PhiW GdW FI brW HypL w0)

/-! ### The data -/

/-- `R = (2·0.3855)^{1/2}`, the radius of the Morse disc. -/
def n71_h_R : ℝ := √(2 * 0.3855)

/-- `û(𝗌) = u(𝗌) + π/2`. -/
def n71_h_uh (s : ℂ) : ℂ := n71_b_M.u s + π / 2

/-- `𝗌₁ = 0.4^{1/2}`, `σ₁ = 𝗌₁²/2 = 0.2`. -/
def n71_h_r : ℝ := √0.4

/-- The rectangle `[π/3 − 0.68, π/3 + 0.68] × [0, 0.01]` in `û`. -/
def n71_h_Kr : Set ℂ := Icc (π / 3 - 0.68) (π / 3 + 0.68) ×ℂ Icc 0 0.01

lemma n71_h_hypL : HypL n71_h_uh n71_h_R := n71_b_hypL n71_b_M (by norm_num) le_rfl

lemma n71_h_R_gt : 0.75 < n71_h_R := by
  rw [n71_h_R, Real.lt_sqrt (by norm_num)]; norm_num

lemma n71_h_r_pos : 0 < n71_h_r := Real.sqrt_pos.2 (by norm_num)

lemma n71_h_r_sq : n71_h_r ^ 2 = 0.4 := Real.sq_sqrt (by norm_num)

lemma n71_h_r_lt : n71_h_r < 0.75 := by
  rw [n71_h_r, Real.sqrt_lt' (by norm_num)]; norm_num

lemma n71_h_r_lt_R : n71_h_r < n71_h_R := n71_h_r_lt.trans n71_h_R_gt

lemma n71_h_cb_sub : closedBall (0 : ℂ) 0.75 ⊆ ball 0 n71_h_R := closedBall_subset_ball n71_h_R_gt

lemma n71_h_Kr_iff {w : ℂ} : w ∈ n71_h_Kr ↔
    π / 3 - 0.68 ≤ w.re ∧ w.re ≤ π / 3 + 0.68 ∧ 0 ≤ w.im ∧ w.im ≤ 0.01 := by
  simp only [n71_h_Kr, mem_reProdIm, mem_Icc, and_assoc]

lemma n71_h_isCompact_Kr : IsCompact n71_h_Kr := isCompact_Icc.reProdIm isCompact_Icc

lemma n71_h_convex_Kr : Convex ℝ n71_h_Kr := by
  intro x hx y hy a b ha hb hab
  rw [n71_h_Kr_iff] at hx hy ⊢
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨y1, y2, y3, y4⟩ := hy
  simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith [mul_le_mul_of_nonneg_left x1 ha, mul_le_mul_of_nonneg_left x2 ha,
      mul_le_mul_of_nonneg_left x3 ha, mul_le_mul_of_nonneg_left x4 ha,
      mul_le_mul_of_nonneg_left y1 hb, mul_le_mul_of_nonneg_left y2 hb,
      mul_le_mul_of_nonneg_left y3 hb, mul_le_mul_of_nonneg_left y4 hb]

lemma n71_h_Kr_E {w : ℂ} (hw : w ∈ n71_h_Kr) :
    w - π / 2 ∈ n71_Gi ∧ ‖n71_fi (w - π / 2)‖ ≤ 0.3 := by
  obtain ⟨h1, h2, h3, h4⟩ := n71_h_Kr_iff.1 hw
  have e : w - π / 2 = ((w.re - π / 2 : ℝ) : ℂ) + (w.im : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [e]
  exact n71_h_E (by rw [abs_le]; constructor <;> linarith) h3 h4

lemma n71_h_Kr_GdW {w : ℂ} (hw : w ∈ n71_h_Kr) : w ∈ GdW := by
  obtain ⟨h1, h2⟩ := n71_h_Kr_E hw
  have := n71_b_GdW (n71_b_Gi_sub h1) (by linarith)
  rwa [sub_add_cancel] at this

/-- The points `π/3 + v + iy`, `|v| ≤ 0.68`, `0 ≤ y ≤ 0.01`, lie in `K`. -/
lemma n71_h_pt_Kr {v y : ℝ} (hv : |v| ≤ 0.68) (hy0 : 0 ≤ y) (hy : y ≤ 0.01) :
    w0 + v + y * I ∈ n71_h_Kr := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  rw [n71_h_Kr_iff, w0]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### Bounds -/

lemma n71_h_bounds : ∃ MA ME MΦ Ma ME2 : ℝ, 0 ≤ MA ∧ 0 ≤ ME ∧ 0 ≤ MΦ ∧ 0 ≤ Ma ∧ 0 ≤ ME2 ∧
    (∀ w ∈ n71_h_Kr, ‖V210.Aamp w‖ ≤ MA) ∧
    (∀ w ∈ n71_h_Kr, ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖V210.Econv (w, (x : ℂ))‖ ≤ ME) ∧
    (∀ w ∈ n71_h_Kr, ∀ z ∈ n71_h_Kr, ‖PhiW z - PhiW w‖ ≤ MΦ * ‖z - w‖) ∧
    (∀ s ∈ closedBall (0 : ℂ) 0.75, ‖V210.aS n71_h_uh s‖ ≤ Ma) ∧
    (∀ s ∈ closedBall (0 : ℂ) 0.75, ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      ‖V210.Econv (n71_h_uh s, (x : ℂ))‖ ≤ ME2) := by
  have hK := n71_h_isCompact_Kr
  obtain ⟨MA, hMA⟩ := hK.exists_bound_of_continuousOn (f := V210.Aamp) fun w hw ↦
    (V211.differentiableAt_Aamp' (n71_h_Kr_GdW hw).1).continuousAt.continuousWithinAt
  have hcE : ContinuousOn (fun p : ℂ × ℝ ↦ V210.Econv (p.1, (p.2 : ℂ)))
      (n71_h_Kr ×ˢ Icc 0 (1 / 2)) :=
    fun p hp ↦ (ContinuousAt.comp (g := V210.Econv)
      (f := fun p : ℂ × ℝ ↦ ((p.1, (p.2 : ℂ)) : ℂ × ℂ))
      (V210.continuousAt_Econv (V211.mem_Omega_of (n71_h_Kr_GdW hp.1)
        (by rw [Complex.norm_real, Real.norm_of_nonneg hp.2.1]; exact hp.2.2))) (by fun_prop))
      |>.continuousWithinAt
  obtain ⟨ME, hME⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hcE
  have hdP : DifferentiableOn ℂ PhiW GdW := fun w hw ↦
    (V211.differentiableAt_PhiW hw.1).differentiableWithinAt
  have hdd : ContinuousOn (deriv PhiW) n71_h_Kr :=
    ((hdP.deriv V211.isOpen_GdW).continuousOn).mono fun w hw ↦ n71_h_Kr_GdW hw
  obtain ⟨MΦ, hMΦ⟩ := hK.exists_bound_of_continuousOn hdd
  obtain ⟨Ma, hMa⟩ := (isCompact_closedBall (0 : ℂ) 0.75).exists_bound_of_continuousOn
    (f := V210.aS n71_h_uh) fun s hs ↦
      (V211.differentiableAt_aS' n71_h_hypL (n71_h_cb_sub hs)).continuousAt.continuousWithinAt
  have hcE2 : ContinuousOn (fun p : ℂ × ℝ ↦ V210.Econv (n71_h_uh p.1, (p.2 : ℂ)))
      (closedBall (0 : ℂ) 0.75 ×ˢ Icc 0 (1 / 2)) := by
    intro p hp
    have hs := n71_h_cb_sub hp.1
    have hu : ContinuousAt n71_h_uh p.1 :=
      (n71_h_hypL.diff.differentiableAt (isOpen_ball.mem_nhds hs)).continuousAt
    exact (ContinuousAt.comp (g := V210.Econv)
      (f := fun p : ℂ × ℝ ↦ ((n71_h_uh p.1, (p.2 : ℂ)) : ℂ × ℂ))
      (V210.continuousAt_Econv (V211.mem_Omega_of (n71_h_hypL.good hs)
        (by rw [Complex.norm_real, Real.norm_of_nonneg hp.2.1]; exact hp.2.2)))
      ((hu.comp continuous_fst.continuousAt).prodMk (by fun_prop))).continuousWithinAt
  obtain ⟨ME2, hME2⟩ := ((isCompact_closedBall (0 : ℂ) 0.75).prod isCompact_Icc)
    |>.exists_bound_of_continuousOn hcE2
  refine ⟨max MA 0, max ME 0, max MΦ 0, max Ma 0, max ME2 0, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun w hw ↦ (hMA w hw).trans (le_max_left _ _),
    fun w hw x hx ↦ (hME (w, x) ⟨hw, hx⟩).trans (le_max_left _ _), fun w hw z hz ↦ ?_,
    fun s hs ↦ (hMa s hs).trans (le_max_left _ _),
    fun s hs x hx ↦ (hME2 (s, x) ⟨hs, hx⟩).trans (le_max_left _ _)⟩
  exact n71_h_convex_Kr.norm_image_sub_le_of_norm_deriv_le
    (fun x hx ↦ V211.differentiableAt_PhiW (n71_h_Kr_GdW hx).1)
    (fun x hx ↦ (hMΦ x hx).trans (le_max_left _ _)) hw hz

lemma n71_h_norm_brW_le {ME : ℝ} {w : ℂ}
    (hME : ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖V210.Econv (w, (x : ℂ))‖ ≤ ME) {t σ : ℝ} (ht : 0 < t) :
    ‖brW ((t : ℂ) * (1 + σ * I)) w‖ ≤ 1 + ME := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  gcongr
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1 / 2) (C := ME)
    (f := fun x : ℝ ↦ cexp (-(x : ℂ) / ((t : ℂ) * (1 + σ * I))) * V210.Econv (w, (x : ℂ))) ?_
  · have hM0 : 0 ≤ ME := (norm_nonneg _).trans (hME 0 ⟨le_rfl, by norm_num⟩)
    refine h.trans ?_
    rw [sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  · intro x hx
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    rw [norm_mul, V210.norm_cexp_neg_div, V210.re_inv_tau ht]
    have hκ : 0 < 1 / (t * (1 + σ ^ 2)) := by positivity
    have h1 : Real.exp (-(1 / (t * (1 + σ ^ 2))) * x) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [hx.1])
    have h2 := hME x ⟨hx.1.le, hx.2⟩
    calc _ ≤ 1 * ME := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = ME := one_mul _

lemma n71_h_norm_mW_le {MA ME : ℝ} {w : ℂ} (hA : ‖V210.Aamp w‖ ≤ MA)
    (hME : ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖V210.Econv (w, (x : ℂ))‖ ≤ ME) {t σ : ℝ} (ht : 0 < t) :
    ‖V211.SaddleData.mW ((t : ℂ) * (1 + σ * I)) w‖ ≤
      MA * Real.exp ((PhiW w / ((t : ℂ) * (1 + σ * I))).re) * (1 + ME) := by
  rw [V211.SaddleData.mW, norm_mul, norm_mul, Complex.norm_exp]
  have h3 := n71_h_norm_brW_le hME ht (σ := σ)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le) h3 (norm_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans hA) (Real.exp_pos _).le)

/-- Lemma P245 (e) near the saddle, moved by `≤ t/2` off the real line. -/
lemma n71_h_re_PhiW_le {MΦ : ℝ}
    (hMΦ : ∀ w ∈ n71_h_Kr, ∀ z ∈ n71_h_Kr, ‖PhiW z - PhiW w‖ ≤ MΦ * ‖z - w‖) (hMΦ0 : 0 ≤ MΦ)
    {v : ℝ} (hv : w0 + v ∈ n71_h_Kr) {z : ℂ} (hz : z ∈ n71_h_Kr) {t σ : ℝ} (ht : 0 < t)
    (hσ : 0 ≤ σ) (hzv : ‖z - (w0 + v)‖ ≤ t / 2) :
    (PhiW z / ((t : ℂ) * (1 + σ * I))).re ≤
      (A1 / ((t : ℂ) * (1 + σ * I))).re - 3 / 8 * v ^ 2 * (1 / (t * (1 + σ ^ 2))) + MΦ / 2 := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hne : cexp (I * (((-(π / 6) + v : ℝ) : ℂ) + π / 2)) ≠ 1 := by
    rw [V211.SaddleData.real_pt_eq]
    intro h
    have := (n71_h_Kr_GdW hv).1
    rw [h, sub_self] at this
    exact slitPlane_ne_zero this rfl
  have hPa : PhiW (w0 + v) = V189.PhiI ((-(π / 6) + v : ℝ) : ℂ) := by
    rw [← V211.SaddleData.real_pt_eq, V211.PhiW_real hne]
  have e : (PhiW z / τ).re = (A1 / τ).re + ((V189.PhiI ((-(π / 6) + v : ℝ) : ℂ) - A1) / τ).re +
      ((PhiW z - PhiW (w0 + v)) / τ).re := by
    rw [← add_re, ← add_re, hPa]; congr 1; ring
  rw [e]
  have h1 := V211.re_PhiI_sub_A1 (-(π / 6) + v) ht hσ
  rw [show -(π / 6) + v + π / 6 = v by ring] at h1
  have h2 : ((PhiW z - PhiW (w0 + v)) / τ).re ≤ MΦ / 2 := by
    refine (V211.re_div_tau_le ht).trans ?_
    rw [div_le_iff₀ ht]
    have := hMΦ _ hv z hz
    nlinarith
  linarith

/-! ### The primitive -/

/-- The integrand of the `𝗌`-plane. -/
def n71_h_gS (τ s : ℂ) : ℂ := cexp (-s ^ 2 / (2 * τ)) * (V210.aS n71_h_uh s * brW τ (n71_h_uh s))

lemma n71_h_differentiableAt_gS (τ : ℂ) {s : ℂ} (hs : s ∈ ball (0 : ℂ) n71_h_R) :
    DifferentiableAt ℂ (n71_h_gS τ) s := by
  have hu := n71_h_hypL.diff.differentiableAt (isOpen_ball.mem_nhds hs)
  have hg : n71_h_uh s ∈ GdW := n71_h_hypL.good hs
  have hb := ((V211.differentiableOn_brW τ).differentiableAt
    (V211.isOpen_GdW.mem_nhds hg)).comp s hu
  exact (by fun_prop : DifferentiableAt ℂ (fun s : ℂ ↦ cexp (-s ^ 2 / (2 * τ))) s).mul
    ((V211.differentiableAt_aS' n71_h_hypL hs).mul hb)

lemma n71_h_exists_Q (τ : ℂ) :
    ∃ Q : ℂ → ℂ, ∀ z ∈ ball (0 : ℂ) n71_h_R, HasDerivAt Q (n71_h_gS τ z) z :=
  DifferentiableOn.isExactOn_ball fun _ hz ↦
    (n71_h_differentiableAt_gS τ hz).differentiableWithinAt

/-- `Pm(û) = e^{A₁/τ}Q(𝗌(û − π/2))`. -/
def n71_h_Pm (τ : ℂ) (Q : ℂ → ℂ) (w : ℂ) : ℂ := cexp (A1 / τ) * Q (n71_b_sg (w - π / 2))

lemma n71_h_Pm_uh (τ : ℂ) (Q : ℂ → ℂ) {s : ℂ} (hs : s ∈ ball (0 : ℂ) n71_h_R) :
    n71_h_Pm τ Q (n71_h_uh s) = cexp (A1 / τ) * Q s := by
  rw [n71_h_Pm, n71_h_uh, add_sub_cancel_right, n71_gp2a_sg_u n71_b_M hs]

lemma n71_h_hasDerivAt_Pm {τ : ℂ} {Q : ℂ → ℂ}
    (hQ : ∀ z ∈ ball (0 : ℂ) n71_h_R, HasDerivAt Q (n71_h_gS τ z) z)
    {w : ℂ} (hw : w - π / 2 ∈ n71_Gi) (hf : ‖n71_fi (w - π / 2)‖ < 0.3855) :
    HasDerivAt (n71_h_Pm τ Q) (V211.SaddleData.mW τ w) w := by
  set u := w - π / 2 with hu
  obtain ⟨hs, hus⟩ := n71_gp2a_u_sg n71_b_M hw hf
  set s := n71_b_sg u with hsdef
  have hsR : s ∈ ball (0 : ℂ) n71_h_R := hs
  have hsg : HasDerivAt n71_b_sg (deriv n71_b_sg u) u :=
    (n71_b_sg_diff.differentiableAt (n71_b_isOpen_Gi.mem_nhds hw)).hasDerivAt
  have hMu : HasDerivAt n71_b_M.u (deriv n71_b_M.u s) s :=
    (n71_b_M.diff.differentiableAt (isOpen_ball.mem_nhds hs)).hasDerivAt
  have hsg' : HasDerivAt n71_b_sg (deriv n71_b_sg u) (n71_b_M.u s) := by rw [hus]; exact hsg
  have hid : HasDerivAt (fun z ↦ n71_b_sg (n71_b_M.u z))
      (deriv n71_b_sg u * deriv n71_b_M.u s) s := hsg'.comp s hMu
  have hid2 : HasDerivAt (fun z ↦ n71_b_sg (n71_b_M.u z)) 1 s := by
    refine (hasDerivAt_id s).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hs] with z hz
    exact n71_gp2a_sg_u n71_b_M hz
  have hprod : deriv n71_b_sg u * deriv n71_b_M.u s = 1 := hid.unique hid2
  have h1 : HasDerivAt (fun w : ℂ ↦ w - π / 2) 1 w := (hasDerivAt_id w).sub_const _
  have h2 : HasDerivAt (fun w ↦ n71_b_sg (w - π / 2)) (deriv n71_b_sg u * 1) w := hsg.comp w h1
  have h3 : HasDerivAt (fun w ↦ Q (n71_b_sg (w - π / 2)))
      (n71_h_gS τ s * (deriv n71_b_sg u * 1)) w := (hQ s hsR).comp w h2
  have h4 := h3.const_mul (cexp (A1 / τ))
  refine h4.congr_deriv ?_
  -- the value of the derivative
  have huh : n71_h_uh s = w := by rw [n71_h_uh, hus, hu, sub_add_cancel]
  have hduh : deriv n71_h_uh s = deriv n71_b_M.u s := by
    have e : n71_h_uh = fun z ↦ n71_b_M.u z + π / 2 := rfl
    rw [e, deriv_add_const]
  have hPhi : PhiW w = A1 - s ^ 2 / 2 := by
    have h := n71_b_M.eq s hs
    rw [hus] at h
    rw [V211.PhiW, ← hu]
    unfold n71_fi at h
    linear_combination -h
  have key : cexp (A1 / τ) * n71_h_gS τ s = V211.SaddleData.mW τ w * deriv n71_b_M.u s := by
    rw [n71_h_gS, V211.SaddleData.mW, V210.aS, huh, hduh, hPhi,
      show (A1 - s ^ 2 / 2) / τ = A1 / τ + -s ^ 2 / (2 * τ) by ring, Complex.exp_add]
    ring
  rw [mul_one, ← mul_assoc, key, mul_assoc, mul_comm (deriv n71_b_M.u s), hprod, mul_one]

lemma n71_h_hasDerivAt_Pm_Kr {τ : ℂ} {Q : ℂ → ℂ}
    (hQ : ∀ z ∈ ball (0 : ℂ) n71_h_R, HasDerivAt Q (n71_h_gS τ z) z) {w : ℂ}
    (hw : w ∈ n71_h_Kr) : HasDerivAt (n71_h_Pm τ Q) (V211.SaddleData.mW τ w) w := by
  obtain ⟨h1, h2⟩ := n71_h_Kr_E hw
  exact n71_h_hasDerivAt_Pm hQ h1 (by linarith)

/-! ### The far part -/

/-- The far part: `|∫_ℝ − ∫_{x₀−d}^{x₀+d}| ≤ C_F·t^{−1}·|e^{A₁/τ}|·e^{−(11/32)d²ϰ}`. -/
lemma n71_h_line_split {d : ℝ} (hd : 0 < d) {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ √15) :
    ‖(∫ v : ℝ, FI ((t : ℂ) * (1 + σ * I)) (v + ((t / 2 : ℝ) : ℂ) * I)) -
        ∫ v in (-d)..d, FI ((t : ℂ) * (1 + σ * I))
          (((-(π / 6) + v : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖ ≤
      V211.SaddleData.CF / t * Real.exp ((A1 / ((t : ℂ) * (1 + σ * I))).re) *
        Real.exp (-(11 / 32 * d ^ 2 * (1 / (t * (1 + σ ^ 2))))) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hτ : 0 < τ.re := by simpa [τ] using ht
  set L : ℝ := t / 2
  have hL : 0 < L := by positivity
  set Mk := Real.exp (V211.K0 + 1 / 16 + 3 / 4 + 16 / 3 +
    1 / (8 * V211.kap0))
  set κ := 1 / (t * (1 + σ ^ 2))
  set H : ℝ → ℂ := fun v ↦ FI τ (v + (L : ℂ) * I)
  have hk : 0 < V211.kap0 / 2 := by norm_num [V211.kap0]
  set B0 : ℝ → ℝ := fun v ↦ 4 / t * Mk * Real.exp ((A1 / τ).re - 11 / 32 * 0 * κ) *
    Real.exp (-(V211.kap0 / 2) * v ^ 2)
  have hB0 : Integrable B0 := (integrable_exp_neg_mul_sq hk).const_mul _
  have hHi : Integrable H :=
    hB0.mono' (V211.SaddleData.continuous_FI_line hτ hL).aestronglyMeasurable
    (ae_of_all _ fun v ↦ V211.SaddleData.FI_line_le ht ht1 hσ0 hσ v le_rfl (sq_nonneg _))
  set x0 : ℝ := -(π / 6)
  set G : ℝ → ℂ := fun v ↦ H (x0 + v)
  have hG : Integrable G := hHi.comp_add_left x0
  have hHG : ∫ v, H v = ∫ v, G v := (integral_add_left_eq_self H x0).symm
  set B : ℝ → ℝ := fun v ↦ 4 / t * Mk * Real.exp ((A1 / τ).re - 11 / 32 * d ^ 2 * κ) *
    Real.exp (-(V211.kap0 / 2) * (x0 + v) ^ 2)
  have hBi : Integrable B :=
    ((integrable_exp_neg_mul_sq hk).comp_add_left x0).const_mul _
  have hT := V210.tail_bound (G := G) (a := d) hG hBi (fun v ↦ by positivity) fun v hv ↦ by
    have hc : d ^ 2 ≤ (x0 + v + π / 6) ^ 2 := by
      rw [show x0 + v + π / 6 = v by simp only [x0]; ring]
      rcases hv with hv | hv
      · nlinarith
      · nlinarith
    exact V211.SaddleData.FI_line_le ht ht1 hσ0 hσ (x0 + v) (sq_nonneg _) hc
  have hIB : ∫ v, B v = 4 / t * Mk * Real.exp ((A1 / τ).re - 11 / 32 * d ^ 2 * κ) *
      √(π / (V211.kap0 / 2)) := by
    simp only [B]
    rw [integral_const_mul]
    congr 1
    rw [integral_add_left_eq_self (fun v ↦ Real.exp (-(V211.kap0 / 2) * v ^ 2)) x0,
      integral_gaussian]
  rw [hHG]
  refine hT.trans (le_of_eq ?_)
  rw [hIB, V211.SaddleData.CF, show (A1 / τ).re - 11 / 32 * d ^ 2 * κ =
    (A1 / τ).re + -(11 / 32 * d ^ 2 * κ) by ring, Real.exp_add]
  ring

end MockTheta.N71
