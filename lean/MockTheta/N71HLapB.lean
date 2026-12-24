module

public import MockTheta.N71HLapA
import Mathlib.Tactic

/-!
# v212, Lemma P250 (b): the near part, the vertical pieces, the `𝗌`-plane and the assembly

`n71_h_laplace`: for `0 < t ≤ 1/50`, `0 ≤ σ ≤ √15`,
`g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}[∫₀^{0.2} e^{−σ/τ}σ^{−1/2}𝔟_i(σ) dσ + ε]`,
`|ε| ≤ C·t^{−1}·e^{−0.158ϰ}`, with `𝔟_i = n71_e_bM n71_b_M` (the function of Lemma P250 (a)).
The path (in `û = u + π/2`): the line `Im û = t/2`; its part `|Re û − π/3| ≥ 0.68` is small
(`n71_h_line_split`, gain `(11/32)·0.68² = 0.15895`); on the near part the integrand is the model
`𝔪` up to `O(e^{−ϰ/4})`; the integral of `𝔪` is `Pm(π/3 + 0.68 + it/2) − Pm(π/3 − 0.68 + it/2)`;
two vertical pieces down to `π/3 ± 0.68 = û(𝗌^±)` (gain `(3/8)·0.68² = 0.1734`); in the
`𝗌`-plane the segments `[𝗌₁, 𝗌⁺]`, `[−𝗌₁, 𝗌⁻]` (gain `0.316/2 = 0.158`, `N71HNum`) and the
segment `[−𝗌₁, 𝗌₁]`, `𝗌₁ = 0.4^{1/2}`, where `V211.piece_eqL` gives the main term with the rest
`O(e^{−0.2ϰ})`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N71

open V211 (A1 PhiW GdW FI brW HypL w0)

lemma n71_h_real_Kr {v : ℝ} (hv : |v| ≤ 0.68) : w0 + (v : ℂ) ∈ n71_h_Kr := by
  have h := n71_h_pt_Kr hv (le_refl 0) (by norm_num)
  simpa using h

/-! ### The near part and the model -/

lemma n71_h_near_model {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 0.68) {t σ : ℝ} (ht : 0 < t)
    (ht0 : t ≤ 1 / 50) (hσ0 : 0 ≤ σ) (hσ : σ ≤ √15) {MA MΦ : ℝ}
    (hMA : ∀ w ∈ n71_h_Kr, ‖V210.Aamp w‖ ≤ MA)
    (hMΦ : ∀ w ∈ n71_h_Kr, ∀ z ∈ n71_h_Kr, ‖PhiW z - PhiW w‖ ≤ MΦ * ‖z - w‖)
    (hMΦ0 : 0 ≤ MΦ) {Pm : ℂ → ℂ}
    (hPm : ∀ z ∈ n71_h_Kr, HasDerivAt Pm (V211.SaddleData.mW ((t : ℂ) * (1 + σ * I)) z) z) :
    ‖(∫ v in (-d)..d, FI ((t : ℂ) * (1 + σ * I))
          (((-(π / 6) + v : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I)) -
        cexp (-(π / 4 : ℂ) * I) * (Pm (w0 + d + ((t / 2 : ℝ) : ℂ) * I) -
          Pm (w0 - d + ((t / 2 : ℝ) : ℂ) * I))‖ ≤
      2 * d * (MA * Real.exp ((A1 / ((t : ℂ) * (1 + σ * I))).re + MΦ / 2) *
        (V211.CT * Real.exp (-(1 / (t * (1 + σ ^ 2))) / 4))) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hτ : 0 < τ.re := by simpa [τ] using ht
  have ht1 : t ≤ 1 / 2 := by linarith
  have hσ2 : σ ^ 2 ≤ 15 := by
    have := pow_le_pow_left₀ hσ0 hσ 2; rwa [Real.sq_sqrt (by norm_num)] at this
  set L : ℝ := t / 2
  set ŵ : ℝ → ℂ := fun v ↦ w0 + v + (L : ℂ) * I
  have hŵ : ∀ v ∈ [[-d, d]], ŵ v ∈ n71_h_Kr := fun v hv ↦ by
    rw [uIcc_of_le (by linarith)] at hv
    exact n71_h_pt_Kr ((abs_le.2 hv).trans hd1) (by positivity) (by simp only [L]; linarith)
  have hu : ∀ v : ℝ, (((-(π / 6) + v : ℝ) : ℂ) + (L : ℂ) * I) + π / 2 = ŵ v := fun v ↦ by
    simp only [ŵ]; rw [w0]; push_cast; ring
  have hdm : ∀ v ∈ [[-d, d]], HasDerivAt (fun v : ℝ ↦ Pm (ŵ v))
      (V211.SaddleData.mW τ (ŵ v)) v := by
    intro v hv
    have hmem : (v : ℂ) + (w0 + (L : ℂ) * I) ∈ n71_h_Kr := by
      rw [show (v : ℂ) + (w0 + (L : ℂ) * I) = ŵ v by simp only [ŵ]; ring]; exact hŵ v hv
    have h := ((hPm _ hmem).comp_add_const (v : ℂ) (w0 + (L : ℂ) * I)).comp_ofReal
    have e : (fun x : ℝ ↦ Pm ((x : ℂ) + (w0 + (L : ℂ) * I))) = fun x ↦ Pm (ŵ x) :=
      funext fun x ↦ by simp only [ŵ]; congr 1; ring
    rw [e, show (v : ℂ) + (w0 + (L : ℂ) * I) = ŵ v by simp only [ŵ]; ring] at h
    exact h
  have hmc : ContinuousOn (fun v : ℝ ↦ V211.SaddleData.mW τ (ŵ v)) [[-d, d]] := fun v hv ↦
    ((((V211.SaddleData.differentiableOn_mW τ).differentiableAt (V211.isOpen_GdW.mem_nhds
      (n71_h_Kr_GdW (hŵ v hv)))).continuousAt).comp
      (f := ŵ) (by fun_prop)).continuousWithinAt
  have hmi : IntervalIntegrable (fun v : ℝ ↦ V211.SaddleData.mW τ (ŵ v)) volume (-d) d :=
    hmc.intervalIntegrable
  have hI : ∫ v in (-d)..d, V211.SaddleData.mW τ (ŵ v) = Pm (ŵ d) - Pm (ŵ (-d)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdm hmi
  have e1 : ŵ d = w0 + d + ((t / 2 : ℝ) : ℂ) * I := rfl
  have e2 : ŵ (-d) = w0 - d + ((t / 2 : ℝ) : ℂ) * I := by
    simp only [ŵ, L]; push_cast; ring
  rw [← e1, ← e2, ← hI, ← intervalIntegral.integral_const_mul]
  have hFi : IntervalIntegrable (fun v : ℝ ↦ FI τ (((-(π / 6) + v : ℝ) : ℂ) + (L : ℂ) * I))
      volume (-d) d :=
    ((V211.SaddleData.continuous_FI_line hτ (by positivity : (0 : ℝ) < L)).comp
      (continuous_const.add continuous_id)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hFi (hmi.const_mul _)]
  have hb : ∀ v ∈ Ι (-d) d, ‖FI τ (((-(π / 6) + v : ℝ) : ℂ) + (L : ℂ) * I) -
      cexp (-(π / 4 : ℂ) * I) * V211.SaddleData.mW τ (ŵ v)‖ ≤
      MA * Real.exp ((A1 / τ).re + MΦ / 2) *
        (V211.CT * Real.exp (-(1 / (t * (1 + σ ^ 2))) / 4)) := by
    intro v hv
    have hv' : v ∈ [[-d, d]] := uIoc_subset_uIcc hv
    have hvd : |v| ≤ d := by rw [uIcc_of_le (by linarith)] at hv'; exact abs_le.2 hv'
    have him : 0 < (((-(π / 6) + v : ℝ) : ℂ) + (L : ℂ) * I).im := by
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add, L]; positivity
    rw [V211.FI_eq hτ him, hu, V211.SaddleData.mW, V211.brW]
    have e : cexp (-(π / 4 : ℂ) * I) * V210.Aamp (ŵ v) * cexp (PhiW (ŵ v) / τ) *
        (1 + V210.LapE τ (ŵ v)) - cexp (-(π / 4 : ℂ) * I) * (V210.Aamp (ŵ v) *
          cexp (PhiW (ŵ v) / τ) * (1 + ∫ x in (0 : ℝ)..(1 / 2), cexp (-(x : ℂ) / τ) *
            V210.Econv (ŵ v, (x : ℂ)))) =
        cexp (-(π / 4 : ℂ) * I) * V210.Aamp (ŵ v) * cexp (PhiW (ŵ v) / τ) *
          (V210.LapE τ (ŵ v) - ∫ x in (0 : ℝ)..(1 / 2), cexp (-(x : ℂ) / τ) *
            V210.Econv (ŵ v, (x : ℂ))) := by
      ring
    rw [e, norm_mul, norm_mul, norm_mul]
    have hc4 : ‖cexp (-(π / 4 : ℂ) * I)‖ = 1 := by
      rw [show -(π / 4 : ℂ) * I = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hwm := hŵ v hv'
    have hA := hMA _ hwm
    have hreal : w0 + (v : ℂ) ∈ n71_h_Kr := n71_h_real_Kr (hvd.trans hd1)
    have hzv : ‖ŵ v - (w0 + v)‖ ≤ t / 2 := by
      simp only [ŵ, L]
      rw [show w0 + (v : ℂ) + ((t / 2 : ℝ) : ℂ) * I - (w0 + v) = ((t / 2 : ℝ) : ℂ) * I by ring,
        norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
    have hre := n71_h_re_PhiW_le hMΦ hMΦ0 hreal hwm ht hσ0 hzv
    have hq : 0 ≤ 3 / 8 * v ^ 2 * (1 / (t * (1 + σ ^ 2))) := by positivity
    have hE : Real.exp (PhiW (ŵ v) / τ).re ≤ Real.exp ((A1 / τ).re + MΦ / 2) :=
      Real.exp_le_exp.2 (by linarith)
    have hT := V211.lapE_tail (w := ŵ v) ht ht1 hσ2 (by simp [ŵ, L, w0])
    rw [hc4, one_mul, Complex.norm_exp]
    exact mul_le_mul (mul_le_mul hA hE (Real.exp_pos _).le ((norm_nonneg _).trans hA)) hT
      (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hA) (Real.exp_pos _).le)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
  rw [show d - -d = 2 * d by ring, abs_of_pos (by linarith)]
  ring

/-- A vertical piece in the `û`-plane, at `π/3 + v`. -/
lemma n71_h_u_vert {t σ : ℝ} (ht : 0 < t) (ht0 : t ≤ 1 / 50) (hσ : 0 ≤ σ) {Pm : ℂ → ℂ}
    (hPm : ∀ z ∈ n71_h_Kr, HasDerivAt Pm (V211.SaddleData.mW ((t : ℂ) * (1 + σ * I)) z) z)
    {MA ME MΦ : ℝ} (hMA : ∀ w ∈ n71_h_Kr, ‖V210.Aamp w‖ ≤ MA)
    (hME : ∀ w ∈ n71_h_Kr, ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖V210.Econv (w, (x : ℂ))‖ ≤ ME)
    (hMΦ : ∀ w ∈ n71_h_Kr, ∀ z ∈ n71_h_Kr, ‖PhiW z - PhiW w‖ ≤ MΦ * ‖z - w‖)
    (hMΦ0 : 0 ≤ MΦ) {v : ℝ} (hv : |v| ≤ 0.68) :
    ‖Pm (w0 + v + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 + v)‖ ≤
      MA * Real.exp ((A1 / ((t : ℂ) * (1 + σ * I))).re - 3 / 8 * v ^ 2 *
        (1 / (t * (1 + σ ^ 2))) + MΦ / 2) * (1 + ME) * (t / 2) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hreal : w0 + (v : ℂ) ∈ n71_h_Kr := n71_h_real_Kr hv
  have hpt : ∀ θ ∈ Icc (0 : ℝ) 1, w0 + v + θ * (w0 + v + ((t / 2 : ℝ) : ℂ) * I - (w0 + v)) =
      w0 + v + ((θ * (t / 2) : ℝ) : ℂ) * I := fun θ _ ↦ by push_cast; ring
  have hmem : ∀ θ ∈ Icc (0 : ℝ) 1, w0 + v + ((θ * (t / 2) : ℝ) : ℂ) * I ∈ n71_h_Kr :=
    fun θ hθ ↦ n71_h_pt_Kr hv (by have := hθ.1; positivity) (by nlinarith [hθ.2, hθ.1])
  have hb := V211.seg_bound (f := Pm) (f' := V211.SaddleData.mW τ) (a := w0 + v)
    (b := w0 + v + ((t / 2 : ℝ) : ℂ) * I) (C := MA * Real.exp ((A1 / τ).re - 3 / 8 * v ^ 2 *
        (1 / (t * (1 + σ ^ 2))) + MΦ / 2) * (1 + ME))
    (fun θ hθ ↦ by rw [hpt θ hθ]; exact hPm _ (hmem θ hθ)) fun θ hθ ↦ by
      rw [hpt θ hθ]
      have hz := hmem θ hθ
      refine (n71_h_norm_mW_le (hMA _ hz) (hME _ hz) ht).trans ?_
      have hzv : ‖w0 + v + ((θ * (t / 2) : ℝ) : ℂ) * I - (w0 + v)‖ ≤ t / 2 := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (by have := hθ.1; positivity)]
        nlinarith [hθ.2, hθ.1]
      have hre := n71_h_re_PhiW_le hMΦ hMΦ0 hreal hz ht hσ hzv
      have hMA0 : 0 ≤ MA := (norm_nonneg _).trans (hMA _ hz)
      have hME0 : 0 ≤ 1 + ME := by
        have := (norm_nonneg _).trans (hME _ hz 0 ⟨le_rfl, by norm_num⟩); linarith
      gcongr
  refine hb.trans (le_of_eq ?_)
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg (by positivity)]

/-! ### The `𝗌`-plane -/

/-- A segment of the `𝗌`-plane path, in the region `Re 𝗌² ≥ m`, `Re 𝗌·Im 𝗌 ≥ 0`. -/
lemma n71_h_s_seg {t σ : ℝ} (ht : 0 < t) (hσ : 0 ≤ σ) {Q : ℂ → ℂ}
    (hQ : ∀ z ∈ ball (0 : ℂ) n71_h_R, HasDerivAt Q (n71_h_gS ((t : ℂ) * (1 + σ * I)) z) z)
    {Ma ME2 : ℝ} (hMa : ∀ s ∈ closedBall (0 : ℂ) 0.75, ‖V210.aS n71_h_uh s‖ ≤ Ma)
    (hME2 : ∀ s ∈ closedBall (0 : ℂ) 0.75, ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      ‖V210.Econv (n71_h_uh s, (x : ℂ))‖ ≤ ME2)
    {p q : ℂ} {m : ℝ} (hseg : ∀ θ ∈ Icc (0 : ℝ) 1, p + θ * (q - p) ∈ closedBall (0 : ℂ) 0.75 ∧
      m ≤ (p + θ * (q - p)).re ^ 2 - (p + θ * (q - p)).im ^ 2 ∧
      0 ≤ (p + θ * (q - p)).re * (p + θ * (q - p)).im) :
    ‖Q q - Q p‖ ≤ Real.exp (-(m / 2 * (1 / (t * (1 + σ ^ 2))))) * (Ma * (1 + ME2)) *
      ‖q - p‖ := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  refine V211.seg_bound (f := Q) (f' := n71_h_gS τ)
    (fun θ hθ ↦ hQ _ (n71_h_cb_sub (hseg θ hθ).1)) fun θ hθ ↦ ?_
  obtain ⟨h1, h2, h3⟩ := hseg θ hθ
  set z := p + θ * (q - p)
  rw [n71_h_gS, norm_mul, norm_mul]
  have hg := V211.SaddleData.norm_gauss_le ht hσ h2 h3
  have ha := hMa z h1
  have hb := n71_h_norm_brW_le (hME2 z h1) ht (σ := σ)
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans ha
  gcongr

/-- The central piece: `Q(𝗌₁) − Q(−𝗌₁) = ∫_{−𝗌₁}^{𝗌₁} g`. -/
lemma n71_h_central {τ : ℂ} {Q : ℂ → ℂ}
    (hQ : ∀ z ∈ ball (0 : ℂ) n71_h_R, HasDerivAt Q (n71_h_gS τ z) z) :
    Q n71_h_r - Q ((-n71_h_r : ℝ) : ℂ) = ∫ s in (-n71_h_r)..n71_h_r, n71_h_gS τ s := by
  have hb : ∀ x ∈ [[-n71_h_r, n71_h_r]], (x : ℂ) ∈ ball (0 : ℂ) n71_h_R := fun x hx ↦ by
    rw [uIcc_of_le (by linarith [n71_h_r_pos])] at hx
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.2 hx).trans_lt n71_h_r_lt_R
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ Q x)
    (fun x hx ↦ (hQ _ (hb x hx)).comp_ofReal) (ContinuousOn.intervalIntegrable ?_)
  intro x hx
  exact ((n71_h_differentiableAt_gS τ (hb x hx)).continuousAt.comp
    (f := ((↑) : ℝ → ℂ)) continuous_ofReal.continuousAt).continuousWithinAt

/-- The two outer segments of the `𝗌`-plane. -/
lemma n71_h_s_outer {t σ : ℝ} (ht : 0 < t) (hσ : 0 ≤ σ) {Q : ℂ → ℂ}
    (hQ : ∀ z ∈ ball (0 : ℂ) n71_h_R, HasDerivAt Q (n71_h_gS ((t : ℂ) * (1 + σ * I)) z) z)
    {Ma ME2 : ℝ} (hMa : ∀ s ∈ closedBall (0 : ℂ) 0.75, ‖V210.aS n71_h_uh s‖ ≤ Ma)
    (hME2 : ∀ s ∈ closedBall (0 : ℂ) 0.75, ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      ‖V210.Econv (n71_h_uh s, (x : ℂ))‖ ≤ ME2) :
    ‖Q n71_h_sp - Q n71_h_r‖ + ‖Q ((-n71_h_r : ℝ) : ℂ) - Q n71_h_sm‖ ≤
      Real.exp (-(0.316 / 2 * (1 / (t * (1 + σ ^ 2))))) * (Ma * (1 + ME2)) * 3 := by
  obtain ⟨p1, p2, p3, p4⟩ := n71_h_sp_facts
  obtain ⟨m1, m2, m3, m4⟩ := n71_h_sm_facts
  have hr := n71_h_r_pos
  have hrl := n71_h_r_lt
  have S1 := n71_h_s_seg ht hσ hQ hMa hME2 (p := (n71_h_r : ℂ)) (q := n71_h_sp) (m := 0.316)
    fun θ hθ ↦ by
      obtain ⟨a, b, c⟩ := n71_h_seg p4 p1 p2 p3 hθ
      exact ⟨mem_closedBall_zero_iff.2 a, b, c⟩
  have hneg : ∀ θ : ℝ, ((-n71_h_r : ℝ) : ℂ) + θ * (n71_h_sm - ((-n71_h_r : ℝ) : ℂ)) =
      -(((√0.4 : ℝ) : ℂ) + θ * (-n71_h_sm - ((√0.4 : ℝ) : ℂ))) := fun θ ↦ by
    rw [n71_h_r]; push_cast; ring
  have S2 := n71_h_s_seg ht hσ hQ hMa hME2 (p := ((-n71_h_r : ℝ) : ℂ)) (q := n71_h_sm)
    (m := 0.316) fun θ hθ ↦ by
      obtain ⟨a, b, c⟩ := n71_h_seg (p := -n71_h_sm) (by simp; linarith)
        (by simp only [neg_re, neg_im, neg_sq]; exact m1)
        (by simp only [neg_re, neg_im, neg_sq]; exact m2)
        (by simp only [neg_re, neg_im, neg_mul_neg]; exact m3) hθ
      rw [hneg θ]
      refine ⟨mem_closedBall_zero_iff.2 (by rw [norm_neg]; exact a), ?_, ?_⟩
      · simp only [neg_re, neg_im, neg_sq]; exact b
      · simp only [neg_re, neg_im, neg_mul_neg]; exact c
  have hn1 : ‖n71_h_sp - n71_h_r‖ ≤ 1.5 := by
    have h0 := (n71_h_seg p4 p1 p2 p3 (θ := 1) ⟨zero_le_one, le_rfl⟩).1
    simp only [ofReal_one, one_mul, add_sub_cancel] at h0
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
    rw [n71_h_r] at hrl ⊢; linarith
  have hn2 : ‖n71_h_sm - ((-n71_h_r : ℝ) : ℂ)‖ ≤ 1.5 := by
    have h0 := (n71_h_seg (p := -n71_h_sm) (by simp; linarith)
        (by simp only [neg_re, neg_im, neg_sq]; exact m1)
        (by simp only [neg_re, neg_im, neg_sq]; exact m2)
        (by simp only [neg_re, neg_im, neg_mul_neg]; exact m3) (θ := 1)
        ⟨zero_le_one, le_rfl⟩).1
    simp only [ofReal_one, one_mul, add_sub_cancel, norm_neg] at h0
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr]
    linarith
  rw [norm_sub_rev (Q _) (Q n71_h_sm)]
  have hK : 0 ≤ Real.exp (-(0.316 / 2 * (1 / (t * (1 + σ ^ 2))))) * (Ma * (1 + ME2)) := by
    have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa 0 (by simp; norm_num))
    have hME0 : 0 ≤ ME2 :=
      (norm_nonneg _).trans (hME2 0 (by simp; norm_num) 0 ⟨le_rfl, by norm_num⟩)
    positivity
  have := mul_le_mul_of_nonneg_left hn1 hK
  have := mul_le_mul_of_nonneg_left hn2 hK
  nlinarith

end MockTheta.N71
