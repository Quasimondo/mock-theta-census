module

public import MockTheta.N75KGenC
public import MockTheta.N71HLapB
import Mathlib.Tactic

/-!
# The path of Lemma P250 (b) of v212 for an abstract amplitude and kernel: the near part, the
vertical pieces and the `𝗌`-plane

The lemmas of `N71HLapB` with `V210.Aamp`, `V210.Econv` replaced by `A`, `Ke`; the near part is
stated for an abstract integrand `H` that equals the model up to a factor `1 + O(e^{−ϰ/4})` of the
bracket (the tail of the Laplace integral beyond `s = 1/2`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N75

open V211 (A1 PhiW GdW w0)
open N71

variable {A : ℂ → ℂ} {Ke : ℂ × ℂ → ℂ} {G : Set ℂ}

/-! ### The near part and the model -/

lemma n75_k_near_model (hK : n75_k_Hyp A Ke G) (hg : n75_k_Geo G) {H : ℝ → ℂ}
    (hHc : Continuous H) {CT : ℝ} {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 0.68) {t σ : ℝ} (ht : 0 < t)
    (ht0 : t ≤ 1 / 50) (hσ0 : 0 ≤ σ)
    (hnear : ∀ v : ℝ, |v| ≤ 0.68 → ∃ ε : ℂ, H (-(π / 6) + v) =
      A (w0 + v + ((t / 2 : ℝ) : ℂ) * I) *
        cexp (PhiW (w0 + v + ((t / 2 : ℝ) : ℂ) * I) / ((t : ℂ) * (1 + σ * I))) *
        (n75_k_brW Ke ((t : ℂ) * (1 + σ * I)) (w0 + v + ((t / 2 : ℝ) : ℂ) * I) + ε) ∧
      ‖ε‖ ≤ CT * Real.exp (-(1 / (t * (1 + σ ^ 2))) / 4))
    {MA MΦ : ℝ} (hMA : ∀ w ∈ n71_h_Kr, ‖A w‖ ≤ MA)
    (hMΦ : ∀ w ∈ n71_h_Kr, ∀ z ∈ n71_h_Kr, ‖PhiW z - PhiW w‖ ≤ MΦ * ‖z - w‖)
    (hMΦ0 : 0 ≤ MΦ) {Pm : ℂ → ℂ}
    (hPm : ∀ z ∈ n71_h_Kr, HasDerivAt Pm (n75_k_mW A Ke ((t : ℂ) * (1 + σ * I)) z) z) :
    ‖(∫ v in (-d)..d, H (-(π / 6) + v)) - (Pm (w0 + d + ((t / 2 : ℝ) : ℂ) * I) -
          Pm (w0 - d + ((t / 2 : ℝ) : ℂ) * I))‖ ≤
      2 * d * (MA * Real.exp ((A1 / ((t : ℂ) * (1 + σ * I))).re + MΦ / 2) *
        (CT * Real.exp (-(1 / (t * (1 + σ ^ 2))) / 4))) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  set L : ℝ := t / 2
  set ŵ : ℝ → ℂ := fun v ↦ w0 + v + (L : ℂ) * I
  have hŵ : ∀ v ∈ [[-d, d]], ŵ v ∈ n71_h_Kr := fun v hv ↦ by
    rw [uIcc_of_le (by linarith)] at hv
    exact n71_h_pt_Kr ((abs_le.2 hv).trans hd1) (by positivity) (by simp only [L]; linarith)
  have hdm : ∀ v ∈ [[-d, d]], HasDerivAt (fun v : ℝ ↦ Pm (ŵ v))
      (n75_k_mW A Ke τ (ŵ v)) v := by
    intro v hv
    have hmem : (v : ℂ) + (w0 + (L : ℂ) * I) ∈ n71_h_Kr := by
      rw [show (v : ℂ) + (w0 + (L : ℂ) * I) = ŵ v by simp only [ŵ]; ring]; exact hŵ v hv
    have h := ((hPm _ hmem).comp_add_const (v : ℂ) (w0 + (L : ℂ) * I)).comp_ofReal
    have e : (fun x : ℝ ↦ Pm ((x : ℂ) + (w0 + (L : ℂ) * I))) = fun x ↦ Pm (ŵ x) :=
      funext fun x ↦ by simp only [ŵ]; congr 1; ring
    rw [e, show (v : ℂ) + (w0 + (L : ℂ) * I) = ŵ v by simp only [ŵ]; ring] at h
    exact h
  have hmc : ContinuousOn (fun v : ℝ ↦ n75_k_mW A Ke τ (ŵ v)) [[-d, d]] := fun v hv ↦
    ((((n75_k_diffOn_mW hK τ).differentiableAt (hK.isOpen.mem_nhds
      (hg.Kr (hŵ v hv)))).continuousAt).comp (f := ŵ) (by fun_prop)).continuousWithinAt
  have hmi : IntervalIntegrable (fun v : ℝ ↦ n75_k_mW A Ke τ (ŵ v)) volume (-d) d :=
    hmc.intervalIntegrable
  have hI : ∫ v in (-d)..d, n75_k_mW A Ke τ (ŵ v) = Pm (ŵ d) - Pm (ŵ (-d)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdm hmi
  have e1 : ŵ d = w0 + d + ((t / 2 : ℝ) : ℂ) * I := rfl
  have e2 : ŵ (-d) = w0 - d + ((t / 2 : ℝ) : ℂ) * I := by
    simp only [ŵ, L]; push_cast; ring
  rw [← e1, ← e2, ← hI]
  have hFi : IntervalIntegrable (fun v : ℝ ↦ H (-(π / 6) + v)) volume (-d) d :=
    (hHc.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hFi hmi]
  have hb : ∀ v ∈ Ι (-d) d, ‖H (-(π / 6) + v) - n75_k_mW A Ke τ (ŵ v)‖ ≤
      MA * Real.exp ((A1 / τ).re + MΦ / 2) *
        (CT * Real.exp (-(1 / (t * (1 + σ ^ 2))) / 4)) := by
    intro v hv
    have hv' : v ∈ [[-d, d]] := uIoc_subset_uIcc hv
    have hvd : |v| ≤ d := by rw [uIcc_of_le (by linarith)] at hv'; exact abs_le.2 hv'
    obtain ⟨ε, he, hε⟩ := hnear v (hvd.trans hd1)
    rw [he, n75_k_mW]
    change ‖A (ŵ v) * cexp (PhiW (ŵ v) / τ) * (n75_k_brW Ke τ (ŵ v) + ε) -
      A (ŵ v) * cexp (PhiW (ŵ v) / τ) * n75_k_brW Ke τ (ŵ v)‖ ≤ _
    rw [show A (ŵ v) * cexp (PhiW (ŵ v) / τ) * (n75_k_brW Ke τ (ŵ v) + ε) -
      A (ŵ v) * cexp (PhiW (ŵ v) / τ) * n75_k_brW Ke τ (ŵ v) =
        A (ŵ v) * cexp (PhiW (ŵ v) / τ) * ε by ring, norm_mul, norm_mul]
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
    rw [Complex.norm_exp]
    exact mul_le_mul (mul_le_mul hA hE (Real.exp_pos _).le ((norm_nonneg _).trans hA)) hε
      (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hA) (Real.exp_pos _).le)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
  rw [show d - -d = 2 * d by ring, abs_of_pos (by linarith)]
  ring

/-- A vertical piece in the `û`-plane, at `π/3 + v`. -/
lemma n75_k_u_vert {t σ : ℝ} (ht : 0 < t) (ht0 : t ≤ 1 / 50) (hσ : 0 ≤ σ) {Pm : ℂ → ℂ}
    (hPm : ∀ z ∈ n71_h_Kr, HasDerivAt Pm (n75_k_mW A Ke ((t : ℂ) * (1 + σ * I)) z) z)
    {MA ME MΦ : ℝ} (hMA : ∀ w ∈ n71_h_Kr, ‖A w‖ ≤ MA)
    (hME : ∀ w ∈ n71_h_Kr, ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖Ke (w, (x : ℂ))‖ ≤ ME)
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
  have hb := V211.seg_bound (f := Pm) (f' := n75_k_mW A Ke τ) (a := w0 + v)
    (b := w0 + v + ((t / 2 : ℝ) : ℂ) * I) (C := MA * Real.exp ((A1 / τ).re - 3 / 8 * v ^ 2 *
        (1 / (t * (1 + σ ^ 2))) + MΦ / 2) * (1 + ME))
    (fun θ hθ ↦ by rw [hpt θ hθ]; exact hPm _ (hmem θ hθ)) fun θ hθ ↦ by
      rw [hpt θ hθ]
      have hz := hmem θ hθ
      refine (n75_k_norm_mW_le (hMA _ hz) (hME _ hz) ht).trans ?_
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
lemma n75_k_s_seg {t σ : ℝ} (ht : 0 < t) (hσ : 0 ≤ σ) {Q : ℂ → ℂ}
    (hQ : ∀ z ∈ ball (0 : ℂ) n71_h_R, HasDerivAt Q (n75_k_gS A Ke ((t : ℂ) * (1 + σ * I)) z) z)
    {Ma ME2 : ℝ} (hMa : ∀ s ∈ closedBall (0 : ℂ) 0.75, ‖n75_k_aS A n71_h_uh s‖ ≤ Ma)
    (hME2 : ∀ s ∈ closedBall (0 : ℂ) 0.75, ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      ‖Ke (n71_h_uh s, (x : ℂ))‖ ≤ ME2)
    {p q : ℂ} {m : ℝ} (hseg : ∀ θ ∈ Icc (0 : ℝ) 1, p + θ * (q - p) ∈ closedBall (0 : ℂ) 0.75 ∧
      m ≤ (p + θ * (q - p)).re ^ 2 - (p + θ * (q - p)).im ^ 2 ∧
      0 ≤ (p + θ * (q - p)).re * (p + θ * (q - p)).im) :
    ‖Q q - Q p‖ ≤ Real.exp (-(m / 2 * (1 / (t * (1 + σ ^ 2))))) * (Ma * (1 + ME2)) *
      ‖q - p‖ := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  refine V211.seg_bound (f := Q) (f' := n75_k_gS A Ke τ)
    (fun θ hθ ↦ hQ _ (n71_h_cb_sub (hseg θ hθ).1)) fun θ hθ ↦ ?_
  obtain ⟨h1, h2, h3⟩ := hseg θ hθ
  set z := p + θ * (q - p)
  rw [n75_k_gS, norm_mul, norm_mul]
  have hg := V211.SaddleData.norm_gauss_le ht hσ h2 h3
  have ha := hMa z h1
  have hb := n75_k_norm_brW_le (hME2 z h1) ht (σ := σ)
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans ha
  gcongr

/-- The central piece: `Q(𝗌₁) − Q(−𝗌₁) = ∫_{−𝗌₁}^{𝗌₁} g`. -/
lemma n75_k_central (hK : n75_k_Hyp A Ke G) (hg : n75_k_Geo G) {τ : ℂ} {Q : ℂ → ℂ}
    (hQ : ∀ z ∈ ball (0 : ℂ) n71_h_R, HasDerivAt Q (n75_k_gS A Ke τ z) z) :
    Q n71_h_r - Q ((-n71_h_r : ℝ) : ℂ) = ∫ s in (-n71_h_r)..n71_h_r, n75_k_gS A Ke τ s := by
  have hb : ∀ x ∈ [[-n71_h_r, n71_h_r]], (x : ℂ) ∈ ball (0 : ℂ) n71_h_R := fun x hx ↦ by
    rw [uIcc_of_le (by linarith [n71_h_r_pos])] at hx
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.2 hx).trans_lt n71_h_r_lt_R
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ Q x)
    (fun x hx ↦ (hQ _ (hb x hx)).comp_ofReal) (ContinuousOn.intervalIntegrable ?_)
  intro x hx
  exact ((n75_k_diffAt_gS hK hg τ (hb x hx)).continuousAt.comp
    (f := ((↑) : ℝ → ℂ)) continuous_ofReal.continuousAt).continuousWithinAt

/-- The two outer segments of the `𝗌`-plane. -/
lemma n75_k_s_outer {t σ : ℝ} (ht : 0 < t) (hσ : 0 ≤ σ) {Q : ℂ → ℂ}
    (hQ : ∀ z ∈ ball (0 : ℂ) n71_h_R, HasDerivAt Q (n75_k_gS A Ke ((t : ℂ) * (1 + σ * I)) z) z)
    {Ma ME2 : ℝ} (hMa : ∀ s ∈ closedBall (0 : ℂ) 0.75, ‖n75_k_aS A n71_h_uh s‖ ≤ Ma)
    (hME2 : ∀ s ∈ closedBall (0 : ℂ) 0.75, ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      ‖Ke (n71_h_uh s, (x : ℂ))‖ ≤ ME2) :
    ‖Q n71_h_sp - Q n71_h_r‖ + ‖Q ((-n71_h_r : ℝ) : ℂ) - Q n71_h_sm‖ ≤
      Real.exp (-(0.316 / 2 * (1 / (t * (1 + σ ^ 2))))) * (Ma * (1 + ME2)) * 3 := by
  obtain ⟨p1, p2, p3, p4⟩ := n71_h_sp_facts
  obtain ⟨m1, m2, m3, m4⟩ := n71_h_sm_facts
  have hr := n71_h_r_pos
  have hrl := n71_h_r_lt
  have S1 := n75_k_s_seg ht hσ hQ hMa hME2 (p := (n71_h_r : ℂ)) (q := n71_h_sp) (m := 0.316)
    fun θ hθ ↦ by
      obtain ⟨a, b, c⟩ := n71_h_seg p4 p1 p2 p3 hθ
      exact ⟨mem_closedBall_zero_iff.2 a, b, c⟩
  have hneg : ∀ θ : ℝ, ((-n71_h_r : ℝ) : ℂ) + θ * (n71_h_sm - ((-n71_h_r : ℝ) : ℂ)) =
      -(((√0.4 : ℝ) : ℂ) + θ * (-n71_h_sm - ((√0.4 : ℝ) : ℂ))) := fun θ ↦ by
    rw [n71_h_r]; push_cast; ring
  have S2 := n75_k_s_seg ht hσ hQ hMa hME2 (p := ((-n71_h_r : ℝ) : ℂ)) (q := n71_h_sm)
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

end MockTheta.N75
