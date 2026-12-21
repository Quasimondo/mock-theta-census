module

public import MockTheta.MinusLaplaceA
import Mathlib.Tactic

/-!
# v211: Lemma P246 (b), a soft form

For `0 < t ≤ t₀`, `0 ≤ σ ≤ λ`:
`g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}[∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟_i(σ) dσ + ε]`,
`|ε| ≤ C·t^{−1}·e^{−κ₀ϰ}`, with `𝔟_i = e^{−iπ/4}·bB û` holomorphic on a disc of radius `> σ₁`.
The proof of v211: Lemma P184 on `Im u = t/2`; the far part `|Re u − x₀| ≥ d` by the
bound (★) of v189 at each point and Lemma P245 (e); on the near part the integrand is
`e^{−iπ/4}𝔪 + O(e^{−ϰ/4})` (Lemma P244 (b)) with the model
`𝔪(û) = A(û)e^{Φ̂(û)/τ}(1 + ∫₀^{1/2} e^{−s/τ}E(û, s) ds)`, holomorphic on the disc about `π/3`; its
integral is moved by a primitive to: two vertical pieces down to `π/3 ± d = û(𝗌^±)`, and the
image under `û` of the path `𝗌⁻ → −a⁻ → −r → r → a⁺ → 𝗌⁺` in the `𝗌`-plane. On the pieces
other than `[−r, r]` the gain is `min(Re 𝗌⁺², Re 𝗌⁻²)/2` (`gp`; the cones of `SaddleData` give the
signs, in place of the arcs of Lemma P245 (c), (d)); on `[−r, r]` it is `piece_eqL`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.V211

open V210 (aS bB Econv)

/-! ### Two general tools -/

/-- The mean value inequality along the segment from `a` to `b`. -/
lemma seg_bound {f f' : ℂ → ℂ} {a b : ℂ} {C : ℝ}
    (hd : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' (a + θ * (b - a))) (a + θ * (b - a)))
    (hb : ∀ θ ∈ Icc (0 : ℝ) 1, ‖f' (a + θ * (b - a))‖ ≤ C) : ‖f b - f a‖ ≤ C * ‖b - a‖ := by
  have hs : ∀ z ∈ segment ℝ a b, ∃ θ ∈ Icc (0 : ℝ) 1, z = a + θ * (b - a) := by
    intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    exact ⟨θ, hθ, by change a + θ • (b - a) = _; rw [Complex.real_smul]⟩
  refine (convex_segment a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f' := f') ?_ ?_
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  · intro z hz
    obtain ⟨θ, hθ, rfl⟩ := hs z hz
    exact (hd θ hθ).hasDerivWithinAt
  · intro z hz
    obtain ⟨θ, hθ, rfl⟩ := hs z hz
    exact hb θ hθ

lemma re_div_tau_le {z : ℂ} {t σ : ℝ} (ht : 0 < t) :
    (z / ((t : ℂ) * (1 + σ * I))).re ≤ ‖z‖ / t := by
  refine (re_le_norm _).trans ?_
  rw [norm_div]
  have h : t ≤ ‖(t : ℂ) * (1 + σ * I)‖ := by
    have := Complex.re_le_norm ((t : ℂ) * (1 + σ * I)); simpa using this
  exact div_le_div_of_nonneg_left (norm_nonneg _) ht h

/-! ### The bound on the real line -/

/-- `K₀ = (1/256)(π/6)²`. -/
def K0 : ℝ := 1 / 256 * (π / 6) ^ 2

/-- `κ = 1/512`. -/
def kap0 : ℝ := 1 / 512

lemma hPhi_bound (v : ℝ) {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) (hσ0 : 0 ≤ σ)
    (hσ : σ ^ 2 ≤ 15) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ (v + π / 6) ^ 2) :
    (V189.PhiI v / ((t : ℂ) * (1 + σ * I))).re ≤
      (A1 / ((t : ℂ) * (1 + σ * I))).re - 11 / 32 * c * (1 / (t * (1 + σ ^ 2))) + K0 -
        kap0 * v ^ 2 := by
  have h := re_PhiI_sub_A1 v ht hσ0
  have e : (V189.PhiI v / ((t : ℂ) * (1 + σ * I))).re =
      (A1 / ((t : ℂ) * (1 + σ * I))).re + ((V189.PhiI v - A1) / ((t : ℂ) * (1 + σ * I))).re := by
    rw [← add_re]; congr 1; ring
  rw [e]
  set κ := 1 / (t * (1 + σ ^ 2))
  have hκ : 1 / 8 ≤ κ := by
    have : t * (1 + σ ^ 2) ≤ 8 := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) this
  set X := (v + π / 6) ^ 2
  have hX : v ^ 2 / 2 - (π / 6) ^ 2 ≤ X := by
    simp only [X]; nlinarith [sq_nonneg (v + 2 * (π / 6))]
  have h2 : 1 / 32 * X * κ ≥ 1 / 256 * X := by nlinarith [sq_nonneg (v + π / 6)]
  have h3 : c * κ ≤ X * κ := mul_le_mul_of_nonneg_right hc (by linarith)
  unfold K0 kap0
  nlinarith

/-! ### The data of `SaddleData` -/

namespace SaddleData

variable (D : SaddleData)

lemma hypL : HypL D.uh D.R :=
  ⟨D.hR, D.hR1, D.diff, fun _ hs ↦ D.hball (ball_subset_closedBall (D.maps hs))⟩

/-- `r = min(Re 𝗌⁺, −Re 𝗌⁻)`. -/
def rr : ℝ := min D.sp.re (-D.sm.re)

lemma rr_pos : 0 < D.rr := lt_min D.sp_re (by linarith [D.sm_re])

lemma rr_lt_R : D.rr < D.R :=
  ((min_le_left _ _).trans (re_le_norm _)).trans_lt D.sp_norm

/-- `R′ = max(|𝗌⁺|, |𝗌⁻|) < R`. -/
def Rp : ℝ := max ‖D.sp‖ ‖D.sm‖

lemma Rp_lt : D.Rp < D.R := max_lt D.sp_norm D.sm_norm

/-- `t₀ = min(1/2, ρ₁/2)`. -/
def t0 : ℝ := min (1 / 2) (D.ρ1 / 2)

lemma t0_pos : 0 < D.t0 := lt_min (by norm_num) (by linarith [D.hρ1])

/-- The model `𝔪(û) = A(û)e^{Φ̂(û)/τ}(1 + ∫₀^{1/2} e^{−s/τ}E(û, s) ds)`. -/
def mW (τ w : ℂ) : ℂ := V210.Aamp w * cexp (PhiW w / τ) * brW τ w

lemma differentiableOn_mW (τ : ℂ) : DifferentiableOn ℂ (mW τ) GdW := fun w hw ↦ by
  have h1 := differentiableAt_Aamp' hw.1
  have h2 := differentiableAt_PhiW hw.1
  have h3 := (differentiableOn_brW τ).differentiableAt (isOpen_GdW.mem_nhds hw)
  exact ((h1.mul (h2.div_const τ).cexp).mul h3).differentiableWithinAt

lemma closedBall_sub : closedBall w0 D.ρ1 ⊆ GdW := D.hball

lemma exists_bounds : ∃ MA ME MΦ Ma : ℝ, 0 ≤ MA ∧ 0 ≤ ME ∧ 0 ≤ MΦ ∧ 0 ≤ Ma ∧
    (∀ w ∈ closedBall w0 D.ρ1, ‖V210.Aamp w‖ ≤ MA) ∧
    (∀ w ∈ closedBall w0 D.ρ1, ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖Econv (w, (x : ℂ))‖ ≤ ME) ∧
    (∀ w ∈ closedBall w0 D.ρ1, ∀ z ∈ closedBall w0 D.ρ1, ‖PhiW z - PhiW w‖ ≤ MΦ * ‖z - w‖) ∧
    (∀ s ∈ closedBall (0 : ℂ) D.Rp, ‖aS D.uh s‖ ≤ Ma) := by
  have hK := isCompact_closedBall w0 D.ρ1
  obtain ⟨MA, hMA⟩ := hK.exists_bound_of_continuousOn (f := V210.Aamp) fun w hw ↦
    (differentiableAt_Aamp' (D.hball hw).1).continuousAt.continuousWithinAt
  have hcE : ContinuousOn (fun p : ℂ × ℝ ↦ Econv (p.1, (p.2 : ℂ)))
      (closedBall w0 D.ρ1 ×ˢ Icc 0 (1 / 2)) :=
    fun p hp ↦ (ContinuousAt.comp (g := Econv) (f := fun p : ℂ × ℝ ↦ ((p.1, (p.2 : ℂ)) : ℂ × ℂ))
      (V210.continuousAt_Econv (mem_Omega_of (D.hball hp.1)
        (by rw [Complex.norm_real, Real.norm_of_nonneg hp.2.1]; exact hp.2.2))) (by fun_prop))
      |>.continuousWithinAt
  obtain ⟨ME, hME⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hcE
  have hdP : DifferentiableOn ℂ PhiW GdW := fun w hw ↦
    (differentiableAt_PhiW hw.1).differentiableWithinAt
  have hdd : ContinuousOn (deriv PhiW) (closedBall w0 D.ρ1) :=
    ((hdP.deriv isOpen_GdW).continuousOn).mono D.hball
  obtain ⟨MΦ, hMΦ⟩ := hK.exists_bound_of_continuousOn hdd
  have hcb : closedBall (0 : ℂ) D.Rp ⊆ ball 0 D.R := closedBall_subset_ball D.Rp_lt
  obtain ⟨Ma, hMa⟩ := (isCompact_closedBall (0 : ℂ) D.Rp).exists_bound_of_continuousOn
    (f := aS D.uh) fun s hs ↦
      (differentiableAt_aS' D.hypL (hcb hs)).continuousAt.continuousWithinAt
  refine ⟨max MA 0, max ME 0, max MΦ 0, max Ma 0, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, le_max_right _ _, fun w hw ↦ (hMA w hw).trans (le_max_left _ _),
    fun w hw x hx ↦ (hME (w, x) ⟨hw, hx⟩).trans (le_max_left _ _), fun w hw z hz ↦ ?_,
    fun s hs ↦ (hMa s hs).trans (le_max_left _ _)⟩
  exact (convex_closedBall w0 D.ρ1).norm_image_sub_le_of_norm_deriv_le
    (fun x hx ↦ differentiableAt_PhiW (D.hball hx).1)
    (fun x hx ↦ (hMΦ x hx).trans (le_max_left _ _)) hw hz


lemma norm_brW_le {ME : ℝ}
    (hME : ∀ w ∈ closedBall w0 D.ρ1, ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖Econv (w, (x : ℂ))‖ ≤ ME)
    {w : ℂ} (hw : w ∈ closedBall w0 D.ρ1) {t σ : ℝ} (ht : 0 < t) :
    ‖brW ((t : ℂ) * (1 + σ * I)) w‖ ≤ 1 + ME := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  gcongr
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1 / 2) (C := ME)
    (f := fun x : ℝ ↦ cexp (-(x : ℂ) / ((t : ℂ) * (1 + σ * I))) * Econv (w, (x : ℂ))) ?_
  · have hM0 : 0 ≤ ME := (norm_nonneg _).trans (hME w hw 0 ⟨le_rfl, by norm_num⟩)
    refine h.trans ?_
    rw [sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  · intro x hx
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    rw [norm_mul, V210.norm_cexp_neg_div, V210.re_inv_tau ht]
    have hκ : 0 < 1 / (t * (1 + σ ^ 2)) := by positivity
    have h1 : Real.exp (-(1 / (t * (1 + σ ^ 2))) * x) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [hx.1])
    have h2 := hME w hw x ⟨hx.1.le, hx.2⟩
    calc _ ≤ 1 * ME := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = ME := one_mul _

lemma norm_mW_le {MA ME : ℝ} (hMA : ∀ w ∈ closedBall w0 D.ρ1, ‖V210.Aamp w‖ ≤ MA)
    (hME : ∀ w ∈ closedBall w0 D.ρ1, ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖Econv (w, (x : ℂ))‖ ≤ ME)
    {w : ℂ} (hw : w ∈ closedBall w0 D.ρ1) {t σ : ℝ} (ht : 0 < t) :
    ‖mW ((t : ℂ) * (1 + σ * I)) w‖ ≤
      MA * Real.exp ((PhiW w / ((t : ℂ) * (1 + σ * I))).re) * (1 + ME) := by
  rw [mW, norm_mul, norm_mul, Complex.norm_exp]
  have h1 := hMA w hw
  have h3 := D.norm_brW_le hME hw ht (σ := σ)
  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) h3 (norm_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans h1) (Real.exp_pos _).le)

lemma real_pt_eq (v : ℝ) : ((-(π / 6) + v : ℝ) : ℂ) + π / 2 = w0 + v := by
  rw [w0]; push_cast; ring

/-- Lemma P245 (e) near the saddle, moved by `≤ t/2` off the real line. -/
lemma re_PhiW_le {MΦ : ℝ}
    (hMΦ : ∀ w ∈ closedBall w0 D.ρ1, ∀ z ∈ closedBall w0 D.ρ1, ‖PhiW z - PhiW w‖ ≤ MΦ * ‖z - w‖)
    (hMΦ0 : 0 ≤ MΦ) {v : ℝ} (hv : w0 + v ∈ closedBall w0 D.ρ1) {z : ℂ}
    (hz : z ∈ closedBall w0 D.ρ1) {t σ : ℝ} (ht : 0 < t) (hσ : 0 ≤ σ)
    (hzv : ‖z - (w0 + v)‖ ≤ t / 2) :
    (PhiW z / ((t : ℂ) * (1 + σ * I))).re ≤
      (A1 / ((t : ℂ) * (1 + σ * I))).re - 3 / 8 * v ^ 2 * (1 / (t * (1 + σ ^ 2))) + MΦ / 2 := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hne : cexp (I * (((-(π / 6) + v : ℝ) : ℂ) + π / 2)) ≠ 1 := by
    rw [real_pt_eq]
    intro h
    have := (D.hball hv).1
    rw [h, sub_self] at this
    exact slitPlane_ne_zero this rfl
  have hPa : PhiW (w0 + v) = V189.PhiI ((-(π / 6) + v : ℝ) : ℂ) := by
    rw [← real_pt_eq, PhiW_real hne]
  have e : (PhiW z / τ).re = (A1 / τ).re + ((V189.PhiI ((-(π / 6) + v : ℝ) : ℂ) - A1) / τ).re +
      ((PhiW z - PhiW (w0 + v)) / τ).re := by
    rw [← add_re, ← add_re, hPa]; congr 1; ring
  rw [e]
  have h1 := re_PhiI_sub_A1 (-(π / 6) + v) ht hσ
  rw [show -(π / 6) + v + π / 6 = v by ring] at h1
  have h2 : ((PhiW z - PhiW (w0 + v)) / τ).re ≤ MΦ / 2 := by
    refine (re_div_tau_le ht).trans ?_
    rw [div_le_iff₀ ht]
    have := hMΦ _ hv z hz
    nlinarith
  linarith

/-! ### The line split (the far part) -/

/-- The constant of the far part. -/
def CF : ℝ := 2 * (4 * Real.exp (K0 + 1 / 16 + 3 / 4 + 16 / 3 + 1 / (8 * kap0)) *
  √(π / (kap0 / 2)))

lemma FI_eq_exp {τ u : ℂ} (hτ : 0 < τ.re) (hu : 0 < u.im) :
    FI τ u = cexp (I * u / 2) * cexp (-u ^ 2 / (2 * τ)) *
      cexp (V210.logPoch (cexp (I * (u + π / 2))) τ) := by
  have hû : 0 < (u + π / 2 : ℂ).im := by simpa using hu
  obtain ⟨h1, -, -⟩ := V210.lemmaP239_b hû hτ
  rw [FI, I_mul_cexp, h1.tprod_eq, Complex.exp_neg, inv_inv]

lemma continuous_FI_line {τ : ℂ} (hτ : 0 < τ.re) {L : ℝ} (hL : 0 < L) :
    Continuous fun v : ℝ ↦ FI τ (v + L * I) := by
  have hu : ∀ v : ℝ, 0 < ((v : ℂ) + L * I).im := fun v ↦ by simpa using hL
  have e : (fun v : ℝ ↦ FI τ (v + L * I)) = fun v : ℝ ↦ cexp (I * (v + L * I) / 2) *
      cexp (-(v + L * I) ^ 2 / (2 * τ)) *
      cexp (V210.logPoch (cexp (I * ((v : ℂ) + L * I + π / 2))) τ) :=
    funext fun v ↦ FI_eq_exp hτ (hu v)
  rw [e]
  refine continuous_iff_continuousAt.2 fun v ↦ ?_
  have hz : cexp (I * ((v : ℂ) + L * I + π / 2)) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; exact V210.norm_exp_Iu_lt (by simpa using hL)
  have hP : ContinuousAt (fun z ↦ V210.logPoch z τ) (cexp (I * ((v : ℂ) + L * I + π / 2))) :=
    ((V210.differentiableOn_logPoch hτ _ hz).differentiableAt
      (isOpen_ball.mem_nhds hz)).continuousAt
  have hc : ContinuousAt (fun v : ℝ ↦ V210.logPoch (cexp (I * ((v : ℂ) + L * I + π / 2))) τ) v :=
    hP.comp (f := fun v : ℝ ↦ cexp (I * ((v : ℂ) + L * I + π / 2))) (by fun_prop)
  exact ((by fun_prop : ContinuousAt (fun v : ℝ ↦ cexp (I * (v + L * I) / 2) *
    cexp (-(v + L * I) ^ 2 / (2 * τ))) v)).mul hc.cexp

lemma FI_line_le {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) (hσ0 : 0 ≤ σ) (hσ : σ ≤ √15)
    (v : ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ (v + π / 6) ^ 2) :
    ‖FI ((t : ℂ) * (1 + σ * I)) (v + ((t / 2 : ℝ) : ℂ) * I)‖ ≤
      4 / t * Real.exp (K0 + 1 / 16 + 3 / 4 + 16 / 3 + 1 / (8 * kap0)) *
        Real.exp ((A1 / ((t : ℂ) * (1 + σ * I))).re - 11 / 32 * c * (1 / (t * (1 + σ ^ 2)))) *
        Real.exp (-(kap0 / 2) * v ^ 2) := by
  have hσ2 : σ ^ 2 ≤ 15 := by
    have := pow_le_pow_left₀ hσ0 hσ 2; rwa [Real.sq_sqrt (by norm_num)] at this
  set X := (A1 / ((t : ℂ) * (1 + σ * I))).re - 11 / 32 * c * (1 / (t * (1 + σ ^ 2)))
  have hΦ := hPhi_bound v ht ht1 hσ0 hσ2 hc0 hc
  have h := V189.integrand_le_pt (c := I) (by simp) (E := t * X) (K := K0) (κ := kap0) ht ht1
    (by rw [abs_of_nonneg hσ0]; exact hσ) (by norm_num [kap0]) (v := v) (by
      rw [mul_div_cancel_left₀ _ ht.ne']; exact hΦ.trans (le_of_eq (by ring)))
  rwa [mul_div_cancel_left₀ _ ht.ne'] at h

/-- The far part: `|∫_ℝ − ∫_{x₀−d}^{x₀+d}| ≤ C_F·t^{−1}·|e^{A₁/τ}|·e^{−(11/32)d²ϰ}`. -/
lemma line_split {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) (hσ0 : 0 ≤ σ) (hσ : σ ≤ √15) :
    ‖(∫ v : ℝ, FI ((t : ℂ) * (1 + σ * I)) (v + ((t / 2 : ℝ) : ℂ) * I)) -
        ∫ v in (-D.d)..D.d, FI ((t : ℂ) * (1 + σ * I))
          (((-(π / 6) + v : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖ ≤
      CF / t * Real.exp ((A1 / ((t : ℂ) * (1 + σ * I))).re) *
        Real.exp (-(11 / 32 * D.d ^ 2 * (1 / (t * (1 + σ ^ 2))))) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hτ : 0 < τ.re := by simpa [τ] using ht
  set L : ℝ := t / 2
  have hL : 0 < L := by positivity
  set Mk := Real.exp (K0 + 1 / 16 + 3 / 4 + 16 / 3 + 1 / (8 * kap0))
  set κ := 1 / (t * (1 + σ ^ 2))
  set H : ℝ → ℂ := fun v ↦ FI τ (v + (L : ℂ) * I)
  have hk : 0 < kap0 / 2 := by norm_num [kap0]
  -- integrability of `H`
  set B0 : ℝ → ℝ := fun v ↦ 4 / t * Mk * Real.exp ((A1 / τ).re - 11 / 32 * 0 * κ) *
    Real.exp (-(kap0 / 2) * v ^ 2)
  have hB0 : Integrable B0 := (integrable_exp_neg_mul_sq hk).const_mul _
  have hHi : Integrable H := hB0.mono' (continuous_FI_line hτ hL).aestronglyMeasurable
    (ae_of_all _ fun v ↦ FI_line_le ht ht1 hσ0 hσ v le_rfl (sq_nonneg _))
  set x0 : ℝ := -(π / 6)
  set G : ℝ → ℂ := fun v ↦ H (x0 + v)
  have hG : Integrable G := hHi.comp_add_left x0
  have hHG : ∫ v, H v = ∫ v, G v := (integral_add_left_eq_self H x0).symm
  set B : ℝ → ℝ := fun v ↦ 4 / t * Mk * Real.exp ((A1 / τ).re - 11 / 32 * D.d ^ 2 * κ) *
    Real.exp (-(kap0 / 2) * (x0 + v) ^ 2)
  have hBi : Integrable B :=
    ((integrable_exp_neg_mul_sq hk).comp_add_left x0).const_mul _
  have hT := V210.tail_bound (G := G) (a := D.d) hG hBi (fun v ↦ by positivity) fun v hv ↦ by
    have hc : D.d ^ 2 ≤ (x0 + v + π / 6) ^ 2 := by
      rw [show x0 + v + π / 6 = v by simp only [x0]; ring]
      rcases hv with hv | hv
      · nlinarith [D.hd]
      · nlinarith [D.hd]
    exact FI_line_le ht ht1 hσ0 hσ (x0 + v) (sq_nonneg _) hc
  have hIB : ∫ v, B v = 4 / t * Mk * Real.exp ((A1 / τ).re - 11 / 32 * D.d ^ 2 * κ) *
      √(π / (kap0 / 2)) := by
    simp only [B]
    rw [integral_const_mul]
    congr 1
    rw [integral_add_left_eq_self (fun v ↦ Real.exp (-(kap0 / 2) * v ^ 2)) x0, integral_gaussian]
  rw [hHG]
  refine hT.trans (le_of_eq ?_)
  rw [hIB, CF, show (A1 / τ).re - 11 / 32 * D.d ^ 2 * κ = (A1 / τ).re + -(11 / 32 * D.d ^ 2 * κ)
    by ring, Real.exp_add]
  ring

/-! ### The near part and the model -/

lemma hw_mem {v y : ℝ} (hv : |v| ≤ D.d) (hy0 : 0 ≤ y) (hy : y ≤ D.ρ1 / 4) :
    w0 + v + y * I ∈ ball w0 D.ρ1 := by
  rw [mem_ball, dist_eq_norm, show w0 + v + y * I - w0 = (v : ℂ) + y * I by ring]
  refine (norm_add_le _ _).trans_lt ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg hy0]
  linarith [D.hdρ, D.hρ1]

lemma near_model {t σ : ℝ} (ht : 0 < t) (ht0 : t ≤ D.t0) (hσ0 : 0 ≤ σ) (hσ : σ ≤ √15)
    {MA MΦ : ℝ} (hMA : ∀ w ∈ closedBall w0 D.ρ1, ‖V210.Aamp w‖ ≤ MA)
    (hMΦ : ∀ w ∈ closedBall w0 D.ρ1, ∀ z ∈ closedBall w0 D.ρ1, ‖PhiW z - PhiW w‖ ≤ MΦ * ‖z - w‖)
    (hMΦ0 : 0 ≤ MΦ) {Pm : ℂ → ℂ}
    (hPm : ∀ z ∈ ball w0 D.ρ1, HasDerivAt Pm (mW ((t : ℂ) * (1 + σ * I)) z) z) :
    ‖(∫ v in (-D.d)..D.d, FI ((t : ℂ) * (1 + σ * I))
          (((-(π / 6) + v : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I)) -
        cexp (-(π / 4 : ℂ) * I) * (Pm (w0 + D.d + ((t / 2 : ℝ) : ℂ) * I) -
          Pm (w0 - D.d + ((t / 2 : ℝ) : ℂ) * I))‖ ≤
      2 * D.d * (MA * Real.exp ((A1 / ((t : ℂ) * (1 + σ * I))).re + MΦ / 2) *
        (CT * Real.exp (-(1 / (t * (1 + σ ^ 2))) / 4))) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hτ : 0 < τ.re := by simpa [τ] using ht
  have ht1 : t ≤ 1 / 2 := ht0.trans (min_le_left _ _)
  have htρ : t ≤ D.ρ1 / 2 := ht0.trans (min_le_right _ _)
  have hσ2 : σ ^ 2 ≤ 15 := by
    have := pow_le_pow_left₀ hσ0 hσ 2; rwa [Real.sq_sqrt (by norm_num)] at this
  set L : ℝ := t / 2
  set ŵ : ℝ → ℂ := fun v ↦ w0 + v + (L : ℂ) * I
  have hŵ : ∀ v ∈ [[-D.d, D.d]], ŵ v ∈ ball w0 D.ρ1 := fun v hv ↦ by
    rw [uIcc_of_le (by linarith [D.hd])] at hv
    exact D.hw_mem (abs_le.2 hv) (by positivity) (by simp only [L]; linarith)
  have hu : ∀ v : ℝ, (((-(π / 6) + v : ℝ) : ℂ) + (L : ℂ) * I) + π / 2 = ŵ v := fun v ↦ by
    simp only [ŵ]; rw [w0]; push_cast; ring
  -- the model integral
  have hdm : ∀ v ∈ [[-D.d, D.d]], HasDerivAt (fun v : ℝ ↦ Pm (ŵ v)) (mW τ (ŵ v)) v := by
    intro v hv
    have hmem : (v : ℂ) + (w0 + (L : ℂ) * I) ∈ ball w0 D.ρ1 := by
      rw [show (v : ℂ) + (w0 + (L : ℂ) * I) = ŵ v by simp only [ŵ]; ring]; exact hŵ v hv
    have h := ((hPm _ hmem).comp_add_const (v : ℂ) (w0 + (L : ℂ) * I)).comp_ofReal
    have e : (fun x : ℝ ↦ Pm ((x : ℂ) + (w0 + (L : ℂ) * I))) = fun x ↦ Pm (ŵ x) :=
      funext fun x ↦ by simp only [ŵ]; congr 1; ring
    rw [e, show (v : ℂ) + (w0 + (L : ℂ) * I) = ŵ v by simp only [ŵ]; ring] at h
    exact h
  have hmc : ContinuousOn (fun v : ℝ ↦ mW τ (ŵ v)) [[-D.d, D.d]] := fun v hv ↦
    ((((differentiableOn_mW τ).differentiableAt (isOpen_GdW.mem_nhds
      (D.hball (ball_subset_closedBall (hŵ v hv))))).continuousAt).comp
      (f := ŵ) (by fun_prop)).continuousWithinAt
  have hmi : IntervalIntegrable (fun v : ℝ ↦ mW τ (ŵ v)) volume (-D.d) D.d :=
    hmc.intervalIntegrable
  have hI : ∫ v in (-D.d)..D.d, mW τ (ŵ v) = Pm (ŵ D.d) - Pm (ŵ (-D.d)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdm hmi
  have e1 : ŵ D.d = w0 + D.d + ((t / 2 : ℝ) : ℂ) * I := rfl
  have e2 : ŵ (-D.d) = w0 - D.d + ((t / 2 : ℝ) : ℂ) * I := by
    simp only [ŵ, L]; push_cast; ring
  rw [← e1, ← e2, ← hI, ← intervalIntegral.integral_const_mul]
  have hFi : IntervalIntegrable (fun v : ℝ ↦ FI τ (((-(π / 6) + v : ℝ) : ℂ) + (L : ℂ) * I))
      volume (-D.d) D.d :=
    ((continuous_FI_line hτ (by positivity : (0 : ℝ) < L)).comp
      (continuous_const.add continuous_id)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hFi (hmi.const_mul _)]
  have hb : ∀ v ∈ Ι (-D.d) D.d, ‖FI τ (((-(π / 6) + v : ℝ) : ℂ) + (L : ℂ) * I) -
      cexp (-(π / 4 : ℂ) * I) * mW τ (ŵ v)‖ ≤
      MA * Real.exp ((A1 / τ).re + MΦ / 2) * (CT * Real.exp (-(1 / (t * (1 + σ ^ 2))) / 4)) := by
    intro v hv
    have hv' : v ∈ [[-D.d, D.d]] := uIoc_subset_uIcc hv
    have hvd : |v| ≤ D.d := by rw [uIcc_of_le (by linarith [D.hd])] at hv'; exact abs_le.2 hv'
    have him : 0 < (((-(π / 6) + v : ℝ) : ℂ) + (L : ℂ) * I).im := by
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add, L]; positivity
    rw [FI_eq hτ him, hu, mW, brW]
    have e : cexp (-(π / 4 : ℂ) * I) * V210.Aamp (ŵ v) * cexp (PhiW (ŵ v) / τ) *
        (1 + V210.LapE τ (ŵ v)) - cexp (-(π / 4 : ℂ) * I) * (V210.Aamp (ŵ v) *
          cexp (PhiW (ŵ v) / τ) * (1 + ∫ x in (0 : ℝ)..(1 / 2), cexp (-(x : ℂ) / τ) *
            Econv (ŵ v, (x : ℂ)))) =
        cexp (-(π / 4 : ℂ) * I) * V210.Aamp (ŵ v) * cexp (PhiW (ŵ v) / τ) *
          (V210.LapE τ (ŵ v) - ∫ x in (0 : ℝ)..(1 / 2), cexp (-(x : ℂ) / τ) *
            Econv (ŵ v, (x : ℂ))) := by
      ring
    rw [e, norm_mul, norm_mul, norm_mul]
    have hc4 : ‖cexp (-(π / 4 : ℂ) * I)‖ = 1 := by
      rw [show -(π / 4 : ℂ) * I = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hwm := ball_subset_closedBall (hŵ v hv')
    have hA := hMA _ hwm
    have hreal : w0 + (v : ℂ) ∈ closedBall w0 D.ρ1 := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
      linarith [D.hdρ, D.hρ1]
    have hzv : ‖ŵ v - (w0 + v)‖ ≤ t / 2 := by
      simp only [ŵ, L]
      rw [show w0 + (v : ℂ) + ((t / 2 : ℝ) : ℂ) * I - (w0 + v) = ((t / 2 : ℝ) : ℂ) * I by ring,
        norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
    have hre := D.re_PhiW_le hMΦ hMΦ0 hreal hwm ht hσ0 hzv
    have hq : 0 ≤ 3 / 8 * v ^ 2 * (1 / (t * (1 + σ ^ 2))) := by positivity
    have hE : Real.exp (PhiW (ŵ v) / τ).re ≤ Real.exp ((A1 / τ).re + MΦ / 2) :=
      Real.exp_le_exp.2 (by linarith)
    have hT := lapE_tail (w := ŵ v) ht ht1 hσ2 (by simp [ŵ, L, w0])
    rw [hc4, one_mul, Complex.norm_exp]
    exact mul_le_mul (mul_le_mul hA hE (Real.exp_pos _).le ((norm_nonneg _).trans hA)) hT
      (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hA) (Real.exp_pos _).le)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
  rw [show D.d - -D.d = 2 * D.d by ring, abs_of_pos (by linarith [D.hd])]
  ring


/-! ### The contour -/

lemma im_inv_tau {t σ : ℝ} (ht : 0 < t) :
    (1 / ((t : ℂ) * (1 + σ * I))).im = -σ * (1 / (t * (1 + σ ^ 2))) := by
  have h1 : (1 : ℝ) + σ ^ 2 ≠ 0 := by positivity
  rw [one_div, inv_im, normSq_apply]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im, one_re, one_im, I_re, I_im]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_add]
  field_simp

lemma norm_gauss_le {t σ : ℝ} (ht : 0 < t) (hσ : 0 ≤ σ) {s : ℂ} {m : ℝ}
    (hm : m ≤ s.re ^ 2 - s.im ^ 2) (hri : 0 ≤ s.re * s.im) :
    ‖cexp (-s ^ 2 / (2 * ((t : ℂ) * (1 + σ * I))))‖ ≤
      Real.exp (-(m / 2 * (1 / (t * (1 + σ ^ 2))))) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have e : ∀ τ : ℂ, -s ^ 2 / (2 * τ) = ((-(1 / 2) : ℝ) : ℂ) * (s ^ 2 * (1 / τ)) := fun τ ↦ by
    push_cast; ring
  have hκ : 0 ≤ 1 / (t * (1 + σ ^ 2)) := by positivity
  rw [e, re_ofReal_mul, mul_re, V210.re_inv_tau ht, im_inv_tau ht]
  have h2 : (s ^ 2).re = s.re ^ 2 - s.im ^ 2 := by rw [sq, mul_re]; ring
  have h3 : (s ^ 2).im = 2 * s.re * s.im := by rw [sq, mul_im]; ring
  rw [h2, h3]
  nlinarith [mul_nonneg (mul_nonneg hσ hri) hκ]


lemma exists_Pm (τ : ℂ) : ∃ Pm : ℂ → ℂ, ∀ z ∈ ball w0 D.ρ1, HasDerivAt Pm (mW τ z) z :=
  ((differentiableOn_mW τ).mono (ball_subset_closedBall.trans D.hball)).isExactOn_ball

/-- The integrand of the `𝗌`-plane. -/
def gS (τ s : ℂ) : ℂ := cexp (-s ^ 2 / (2 * τ)) * (aS D.uh s * brW τ (D.uh s))

lemma mW_uh {s : ℂ} (hs : s ∈ ball (0 : ℂ) D.R) (τ : ℂ) :
    mW τ (D.uh s) * deriv D.uh s = cexp (A1 / τ) * D.gS τ s := by
  rw [mW, D.phi s hs, gS, aS, show (A1 - s ^ 2 / 2) / τ = A1 / τ + -s ^ 2 / (2 * τ) by ring,
    Complex.exp_add]
  ring

lemma hasDerivAt_Q {τ : ℂ} {Pm : ℂ → ℂ} (hPm : ∀ z ∈ ball w0 D.ρ1, HasDerivAt Pm (mW τ z) z)
    {s : ℂ} (hs : s ∈ ball (0 : ℂ) D.R) :
    HasDerivAt (fun s ↦ Pm (D.uh s)) (cexp (A1 / τ) * D.gS τ s) s := by
  have hu := (D.diff.differentiableAt (isOpen_ball.mem_nhds hs)).hasDerivAt
  rw [← D.mW_uh hs]
  exact (hPm _ (D.maps hs)).comp s hu

lemma differentiableAt_gS (τ : ℂ) {s : ℂ} (hs : s ∈ ball (0 : ℂ) D.R) :
    DifferentiableAt ℂ (D.gS τ) s := by
  have hu := D.diff.differentiableAt (isOpen_ball.mem_nhds hs)
  have hg : D.uh s ∈ GdW := D.hball (ball_subset_closedBall (D.maps hs))
  have hb := ((differentiableOn_brW τ).differentiableAt (isOpen_GdW.mem_nhds hg)).comp s hu
  exact (by fun_prop : DifferentiableAt ℂ (fun s : ℂ ↦ cexp (-s ^ 2 / (2 * τ))) s).mul
    ((differentiableAt_aS' D.hypL hs).mul hb)

/-- A piece of the `𝗌`-plane path. -/
lemma s_seg {t σ : ℝ} (ht : 0 < t) (hσ : 0 ≤ σ) {Pm : ℂ → ℂ}
    (hPm : ∀ z ∈ ball w0 D.ρ1, HasDerivAt Pm (mW ((t : ℂ) * (1 + σ * I)) z) z) {Ma ME : ℝ}
    (hMa : ∀ s ∈ closedBall (0 : ℂ) D.Rp, ‖aS D.uh s‖ ≤ Ma)
    (hME : ∀ w ∈ closedBall w0 D.ρ1, ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖Econv (w, (x : ℂ))‖ ≤ ME)
    {p q : ℂ} {m : ℝ} (hseg : ∀ θ ∈ Icc (0 : ℝ) 1, p + θ * (q - p) ∈ closedBall (0 : ℂ) D.Rp ∧
      m ≤ (p + θ * (q - p)).re ^ 2 - (p + θ * (q - p)).im ^ 2 ∧
      0 ≤ (p + θ * (q - p)).re * (p + θ * (q - p)).im) :
    ‖Pm (D.uh q) - Pm (D.uh p)‖ ≤ Real.exp ((A1 / ((t : ℂ) * (1 + σ * I))).re) *
      (Real.exp (-(m / 2 * (1 / (t * (1 + σ ^ 2))))) * (Ma * (1 + ME))) * ‖q - p‖ := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hsub : closedBall (0 : ℂ) D.Rp ⊆ ball 0 D.R := closedBall_subset_ball D.Rp_lt
  refine seg_bound (f := fun s ↦ Pm (D.uh s)) (f' := fun s ↦ cexp (A1 / τ) * D.gS τ s)
    (fun θ hθ ↦ D.hasDerivAt_Q hPm (hsub (hseg θ hθ).1)) fun θ hθ ↦ ?_
  obtain ⟨h1, h2, h3⟩ := hseg θ hθ
  set z := p + θ * (q - p)
  rw [norm_mul, Complex.norm_exp, gS, norm_mul, norm_mul]
  have hg := norm_gauss_le ht hσ h2 h3
  have ha := hMa z h1
  have hb := D.norm_brW_le hME (ball_subset_closedBall (D.maps (hsub h1))) ht (σ := σ)
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans ha
  gcongr

/-- A vertical piece in the `û`-plane, at `π/3 + v`. -/
lemma u_vert {t σ : ℝ} (ht : 0 < t) (ht0 : t ≤ D.t0) (hσ : 0 ≤ σ) {Pm : ℂ → ℂ}
    (hPm : ∀ z ∈ ball w0 D.ρ1, HasDerivAt Pm (mW ((t : ℂ) * (1 + σ * I)) z) z) {MA ME MΦ : ℝ}
    (hMA : ∀ w ∈ closedBall w0 D.ρ1, ‖V210.Aamp w‖ ≤ MA)
    (hME : ∀ w ∈ closedBall w0 D.ρ1, ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖Econv (w, (x : ℂ))‖ ≤ ME)
    (hMΦ : ∀ w ∈ closedBall w0 D.ρ1, ∀ z ∈ closedBall w0 D.ρ1, ‖PhiW z - PhiW w‖ ≤ MΦ * ‖z - w‖)
    (hMΦ0 : 0 ≤ MΦ) {v : ℝ} (hv : |v| ≤ D.d) :
    ‖Pm (w0 + v + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 + v)‖ ≤
      MA * Real.exp ((A1 / ((t : ℂ) * (1 + σ * I))).re - 3 / 8 * v ^ 2 *
        (1 / (t * (1 + σ ^ 2))) + MΦ / 2) * (1 + ME) * (t / 2) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have htρ : t ≤ D.ρ1 / 2 := ht0.trans (min_le_right _ _)
  have hreal : w0 + (v : ℂ) ∈ closedBall w0 D.ρ1 := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    linarith [D.hdρ, D.hρ1]
  have hpt : ∀ θ ∈ Icc (0 : ℝ) 1, w0 + v + θ * (w0 + v + ((t / 2 : ℝ) : ℂ) * I - (w0 + v)) =
      w0 + v + ((θ * (t / 2) : ℝ) : ℂ) * I := fun θ _ ↦ by push_cast; ring
  have hmem : ∀ θ ∈ Icc (0 : ℝ) 1, w0 + v + ((θ * (t / 2) : ℝ) : ℂ) * I ∈ ball w0 D.ρ1 :=
    fun θ hθ ↦ D.hw_mem hv (by have := hθ.1; positivity) (by nlinarith [hθ.2, hθ.1])
  have hb := seg_bound (f := Pm) (f' := mW τ) (a := w0 + v)
    (b := w0 + v + ((t / 2 : ℝ) : ℂ) * I) (C := MA * Real.exp ((A1 / τ).re - 3 / 8 * v ^ 2 *
        (1 / (t * (1 + σ ^ 2))) + MΦ / 2) * (1 + ME))
    (fun θ hθ ↦ by rw [hpt θ hθ]; exact hPm _ (hmem θ hθ)) fun θ hθ ↦ by
      rw [hpt θ hθ]
      have hz := ball_subset_closedBall (hmem θ hθ)
      refine (D.norm_mW_le hMA hME hz ht).trans ?_
      have hzv : ‖w0 + v + ((θ * (t / 2) : ℝ) : ℂ) * I - (w0 + v)‖ ≤ t / 2 := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (by have := hθ.1; positivity)]
        nlinarith [hθ.2, hθ.1]
      have hre := D.re_PhiW_le hMΦ hMΦ0 hreal hz ht hσ hzv
      have hMA0 : 0 ≤ MA := (norm_nonneg _).trans (hMA _ hz)
      have hME0 : 0 ≤ 1 + ME := by
        have := (norm_nonneg _).trans (hME _ hz 0 ⟨le_rfl, by norm_num⟩); linarith
      gcongr
  refine hb.trans (le_of_eq ?_)
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg (by positivity)]


/-- The gain on the `𝗌`-plane path: `min(Re 𝗌⁺², Re 𝗌⁻²)`. -/
def gp : ℝ := min (D.sp.re ^ 2 - D.sp.im ^ 2) (D.sm.re ^ 2 - D.sm.im ^ 2)

lemma gp_le_rr : D.gp ≤ D.rr ^ 2 := by
  have h1 : D.gp ≤ D.sp.re ^ 2 := (min_le_left _ _).trans (by nlinarith [sq_nonneg D.sp.im])
  have h2 : D.gp ≤ D.sm.re ^ 2 := (min_le_right _ _).trans (by nlinarith [sq_nonneg D.sm.im])
  have hr := D.rr_pos
  rcases min_cases D.sp.re (-D.sm.re) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [rr, h]; exact h1
  · rw [rr, h, neg_sq]; exact h2

lemma rr_le_gp : D.rr ^ 2 / 2 ≤ D.gp := by
  have hr := D.rr_pos
  have h1 : D.rr ≤ D.sp.re := min_le_left _ _
  have h2 : D.rr ≤ -D.sm.re := min_le_right _ _
  have hc1 := D.sp_cone
  have hc2 := D.sm_cone
  refine le_min ?_ ?_
  · nlinarith
  · nlinarith

lemma gp_pos : 0 < D.gp := lt_of_lt_of_le (by have := D.rr_pos; positivity) D.rr_le_gp

lemma s_seg2 {t σ : ℝ} (ht : 0 < t) (hσ : 0 ≤ σ) {Pm : ℂ → ℂ}
    (hPm : ∀ z ∈ ball w0 D.ρ1, HasDerivAt Pm (mW ((t : ℂ) * (1 + σ * I)) z) z) {Ma ME : ℝ}
    (hMa : ∀ s ∈ closedBall (0 : ℂ) D.Rp, ‖aS D.uh s‖ ≤ Ma) (hMa0 : 0 ≤ Ma) (hME0 : 0 ≤ 1 + ME)
    (hME : ∀ w ∈ closedBall w0 D.ρ1, ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖Econv (w, (x : ℂ))‖ ≤ ME)
    {p q : ℂ} (hseg : ∀ θ ∈ Icc (0 : ℝ) 1, p + θ * (q - p) ∈ closedBall (0 : ℂ) D.Rp ∧
      D.gp ≤ (p + θ * (q - p)).re ^ 2 - (p + θ * (q - p)).im ^ 2 ∧
      0 ≤ (p + θ * (q - p)).re * (p + θ * (q - p)).im) :
    ‖Pm (D.uh q) - Pm (D.uh p)‖ ≤ Real.exp ((A1 / ((t : ℂ) * (1 + σ * I))).re) *
      (Real.exp (-(D.gp / 2 * (1 / (t * (1 + σ ^ 2))))) * (Ma * (1 + ME))) *
        (2 * D.Rp) := by
  refine (D.s_seg ht hσ hPm hMa hME hseg).trans ?_
  have hp := (hseg 0 ⟨le_rfl, zero_le_one⟩).1
  have hq := (hseg 1 ⟨zero_le_one, le_rfl⟩).1
  simp only [ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul, add_sub_cancel] at hp hq
  rw [mem_closedBall_zero_iff] at hp hq
  gcongr
  exact (norm_sub_le _ _).trans (by linarith)

lemma seg_re (p q : ℂ) (θ : ℝ) : (p + θ * (q - p)).re = p.re + θ * (q.re - p.re) := by simp
lemma seg_im (p q : ℂ) (θ : ℝ) : (p + θ * (q - p)).im = p.im + θ * (q.im - p.im) := by simp

lemma norm_le_of {z w : ℂ} (h : z.re ^ 2 + z.im ^ 2 ≤ w.re ^ 2 + w.im ^ 2) : ‖z‖ ≤ ‖w‖ := by
  rw [norm_eq_sqrt_sq_add_sq z, norm_eq_sqrt_sq_add_sq w]; exact Real.sqrt_le_sqrt h

lemma sp_le : ‖D.sp‖ ≤ D.Rp := le_max_left _ _
lemma sm_le : ‖D.sm‖ ≤ D.Rp := le_max_right _ _
lemma rr_le_sp : D.rr ≤ D.sp.re := min_le_left _ _
lemma rr_le_sm : D.rr ≤ -D.sm.re := min_le_right _ _

/-- The central piece: `Pm(û(r)) − Pm(û(−r)) = e^{A₁/τ}∫_{−r}^{r} g`. -/
lemma central {τ : ℂ} {Pm : ℂ → ℂ} (hPm : ∀ z ∈ ball w0 D.ρ1, HasDerivAt Pm (mW τ z) z) :
    Pm (D.uh D.rr) - Pm (D.uh (-D.rr : ℝ)) =
      cexp (A1 / τ) * ∫ s in (-D.rr)..D.rr, D.gS τ s := by
  have hb : ∀ x ∈ [[-D.rr, D.rr]], (x : ℂ) ∈ ball (0 : ℂ) D.R := fun x hx ↦ by
    rw [uIcc_of_le (by linarith [D.rr_pos])] at hx
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.2 hx).trans_lt D.rr_lt_R
  rw [← intervalIntegral.integral_const_mul]
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ Pm (D.uh x))
    (fun x hx ↦ (D.hasDerivAt_Q hPm (hb x hx)).comp_ofReal) (ContinuousOn.intervalIntegrable ?_)
  intro x hx
  exact (continuousAt_const.mul ((D.differentiableAt_gS τ (hb x hx)).continuousAt.comp
    (f := ((↑) : ℝ → ℂ)) continuous_ofReal.continuousAt)).continuousWithinAt

/-- The `𝗌`-plane path: `Pm(û(𝗌⁺)) − Pm(û(𝗌⁻)) − e^{A₁/τ}∫_{−r}^{r} g` is small. -/
lemma s_path {t σ : ℝ} (ht : 0 < t) (hσ : 0 ≤ σ) {Pm : ℂ → ℂ}
    (hPm : ∀ z ∈ ball w0 D.ρ1, HasDerivAt Pm (mW ((t : ℂ) * (1 + σ * I)) z) z) {Ma ME : ℝ}
    (hMa : ∀ s ∈ closedBall (0 : ℂ) D.Rp, ‖aS D.uh s‖ ≤ Ma) (hMa0 : 0 ≤ Ma) (hME0 : 0 ≤ 1 + ME)
    (hME : ∀ w ∈ closedBall w0 D.ρ1, ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖Econv (w, (x : ℂ))‖ ≤ ME) :
    ‖Pm (D.uh D.sp) - Pm (D.uh D.sm) - cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
        ∫ s in (-D.rr)..D.rr, D.gS ((t : ℂ) * (1 + σ * I)) s‖ ≤
      4 * (Real.exp ((A1 / ((t : ℂ) * (1 + σ * I))).re) *
        (Real.exp (-(D.gp / 2 * (1 / (t * (1 + σ ^ 2))))) * (Ma * (1 + ME))) *
          (2 * D.Rp)) := by
  set B := Real.exp ((A1 / ((t : ℂ) * (1 + σ * I))).re) *
    (Real.exp (-(D.gp / 2 * (1 / (t * (1 + σ ^ 2))))) * (Ma * (1 + ME))) * (2 * D.Rp)
  have hr := D.rr_pos
  have h1 := D.rr_le_sp
  have h2 := D.rr_le_sm
  have hc1 := D.sp_cone
  have hc2 := D.sm_cone
  have hsp := D.sp_le
  have hsm := D.sm_le
  have hpi := D.sp_im
  have hmi := D.sm_im
  have hsr := re_le_norm D.sp
  have hsr' : -D.sm.re ≤ ‖D.sm‖ := by have := abs_re_le_norm D.sm; rw [abs_le] at this; linarith
  have hz := fun (z : ℂ) ↦ norm_nonneg z
  have hg1 : D.gp ≤ D.sp.re ^ 2 - D.sp.im ^ 2 := min_le_left _ _
  have hg2 : D.gp ≤ D.sm.re ^ 2 - D.sm.im ^ 2 := min_le_right _ _
  have hgr := D.gp_le_rr
  -- the four pieces
  have P1 := D.s_seg2 ht hσ hPm hMa hMa0 hME0 hME (p := (D.sp.re : ℂ)) (q := D.sp) fun θ hθ ↦ by
    rw [seg_re, seg_im]
    simp only [ofReal_re, ofReal_im, sub_self, mul_zero, add_zero, zero_add, sub_zero]
    obtain ⟨hθ0, hθ1⟩ := hθ
    have hq : (θ * D.sp.im) ^ 2 ≤ D.sp.im ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    have hr2 : D.rr ^ 2 ≤ D.sp.re ^ 2 := pow_le_pow_left₀ hr.le h1 2
    refine ⟨?_, by linarith, ?_⟩
    · rw [mem_closedBall_zero_iff]
      refine (norm_le_of (w := D.sp) ?_).trans hsp
      simp only [seg_re, seg_im, ofReal_re, ofReal_im, sub_self, mul_zero, add_zero, zero_add,
        sub_zero]
      linarith
    · have := D.sp_re; positivity
  have P2 := D.s_seg2 ht hσ hPm hMa hMa0 hME0 hME (p := (D.rr : ℂ)) (q := (D.sp.re : ℂ))
    fun θ hθ ↦ by
    rw [seg_re, seg_im]
    simp only [ofReal_re, ofReal_im, sub_self, mul_zero, add_zero]
    obtain ⟨hθ0, hθ1⟩ := hθ
    have hlo : D.rr ≤ D.rr + θ * (D.sp.re - D.rr) := by nlinarith
    have hhi : D.rr + θ * (D.sp.re - D.rr) ≤ D.sp.re := by nlinarith
    refine ⟨?_, ?_, by simp⟩
    · rw [mem_closedBall_zero_iff]
      refine (norm_le_of (w := D.sp) ?_).trans hsp
      simp only [seg_re, seg_im, ofReal_re, ofReal_im, sub_self, mul_zero, add_zero]
      nlinarith
    · nlinarith
  have P3 := D.s_seg2 ht hσ hPm hMa hMa0 hME0 hME (p := (D.sm.re : ℂ)) (q := ((-D.rr : ℝ) : ℂ))
    fun θ hθ ↦ by
    rw [seg_re, seg_im]
    simp only [ofReal_re, ofReal_im, sub_self, mul_zero, add_zero]
    obtain ⟨hθ0, hθ1⟩ := hθ
    have hlo : D.sm.re ≤ D.sm.re + θ * (-D.rr - D.sm.re) := by nlinarith
    have hhi : D.sm.re + θ * (-D.rr - D.sm.re) ≤ -D.rr := by nlinarith
    refine ⟨?_, ?_, by simp⟩
    · rw [mem_closedBall_zero_iff]
      refine (norm_le_of (w := D.sm) ?_).trans hsm
      simp only [seg_re, seg_im, ofReal_re, ofReal_im, sub_self, mul_zero, add_zero]
      nlinarith
    · nlinarith
  have P4 := D.s_seg2 ht hσ hPm hMa hMa0 hME0 hME (p := D.sm) (q := (D.sm.re : ℂ)) fun θ hθ ↦ by
    rw [seg_re, seg_im]
    simp only [ofReal_re, ofReal_im, sub_self, mul_zero, add_zero, zero_sub]
    obtain ⟨hθ0, hθ1⟩ := hθ
    have hk : 0 ≤ 1 - θ := by linarith
    have e : D.sm.im + θ * -D.sm.im = (1 - θ) * D.sm.im := by ring
    rw [e]
    have hq : ((1 - θ) * D.sm.im) ^ 2 ≤ D.sm.im ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    have hr2 : D.rr ^ 2 ≤ D.sm.re ^ 2 := by
      have := pow_le_pow_left₀ hr.le h2 2; rwa [neg_sq] at this
    refine ⟨?_, by linarith, ?_⟩
    · rw [mem_closedBall_zero_iff]
      refine (norm_le_of (w := D.sm) ?_).trans hsm
      simp only [seg_re, seg_im, ofReal_re, ofReal_im, sub_self, mul_zero, add_zero, zero_sub, e]
      linarith
    · have h := mul_nonneg_of_nonpos_of_nonpos D.sm_re.le hmi.le
      have := mul_nonneg hk h
      linarith [show D.sm.re * ((1 - θ) * D.sm.im) = (1 - θ) * (D.sm.re * D.sm.im) by ring]
  have hC := D.central hPm (τ := (t : ℂ) * (1 + σ * I))
  have e : Pm (D.uh D.sp) - Pm (D.uh D.sm) - cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
      ∫ s in (-D.rr)..D.rr, D.gS ((t : ℂ) * (1 + σ * I)) s =
      (Pm (D.uh D.sp) - Pm (D.uh (D.sp.re : ℂ))) + (Pm (D.uh (D.sp.re : ℂ)) - Pm (D.uh D.rr)) +
      (Pm (D.uh ((-D.rr : ℝ) : ℂ)) - Pm (D.uh (D.sm.re : ℂ))) +
      (Pm (D.uh (D.sm.re : ℂ)) - Pm (D.uh D.sm)) := by
    rw [← hC]; ring
  rw [e]
  refine (norm_add₄_le).trans ?_
  linarith


lemma gain {g κ₀ κ : ℝ} (hg : κ₀ ≤ g) (hκ : 0 ≤ κ) : Real.exp (-(g * κ)) ≤ Real.exp (-(κ₀ * κ)) :=
  Real.exp_le_exp.2 (by nlinarith)

/-- The decay rate of the remainder of `laplace`: `κ₀ = min(11d²/32, ¼, g/2)`, `g = gp`. -/
def κL (D : SaddleData) : ℝ := min (min (11 / 32 * D.d ^ 2) (1 / 4)) (D.gp / 2)

lemma κL_pos (D : SaddleData) : 0 < D.κL :=
  lt_min (lt_min (by have := D.hd; positivity) (by norm_num)) (by have := D.gp_pos; positivity)

/-- The rate in terms of `r` alone (as used for `saddleX`). -/
lemma κL_ge (D : SaddleData) : min (min (11 / 32 * D.d ^ 2) (1 / 4)) (D.rr ^ 2 / 4) ≤ D.κL :=
  min_le_min_left _ (by linarith [D.rr_le_gp])

/-- **Lemma P246 (b)**, soft form, for given `SaddleData`, with `κ₀ = D.κL`. -/
theorem laplaceX (D : SaddleData) : ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
    0 ≤ σ → σ ≤ √15 → ∃ ε : ℂ,
      V189.gc I ((t : ℂ) * (1 + σ * I)) = (2 * π * ((t : ℂ) * (1 + σ * I))) ^ (-(1 / 2 : ℂ)) *
        cexp ((t : ℂ) * (1 + σ * I) / 8) * cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
        ((∫ x in (0 : ℝ)..(D.rr ^ 2 / 2), cexp (-(x : ℂ) / ((t : ℂ) * (1 + σ * I))) *
          (((√x)⁻¹ : ℝ) : ℂ) * (cexp (-(π / 4 : ℂ) * I) * bB D.uh x)) + ε) ∧
      ‖ε‖ ≤ C / t * Real.exp (-(D.κL * (1 / (t * (1 + σ ^ 2))))) := by
  obtain ⟨MA, ME, MΦ, Ma, hMA0, hME0, hMΦ0, hMa0, hMA, hME, hMΦ, hMa⟩ := D.exists_bounds
  obtain ⟨Ce, hCe⟩ := norm_epsL_le D.hypL D.rr_pos D.rr_lt_R
  have hr := D.rr_pos
  have hd := D.hd
  set κ₀ := D.κL
  have hκ1 : κ₀ ≤ 11 / 32 * D.d ^ 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ₀ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : κ₀ ≤ D.gp / 2 := min_le_right _ _
  have hgr := D.gp_le_rr
  have hκ0 : 0 < κ₀ := D.κL_pos
  set C := CF + 2 * D.d * MA * Real.exp (MΦ / 2) * CT + MA * Real.exp (MΦ / 2) * (1 + ME) +
    8 * (Ma * (1 + ME)) * D.Rp + max Ce 0 + MA * Real.exp (MΦ / 2) * (1 + ME)
  refine ⟨D.t0, C, D.t0_pos, fun t σ ht ht0 hσ0 hσ ↦ ?_⟩
  have ht1 : t ≤ 1 / 2 := ht0.trans (min_le_left _ _)
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hτ : 0 < τ.re := by simpa [τ] using ht
  set κ := 1 / (t * (1 + σ ^ 2))
  have hκ : 0 ≤ κ := by positivity
  set Ek := Real.exp (-(κ₀ * κ))
  set A := cexp (A1 / τ)
  set eA := Real.exp (A1 / τ).re
  have hA : ‖A‖ = eA := Complex.norm_exp _
  have hA0 : A ≠ 0 := Complex.exp_ne_zero _
  have heA : 0 < eA := Real.exp_pos _
  have he4 : ‖cexp (-(π / 4 : ℂ) * I)‖ = 1 := by
    rw [show -(π / 4 : ℂ) * I = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  set e4 := cexp (-(π / 4 : ℂ) * I)
  obtain ⟨Pm, hPm⟩ := D.exists_Pm τ
  set Iline := ∫ v : ℝ, FI τ (v + ((t / 2 : ℝ) : ℂ) * I)
  set Nn := ∫ v in (-D.d)..D.d, FI τ (((-(π / 6) + v : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I)
  set X := Pm (w0 + D.d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 - D.d + ((t / 2 : ℝ) : ℂ) * I)
  set Lap := ∫ x in (0 : ℝ)..(D.rr ^ 2 / 2), cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) *
    bB D.uh x
  set Lap' := ∫ x in (0 : ℝ)..(D.rr ^ 2 / 2), cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) *
    (e4 * bB D.uh x)
  have hLap : Lap' = e4 * Lap := by
    simp only [Lap', Lap]
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext x; ring
  have hG : ∫ s in (-D.rr)..D.rr, D.gS τ s = Lap + epsL D.uh τ D.rr :=
    piece_eqL D.hypL D.rr_pos D.rr_lt_R τ
  refine ⟨A⁻¹ * Iline - Lap', ?_, ?_⟩
  · rw [gc_eq_FI hτ (by positivity : (0 : ℝ) < t / 2)]
    change _ * Iline = _
    rw [mul_assoc _ A, add_sub_cancel, ← mul_assoc A, mul_inv_cancel₀ hA0, one_mul]
  -- the bound
  have hF := D.line_split ht ht1 hσ0 hσ
  have hN := D.near_model ht ht0 hσ0 hσ hMA hMΦ hMΦ0 hPm
  have hU1 := D.u_vert ht ht0 hσ0 hPm hMA hME hMΦ hMΦ0 (v := D.d) (by rw [abs_of_pos hd])
  have hU2 := D.u_vert ht ht0 hσ0 hPm hMA hME hMΦ hMΦ0 (v := -D.d) (by rw [abs_neg, abs_of_pos hd])
  have e2 : w0 + ((-D.d : ℝ) : ℂ) = w0 - D.d := by push_cast; ring
  rw [e2, neg_sq] at hU2
  have hS := D.s_path ht hσ0 hPm hMa hMa0 (by linarith) hME
  rw [D.sp_eq, D.sm_eq, hG] at hS
  have hE := hCe t σ ht
  -- the decomposition
  have hdec : Iline - A * Lap' = (Iline - Nn) + (Nn - e4 * X) +
      e4 * ((Pm (w0 + D.d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 + D.d)) -
        (Pm (w0 - D.d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 - D.d))) +
      e4 * (Pm (w0 + D.d) - Pm (w0 - D.d) - A * (Lap + epsL D.uh τ D.rr)) +
      e4 * A * epsL D.uh τ D.rr := by
    rw [hLap]; ring
  have hU : ‖(Pm (w0 + D.d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 + D.d)) -
        (Pm (w0 - D.d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 - D.d))‖ ≤
      2 * (MA * Real.exp ((A1 / τ).re - 3 / 8 * D.d ^ 2 * κ + MΦ / 2) * (1 + ME) * (t / 2)) :=
    (norm_sub_le _ _).trans (by linarith)
  have hsum : ‖Iline - A * Lap'‖ ≤ CF / t * eA * Real.exp (-(11 / 32 * D.d ^ 2 * κ)) +
      2 * D.d * (MA * Real.exp ((A1 / τ).re + MΦ / 2) * (CT * Real.exp (-κ / 4))) +
      2 * (MA * Real.exp ((A1 / τ).re - 3 / 8 * D.d ^ 2 * κ + MΦ / 2) * (1 + ME) * (t / 2)) +
      4 * (eA * (Real.exp (-(D.gp / 2 * κ)) * (Ma * (1 + ME))) * (2 * D.Rp)) +
      eA * (Ce * Real.exp (-(D.rr ^ 2 / 2 * κ))) := by
    rw [hdec]
    refine (norm_add_le _ _).trans (add_le_add (norm_add₄_le.trans ?_) ?_)
    · rw [norm_mul, norm_mul, he4, one_mul, one_mul]
      linarith
    · rw [norm_mul, norm_mul, he4, hA, one_mul]
      exact mul_le_mul_of_nonneg_left hE heA.le
  -- each term
  have hCF : 0 ≤ CF := by unfold CF; positivity
  have hCT : 0 < CT := by unfold CT; positivity
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hKe : ∀ K : ℝ, 0 ≤ K → K ≤ K / t := fun K hK ↦ le_div_self hK ht (by linarith)
  have T1 : CF / t * eA * Real.exp (-(11 / 32 * D.d ^ 2 * κ)) ≤ eA * (CF / t * Ek) := by
    have := gain hκ1 hκ (g := 11 / 32 * D.d ^ 2)
    rw [show CF / t * eA * Real.exp (-(11 / 32 * D.d ^ 2 * κ)) =
      eA * (CF / t * Real.exp (-(11 / 32 * D.d ^ 2 * κ))) by ring]
    gcongr
  have T2 : 2 * D.d * (MA * Real.exp ((A1 / τ).re + MΦ / 2) * (CT * Real.exp (-κ / 4))) ≤
      eA * (2 * D.d * MA * Real.exp (MΦ / 2) * CT / t * Ek) := by
    have h := gain hκ2 hκ (g := 1 / 4)
    rw [show -(1 / 4 * κ) = -κ / 4 by ring] at h
    have hK := hKe (2 * D.d * MA * Real.exp (MΦ / 2) * CT) (by positivity)
    rw [Real.exp_add]
    calc _ = eA * (2 * D.d * MA * Real.exp (MΦ / 2) * CT * Real.exp (-κ / 4)) := by ring
      _ ≤ eA * (2 * D.d * MA * Real.exp (MΦ / 2) * CT / t * Ek) := by gcongr
  have T3 : 2 * (MA * Real.exp ((A1 / τ).re - 3 / 8 * D.d ^ 2 * κ + MΦ / 2) * (1 + ME) *
      (t / 2)) ≤ eA * (MA * Real.exp (MΦ / 2) * (1 + ME) / t * Ek) := by
    have h := gain (show κ₀ ≤ 3 / 8 * D.d ^ 2 by linarith [sq_nonneg D.d]) hκ
    have hK0 : 0 ≤ MA * Real.exp (MΦ / 2) * (1 + ME) := by positivity
    have ht' : t ≤ 1 / t := by
      rw [le_div_iff₀ ht]; nlinarith
    rw [show (A1 / τ).re - 3 / 8 * D.d ^ 2 * κ + MΦ / 2 =
      (A1 / τ).re + (-(3 / 8 * D.d ^ 2 * κ)) + MΦ / 2 by ring, Real.exp_add, Real.exp_add]
    calc _ = eA * (MA * Real.exp (MΦ / 2) * (1 + ME) * t * Real.exp (-(3 / 8 * D.d ^ 2 * κ))) :=
          by ring
      _ ≤ eA * (MA * Real.exp (MΦ / 2) * (1 + ME) * (1 / t) * Ek) := by gcongr
      _ = _ := by ring
  have T4 : 4 * (eA * (Real.exp (-(D.gp / 2 * κ)) * (Ma * (1 + ME))) * (2 * D.Rp)) ≤
      eA * (8 * (Ma * (1 + ME)) * D.Rp / t * Ek) := by
    have h := gain (show κ₀ ≤ D.gp / 2 by linarith) hκ
    have hRp : 0 ≤ D.Rp := (norm_nonneg _).trans (le_max_left _ _)
    have hK := hKe (8 * (Ma * (1 + ME)) * D.Rp) (by positivity)
    calc _ = eA * (8 * (Ma * (1 + ME)) * D.Rp * Real.exp (-(D.gp / 2 * κ))) := by ring
      _ ≤ eA * (8 * (Ma * (1 + ME)) * D.Rp / t * Ek) := by gcongr
  have T5 : eA * (Ce * Real.exp (-(D.rr ^ 2 / 2 * κ))) ≤ eA * (max Ce 0 / t * Ek) := by
    have h := gain (show κ₀ ≤ D.rr ^ 2 / 2 by linarith [hκ3, hgr, sq_nonneg D.rr]) hκ
    have hK := hKe (max Ce 0) (le_max_right _ _)
    refine mul_le_mul_of_nonneg_left ?_ heA.le
    calc Ce * Real.exp (-(D.rr ^ 2 / 2 * κ)) ≤ max Ce 0 * Real.exp (-(D.rr ^ 2 / 2 * κ)) := by
          gcongr; exact le_max_left _ _
      _ ≤ max Ce 0 / t * Ek := by gcongr
  have hEk : 0 ≤ Ek := (Real.exp_pos _).le
  have hlast : 0 ≤ MA * Real.exp (MΦ / 2) * (1 + ME) / t * Ek := by positivity
  have htot : ‖Iline - A * Lap'‖ ≤ eA * (C / t * Ek) := by
    refine hsum.trans ?_
    have : eA * (C / t * Ek) = eA * (CF / t * Ek) +
        eA * (2 * D.d * MA * Real.exp (MΦ / 2) * CT / t * Ek) +
        eA * (MA * Real.exp (MΦ / 2) * (1 + ME) / t * Ek) +
        eA * (8 * (Ma * (1 + ME)) * D.Rp / t * Ek) + eA * (max Ce 0 / t * Ek) +
        eA * (MA * Real.exp (MΦ / 2) * (1 + ME) / t * Ek) := by
      simp only [C]; ring
    rw [this]
    linarith [mul_nonneg heA.le hlast]
  have e : A⁻¹ * Iline - Lap' = A⁻¹ * (Iline - A * Lap') := by field_simp
  rw [e, norm_mul, norm_inv, hA]
  calc eA⁻¹ * ‖Iline - A * Lap'‖ ≤ eA⁻¹ * (eA * (C / t * Ek)) := by gcongr
    _ = C / t * Ek := by field_simp

/-- **Lemma P246 (b)**, soft form, for given `SaddleData`. -/
theorem laplace (D : SaddleData) : ∃ t₀ C κ₀ : ℝ, 0 < t₀ ∧ 0 < κ₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
    0 ≤ σ → σ ≤ √15 → ∃ ε : ℂ,
      V189.gc I ((t : ℂ) * (1 + σ * I)) = (2 * π * ((t : ℂ) * (1 + σ * I))) ^ (-(1 / 2 : ℂ)) *
        cexp ((t : ℂ) * (1 + σ * I) / 8) * cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
        ((∫ x in (0 : ℝ)..(D.rr ^ 2 / 2), cexp (-(x : ℂ) / ((t : ℂ) * (1 + σ * I))) *
          (((√x)⁻¹ : ℝ) : ℂ) * (cexp (-(π / 4 : ℂ) * I) * bB D.uh x)) + ε) ∧
      ‖ε‖ ≤ C / t * Real.exp (-(κ₀ * (1 / (t * (1 + σ ^ 2))))) := by
  obtain ⟨t₀, C, h1, h⟩ := D.laplaceX
  exact ⟨t₀, C, D.κL, h1, D.κL_pos, h⟩

end SaddleData

/-- **Lemma P246 (b)** of v211, a soft form: the constants are not explicit.

[formalises: v211 Lemma P246 (b)]

Scope: there are `û` analytic on `|𝗌| < R` (with `R ≤ 1`, values in `G`, `Φ̂(û(𝗌)) = A₁ − 𝗌²/2`),
`0 < r < R`, `t₀, κ₀ > 0` and `C` such that for `τ = t(1 + iσ)`, `0 < t ≤ t₀`, `0 ≤ σ ≤ λ = √15`:
`g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}[∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟_i(σ) dσ + ε]` with
`|ε| ≤ C·t^{−1}·e^{−κ₀ϰ}`, `ϰ = Re(1/τ)`, `σ₁ = r²/2`, `𝔟_i = e^{−iπ/4}·bB û`, holomorphic on
`|σ| < R²/2` (`differentiableOn_bB'`); `g_i = gc i` the series of Lemma P184. In place of the
explicit `ρ_i = 0.28`, `σ₁ = 0.2` and `κ₀` of v211 (certified computations), `û` comes from the
holomorphic Morse lemma at the saddle `π/3` (`exists_saddleData`), and `r`, `κ₀`, `t₀` from it;
the arcs of Lemma P245 (c), (d) are replaced by segments in cones about the real `𝗌`-axis. -/
theorem lemmaP246_b : ∃ (uh : ℂ → ℂ) (R r : ℝ), HypL uh R ∧ 0 < r ∧ r < R ∧
    ∃ t₀ C κ₀ : ℝ, 0 < t₀ ∧ 0 < κ₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 → ∃ ε : ℂ,
      V189.gc I ((t : ℂ) * (1 + σ * I)) = (2 * π * ((t : ℂ) * (1 + σ * I))) ^ (-(1 / 2 : ℂ)) *
        cexp ((t : ℂ) * (1 + σ * I) / 8) * cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
        ((∫ x in (0 : ℝ)..(r ^ 2 / 2), cexp (-(x : ℂ) / ((t : ℂ) * (1 + σ * I))) *
          (((√x)⁻¹ : ℝ) : ℂ) * (cexp (-(π / 4 : ℂ) * I) * bB uh x)) + ε) ∧
      ‖ε‖ ≤ C / t * Real.exp (-(κ₀ * (1 / (t * (1 + σ ^ 2))))) := by
  obtain ⟨D⟩ := exists_saddleData
  obtain ⟨t₀, C, κ₀, h1, h2, h⟩ := D.laplace
  exact ⟨D.uh, D.R, D.rr, D.hypL, D.rr_pos, D.rr_lt_R, t₀, C, κ₀, h1, h2, h⟩

end MockTheta.V211
