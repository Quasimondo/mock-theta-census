module

public import MockTheta.N75KGenB
public import MockTheta.N71HLapA
import Mathlib.Tactic

/-!
# The path of Lemma P250 (b) of v212 for an abstract amplitude and kernel: bounds, primitive,
far part

The objects of `N71HLapA` (the Morse coordinate `n71_b_M`, `ρ_G = 0.3855`, the rectangle
`K = n71_h_Kr`, the primitive `Pm = n71_h_Pm`) with `V210.Aamp`, `V210.Econv` replaced by `A`,
`Ke` (`n75_k_Hyp A Ke G`, with `K ⊆ G` and `û(𝗌) ∈ G` on the Morse disc, `n75_k_Geo`), and the
far part for an abstract integrand `H` on the line `Im û = t/2` satisfying the bound of the form
(★) of v189 (`n75_k_line_split`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N75

open V211 (A1 PhiW GdW w0)
open N71

variable {A : ℂ → ℂ} {Ke : ℂ × ℂ → ℂ} {G : Set ℂ}

/-- The geometric hypotheses: `K ⊆ G` and `û(𝗌) = u(𝗌) + π/2 ∈ G` on the Morse disc. -/
structure n75_k_Geo (G : Set ℂ) : Prop where
  Kr : n71_h_Kr ⊆ G
  disc : ∀ s ∈ ball (0 : ℂ) n71_h_R, n71_h_uh s ∈ G

lemma n75_k_hypL (hg : n75_k_Geo G) : n75_k_HypL G n71_h_uh n71_h_R :=
  ⟨n71_h_hypL.pos, n71_h_hypL.le1, n71_h_hypL.diff, fun s hs ↦ hg.disc s hs⟩

variable (A Ke) in
/-- The model `𝔪(û) = A(û)e^{Φ̂(û)/τ}(1 + ∫₀^{1/2} e^{−s/τ}Ke(û, s) ds)`. -/
def n75_k_mW (τ w : ℂ) : ℂ := A w * cexp (PhiW w / τ) * n75_k_brW Ke τ w

variable (A Ke) in
/-- The integrand of the `𝗌`-plane. -/
def n75_k_gS (τ s : ℂ) : ℂ :=
  cexp (-s ^ 2 / (2 * τ)) * (n75_k_aS A n71_h_uh s * n75_k_brW Ke τ (n71_h_uh s))

lemma n75_k_diffOn_mW (hK : n75_k_Hyp A Ke G) (τ : ℂ) :
    DifferentiableOn ℂ (n75_k_mW A Ke τ) G := fun w hw ↦ by
  have h1 := hK.dA.differentiableAt (hK.isOpen.mem_nhds hw)
  have h2 := V211.differentiableAt_PhiW (hK.sub hw).1
  have h3 := (n75_k_diffOn_brW hK τ).differentiableAt (hK.isOpen.mem_nhds hw)
  exact ((h1.mul (h2.div_const τ).cexp).mul h3).differentiableWithinAt

/-! ### Bounds -/

lemma n75_k_bounds (hK : n75_k_Hyp A Ke G) (hg : n75_k_Geo G) :
    ∃ MA ME MΦ Ma ME2 : ℝ, 0 ≤ MA ∧ 0 ≤ ME ∧ 0 ≤ MΦ ∧ 0 ≤ Ma ∧ 0 ≤ ME2 ∧
    (∀ w ∈ n71_h_Kr, ‖A w‖ ≤ MA) ∧
    (∀ w ∈ n71_h_Kr, ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖Ke (w, (x : ℂ))‖ ≤ ME) ∧
    (∀ w ∈ n71_h_Kr, ∀ z ∈ n71_h_Kr, ‖PhiW z - PhiW w‖ ≤ MΦ * ‖z - w‖) ∧
    (∀ s ∈ closedBall (0 : ℂ) 0.75, ‖n75_k_aS A n71_h_uh s‖ ≤ Ma) ∧
    (∀ s ∈ closedBall (0 : ℂ) 0.75, ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      ‖Ke (n71_h_uh s, (x : ℂ))‖ ≤ ME2) := by
  have hK' := n71_h_isCompact_Kr
  have hu := n75_k_hypL hg
  obtain ⟨MA, hMA⟩ := hK'.exists_bound_of_continuousOn (f := A) fun w hw ↦
    (hK.dA.differentiableAt (hK.isOpen.mem_nhds (hg.Kr hw))).continuousAt.continuousWithinAt
  have hcE : ContinuousOn (fun p : ℂ × ℝ ↦ Ke (p.1, (p.2 : ℂ)))
      (n71_h_Kr ×ˢ Icc 0 (1 / 2)) :=
    fun p hp ↦ (ContinuousAt.comp (g := Ke)
      (f := fun p : ℂ × ℝ ↦ ((p.1, (p.2 : ℂ)) : ℂ × ℂ))
      (n75_k_contK hK (n75_k_mem_Omega (n71_h_Kr_GdW hp.1)
        (by rw [Complex.norm_real, Real.norm_of_nonneg hp.2.1]; exact hp.2.2))) (by fun_prop))
      |>.continuousWithinAt
  obtain ⟨ME, hME⟩ := (hK'.prod isCompact_Icc).exists_bound_of_continuousOn hcE
  have hdP : DifferentiableOn ℂ PhiW GdW := fun w hw ↦
    (V211.differentiableAt_PhiW hw.1).differentiableWithinAt
  have hdd : ContinuousOn (deriv PhiW) n71_h_Kr :=
    ((hdP.deriv V211.isOpen_GdW).continuousOn).mono fun w hw ↦ n71_h_Kr_GdW hw
  obtain ⟨MΦ, hMΦ⟩ := hK'.exists_bound_of_continuousOn hdd
  obtain ⟨Ma, hMa⟩ := (isCompact_closedBall (0 : ℂ) 0.75).exists_bound_of_continuousOn
    (f := n75_k_aS A n71_h_uh) fun s hs ↦
      (n75_k_diffAt_aS hK hu (n71_h_cb_sub hs)).continuousAt.continuousWithinAt
  have hcE2 : ContinuousOn (fun p : ℂ × ℝ ↦ Ke (n71_h_uh p.1, (p.2 : ℂ)))
      (closedBall (0 : ℂ) 0.75 ×ˢ Icc 0 (1 / 2)) := by
    intro p hp
    have hs := n71_h_cb_sub hp.1
    have hu' : ContinuousAt n71_h_uh p.1 :=
      (hu.diff.differentiableAt (isOpen_ball.mem_nhds hs)).continuousAt
    exact (ContinuousAt.comp (g := Ke)
      (f := fun p : ℂ × ℝ ↦ ((n71_h_uh p.1, (p.2 : ℂ)) : ℂ × ℂ))
      (n75_k_contK hK (n75_k_mem_Omega (hK.sub (hu.good hs))
        (by rw [Complex.norm_real, Real.norm_of_nonneg hp.2.1]; exact hp.2.2)))
      ((hu'.comp continuous_fst.continuousAt).prodMk (by fun_prop))).continuousWithinAt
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

lemma n75_k_norm_brW_le {ME : ℝ} {w : ℂ}
    (hME : ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖Ke (w, (x : ℂ))‖ ≤ ME) {t σ : ℝ} (ht : 0 < t) :
    ‖n75_k_brW Ke ((t : ℂ) * (1 + σ * I)) w‖ ≤ 1 + ME := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  gcongr
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1 / 2) (C := ME)
    (f := fun x : ℝ ↦ cexp (-(x : ℂ) / ((t : ℂ) * (1 + σ * I))) * Ke (w, (x : ℂ))) ?_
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

lemma n75_k_norm_mW_le {MA ME : ℝ} {w : ℂ} (hA : ‖A w‖ ≤ MA)
    (hME : ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖Ke (w, (x : ℂ))‖ ≤ ME) {t σ : ℝ} (ht : 0 < t) :
    ‖n75_k_mW A Ke ((t : ℂ) * (1 + σ * I)) w‖ ≤
      MA * Real.exp ((PhiW w / ((t : ℂ) * (1 + σ * I))).re) * (1 + ME) := by
  rw [n75_k_mW, norm_mul, norm_mul, Complex.norm_exp]
  have h3 := n75_k_norm_brW_le hME ht (σ := σ)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le) h3 (norm_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans hA) (Real.exp_pos _).le)

/-! ### The primitive -/

lemma n75_k_diffAt_gS (hK : n75_k_Hyp A Ke G) (hg : n75_k_Geo G) (τ : ℂ) {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) n71_h_R) : DifferentiableAt ℂ (n75_k_gS A Ke τ) s := by
  have hu := n75_k_hypL hg
  have hd := hu.diff.differentiableAt (isOpen_ball.mem_nhds hs)
  have hgd : n71_h_uh s ∈ G := hu.good hs
  have hb := ((n75_k_diffOn_brW hK τ).differentiableAt (hK.isOpen.mem_nhds hgd)).comp s hd
  exact (by fun_prop : DifferentiableAt ℂ (fun s : ℂ ↦ cexp (-s ^ 2 / (2 * τ))) s).mul
    ((n75_k_diffAt_aS hK hu hs).mul hb)

lemma n75_k_exists_Q (hK : n75_k_Hyp A Ke G) (hg : n75_k_Geo G) (τ : ℂ) :
    ∃ Q : ℂ → ℂ, ∀ z ∈ ball (0 : ℂ) n71_h_R, HasDerivAt Q (n75_k_gS A Ke τ z) z :=
  DifferentiableOn.isExactOn_ball fun _ hz ↦
    (n75_k_diffAt_gS hK hg τ hz).differentiableWithinAt

lemma n75_k_hasDerivAt_Pm {τ : ℂ} {Q : ℂ → ℂ}
    (hQ : ∀ z ∈ ball (0 : ℂ) n71_h_R, HasDerivAt Q (n75_k_gS A Ke τ z) z)
    {w : ℂ} (hw : w - π / 2 ∈ n71_Gi) (hf : ‖n71_fi (w - π / 2)‖ < 0.3855) :
    HasDerivAt (n71_h_Pm τ Q) (n75_k_mW A Ke τ w) w := by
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
  have h2 : HasDerivAt (fun w ↦ n71_b_sg (w - π / 2)) (deriv n71_b_sg u * 1) w :=
    hsg.comp w h1
  have h3 : HasDerivAt (fun w ↦ Q (n71_b_sg (w - π / 2)))
      (n75_k_gS A Ke τ s * (deriv n71_b_sg u * 1)) w := (hQ s hsR).comp w h2
  have h4 := h3.const_mul (cexp (A1 / τ))
  refine h4.congr_deriv ?_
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
  have key : cexp (A1 / τ) * n75_k_gS A Ke τ s = n75_k_mW A Ke τ w * deriv n71_b_M.u s := by
    rw [n75_k_gS, n75_k_mW, n75_k_aS, huh, hduh, hPhi,
      show (A1 - s ^ 2 / 2) / τ = A1 / τ + -s ^ 2 / (2 * τ) by ring, Complex.exp_add]
    ring
  rw [mul_one, ← mul_assoc, key, mul_assoc, mul_comm (deriv n71_b_M.u s), hprod, mul_one]

lemma n75_k_hasDerivAt_Pm_Kr {τ : ℂ} {Q : ℂ → ℂ}
    (hQ : ∀ z ∈ ball (0 : ℂ) n71_h_R, HasDerivAt Q (n75_k_gS A Ke τ z) z) {w : ℂ}
    (hw : w ∈ n71_h_Kr) : HasDerivAt (n71_h_Pm τ Q) (n75_k_mW A Ke τ w) w := by
  obtain ⟨h1, h2⟩ := n71_h_Kr_E hw
  exact n75_k_hasDerivAt_Pm hQ h1 (by linarith)

/-! ### The far part for an abstract integrand -/

/-- The far part: if `H` is continuous and satisfies the bound (★) on the line, then
`|∫_ℝ H − ∫_{x₀−d}^{x₀+d} H| ≤ C_F·t^{−1}·|e^{A₁/τ}|·e^{−(11/32)d²ϰ}`. -/
lemma n75_k_line_split {H : ℝ → ℂ} (hHc : Continuous H) {CF0 : ℝ} (hCF0 : 0 ≤ CF0)
    {d : ℝ} (hd : 0 < d) {t σ : ℝ} (ht : 0 < t)
    (hH : ∀ v c : ℝ, 0 ≤ c → c ≤ (v + π / 6) ^ 2 → ‖H v‖ ≤ CF0 / t *
      Real.exp ((A1 / ((t : ℂ) * (1 + σ * I))).re - 11 / 32 * c * (1 / (t * (1 + σ ^ 2)))) *
      Real.exp (-(V211.kap0 / 2) * v ^ 2)) :
    ‖(∫ v : ℝ, H v) - ∫ v in (-d)..d, H (-(π / 6) + v)‖ ≤
      2 * (CF0 * √(π / (V211.kap0 / 2))) / t *
        Real.exp ((A1 / ((t : ℂ) * (1 + σ * I))).re) *
        Real.exp (-(11 / 32 * d ^ 2 * (1 / (t * (1 + σ ^ 2))))) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  set κ := 1 / (t * (1 + σ ^ 2))
  have hk : 0 < V211.kap0 / 2 := by norm_num [V211.kap0]
  set B0 : ℝ → ℝ := fun v ↦ CF0 / t * Real.exp ((A1 / τ).re - 11 / 32 * 0 * κ) *
    Real.exp (-(V211.kap0 / 2) * v ^ 2)
  have hB0 : Integrable B0 := (integrable_exp_neg_mul_sq hk).const_mul _
  have hHi : Integrable H :=
    hB0.mono' hHc.aestronglyMeasurable (ae_of_all _ fun v ↦ hH v 0 le_rfl (sq_nonneg _))
  set x0 : ℝ := -(π / 6)
  set G' : ℝ → ℂ := fun v ↦ H (x0 + v)
  have hG : Integrable G' := hHi.comp_add_left x0
  have hHG : ∫ v, H v = ∫ v, G' v := (integral_add_left_eq_self H x0).symm
  set B : ℝ → ℝ := fun v ↦ CF0 / t * Real.exp ((A1 / τ).re - 11 / 32 * d ^ 2 * κ) *
    Real.exp (-(V211.kap0 / 2) * (x0 + v) ^ 2)
  have hBi : Integrable B :=
    ((integrable_exp_neg_mul_sq hk).comp_add_left x0).const_mul _
  have hT := V210.tail_bound (G := G') (a := d) hG hBi (fun v ↦ by positivity) fun v hv ↦ by
    have hc : d ^ 2 ≤ (x0 + v + π / 6) ^ 2 := by
      rw [show x0 + v + π / 6 = v by simp only [x0]; ring]
      rcases hv with hv | hv
      · nlinarith
      · nlinarith
    exact hH (x0 + v) _ (sq_nonneg _) hc
  have hIB : ∫ v, B v = CF0 / t * Real.exp ((A1 / τ).re - 11 / 32 * d ^ 2 * κ) *
      √(π / (V211.kap0 / 2)) := by
    simp only [B]
    rw [integral_const_mul]
    congr 1
    rw [integral_add_left_eq_self (fun v ↦ Real.exp (-(V211.kap0 / 2) * v ^ 2)) x0,
      integral_gaussian]
  rw [hHG]
  refine hT.trans (le_of_eq ?_)
  rw [hIB, show (A1 / τ).re - 11 / 32 * d ^ 2 * κ =
    (A1 / τ).re + -(11 / 32 * d ^ 2 * κ) by ring, Real.exp_add]
  ring

end MockTheta.N75
