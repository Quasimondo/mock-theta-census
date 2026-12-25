module

public import MockTheta.N71BMorse
public import MockTheta.N71EP270
public import MockTheta.N71EP271a
import Mathlib.Tactic

/-!
# `𝔟_i` on `|ξ| < 0.3855` (v218 Lemma P269 (a), v212 Lemma P250 (a))

For a Morse inverse `M : n71_MorseInv ρ` with `ρ ≤ 0.3855`, `û = M.u + π/2` takes values in
`GdW` (by `|f_i| ≥ 0.3856` near `u = −π/2`, `n71_b_lens`), so `𝔟_i = e^{−iπ/4}·bB û` is
holomorphic on `|ξ| < ρ` (`V211.differentiableOn_bB'`). All such `M` agree with `n71_b_M` on their
disc (`n71_b_unique`: `σ ∘ M.u = id` and `n71_b_M.u ∘ σ = id` on `E`), and near `0` with the
explicit Morse map of v212 (`V211.saddleY`), so `𝔟_i` has the germ of `V211.saddleY.bd.b` at `0`.
-/

@[expose] public section

open Complex Set Metric Filter Topology

noncomputable section

namespace MockTheta.N71

/-! ### `û ∈ GdW` -/

theorem n71_b_GdW {u : ℂ} (hu : u ∈ n71_b_Gbar) (hf : ‖n71_fi u‖ < 0.3856) :
    u + (Real.pi : ℂ) / 2 ∈ V211.GdW := by
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  obtain ⟨h1, h2, h3, h4⟩ := hu
  refine ⟨?_, ?_⟩
  · have := n71_b_slit (n71_b_Gbar_strip ⟨h1, h2, h3, h4⟩)
    rwa [V211.I_mul_cexp] at this
  · have hl : 0.16 < ‖u + ((Real.pi / 2 : ℝ) : ℂ)‖ := by
      by_contra h
      exact absurd (n71_b_lens ⟨h1, h2, h3, h4⟩ (not_lt.1 h)) (not_le.2 hf)
    have e : u + (Real.pi : ℂ) / 2 = u + ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    set v := u + ((Real.pi / 2 : ℝ) : ℂ)
    have hre : v.re = u.re + Real.pi / 2 := by simp [v]
    have him : v.im = u.im := by simp [v]
    have hv : ‖v‖ ≤ Real.pi := by
      have : ‖v‖ ^ 2 ≤ Real.pi ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) Real.pi_pos.le two_ne_zero).1 this
    rw [V210.infDist_S2pi hv]
    nlinarith

/-- `û = M.u + π/2` satisfies `HypL` on the disc of `M`. -/
theorem n71_b_hypL {ρ : ℝ} (M : n71_MorseInv ρ) (h0 : 0 < ρ) (h1 : ρ ≤ 0.3855) :
    V211.HypL (fun s ↦ M.u s + (Real.pi : ℂ) / 2) (√(2 * ρ)) where
  pos := Real.sqrt_pos.2 (by positivity)
  le1 := by rw [Real.sqrt_le_one]; linarith
  diff := M.diff.add_const _
  good := fun s hs ↦ by
    refine n71_b_GdW (n71_b_Gi_sub (M.mapsTo hs)) ?_
    rw [M.eq s hs, norm_div, norm_pow]
    have := mem_ball_zero_iff.1 hs
    have h2 : ‖s‖ ^ 2 < 2 * ρ := by
      have := (Real.lt_sqrt (norm_nonneg _)).1 this; linarith
    norm_num; linarith

/-! ### Uniqueness of the Morse inverse -/

/-- If `w` maps a disc into `G_i` with `f_i(w(𝗌)) = 𝗌²/2`, `w(0) = x₀`, `w′(0) = c⁻¹`, then
`σ(w(𝗌)) = 𝗌` on the disc. -/
theorem n71_b_sg_comp {r : ℝ} (hr : 0 < r) {w : ℂ → ℂ} (hwd : DifferentiableOn ℂ w (ball 0 r))
    (hwm : MapsTo w (ball 0 r) n71_Gi) (hwf : ∀ s ∈ ball (0 : ℂ) r, n71_fi (w s) = s ^ 2 / 2)
    (hw0 : w 0 = n71_b_x0) (hwc : HasDerivAt w V211.cc⁻¹ 0) :
    ∀ s ∈ ball (0 : ℂ) r, n71_b_sg (w s) = s := by
  have hb : ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 hr
  set F := fun s ↦ n71_b_sg (w s) with hFdef
  have hFd : DifferentiableOn ℂ F (ball 0 r) := n71_b_sg_diff.comp hwd hwm
  have hF0 : F 0 = 0 := by simp [F, hw0, n71_b_sg_x0]
  have hFsq : ∀ s ∈ ball (0 : ℂ) r, F s ^ 2 = s ^ 2 := fun s hs ↦ by
    simp only [F]; rw [n71_b_sg_sq, hwf s hs]; ring
  have hk' : HasDerivAt n71_b_sg V211.cc (w 0) := by rw [hw0]; exact n71_b_sg_d0
  have hFd0 : HasDerivAt F 1 0 := by
    have := hk'.comp 0 hwc
    refine this.congr_deriv ?_
    rw [mul_inv_cancel₀ V211.cc_ne]
  set F1 := dslope F 0
  have hF1c : ContinuousOn F1 (ball 0 r) := ((differentiableOn_dslope hb).2 hFd).continuousOn
  have hF10 : F1 0 = 1 := by simp [F1, dslope_same, hFd0.deriv]
  have hFe : ∀ s, F s = s * F1 s := fun s ↦ by
    have := sub_smul_dslope F 0 s
    rw [sub_zero, smul_eq_mul, hF0, sub_zero] at this
    exact this.symm
  have hall : ∀ s ∈ ball (0 : ℂ) r, F1 s ^ 2 = 1 := fun s hs ↦ by
    rcases eq_or_ne s 0 with rfl | h0
    · rw [hF10, one_pow]
    · have := hFsq s hs
      rw [hFe, mul_pow] at this
      exact mul_left_cancel₀ (pow_ne_zero 2 h0) (by rw [this, mul_one])
  have hconst : EqOn F1 (fun _ ↦ 1) (ball 0 r) :=
    (convex_ball (0 : ℂ) r).isPreconnected.eq_of_sq_eq hF1c continuousOn_const
      (fun s hs ↦ by simp [hall s hs]) (fun _ ↦ one_ne_zero) (mem_ball_self hr) hF10
  intro s hs
  change F s = s
  rw [hFe, hconst hs, mul_one]

lemma n71_b_U_left {w : ℂ} (hw : w ∈ n71_b_E) : n71_b_U (n71_b_sg w) = w :=
  n71_b_inverse.choose_spec.2.2.2.2 w hw

/-- A map `w` as in `n71_b_sg_comp`, with values in `E`, is `n71_b_U` on the disc. -/
theorem n71_b_eq_U {r : ℝ} (hr : 0 < r) {w : ℂ → ℂ} (hwd : DifferentiableOn ℂ w (ball 0 r))
    (hwm : MapsTo w (ball 0 r) n71_Gi) (hwf : ∀ s ∈ ball (0 : ℂ) r, n71_fi (w s) = s ^ 2 / 2)
    (hw0 : w 0 = n71_b_x0) (hwc : HasDerivAt w V211.cc⁻¹ 0)
    (hwE : ∀ s ∈ ball (0 : ℂ) r, ‖s‖ ^ 2 / 2 < n71_b_rho) :
    ∀ s ∈ ball (0 : ℂ) r, w s = n71_b_U s := fun s hs ↦ by
  have hE : w s ∈ n71_b_E := ⟨hwm hs, by
    change ‖n71_fi (w s)‖ < n71_b_rho
    rw [hwf s hs, norm_div, norm_pow]; norm_num; exact hwE s hs⟩
  rw [← n71_b_U_left hE, n71_b_sg_comp hr hwd hwm hwf hw0 hwc s hs]

/-- Every Morse inverse with `ρ ≤ 0.3855` is `n71_b_M` on its disc. -/
theorem n71_b_unique {ρ : ℝ} (M : n71_MorseInv ρ) (h0 : 0 < ρ) (h1 : ρ ≤ 0.3855) :
    ∀ s ∈ ball (0 : ℂ) (√(2 * ρ)), M.u s = n71_b_M.u s := by
  have hr : 0 < √(2 * ρ) := Real.sqrt_pos.2 (by positivity)
  have hc : HasDerivAt M.u V211.cc⁻¹ 0 := by
    have := (M.diff.differentiableAt (ball_mem_nhds 0 hr)).hasDerivAt
    rwa [M.deriv_zero, ← n71_b_cc_inv] at this
  refine n71_b_eq_U hr M.diff M.mapsTo M.eq (by rw [M.zero]; rfl) hc fun s hs ↦ ?_
  have := (Real.lt_sqrt (norm_nonneg _)).1 (mem_ball_zero_iff.1 hs)
  simp only [n71_b_rho]; linarith

/-- The certified Morse map `V211.saddleY.uh` of v212 (`R = 0.7`) is `n71_b_M.u + π/2`. -/
theorem n71_b_saddleY_eq :
    ∀ s ∈ ball (0 : ℂ) 0.70, V211.saddleY.uh s = n71_b_M.u s + (Real.pi : ℂ) / 2 := by
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  have hw : ∀ s, V211.saddleY.uh s - (Real.pi : ℂ) / 2 = N48.n48_fu s := fun s ↦ by
    simp only [V211.saddleY, N48.n48_fu, N48.n48_fx0, V211.w0]; push_cast; ring
  have hR : V211.saddleY.R = 0.70 := rfl
  have hd := V211.saddleY.diff.sub_const ((Real.pi : ℂ) / 2)
  rw [hR] at hd
  have key := n71_b_eq_U (r := 0.70) (w := fun s ↦ V211.saddleY.uh s - (Real.pi : ℂ) / 2)
    (by norm_num) hd (fun s hs ↦ ?_) (fun s hs ↦ ?_) ?_ ?_ (fun s hs ↦ ?_)
  · intro s hs
    have := key s hs
    change _ = n71_b_U s + _
    rw [← this]; ring
  · rw [← hR] at hs
    have h := V211.saddleY.maps hs
    change V211.saddleY.uh s ∈ ball V211.w0 0.87 at h
    rw [mem_ball, dist_eq_norm] at h
    have a1 := (abs_re_le_norm (V211.saddleY.uh s - V211.w0)).trans h.le
    have a2 := (abs_im_le_norm (V211.saddleY.uh s - V211.w0)).trans h.le
    simp only [V211.w0, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero] at a1 a2
    obtain ⟨b1, b2⟩ := abs_le.1 a1
    obtain ⟨c1, c2⟩ := abs_le.1 a2
    simp only [n71_Gi, mem_ofPred_eq, sub_re, sub_im, div_ofNat_re, div_ofNat_im, ofReal_re,
      ofReal_im, zero_div, sub_zero]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [← hR] at hs
    have := V211.saddleY.phi s hs
    simp only [V211.PhiW] at this
    simp only [n71_fi, this]; ring
  · simp only [hw]; rw [N48.n48_fu, N48.n48_ffpL_zero, add_zero]; rfl
  · have h := N48.n48_fhasDerivAt
    rw [← N48.n48_fcc_inv] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hw s)
  · have := mem_ball_zero_iff.1 hs
    have : ‖s‖ ^ 2 < 0.49 := by nlinarith [norm_nonneg s]
    simp only [n71_b_rho]; linarith

/-! ### `bB` depends only on `û` near the segment -/

lemma n71_b_norm_sqrt {σ : ℂ} : ‖(2 * σ) ^ (1 / 2 : ℂ)‖ ^ 2 = 2 * ‖σ‖ := by
  rw [← norm_pow, V211.cpow_half_sq, norm_mul]; norm_num

lemma n71_b_aS_congr {u v : ℂ → ℂ} {r : ℝ} (h : EqOn u v (ball 0 r)) {p : ℂ} (hp : ‖p‖ < r) :
    V210.aS u p = V210.aS v p := by
  have hp' : p ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 hp
  have hev : u =ᶠ[𝓝 p] v := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hp') h
  rw [V210.aS, V210.aS, h hp', hev.deriv_eq]

theorem n71_b_bB_congr {u v : ℂ → ℂ} {r : ℝ} (h : EqOn u v (ball 0 r)) {σ : ℂ}
    (hσ : 2 * ‖σ‖ < r ^ 2) (hr : 0 < r) : V210.bB u σ = V210.bB v σ := by
  set w := (2 * σ) ^ (1 / 2 : ℂ)
  have hw : ‖w‖ < r := by
    have := n71_b_norm_sqrt (σ := σ)
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 (by rw [this]; exact hσ)
  have hpt : ∀ y : ℝ, y ∈ uIcc (0 : ℝ) 1 → ‖(y : ℂ) * w‖ < r := fun y hy ↦ by
    rw [uIcc_of_le zero_le_one] at hy
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy.1]
    nlinarith [norm_nonneg w, hy.2]
  simp only [V210.bB, V210.Bw]
  rw [n71_b_aS_congr h hw, n71_b_aS_congr h (by rwa [norm_neg])]
  congr 2
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  have h1 := hpt y hy
  simp only [V210.mS]
  rw [n71_b_aS_congr h h1, n71_b_aS_congr h (by rwa [norm_neg]), h (mem_ball_zero_iff.2 h1),
    h (mem_ball_zero_iff.2 (by rwa [norm_neg]))]

/-! ### The function `𝔟_i` -/

lemma n71_b_R2 : √(2 * (0.3855 : ℝ)) ^ 2 / 2 = 0.3855 := by
  rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- `𝔟_i` is holomorphic on `|ξ| < 0.3855`. -/
theorem n71_b_bM_diff {ρ : ℝ} (M : n71_MorseInv ρ) (h0 : 0 < ρ) (h1 : ρ ≤ 0.3855) :
    DifferentiableOn ℂ (n71_e_bM M) (ball 0 ρ) := by
  have := (V211.differentiableOn_bB' (n71_b_hypL M h0 h1)).const_mul (cexp (-(Real.pi / 4 : ℂ) * I))
  rw [Real.sq_sqrt (by positivity), show 2 * ρ / 2 = ρ by ring] at this
  exact this

/-- `𝔟_i` of any `M : n71_MorseInv 0.3855` is that of `n71_b_M` on `|ξ| < 0.3855`. -/
theorem n71_b_bM_eq (M : n71_MorseInv 0.3855) {ξ : ℂ} (hξ : ‖ξ‖ < 0.3855) :
    n71_e_bM M ξ = n71_e_bM n71_b_M ξ := by
  have hr : 0 < √(2 * (0.3855 : ℝ)) := Real.sqrt_pos.2 (by norm_num)
  simp only [n71_e_bM]
  congr 1
  refine n71_b_bB_congr (r := √(2 * (0.3855 : ℝ))) (fun s hs ↦ ?_) ?_ hr
  · simp only [n71_b_unique M (by norm_num) le_rfl s hs]
  · rw [Real.sq_sqrt (by norm_num)]; linarith

/-- On `|ξ| < 0.245`, `𝔟_i` is `V211.saddleY.bd.b`. -/
theorem n71_b_eq_saddleY {ξ : ℂ} (hξ : ‖ξ‖ < 0.245) :
    n71_e_bM n71_b_M ξ = V211.saddleY.bd.b ξ := by
  simp only [n71_e_bM, V211.SaddleData.bd]
  congr 1
  refine n71_b_bB_congr (r := 0.70) (fun s hs ↦ ?_) (by norm_num; linarith) (by norm_num)
  exact (n71_b_saddleY_eq s hs).symm

/-- Near `0`, `𝔟_i` is `V211.saddleY.bd.b`. -/
theorem n71_b_germ : n71_e_bM n71_b_M =ᶠ[𝓝 0] V211.saddleY.bd.b := by
  filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 0.245)] with ξ hξ
  exact n71_b_eq_saddleY (mem_ball_zero_iff.1 hξ)

/-- **The interface for Lemma P271 of v218**: `𝔟_i` with `ρ′ = 0.3855`. -/
def n71_b_BI : n71_e_BI where
  b := n71_e_bM n71_b_M
  ρ' := 0.3855
  hρ' := by norm_num
  diff := n71_b_bM_diff n71_b_M (by norm_num) le_rfl
  germ := ⟨V211.saddleY, n71_b_germ⟩

/-- `𝔟_i` is bounded on `|ξ| ≤ 0.385`. -/
theorem n71_b_bM_bdd (M : n71_MorseInv 0.3855) :
    ∃ K, ∀ ξ ∈ closedBall (0 : ℂ) 0.385, ‖n71_e_bM M ξ‖ ≤ K := by
  have hd := n71_b_bM_diff M (by norm_num) le_rfl
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 0.385).exists_bound_of_continuousOn
    (hd.continuousOn.mono (closedBall_subset_ball (by norm_num)))
  exact ⟨K, hK⟩

end MockTheta.N71
