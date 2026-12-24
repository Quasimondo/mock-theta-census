module

public import MockTheta.N71BMorse
import Mathlib.Tactic

/-!
# v218, Lemma P270, step 5: the Morse coordinate inverts `σ`, so `u(𝗌) ≠ u(−𝗌)` for `𝗌 ≠ 0`

Let `u = M.u` be any Morse coordinate (`M : n71_MorseInv ρ`) and `σ = n71_b_sg` the holomorphic
square root of `2f` on `G_i` with `σ′(x₀) = c` (`N71BMorse`). Then `σ(u(𝗌)) = 𝗌` on the whole disc
`|𝗌| < (2ρ)^{1/2}` (`n71_gp2a_sg_u`): `h = σ ∘ u` is holomorphic with `h² = 𝗌²`, and
`h′(0) = c·u′(0) = 1`, so `h + 𝗌` is not identically zero near `0`, hence nonzero on a punctured
neighbourhood (isolated zeros), so `h − 𝗌` vanishes there, and by the identity theorem on the
(connected) disc `h = 𝗌`. Consequences: `u` is injective on the disc (`n71_gp2a_inj`), so
`u(𝗌) = u(−𝗌)` forces `𝗌 = 0` (`n71_gp2a_even`, the statement used in step 5, proved here without
the local-injectivity argument of the text), and `u(σ(w)) = w` for every `w ∈ G_i` with
`|f(w)| < ρ` (`n71_gp2a_u_sg`): the preimage of such a `w` is exactly `σ(w)`.
-/

@[expose] public section

open Complex Set Metric Filter Topology

noncomputable section

namespace MockTheta.N71

/-- `σ(u(𝗌)) = 𝗌` on the disc of the Morse coordinate. -/
theorem n71_gp2a_sg_u {ρ : ℝ} (M : n71_MorseInv ρ) {s : ℂ} (hs : s ∈ ball (0 : ℂ) √(2 * ρ)) :
    n71_b_sg (M.u s) = s := by
  set B := ball (0 : ℂ) √(2 * ρ) with hBdef
  have hR : 0 < √(2 * ρ) := lt_of_le_of_lt (norm_nonneg s) (mem_ball_zero_iff.1 hs)
  have hB0 : (0 : ℂ) ∈ B := mem_ball_self hR
  have hBo : IsOpen B := isOpen_ball
  have hBc : IsPreconnected B := (convex_ball _ _).isPreconnected
  set h : ℂ → ℂ := fun s ↦ n71_b_sg (M.u s) with hh
  have hdiff : DifferentiableOn ℂ h B := n71_b_sg_diff.comp M.diff M.mapsTo
  have hsq : ∀ z ∈ B, h z ^ 2 = z ^ 2 := fun z hz ↦ by
    simp only [hh]; rw [n71_b_sg_sq, M.eq z hz]; ring
  have hF : AnalyticOnNhd ℂ (fun z ↦ h z + z) B :=
    (hdiff.add differentiableOn_id).analyticOnNhd hBo
  have hG : AnalyticOnNhd ℂ (fun z ↦ h z - z) B :=
    (hdiff.sub differentiableOn_id).analyticOnNhd hBo
  -- the derivative of `h` at `0`
  have hu := (M.diff.differentiableAt (ball_mem_nhds 0 hR)).hasDerivAt
  have hσ : HasDerivAt n71_b_sg V211.cc (M.u 0) := by rw [M.zero]; exact n71_b_sg_d0
  have h1 : HasDerivAt h 1 0 := by
    have := hσ.comp 0 hu
    rwa [M.deriv_zero, ← n71_b_cc_inv, mul_inv_cancel₀ V211.cc_ne] at this
  have h00 : h 0 = 0 := by simp only [hh]; rw [M.zero]; exact n71_b_sg_x0
  have hFd : HasDerivAt (fun z ↦ h z + z) 2 0 := by
    have := h1.add (hasDerivAt_id (0 : ℂ)); norm_num at this ⊢; exact this
  have hnot : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z + z = 0 := by
    intro hev
    have h0 : HasDerivAt (fun z ↦ h z + z) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hev
    have := hFd.unique h0
    norm_num at this
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), h z + z ≠ 0 :=
    ((hF 0 hB0).eventually_eq_zero_or_eventually_ne_zero).resolve_left hnot
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), h z - z = 0 := by
    refine Eventually.frequently ?_
    filter_upwards [hne, nhdsWithin_le_nhds (hBo.mem_nhds hB0)] with z hz hzB
    have : (h z + z) * (h z - z) = 0 := by linear_combination hsq z hzB
    exact (mul_eq_zero.1 this).resolve_left hz
  have := hG.eqOn_zero_of_preconnected_of_frequently_eq_zero hBc hB0 hfreq hs
  simp only [Pi.zero_apply] at this
  exact sub_eq_zero.1 this

/-- `u(σ(w)) = w` for `w ∈ G_i` with `|f(w)| < ρ`, and `σ(w)` lies in the disc. -/
theorem n71_gp2a_u_sg {ρ : ℝ} (M : n71_MorseInv ρ) {w : ℂ} (hw : w ∈ n71_Gi)
    (hf : ‖n71_fi w‖ < ρ) : n71_b_sg w ∈ ball (0 : ℂ) √(2 * ρ) ∧ M.u (n71_b_sg w) = w := by
  obtain ⟨s, hs, rfl⟩ := M.surj w hw hf
  rw [n71_gp2a_sg_u M hs]
  exact ⟨hs, rfl⟩

/-- The Morse coordinate is injective on its disc. -/
theorem n71_gp2a_inj {ρ : ℝ} (M : n71_MorseInv ρ) {s s₁ : ℂ} (hs : s ∈ ball (0 : ℂ) √(2 * ρ))
    (hs₁ : s₁ ∈ ball (0 : ℂ) √(2 * ρ)) (heq : M.u s = M.u s₁) : s = s₁ := by
  rw [← n71_gp2a_sg_u M hs, ← n71_gp2a_sg_u M hs₁, heq]

/-- **`u(𝗌) ≠ u(−𝗌)` for `𝗌 ≠ 0`** (Lemma P270, step 5; the hypotheses `hU`, `hd` of the
local-injectivity argument of the text are not needed). -/
theorem n71_gp2a_even {ρ : ℝ} (M : n71_MorseInv ρ) {s : ℂ} (hs : s ∈ ball (0 : ℂ) √(2 * ρ))
    (hs0 : s ≠ 0) (heq : M.u s = M.u (-s)) (_hU : I * cexp (I * M.u s) ∈ V189.Uslit)
    (_hd : V189.PhiI' (M.u s) ≠ 0) : False := by
  have hs' : -s ∈ ball (0 : ℂ) √(2 * ρ) := by
    rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 hs
  have := n71_gp2a_inj M hs hs' heq
  exact hs0 (by linear_combination this / 2)

end MockTheta.N71
