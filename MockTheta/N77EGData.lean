module

public import MockTheta.N77EGPiece
public import MockTheta.N77EP286Defs
public import MockTheta.N71E2Geo
public import MockTheta.N75C2P281
import Mathlib.Tactic

/-!
# v225 Lemma P286, step 6: the data of the rotated Morse coordinate

A copy of `N71E2Data` (v218) for a Morse coordinate with values in `G″` (`n77_e_MorseInv`).

For the Morse coordinate `M` (`u(𝗌)` on `|𝗌| < (2ρ)^{1/2}`), a unit `ε = e^{iφ/2}` and
`0 ≤ r < (2ρ)^{1/2}`: on the real segment `𝗌 = yε`, `|y| ≤ r`, the generic data of `N71E2Near`
are `P(y) = û(yε) = u(yε) + π/2` and `a(y) = A(û(yε))u′(yε)ε` (`n77_e_gP`, `n77_e_ga`; clamped
to `[−r, r]` outside, so that they are continuous on `ℝ`). `n77_e_gBw_eq`: with `ω = ε²`, the
function `Bw` of v210 at `Wε` is `ε^{−1}` times the generic `𝔟` at `W` (`n77_e_gBg`), so that
`𝔟_i(xω) = e^{−iπ/4}ε^{−1}𝔟((2x)^{1/2})`.
-/

@[expose] public section

open Complex Set Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.N71

/-- `A(û(𝗌))u′(𝗌)`, `û = u + π/2`. -/
def n77_e_gAf {ρ : ℝ} (M : n77_e_MorseInv ρ) (s : ℂ) : ℂ :=
  V210.Aamp (M.u s + π / 2) * deriv M.u s

/-- The clamp of `y` to `[−r, r]`. -/
def n77_e_gcl (r y : ℝ) : ℝ := max (-r) (min r y)

/-- `a(y) = A(û(yε))u′(yε)ε` (clamped). -/
def n77_e_ga {ρ : ℝ} (M : n77_e_MorseInv ρ) (ε : ℂ) (r y : ℝ) : ℂ :=
  n77_e_gAf M ((n77_e_gcl r y : ℂ) * ε) * ε

/-- `P(y) = û(yε) = u(yε) + π/2` (clamped). -/
def n77_e_gP {ρ : ℝ} (M : n77_e_MorseInv ρ) (ε : ℂ) (r y : ℝ) : ℂ :=
  M.u ((n77_e_gcl r y : ℂ) * ε) + π / 2

/-- For `u ∈ G″`: `π·dist(û, 2πℤ) + |f(u)| ≥ 1/2` (Lemma P281 (c) of v222) and
`1 − e^{iû} ∈ ℂ ∖ (−∞, 0]`. -/
lemma n77_e_Gpp_props {v : ℂ} (hv : v ∈ N76.n76_kk_Gpp) :
    1 / 2 ≤ Real.pi * infDist (v + Real.pi / 2) V210.S2pi + ‖n71_fi v‖ ∧
      1 - cexp (I * (v + Real.pi / 2)) ∈ slitPlane := by
  have hG := N76.n76_kk_Gpp_G hv
  have hGb : v ∈ N75.n75_c2_Gbar := ⟨hG.1.le, hG.2.1.le, hG.2.2.1.le, hG.2.2.2.le⟩
  obtain ⟨h1, -, h3⟩ := N75.n75_c2_P281.2.2.2.2.2.2.2 v hGb
  have e : (v + ((Real.pi / 2 : ℝ) : ℂ)) = v + Real.pi / 2 := by push_cast; ring
  rw [e] at h1 h3
  refine ⟨by rw [h1]; exact h3, ?_⟩
  obtain ⟨a1, a2, -, -⟩ := hv
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  refine mem_slitPlane_iff.2 (Or.inr ?_)
  rw [sub_im, one_im, zero_sub, neg_ne_zero, Complex.exp_im]
  have hs : 0 < Real.sin (I * (v + Real.pi / 2)).im := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_ <;> simp <;> linarith
  exact (mul_pos (Real.exp_pos _) hs).ne'

variable {ρ : ℝ} (M : n77_e_MorseInv ρ)

lemma n77_e_gcontinuousOn_Af : ContinuousOn (n77_e_gAf M) (ball 0 (√(2 * ρ))) := by
  intro s hs
  have hd := M.diff.differentiableAt (isOpen_ball.mem_nhds hs)
  have hG := n77_e_Gpp_props (M.mapsTo hs)
  have h1 : ContinuousAt (fun s ↦ V210.Aamp (M.u s + π / 2)) s :=
    (DifferentiableAt.comp (g := V210.Aamp) (f := fun s ↦ M.u s + π / 2) s
      (V211.differentiableAt_Aamp' hG.2) (hd.add_const _)).continuousAt
  have h2 : ContinuousAt (deriv M.u) s :=
    (((M.diff.deriv isOpen_ball) s hs).differentiableAt (isOpen_ball.mem_nhds hs)).continuousAt
  exact (h1.mul h2).continuousWithinAt

lemma n77_e_gcl_abs {r : ℝ} (hr : 0 ≤ r) (y : ℝ) : |n77_e_gcl r y| ≤ r := by
  unfold n77_e_gcl
  rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma n77_e_gcl_eq {r y : ℝ} (hy : y ∈ Icc (-r) r) : n77_e_gcl r y = y := by
  unfold n77_e_gcl
  rw [min_eq_right hy.2, max_eq_right hy.1]

lemma n77_e_gcontinuous_cl (r : ℝ) : Continuous (n77_e_gcl r) := by
  unfold n77_e_gcl; fun_prop

variable {M}

lemma n77_e_gmem_ball {ε : ℂ} (hε : ‖ε‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hrρ : r < √(2 * ρ)) (y : ℝ) :
    (n77_e_gcl r y : ℂ) * ε ∈ ball (0 : ℂ) (√(2 * ρ)) := by
  rw [mem_ball_zero_iff, norm_mul, hε, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact (n77_e_gcl_abs hr y).trans_lt hrρ

lemma n77_e_gcontinuous_a {ε : ℂ} (hε : ‖ε‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hrρ : r < √(2 * ρ)) :
    Continuous (n77_e_ga M ε r) := by
  unfold n77_e_ga
  have hc : Continuous fun y : ℝ ↦ (n77_e_gcl r y : ℂ) * ε :=
    (Complex.continuous_ofReal.comp (n77_e_gcontinuous_cl r)).mul continuous_const
  exact ((n77_e_gcontinuousOn_Af M).comp_continuous hc (n77_e_gmem_ball hε hr hrρ)).mul
    continuous_const

lemma n77_e_gcontinuous_P {ε : ℂ} (hε : ‖ε‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hrρ : r < √(2 * ρ)) :
    Continuous (n77_e_gP M ε r) := by
  unfold n77_e_gP
  have hc : Continuous fun y : ℝ ↦ (n77_e_gcl r y : ℂ) * ε :=
    (Complex.continuous_ofReal.comp (n77_e_gcontinuous_cl r)).mul continuous_const
  exact (M.diff.continuousOn.comp_continuous hc (n77_e_gmem_ball hε hr hrρ)).add continuous_const

lemma n77_e_gaS_eq (ε : ℂ) {r v : ℝ} (hv : v ∈ Icc (-r) r) :
    ε * V210.aS (fun s ↦ M.u s + π / 2) ((v : ℂ) * ε) = n77_e_ga M ε r v := by
  rw [n77_e_ga, n77_e_gcl_eq hv, V210.aS, n77_e_gAf, deriv_add_const]
  ring

lemma n77_e_gP_eq (ε : ℂ) {r v : ℝ} (hv : v ∈ Icc (-r) r) :
    n77_e_gP M ε r v = M.u ((v : ℂ) * ε) + π / 2 := by
  rw [n77_e_gP, n77_e_gcl_eq hv]

lemma n77_e_gmS_eq (ε ω : ℂ) {r v : ℝ} (hv : v ∈ Icc (-r) r) (s : ℝ) :
    ε * V210.mS (fun s ↦ M.u s + π / 2) ((v : ℂ) * ε) ((s : ℂ) * ω) =
      n77_e_gmS (n77_e_ga M ε r) (n77_e_gP M ε r) ω v s := by
  have hv' : -v ∈ Icc (-r) r := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have e : -((v : ℂ) * ε) = ((-v : ℝ) : ℂ) * ε := by push_cast; ring
  rw [V210.mS, e, n77_e_gmS, ← n77_e_gaS_eq ε hv, ← n77_e_gaS_eq ε hv', n77_e_gP_eq ε hv,
    n77_e_gP_eq ε hv']
  ring

lemma n77_e_gBw_eq {ε ω : ℂ} (hεω : ε ^ 2 = ω) {r W : ℝ} (hW : W ∈ Icc 0 r) :
    ε * V210.Bw (fun s ↦ M.u s + π / 2) ((W : ℂ) * ε) =
      n77_e_gBg (n77_e_ga M ε r) (n77_e_gP M ε r) ω W := by
  have hW1 : W ∈ Icc (-r) r := ⟨by linarith [hW.1, hW.2], hW.2⟩
  have hW2 : -W ∈ Icc (-r) r := ⟨by linarith [hW.2], by linarith [hW.1, hW.2]⟩
  have hI : ε * ∫ y in (0 : ℝ)..1, V210.mS (fun s ↦ M.u s + π / 2) ((y : ℂ) * ((W : ℂ) * ε))
        ((1 - (y : ℂ) ^ 2) * ((W : ℂ) * ε) ^ 2 / 2) / (√2 : ℂ) =
      n77_e_gJf (n77_e_ga M ε r) (n77_e_gP M ε r) ω W / (√2 : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, n77_e_gJf, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    have hyW : y * W ∈ Icc (-r) r :=
      ⟨by nlinarith [hy.1, hy.2, hW.1, hW.2], by nlinarith [hy.1, hy.2, hW.1, hW.2]⟩
    have e1 : (y : ℂ) * ((W : ℂ) * ε) = ((y * W : ℝ) : ℂ) * ε := by push_cast; ring
    have e2 : (1 - (y : ℂ) ^ 2) * ((W : ℂ) * ε) ^ 2 / 2 =
        (((1 - y ^ 2) * W ^ 2 / 2 : ℝ) : ℂ) * ω := by
      rw [← hεω]; push_cast; ring
    rw [e1, e2, ← n77_e_gmS_eq ε ω hyW]
    ring
  have e3 : -((W : ℂ) * ε) = ((-W : ℝ) : ℂ) * ε := by push_cast; ring
  rw [V210.Bw, n77_e_gBg, mul_add, ← mul_div_assoc, mul_add, e3, n77_e_gaS_eq ε hW1,
    n77_e_gaS_eq ε hW2]
  rw [show ε * (((W : ℂ) * ε) ^ 2 * ∫ y in (0 : ℝ)..1, V210.mS (fun s ↦ M.u s + π / 2)
        ((y : ℂ) * ((W : ℂ) * ε)) ((1 - (y : ℂ) ^ 2) * ((W : ℂ) * ε) ^ 2 / 2) / (√2 : ℂ)) =
      ((W : ℂ) ^ 2 * ε ^ 2) * (ε * ∫ y in (0 : ℝ)..1, V210.mS (fun s ↦ M.u s + π / 2)
        ((y : ℂ) * ((W : ℂ) * ε)) ((1 - (y : ℂ) ^ 2) * ((W : ℂ) * ε) ^ 2 / 2) / (√2 : ℂ)) by ring,
    hI, hεω]
  ring

end MockTheta.N77
