module

public import MockTheta.N71E2Geo
import Mathlib.Tactic

/-!
# Step 6 of the proof of Lemma P270 (v218): the data of the rotated Morse coordinate

For the Morse coordinate `M` (`u(𝗌)` on `|𝗌| < (2ρ)^{1/2}`), a unit `ε = e^{iφ/2}` and
`0 ≤ r < (2ρ)^{1/2}`: on the real segment `𝗌 = yε`, `|y| ≤ r`, the generic data of `N71E2Near`
are `P(y) = û(yε) = u(yε) + π/2` and `a(y) = A(û(yε))u′(yε)ε` (`n71_e2_P`, `n71_e2_a`; clamped
to `[−r, r]` outside, so that they are continuous on `ℝ`). `n71_e2_Bw_eq`: with `ω = ε²`, the
function `Bw` of v210 at `Wε` is `ε^{−1}` times the generic `𝔟` at `W` (`n71_e2_Bg`), so that
`𝔟_i(xω) = e^{−iπ/4}ε^{−1}𝔟((2x)^{1/2})`.
-/

@[expose] public section

open Complex Set Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N71

/-- `A(û(𝗌))u′(𝗌)`, `û = u + π/2`. -/
def n71_e2_Af {ρ : ℝ} (M : n71_MorseInv ρ) (s : ℂ) : ℂ :=
  V210.Aamp (M.u s + π / 2) * deriv M.u s

/-- The clamp of `y` to `[−r, r]`. -/
def n71_e2_cl (r y : ℝ) : ℝ := max (-r) (min r y)

/-- `a(y) = A(û(yε))u′(yε)ε` (clamped). -/
def n71_e2_a {ρ : ℝ} (M : n71_MorseInv ρ) (ε : ℂ) (r y : ℝ) : ℂ :=
  n71_e2_Af M ((n71_e2_cl r y : ℂ) * ε) * ε

/-- `P(y) = û(yε) = u(yε) + π/2` (clamped). -/
def n71_e2_P {ρ : ℝ} (M : n71_MorseInv ρ) (ε : ℂ) (r y : ℝ) : ℂ :=
  M.u ((n71_e2_cl r y : ℂ) * ε) + π / 2

variable {ρ : ℝ} (M : n71_MorseInv ρ)

lemma n71_e2_continuousOn_Af : ContinuousOn (n71_e2_Af M) (ball 0 (√(2 * ρ))) := by
  intro s hs
  have hd := M.diff.differentiableAt (isOpen_ball.mem_nhds hs)
  have hG := n71_e2_Gi_props (M.mapsTo hs)
  have h1 : ContinuousAt (fun s ↦ V210.Aamp (M.u s + π / 2)) s :=
    (DifferentiableAt.comp (g := V210.Aamp) (f := fun s ↦ M.u s + π / 2) s
      (V211.differentiableAt_Aamp' hG.2) (hd.add_const _)).continuousAt
  have h2 : ContinuousAt (deriv M.u) s :=
    (((M.diff.deriv isOpen_ball) s hs).differentiableAt (isOpen_ball.mem_nhds hs)).continuousAt
  exact (h1.mul h2).continuousWithinAt

lemma n71_e2_cl_abs {r : ℝ} (hr : 0 ≤ r) (y : ℝ) : |n71_e2_cl r y| ≤ r := by
  unfold n71_e2_cl
  rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma n71_e2_cl_eq {r y : ℝ} (hy : y ∈ Icc (-r) r) : n71_e2_cl r y = y := by
  unfold n71_e2_cl
  rw [min_eq_right hy.2, max_eq_right hy.1]

lemma n71_e2_continuous_cl (r : ℝ) : Continuous (n71_e2_cl r) := by
  unfold n71_e2_cl; fun_prop

variable {M}

lemma n71_e2_mem_ball {ε : ℂ} (hε : ‖ε‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hrρ : r < √(2 * ρ)) (y : ℝ) :
    (n71_e2_cl r y : ℂ) * ε ∈ ball (0 : ℂ) (√(2 * ρ)) := by
  rw [mem_ball_zero_iff, norm_mul, hε, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact (n71_e2_cl_abs hr y).trans_lt hrρ

lemma n71_e2_continuous_a {ε : ℂ} (hε : ‖ε‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hrρ : r < √(2 * ρ)) :
    Continuous (n71_e2_a M ε r) := by
  unfold n71_e2_a
  have hc : Continuous fun y : ℝ ↦ (n71_e2_cl r y : ℂ) * ε :=
    (Complex.continuous_ofReal.comp (n71_e2_continuous_cl r)).mul continuous_const
  exact ((n71_e2_continuousOn_Af M).comp_continuous hc (n71_e2_mem_ball hε hr hrρ)).mul
    continuous_const

lemma n71_e2_continuous_P {ε : ℂ} (hε : ‖ε‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hrρ : r < √(2 * ρ)) :
    Continuous (n71_e2_P M ε r) := by
  unfold n71_e2_P
  have hc : Continuous fun y : ℝ ↦ (n71_e2_cl r y : ℂ) * ε :=
    (Complex.continuous_ofReal.comp (n71_e2_continuous_cl r)).mul continuous_const
  exact (M.diff.continuousOn.comp_continuous hc (n71_e2_mem_ball hε hr hrρ)).add continuous_const

lemma n71_e2_aS_eq (ε : ℂ) {r v : ℝ} (hv : v ∈ Icc (-r) r) :
    ε * V210.aS (fun s ↦ M.u s + π / 2) ((v : ℂ) * ε) = n71_e2_a M ε r v := by
  rw [n71_e2_a, n71_e2_cl_eq hv, V210.aS, n71_e2_Af, deriv_add_const]
  ring

lemma n71_e2_P_eq (ε : ℂ) {r v : ℝ} (hv : v ∈ Icc (-r) r) :
    n71_e2_P M ε r v = M.u ((v : ℂ) * ε) + π / 2 := by
  rw [n71_e2_P, n71_e2_cl_eq hv]

lemma n71_e2_mS_eq (ε ω : ℂ) {r v : ℝ} (hv : v ∈ Icc (-r) r) (s : ℝ) :
    ε * V210.mS (fun s ↦ M.u s + π / 2) ((v : ℂ) * ε) ((s : ℂ) * ω) =
      n71_e2_mS (n71_e2_a M ε r) (n71_e2_P M ε r) ω v s := by
  have hv' : -v ∈ Icc (-r) r := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have e : -((v : ℂ) * ε) = ((-v : ℝ) : ℂ) * ε := by push_cast; ring
  rw [V210.mS, e, n71_e2_mS, ← n71_e2_aS_eq ε hv, ← n71_e2_aS_eq ε hv', n71_e2_P_eq ε hv,
    n71_e2_P_eq ε hv']
  ring

lemma n71_e2_Bw_eq {ε ω : ℂ} (hεω : ε ^ 2 = ω) {r W : ℝ} (hW : W ∈ Icc 0 r) :
    ε * V210.Bw (fun s ↦ M.u s + π / 2) ((W : ℂ) * ε) =
      n71_e2_Bg (n71_e2_a M ε r) (n71_e2_P M ε r) ω W := by
  have hW1 : W ∈ Icc (-r) r := ⟨by linarith [hW.1, hW.2], hW.2⟩
  have hW2 : -W ∈ Icc (-r) r := ⟨by linarith [hW.2], by linarith [hW.1, hW.2]⟩
  have hI : ε * ∫ y in (0 : ℝ)..1, V210.mS (fun s ↦ M.u s + π / 2) ((y : ℂ) * ((W : ℂ) * ε))
        ((1 - (y : ℂ) ^ 2) * ((W : ℂ) * ε) ^ 2 / 2) / (√2 : ℂ) =
      n71_e2_Jf (n71_e2_a M ε r) (n71_e2_P M ε r) ω W / (√2 : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, n71_e2_Jf, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    have hyW : y * W ∈ Icc (-r) r :=
      ⟨by nlinarith [hy.1, hy.2, hW.1, hW.2], by nlinarith [hy.1, hy.2, hW.1, hW.2]⟩
    have e1 : (y : ℂ) * ((W : ℂ) * ε) = ((y * W : ℝ) : ℂ) * ε := by push_cast; ring
    have e2 : (1 - (y : ℂ) ^ 2) * ((W : ℂ) * ε) ^ 2 / 2 =
        (((1 - y ^ 2) * W ^ 2 / 2 : ℝ) : ℂ) * ω := by
      rw [← hεω]; push_cast; ring
    rw [e1, e2, ← n71_e2_mS_eq ε ω hyW]
    ring
  have e3 : -((W : ℂ) * ε) = ((-W : ℝ) : ℂ) * ε := by push_cast; ring
  rw [V210.Bw, n71_e2_Bg, mul_add, ← mul_div_assoc, mul_add, e3, n71_e2_aS_eq ε hW1,
    n71_e2_aS_eq ε hW2]
  rw [show ε * (((W : ℂ) * ε) ^ 2 * ∫ y in (0 : ℝ)..1, V210.mS (fun s ↦ M.u s + π / 2)
        ((y : ℂ) * ((W : ℂ) * ε)) ((1 - (y : ℂ) ^ 2) * ((W : ℂ) * ε) ^ 2 / 2) / (√2 : ℂ)) =
      ((W : ℂ) ^ 2 * ε ^ 2) * (ε * ∫ y in (0 : ℝ)..1, V210.mS (fun s ↦ M.u s + π / 2)
        ((y : ℂ) * ((W : ℂ) * ε)) ((1 - (y : ℂ) ^ 2) * ((W : ℂ) * ε) ^ 2 / 2) / (√2 : ℂ)) by ring,
    hI, hεω]
  ring

end MockTheta.N71
