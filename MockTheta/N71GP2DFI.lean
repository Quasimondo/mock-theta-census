module

public import MockTheta.N71GP270Defs
public import MockTheta.MinusLaplaceB
import Mathlib.Tactic

/-!
# v218, Lemma P270, step 1: the integrand `𝔦 = V211.FI τ` for fixed `τ`

For `Re τ > 0` the integrand `𝔦(u) = e^{iu/2}e^{−u²/(2τ)}/(z; Q)_∞`, `z = i·e^{iu}`,
`Q = e^{−2τ}`, is holomorphic on `Im u > 0` (`n71_gp2d_diff_FI`), and Euler's series
`1/(z; Q)_∞ = Σ zⁿ/(Q; Q)_n` gives the crude bound (fixed `τ`)

  `|𝔦(u)| ≤ e^{|Q|/(1 − |Q|)²}·(1 − e^{−Im u})^{−1}·|e^{−u²/(2τ)}|`

(`n71_gp2d_FI_le`). For `τ = t(1 + iσ)`:
`Re(u²/τ) = (x² − y² + 2σxy)/(t(1 + σ²))`, `u = x + iy` (`n71_gp2d_re_sq_div_tau`).
-/

@[expose] public section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N71

/-- `𝔦 = V211.FI τ` is holomorphic on the upper half-plane. -/
lemma n71_gp2d_diff_FI {τ : ℂ} (hτ : 0 < τ.re) :
    DifferentiableOn ℂ (V211.FI τ) {u | 0 < u.im} := by
  intro u hu
  have hu' : 0 < u.im := hu
  have hev : (fun u : ℂ ↦ cexp (I * u / 2) * cexp (-u ^ 2 / (2 * τ)) *
      cexp (V210.logPoch (cexp (I * (u + π / 2))) τ)) =ᶠ[𝓝 u] V211.FI τ := by
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hu'] with w hw
    exact (V211.SaddleData.FI_eq_exp hτ hw).symm
  have hu2 : 0 < (u + π / 2 : ℂ).im := by simpa using hu'
  have hz : cexp (I * (u + π / 2)) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; exact V210.norm_exp_Iu_lt hu2
  have hL0 : DifferentiableAt ℂ (fun z ↦ V210.logPoch z τ) (cexp (I * (u + π / 2))) :=
    (V210.differentiableOn_logPoch hτ _ hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hL : DifferentiableAt ℂ (fun u ↦ V210.logPoch (cexp (I * (u + π / 2))) τ) u :=
    DifferentiableAt.comp (g := fun z ↦ V210.logPoch z τ)
      (f := fun u : ℂ ↦ cexp (I * (u + π / 2))) u hL0 (by fun_prop)
  have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ cexp (I * u / 2)) u := by fun_prop
  have h2 : DifferentiableAt ℂ (fun u : ℂ ↦ cexp (-u ^ 2 / (2 * τ))) u :=
    ((((differentiableAt_id.pow 2).neg).div_const (2 * τ))).cexp
  exact (((h1.mul h2).mul hL.cexp).congr_of_eventuallyEq hev.symm).differentiableWithinAt

/-- `𝔦` is continuous on the upper half-plane. -/
lemma n71_gp2d_contOn_FI {τ : ℂ} (hτ : 0 < τ.re) :
    ContinuousOn (V211.FI τ) {u | 0 < u.im} :=
  (n71_gp2d_diff_FI hτ).continuousOn

/-- `𝔦` is continuous at every point of the upper half-plane. -/
lemma n71_gp2d_contAt_FI {τ : ℂ} (hτ : 0 < τ.re) {u : ℂ} (hu : 0 < u.im) :
    ContinuousAt (V211.FI τ) u :=
  (n71_gp2d_contOn_FI hτ).continuousAt ((isOpen_lt continuous_const continuous_im).mem_nhds hu)

/-- The constant `e^{|Q|/(1 − |Q|)²}`, `Q = e^{−2τ}`. -/
def n71_gp2d_B (τ : ℂ) : ℝ := Real.exp (‖cexp (-2 * τ)‖ / (1 - ‖cexp (-2 * τ)‖) ^ 2)

lemma n71_gp2d_B_pos (τ : ℂ) : 0 < n71_gp2d_B τ := Real.exp_pos _

/-- The crude bound `|𝔦(u)| ≤ B(τ)·(1 − e^{−Im u})^{−1}·|e^{−u²/(2τ)}|`. -/
lemma n71_gp2d_FI_le {τ u : ℂ} (hτ : 0 < τ.re) (hu : 0 < u.im) :
    ‖V211.FI τ u‖ ≤
      n71_gp2d_B τ / (1 - Real.exp (-u.im)) * ‖cexp (-u ^ 2 / (2 * τ))‖ := by
  set Q := cexp (-2 * τ)
  have hQ : ‖Q‖ < 1 := V189.norm_Q_lt hτ
  set w := I * cexp (I * u)
  have hwn : ‖w‖ = Real.exp (-u.im) := by
    simp only [w]; rw [norm_mul, Complex.norm_I, one_mul, V210.norm_cexp_I_mul]
  have hw1 : ‖w‖ < 1 := by rw [hwn]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hp := V210.hasProd_q hw1 hQ
  have hs := V189.hasSum_euler hQ hw1 hp
  have hden : 0 < 1 - ‖w‖ := by linarith
  have hsum : ‖(∏' k : ℕ, (1 - w * Q ^ k))⁻¹‖ ≤ n71_gp2d_B τ / (1 - ‖w‖) := by
    rw [hp.tprod_eq]
    have hb : ∀ n : ℕ, ‖w ^ n / V189.pochQ Q n‖ ≤ n71_gp2d_B τ * ‖w‖ ^ n := fun n ↦ by
      rw [div_eq_mul_inv, norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (V189.norm_inv_pochQ_le hQ n) (by positivity)
    have hg : HasSum (fun n : ℕ ↦ n71_gp2d_B τ * ‖w‖ ^ n) (n71_gp2d_B τ * (1 - ‖w‖)⁻¹) :=
      (hasSum_geometric_of_lt_one (norm_nonneg _) hw1).mul_left _
    have := hs.norm_le_of_bounded hg hb
    rwa [div_eq_mul_inv]
  rw [V211.FI, norm_mul, norm_mul]
  have h1 : ‖cexp (I * u / 2)‖ ≤ 1 := by
    rw [Complex.norm_exp]; apply Real.exp_le_one_iff.2
    simp only [Complex.div_ofNat_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
    linarith
  rw [← hwn]
  calc ‖cexp (I * u / 2)‖ * ‖cexp (-u ^ 2 / (2 * τ))‖ * ‖(∏' k : ℕ, (1 - w * Q ^ k))⁻¹‖
      ≤ 1 * ‖cexp (-u ^ 2 / (2 * τ))‖ * (n71_gp2d_B τ / (1 - ‖w‖)) := by gcongr
    _ = _ := by ring

/-- `Re(u²/τ) = (x² − y² + 2σxy)/(t(1 + σ²))` for `τ = t(1 + iσ)`, `u = x + iy`. -/
lemma n71_gp2d_re_sq_div_tau {t : ℝ} (ht : 0 < t) (σ : ℝ) (u : ℂ) :
    (u ^ 2 / n71_tau t σ).re =
      (u.re ^ 2 - u.im ^ 2 + 2 * σ * u.re * u.im) / (t * (1 + σ ^ 2)) := by
  rw [Complex.div_re]
  simp only [n71_tau, Complex.normSq_apply, mul_re, ofReal_re, add_re, one_re, mul_im,
    ofReal_im, I_re, I_im, add_im, one_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add,
    mul_one, pow_two]
  have h1 : 0 < 1 + σ * σ := by nlinarith [sq_nonneg σ]
  have hd : t * t + t * σ * (t * σ) ≠ 0 := by
    have : t * t + t * σ * (t * σ) = t * t * (1 + σ * σ) := by ring
    rw [this]; positivity
  field_simp
  ring

/-- `|e^{−u²/(2τ)}| = exp(−(x² − y² + 2σxy)/(2t(1 + σ²)))`. -/
lemma n71_gp2d_norm_gauss {t : ℝ} (ht : 0 < t) (σ : ℝ) (u : ℂ) :
    ‖cexp (-u ^ 2 / (2 * n71_tau t σ))‖ =
      Real.exp (-((u.re ^ 2 - u.im ^ 2 + 2 * σ * u.re * u.im) / (2 * (t * (1 + σ ^ 2))))) := by
  rw [Complex.norm_exp]
  congr 1
  have e : -u ^ 2 / (2 * n71_tau t σ) = -(1 / 2 : ℂ) * (u ^ 2 / n71_tau t σ) := by ring
  rw [e, show -(1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul,
    n71_gp2d_re_sq_div_tau ht]
  have : 0 < t * (1 + σ ^ 2) := by positivity
  field_simp

/-- `0 < Re τ` for `τ = t(1 + iσ)`, `t > 0`. -/
lemma n71_gp2d_tau_re {t : ℝ} (ht : 0 < t) (σ : ℝ) : 0 < (n71_tau t σ).re := by
  simpa [n71_tau] using ht

/-- The crude bound for `τ = t(1 + iσ)` and `Im u ≥ L > 0`. -/
lemma n71_gp2d_FI_le_tau {t σ L : ℝ} (ht : 0 < t) (hL : 0 < L) {u : ℂ} (hu : L ≤ u.im) :
    ‖V211.FI (n71_tau t σ) u‖ ≤ n71_gp2d_B (n71_tau t σ) / (1 - Real.exp (-L)) *
      Real.exp (-((u.re ^ 2 - u.im ^ 2 + 2 * σ * u.re * u.im) / (2 * (t * (1 + σ ^ 2))))) := by
  refine (n71_gp2d_FI_le (n71_gp2d_tau_re ht σ) (hL.trans_le hu)).trans ?_
  rw [n71_gp2d_norm_gauss ht]
  have h1 : 0 < 1 - Real.exp (-L) := by
    have := Real.exp_lt_one_iff.2 (show -L < 0 by linarith); linarith
  have h2 : 1 - Real.exp (-L) ≤ 1 - Real.exp (-u.im) := by
    have := Real.exp_le_exp.2 (show -u.im ≤ -L by linarith); linarith
  gcongr
  exact (n71_gp2d_B_pos _).le

end MockTheta.N71
