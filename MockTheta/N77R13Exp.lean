module

public import MockTheta.N77R13Ratio
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-!
# v281 Lemma P391: the exponent on the remainder rays

For `|c| = 1` and `W ≠ 0` with `Re W ≥ (11/25)|W|`, `Re(cW) ≥ 0`, `|Im(cW)| ≤ σ|W|`:

  `Re(c(π²/6 − Li₂(e^{−W}))) ≤ j(|W|) + (π/2)σ|W|`,  `j(s) = s − s log(11s/25) + 11s²/100`
  (`n77_r13_li2_ray`),

by integrating `d/ds(π²/6 − Li₂(e^{−sω})) = −ω log(1 − e^{−sω})` along `[0, W]`, with
`Re(−log(1 − e^{−v})) ≤ −log(1 − e^{−Re v})`, `|arg(1 − e^{−v})| ≤ π/2` and
`1 − e^{−x} ≥ xe^{−x/2}`. With `Re(cW²) ≥ 0.1414|W|²` this gives (`n77_r13_ray_exp`)

  `Re(c·H(W)) − 2π·0.3162·|W| ≤ 0.6 − |W|²/400`,  `0.6 < π²cos 45°/10`,

the exponent bound of the remainder rays `arg z = ∓θ`, `tan θ = 1/3` (in units of `1/(2k²|t|)`,
`c = |t|/t`, after the kernel decay `e^{−2π|Im z|}`). This replaces the text's choice
`θ = π/16` with the bounds `0.475`, `−2.97` there.
-/

open Complex Finset Filter Topology QSeries.Modular QSeries.Analytic MockTheta.N74
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

/-- `j(s) = s − s log(11s/25) + 11s²/100`. -/
def n77_r13_j (s : ℝ) : ℝ := s - s * Real.log (11 / 25 * s) + 11 / 100 * s ^ 2

lemma n77_r13_j_cont : Continuous n77_r13_j := by
  have h := Real.continuous_mul_log.comp
    (continuous_const.mul continuous_id : Continuous fun s : ℝ ↦ 11 / 25 * s)
  have e : (fun s : ℝ ↦ s * Real.log (11 / 25 * s)) =
      fun s ↦ 25 / 11 * ((11 / 25 * s) * Real.log (11 / 25 * s)) := by funext s; ring
  have hc : Continuous fun s : ℝ ↦ s * Real.log (11 / 25 * s) := by
    rw [e]; exact continuous_const.mul h
  exact (continuous_id.sub hc).add (continuous_const.mul (continuous_pow 2))

lemma n77_r13_j_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt n77_r13_j (-Real.log (11 / 25 * s) + 11 / 50 * s) s := by
  have hl : HasDerivAt (fun s : ℝ ↦ Real.log (11 / 25 * s)) ((11 / 25 * 1) / (11 / 25 * s)) s :=
    ((hasDerivAt_id s).const_mul (11 / 25)).log (mul_ne_zero (by norm_num) hs.ne')
  have h1 := ((hasDerivAt_id s).sub ((hasDerivAt_id s).mul hl)).add
    ((hasDerivAt_pow 2 s).const_mul (11 / 100))
  have h2 : HasDerivAt (fun s : ℝ ↦ s - s * Real.log (11 / 25 * s) + 11 / 100 * s ^ 2) _ s := h1
  change HasDerivAt (fun s : ℝ ↦ s - s * Real.log (11 / 25 * s) + 11 / 100 * s ^ 2) _ s
  refine h2.congr_deriv ?_
  simp only [id]; push_cast
  field_simp
  ring

/-- `−log(1 − e^{−x}) ≤ −log x + x/2` for `x > 0`. -/
lemma n77_r13_neg_log_one_sub_exp {x : ℝ} (hx : 0 < x) :
    -Real.log (1 - Real.exp (-x)) ≤ -Real.log x + x / 2 := by
  have hs := (Real.self_le_sinh_iff (x := x / 2)).2 (by linarith)
  rw [Real.sinh_eq] at hs
  have h1 : x * Real.exp (-(x / 2)) ≤ 1 - Real.exp (-x) := by
    have e1 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have e2 : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
      rw [← Real.exp_add]; ring_nf
    have hp := Real.exp_pos (-(x / 2))
    nlinarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
  linarith

set_option maxHeartbeats 400000 in
-- the monotonicity argument elaborates many real/complex coercions
/-- **The dilogarithm along a ray**: `Re(c(π²/6 − Li₂(e^{−W}))) ≤ j(|W|) + (π/2)σ|W|`. -/
theorem n77_r13_li2_ray {c W : ℂ} {σ : ℝ} (hc : ‖c‖ = 1) (hW : W ≠ 0)
    (hre : 11 / 25 * ‖W‖ ≤ W.re) (hcre : 0 ≤ (c * W).re) (hcim : |(c * W).im| ≤ σ * ‖W‖) :
    (c * (((π ^ 2 / 6 : ℝ) : ℂ) - li2 (cexp (-W)))).re ≤ n77_r13_j ‖W‖ + π / 2 * σ * ‖W‖ := by
  have hWn : 0 < ‖W‖ := norm_pos_iff.2 hW
  set ω : ℂ := W / (‖W‖ : ℂ) with hω
  have hWc : ((‖W‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hWn.ne'
  have hωre : 11 / 25 ≤ ω.re := by
    rw [hω, div_ofReal_re, le_div_iff₀ hWn]; linarith
  set e : ℂ := c * ω with he
  have hen : ‖e‖ = 1 := by rw [he, norm_mul, hc, hω, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hWn.le, div_self hWn.ne', one_mul]
  have here : 0 ≤ e.re := by
    rw [he, hω, mul_div_assoc', div_ofReal_re]; exact div_nonneg hcre hWn.le
  have hre1 : e.re ≤ 1 := (Complex.re_le_norm e).trans hen.le
  have heim : |e.im| ≤ σ := by
    rw [he, hω, mul_div_assoc', div_ofReal_im, abs_div, abs_of_pos hWn, div_le_iff₀ hWn]
    exact hcim
  -- the path
  set v : ℝ → ℂ := fun s ↦ cexp (-((s : ℂ) * ω)) with hv
  have hvn : ∀ s : ℝ, ‖v s‖ = Real.exp (-(s * ω.re)) := fun s ↦ by
    simp only [hv, Complex.norm_exp, neg_re, re_ofReal_mul]
  have hv1 : ∀ s : ℝ, 0 ≤ s → ‖v s‖ ≤ 1 := fun s hs ↦ by
    rw [hvn, Real.exp_le_one_iff]; nlinarith
  have hvlt : ∀ s : ℝ, 0 < s → ‖v s‖ ≤ Real.exp (-(11 / 25 * s)) := fun s hs ↦ by
    rw [hvn]; exact Real.exp_le_exp.2 (by nlinarith)
  set g : ℝ → ℝ := fun s ↦ (c * (((π ^ 2 / 6 : ℝ) : ℂ) - li2 (v s))).re with hg
  set f : ℝ → ℝ := fun s ↦ g s - n77_r13_j s - π / 2 * σ * s with hf
  -- derivative of `g`
  have hdg : ∀ s : ℝ, 0 < s → HasDerivAt g
      ((e * -Complex.log (1 - v s)).re) s := by
    intro s hs
    have hvs : ‖v s‖ < 1 := (hvlt s hs).trans_lt (Real.exp_lt_one_iff.2 (by linarith))
    have hin : HasDerivAt v (cexp (-((s : ℂ) * ω)) * -(1 * ω)) s :=
      (((hasDerivAt_id s).ofReal_comp.mul_const ω).neg).cexp
    have hli := (hasDerivAt_li2 hvs).comp s hin
    have hG := (hli.const_sub (((π ^ 2 / 6 : ℝ) : ℂ))).const_mul c
    have hR := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hG
    have hR' : HasDerivAt g _ s := hR
    refine hR'.congr_deriv ?_
    rw [Complex.reCLM_apply]
    congr 1
    have hm := mul_li2D hvs
    simp only [hv] at hm ⊢
    linear_combination (c * ω) * hm
  -- the pointwise bound on the derivative
  have hbd : ∀ s : ℝ, 0 < s → (e * -Complex.log (1 - v s)).re ≤
      -Real.log (11 / 25 * s) + 11 / 50 * s + π / 2 * σ := by
    intro s hs
    have hvs := hvlt s hs
    have hx : 0 < 11 / 25 * s := by positivity
    have hE1 : Real.exp (-(11 / 25 * s)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hgap : 1 - Real.exp (-(11 / 25 * s)) ≤ ‖1 - v s‖ := by
      have := norm_sub_norm_le (1 : ℂ) (v s); rw [norm_one] at this; linarith
    have hP0 : 0 < 1 - Real.exp (-(11 / 25 * s)) := by linarith
    have hLre : (-Complex.log (1 - v s)).re ≤ -Real.log (1 - Real.exp (-(11 / 25 * s))) := by
      rw [neg_re, Complex.log_re, neg_le_neg_iff]; exact Real.log_le_log hP0 hgap
    have hPnn : 0 ≤ -Real.log (1 - Real.exp (-(11 / 25 * s))) := by
      rw [neg_nonneg]; exact Real.log_nonpos hP0.le (by linarith [Real.exp_pos (-(11 / 25 * s))])
    have hLim : |(-Complex.log (1 - v s)).im| ≤ π / 2 := by
      rw [neg_im, Complex.log_im, abs_neg, Complex.abs_arg_le_pi_div_two_iff, sub_re, one_re]
      linarith [(Complex.re_le_norm (v s)).trans (hvs.trans hE1.le)]
    have hk := n77_r13_neg_log_one_sub_exp hx
    rw [mul_re]
    have h1 : e.re * (-Complex.log (1 - v s)).re ≤
        -Real.log (1 - Real.exp (-(11 / 25 * s))) := by
      calc e.re * (-Complex.log (1 - v s)).re
          ≤ e.re * -Real.log (1 - Real.exp (-(11 / 25 * s))) :=
            mul_le_mul_of_nonneg_left hLre here
        _ ≤ 1 * -Real.log (1 - Real.exp (-(11 / 25 * s))) :=
            mul_le_mul_of_nonneg_right hre1 hPnn
        _ = _ := one_mul _
    have h2 : -(e.im * (-Complex.log (1 - v s)).im) ≤ π / 2 * σ := by
      have := abs_mul e.im (-Complex.log (1 - v s)).im
      have h3 : |e.im| * |(-Complex.log (1 - v s)).im| ≤ σ * (π / 2) :=
        mul_le_mul heim hLim (abs_nonneg _) ((abs_nonneg _).trans heim)
      have h4 := neg_abs_le (e.im * (-Complex.log (1 - v s)).im)
      linarith
    have e2 : 11 / 50 * s = 11 / 25 * s / 2 := by ring
    linarith
  -- monotonicity
  have hcont : ContinuousOn f (Set.Icc 0 ‖W‖) := by
    have hvc : Continuous v := by simp only [hv]; fun_prop
    have hli : ContinuousOn (fun s ↦ li2 (v s)) (Set.Icc 0 ‖W‖) :=
      continuousOn_li2.comp hvc.continuousOn fun s hs ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hv1 s hs.1
    have hgc : ContinuousOn g (Set.Icc 0 ‖W‖) :=
      Complex.continuous_re.comp_continuousOn (continuousOn_const.mul
        (continuousOn_const.sub hli))
    exact (hgc.sub n77_r13_j_cont.continuousOn).sub (by fun_prop)
  have hdf : ∀ s : ℝ, 0 < s → HasDerivAt f ((e * -Complex.log (1 - v s)).re -
      (-Real.log (11 / 25 * s) + 11 / 50 * s) - π / 2 * σ) s := fun s hs ↦
    ((hdg s hs).sub (n77_r13_j_deriv hs)).sub ((hasDerivAt_id s).const_mul _ |>.congr_deriv
      (by simp))
  have hanti : AntitoneOn f (Set.Icc 0 ‖W‖) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 ‖W‖) hcont (fun s hs ↦ ?_) fun s hs ↦ ?_
    · rw [interior_Icc] at hs; exact (hdf s hs.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hdf s hs.1).deriv]; linarith [hbd s hs.1]
  have hle := hanti ⟨le_rfl, hWn.le⟩ ⟨hWn.le, le_rfl⟩ hWn.le
  have hf0 : f 0 = 0 := by
    simp only [hf, hg, hv, n77_r13_j, ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, li2_one,
      sub_self, mul_zero, zero_re]
    simp
  have hvW : v ‖W‖ = cexp (-W) := by
    simp only [hv, hω]; congr 2; field_simp
  rw [hf0] at hle
  simp only [hf, hg, hvW] at hle
  linarith

/-- The crude bound `Re(c(π²/6 − Li₂(e^{−W}))) ≤ π²/6 + 2` (`Re W ≥ 0`). -/
lemma n77_r13_li2_crude {c W : ℂ} (hc : ‖c‖ = 1) (hW : 0 ≤ W.re) :
    (c * (((π ^ 2 / 6 : ℝ) : ℂ) - li2 (cexp (-W)))).re ≤ π ^ 2 / 6 + 2 := by
  have hx : ‖cexp (-W)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, neg_re]; linarith
  have h1 := norm_li2_le hx
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, hc, one_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith

/-- The real inequality behind the ray bound. -/
lemma n77_r13_real_ineq {s : ℝ} (hs : 0 ≤ s) :
    min (n77_r13_j s + π / 2 * 0.3163 * s) (π ^ 2 / 6 + 2) - 2 * π * 0.3162 * s -
      (0.1414 / 4 - 1 / 400) * s ^ 2 ≤ 0.6 := by
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  have hl2 := Real.log_two_lt_d9
  rcases le_or_gt s (6 / 5) with h1 | h1
  · -- tangent at `25/44`
    refine (sub_le_sub_right (sub_le_sub_right (min_le_left _ _) _) _).trans ?_
    have ht : -(s * Real.log (11 / 25 * s)) ≤ 25 / 44 - s + 2 * s * Real.log 2 := by
      rcases hs.lt_or_eq with hs0 | hs0
      · have hu : 0 < 25 / (44 * s) := by positivity
        have e : Real.log (11 / 25 * s) = Real.log (1 / 4) - Real.log (25 / (44 * s)) := by
          rw [← Real.log_div (by norm_num) hu.ne']; congr 1; field_simp; ring
        have e4 : Real.log (1 / 4) = -(2 * Real.log 2) := by
          rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
          ring
        have hlu := Real.log_le_sub_one_of_pos hu
        rw [e, e4]
        have : s * (25 / (44 * s)) = 25 / 44 := by field_simp
        nlinarith
      · subst hs0; simp; linarith [Real.log_pos one_lt_two]
    unfold n77_r13_j
    nlinarith
  rcases le_or_gt s 2 with h2 | h2
  · -- tangent at `25/22`
    refine (sub_le_sub_right (sub_le_sub_right (min_le_left _ _) _) _).trans ?_
    have hs0 : 0 < s := by linarith
    have ht : -(s * Real.log (11 / 25 * s)) ≤ 25 / 22 - s + s * Real.log 2 := by
      have hu : 0 < 25 / (22 * s) := by positivity
      have e : Real.log (11 / 25 * s) = Real.log (1 / 2) - Real.log (25 / (22 * s)) := by
        rw [← Real.log_div (by norm_num) hu.ne']; congr 1; field_simp; ring
      have e2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have hlu := Real.log_le_sub_one_of_pos hu
      rw [e, e2]
      have : s * (25 / (22 * s)) = 25 / 22 := by field_simp
      nlinarith
    unfold n77_r13_j
    nlinarith
  · refine (sub_le_sub_right (sub_le_sub_right (min_le_right _ _) _) _).trans ?_
    nlinarith

/-- **The ray exponent**: `Re(c·H(W)) − 2π·0.3162·|W| ≤ 0.6 − |W|²/400`. -/
theorem n77_r13_ray_exp {c W : ℂ} (hc : ‖c‖ = 1) (hre : 11 / 25 * ‖W‖ ≤ W.re)
    (hcre : 0 ≤ (c * W).re) (hcim : |(c * W).im| ≤ 0.3163 * ‖W‖)
    (hq : 0.1414 * ‖W‖ ^ 2 ≤ (c * W ^ 2).re) :
    (c * n77_r13_H W).re - 2 * π * 0.3162 * ‖W‖ ≤ 0.6 - ‖W‖ ^ 2 / 400 := by
  rcases eq_or_ne W 0 with hW | hW
  · subst hW
    simp [n77_r13_H, li2_one]; norm_num
  have hWre : 0 ≤ W.re := le_trans (by positivity) hre
  have h1 := n77_r13_li2_ray hc hW hre hcre hcim
  have h2 := n77_r13_li2_crude hc hWre
  have hR := n77_r13_real_ineq (norm_nonneg W)
  have e : (c * n77_r13_H W).re =
      (c * (((π ^ 2 / 6 : ℝ) : ℂ) - li2 (cexp (-W)))).re - (c * W ^ 2).re / 4 := by
    rw [n77_r13_H, mul_sub, sub_re]; congr 1
    rw [show c * (W ^ 2 / 4) = (c * W ^ 2) / 4 by ring, div_ofNat_re]
  have hm : (c * (((π ^ 2 / 6 : ℝ) : ℂ) - li2 (cexp (-W)))).re ≤
      min (n77_r13_j ‖W‖ + π / 2 * 0.3163 * ‖W‖) (π ^ 2 / 6 + 2) := le_min h1 h2
  rw [e]
  nlinarith

end MockTheta.N77
