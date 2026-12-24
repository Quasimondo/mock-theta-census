module

public import MockTheta.N62GDefs
public import MockTheta.N51GrowHeight
public import MockTheta.N53VLi2
public import MockTheta.N54SThm
import Mathlib.Tactic

/-!
# v19 §5: the heights `H_τ` on the contour `Γ` (condition (L1) at complex `x`)

Notation of v19 §1, §5: `V = n51_gV (1/2)`, `V(w) = −w²/2 + iπw + Li₂(−e^w)`, `w₀ = 2πi/3`,
`H_τ(w) = −Im V(w) + τ·Re V(w)` (`n62_g_H`), the contour `γ = n62_g_gam` (`N62GDefs`).

* `n62_g_Li2c_im_nonneg`: `Im Li₂(z) ≥ 0` for `|z| ≤ 1`, `Im z ≥ 0` (from the integral
  `Li₂(z) = −∫₀¹ log(1 − sz)/s ds`, `arg(1 − sz) ≤ 0`);
* `Γ₂`: `d/dη H_τ(iη) = log(2cos(η/2)) − τ(π − 3η/2)` (`n62_g_H_vert`); the chord bound
  `log(2cos(η/2)) ≥ log 2·(1 − 3η/(2π))` on `[0, 2π/3]` (`n62_g_L_chord`, concavity of `cos` and
  `log`) and the tangent bound `log(2cos(η/2)) ≤ −(√3/2)(η − 2π/3)` on `[2π/3, π)`
  (`n62_g_L_tangent`) give `H_τ(iη) − H_τ(w₀) ≤ −(3/200)(η − 2π/3)²` on `[0, π]` for
  `τ ≤ 1/5` (`n62_g_G2`);
* `Γ₃`: `d/dr H_τ(r) ≤ −π` (`n62_g_G3`);
* `Γ₁`: `H_τ(iπ + ρd) ≤ H_τ(iπ) − (√3/8)ρ²` (`n62_g_G1`), from `Q(iπ + ρd) = −π²/2 − ρ²d²/2`,
  `Im Li₂ ≥ 0` for `ρ ≤ 2π`, and `|Li₂| ≤ π²/6`;
* `n62_g_height`: `H_τ(γ(s)) − H_τ(w₀) ≤ −c·min(s², |s|)` for all `s`, `0 ≤ τ ≤ 1/5`;
* `n62_g_L1`: (L1) in the form of Laplace's lemma, `Re((V(γ(s)) − V(w₀))·|t|/t) ≤
  −c·min(s², |s|)` for `x ≠ 0`, `0 ≤ 5·Im x ≤ Re x`.

The text compares the heights on `Γ₁`, `Γ₃` with `H_τ(w₀) ≥ 0.19`; here they are compared with
the corners `iπ` and `0` of `Γ₂`, which needs no value of `Cl₂(π/3)`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.V189 MockTheta.N47 MockTheta.N49 MockTheta.N51 MockTheta.N53 MockTheta.N54
  QSeries.Analytic

/-- `H_τ(w) = −Im V(w) + τ·Re V(w)`, `V = n51_gV (1/2)`. -/
def n62_g_H (τ : ℝ) (w : ℂ) : ℝ := -(n51_gV (1 / 2) w).im + τ * (n51_gV (1 / 2) w).re

/-! ### `Im Li₂ ≥ 0` on the upper half of the unit disc -/

/-- `Im Li₂(z) ≥ 0` for `|z| ≤ 1`, `Im z ≥ 0`. -/
lemma n62_g_Li2c_im_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) (him : 0 ≤ z.im) : 0 ≤ (Li2c z).im := by
  rw [Li2c]
  by_cases hI : IntervalIntegrable (fun t : ℝ ↦ z * fL ((t : ℂ) * z)) volume 0 1
  · have h := intervalIntegral.intervalIntegral_im hI
    simp only [RCLike.im_to_complex] at h
    rw [← h]
    refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
    rcases eq_or_ne ((t : ℂ) * z) 0 with h0 | h0
    · rw [h0, fL_zero, mul_one]; exact him
    have ht0 : (t : ℂ) ≠ 0 := left_ne_zero_of_mul h0
    have htp : 0 < t := lt_of_le_of_ne ht.1 fun h' ↦ ht0 (by rw [← h']; simp)
    rw [fL_eq h0]
    have e : z * (-Complex.log (1 - (t : ℂ) * z) / ((t : ℂ) * z)) =
        -Complex.log (1 - (t : ℂ) * z) / (t : ℂ) := by
      have hz0 : z ≠ 0 := right_ne_zero_of_mul h0
      field_simp
    rw [e, Complex.div_ofReal_im, neg_im, log_im]
    refine div_nonneg ?_ htp.le
    rw [neg_nonneg]
    have hIm : (1 - (t : ℂ) * z).im = -(t * z.im) := by simp
    rcases lt_or_eq_of_le (mul_nonneg htp.le him) with hlt | heq
    · exact (Complex.arg_neg_iff.2 (by rw [hIm]; linarith)).le
    · have hre : 0 ≤ (1 - (t : ℂ) * z).re := by
        have h1 : z.re ≤ 1 := (re_le_norm z).trans hz
        simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        nlinarith [ht.2]
      rw [Complex.arg_eq_zero_iff.2 ⟨hre, by rw [hIm, ← heq]; ring⟩]
  · rw [intervalIntegral.integral_undef hI]; simp

/-! ### `Γ₂`: the imaginary axis -/

/-- `1 + e^{iη} = 2cos(η/2)·e^{iη/2}`. -/
lemma n62_g_one_add_exp (η : ℝ) :
    1 + cexp ((η : ℂ) * I) = ((2 * Real.cos (η / 2) : ℝ) : ℂ) * cexp (((η / 2 : ℝ) : ℂ) * I) := by
  have hc := Real.cos_sq (η / 2)
  rw [show 2 * (η / 2) = η by ring] at hc
  have hs : Real.sin η = 2 * Real.sin (η / 2) * Real.cos (η / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  apply Complex.ext
  · simp only [add_re, one_re, exp_ofReal_mul_I_re, re_ofReal_mul]
    nlinarith
  · simp only [add_im, one_im, exp_ofReal_mul_I_im, im_ofReal_mul, zero_add]
    rw [hs]; ring

lemma n62_g_cos_half_pos {η : ℝ} (hη : |η| < π) : 0 < Real.cos (η / 2) := by
  rw [abs_lt] at hη
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- `Re V′(iη) = −log(2cos(η/2))`, `Im V′(iη) = π − 3η/2` (`a = ½`, `|η| < π`). -/
lemma n62_g_V1_vert {η : ℝ} (hη : |η| < π) :
    (n51_gV1 (1 / 2) ((η : ℂ) * I)).re = -Real.log (2 * Real.cos (η / 2)) ∧
      (n51_gV1 (1 / 2) ((η : ℂ) * I)).im = π - 3 * η / 2 := by
  have hc := n62_g_cos_half_pos hη
  have hpi := Real.pi_pos
  rw [abs_lt] at hη
  have hr : 0 < 2 * Real.cos (η / 2) := by positivity
  have hlog : Complex.log (1 + cexp ((η : ℂ) * I)) =
      ((Real.log (2 * Real.cos (η / 2)) : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * I := by
    rw [n62_g_one_add_exp, Complex.log_ofReal_mul hr (Complex.exp_ne_zero _),
      Complex.log_exp (by simp; linarith) (by simp; linarith)]
  simp only [n51_gV1, hlog]
  constructor
  · simp
  · simp; ring

/-- `d/dσ V(iσ) = V′(iσ)·i`. -/
lemma n62_g_V_vert {η : ℝ} (hη : |η| < π) :
    HasDerivAt (fun σ : ℝ ↦ n51_gV (1 / 2) ((σ : ℂ) * I))
      (n51_gV1 (1 / 2) ((η : ℂ) * I) * I) η := by
  have h := n51_gV_hasDeriv (1 / 2) (w := (η : ℂ) * I) (by simpa using hη)
  have h1 : HasDerivAt (fun z : ℂ ↦ n51_gV (1 / 2) (z * I))
      (n51_gV1 (1 / 2) ((η : ℂ) * I) * I) (η : ℂ) := by
    exact h.comp (η : ℂ) (hasDerivAt_mul_const I)
  exact h1.comp_ofReal

lemma n62_g_re_im_deriv {F : ℝ → ℂ} {D : ℂ} {η : ℝ} (h : HasDerivAt F D η) (τ : ℝ) :
    HasDerivAt (fun σ ↦ -(F σ).im + τ * (F σ).re) (-D.im + τ * D.re) η := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt η h
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt η h
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  exact him.neg.add (hre.const_mul τ)

/-- `d/dη H_τ(iη) = log(2cos(η/2)) + τ(3η/2 − π)` for `|η| < π`. -/
lemma n62_g_H_vert (τ : ℝ) {η : ℝ} (hη : |η| < π) :
    HasDerivAt (fun σ : ℝ ↦ n62_g_H τ ((σ : ℂ) * I))
      (Real.log (2 * Real.cos (η / 2)) + τ * (3 * η / 2 - π)) η := by
  obtain ⟨h1, h2⟩ := n62_g_V1_vert hη
  have := n62_g_re_im_deriv (n62_g_V_vert hη) τ
  simp only [mul_im, mul_re, I_re, I_im, mul_zero, mul_one, zero_sub, h1, h2] at this
  exact this.congr_deriv (by ring)

/-- Continuity of `σ ↦ V(iσ)` from the left at `σ = π` (`n49_tendsto_Li2c_cut` at `X = 1`). -/
lemma n62_g_V_cont_pi :
    ContinuousWithinAt (fun σ : ℝ ↦ n51_gV (1 / 2) ((σ : ℂ) * I)) (Iic π) π := by
  have hP : Continuous (fun σ : ℝ ↦
      -(((σ : ℂ) * I) ^ 2 / 2) - 2 * π * I * (((1 / 2 : ℝ) : ℂ) - 1) * ((σ : ℂ) * I)) := by
    fun_prop
  suffices hL : ContinuousWithinAt (fun σ : ℝ ↦ Li2c (-cexp ((σ : ℂ) * I))) (Iic π) π from
    hP.continuousWithinAt.add hL
  have hf : ∀ σ : ℝ, -cexp ((σ : ℂ) * I) = ((1 : ℝ) : ℂ) * cexp (-(((π - σ : ℝ) : ℂ) * I)) := by
    intro σ
    rw [show -(((π - σ : ℝ) : ℂ) * I) = (σ : ℂ) * I - π * I by push_cast; ring,
      Complex.exp_sub, Complex.exp_pi_mul_I]
    push_cast; ring
  have hpi1 : -cexp (((π : ℝ) : ℂ) * I) = ((1 : ℝ) : ℂ) := by
    rw [Complex.exp_pi_mul_I]; push_cast; ring
  rw [← continuousWithinAt_Iio_iff_Iic]
  have hG := n49_tendsto_Li2c_cut (X := 1) le_rfl
  have hm : Tendsto (fun σ : ℝ ↦ π - σ) (𝓝[<] π) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun σ : ℝ ↦ π - σ) (𝓝 π) (𝓝 (π - π)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      simp only [mem_Iio] at hσ; simp only [mem_Ioi]; linarith
  change Tendsto _ _ (𝓝 (Li2c (-cexp (((π : ℝ) : ℂ) * I))))
  rw [hpi1]
  refine (hG.comp hm).congr (fun σ ↦ ?_)
  simp only [Function.comp, hf σ]

/-- `σ ↦ H_τ(iσ)` is continuous on `[0, π]`. -/
lemma n62_g_H_vert_cont (τ : ℝ) : ContinuousOn (fun σ : ℝ ↦ n62_g_H τ ((σ : ℂ) * I))
    (Icc 0 π) := by
  have hpi := Real.pi_pos
  intro σ hσ
  rcases lt_or_eq_of_le hσ.2 with h | h
  · have : |σ| < π := by rw [abs_lt]; constructor <;> linarith [hσ.1]
    exact (n62_g_H_vert τ this).continuousAt.continuousWithinAt
  · rw [h]
    have hc := n62_g_V_cont_pi
    have : ContinuousWithinAt (fun σ : ℝ ↦ n62_g_H τ ((σ : ℂ) * I)) (Iic π) π := by
      unfold n62_g_H
      exact ((Complex.continuous_im.continuousAt.comp_continuousWithinAt hc).neg).add
        (continuousWithinAt_const.mul
          (Complex.continuous_re.continuousAt.comp_continuousWithinAt hc))
    exact this.mono fun y hy ↦ hy.2

/-- **The chord bound**: `log(2cos(η/2)) ≥ log 2·(1 − 3η/(2π))` on `[0, 2π/3]`. -/
lemma n62_g_L_chord {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 2 * π / 3) :
    Real.log 2 * (1 - 3 * η / (2 * π)) ≤ Real.log (2 * Real.cos (η / 2)) := by
  have hpi := Real.pi_pos
  set l := 3 * η / (2 * π) with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 := by rw [hl, div_le_one (by positivity)]; linarith
  -- concavity of `cos` between `0` and `π/3`
  have hcos := strictConcaveOn_cos_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Icc (-(π / 2)) (π / 2) from ⟨by linarith, by linarith⟩)
    (show π / 3 ∈ Icc (-(π / 2)) (π / 2) from ⟨by linarith, by linarith⟩)
    (show (0 : ℝ) ≤ 1 - l by linarith) hl0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.cos_zero, Real.cos_pi_div_three] at hcos
  have e : l * (π / 3) = η / 2 := by rw [hl]; field_simp
  rw [e] at hcos
  -- concavity of `log` between `1` and `2`
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) hl0 (show (0 : ℝ) ≤ 1 - l by linarith) (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at hlog
  have h2 : 2 - l ≤ 2 * Real.cos (η / 2) := by linarith
  have h3 : Real.log (l + (1 - l) * 2) ≤ Real.log (2 * Real.cos (η / 2)) :=
    Real.log_le_log (by nlinarith) (by linarith)
  linarith

/-- **The tangent bound**: `log(2cos(η/2)) ≤ −(√3/2)(η − 2π/3)` on `[2π/3, π)`. -/
lemma n62_g_L_tangent {η : ℝ} (h0 : 2 * π / 3 ≤ η) (h1 : η < π) :
    Real.log (2 * Real.cos (η / 2)) ≤ -(Real.sqrt 3 / 2 * (η - 2 * π / 3)) := by
  have hpi := Real.pi_pos
  set ψ : ℝ → ℝ := fun σ ↦ Real.log (2 * Real.cos (σ / 2)) + Real.sqrt 3 / 2 * (σ - 2 * π / 3)
  have hcp : ∀ σ ∈ Icc (2 * π / 3) η, 0 < Real.cos (σ / 2) := fun σ hσ ↦
    n62_g_cos_half_pos (by rw [abs_lt]; constructor <;> linarith [hσ.1, hσ.2])
  have hd : ∀ σ ∈ Icc (2 * π / 3) η, HasDerivAt ψ
      (-(Real.sin (σ / 2)) / (2 * Real.cos (σ / 2)) + Real.sqrt 3 / 2) σ := by
    intro σ hσ
    have hc := hcp σ hσ
    have h0 : HasDerivAt (fun σ : ℝ ↦ σ / 2) (1 / 2) σ := (hasDerivAt_id' σ).div_const 2
    have h1 : HasDerivAt (fun σ : ℝ ↦ Real.cos (σ / 2)) (-Real.sin (σ / 2) * (1 / 2)) σ :=
      h0.cos
    have h2 : HasDerivAt (fun σ : ℝ ↦ 2 * Real.cos (σ / 2)) (2 * (-Real.sin (σ / 2) * (1 / 2)))
        σ := h1.const_mul 2
    have h3 := (h2.log (by positivity)).add
      (((hasDerivAt_id σ).sub_const (2 * π / 3)).const_mul (Real.sqrt 3 / 2))
    exact h3.congr_deriv (by field_simp)
  have hanti : AntitoneOn ψ (Icc (2 * π / 3) η) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun σ hσ ↦ (hd σ hσ).continuousAt.continuousWithinAt)
      (fun σ hσ ↦ (hd σ (interior_subset hσ)).hasDerivWithinAt) fun σ hσ ↦ ?_
    rw [interior_Icc] at hσ
    have hc := hcp σ ⟨hσ.1.le, hσ.2.le⟩
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    -- `sin θ − √3 cos θ = 2 sin(θ − π/3) ≥ 0` for `θ = σ/2 ∈ [π/3, π/2]`
    have hs : 0 ≤ Real.sin (σ / 2 - π / 3) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hσ.1]) (by linarith [hσ.2])
    rw [Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three] at hs
    rw [div_add' _ _ _ (by positivity), div_nonpos_iff]
    right
    constructor
    · nlinarith
    · positivity
  have := hanti ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  simp only [ψ, sub_self, mul_zero, add_zero] at this
  have e : 2 * Real.cos (2 * π / 3 / 2) = 1 := by
    rw [show 2 * π / 3 / 2 = π / 3 by ring, Real.cos_pi_div_three]; ring
  rw [e, Real.log_one] at this
  linarith

/-- **`Γ₂`**: `H_τ(iη) − H_τ(w₀) ≤ −(3/200)(η − 2π/3)²` for `0 ≤ η ≤ π`, `τ ≤ 1/5`. -/
theorem n62_g_G2 {τ : ℝ} (hτ1 : τ ≤ 1 / 5) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ π) :
    n62_g_H τ ((η : ℂ) * I) - n62_g_H τ (((2 * π / 3 : ℝ) : ℂ) * I) ≤
      -(3 / 200 * (η - 2 * π / 3) ^ 2) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d4
  have hl2 := Real.log_two_gt_d9
  set ψ : ℝ → ℝ := fun σ ↦ -n62_g_H τ ((σ : ℂ) * I) with hψ
  set g : ℝ → ℝ := fun σ ↦ -(Real.log (2 * Real.cos (σ / 2)) + τ * (3 * σ / 2 - π)) with hg
  have hcont : ContinuousOn ψ (Icc 0 π) := (n62_g_H_vert_cont τ).neg
  have hd : ∀ σ ∈ Ioo 0 π, HasDerivAt ψ (g σ) σ := fun σ hσ ↦
    (n62_g_H_vert τ (by rw [abs_lt]; constructor <;> linarith [hσ.1, hσ.2])).neg
  rcases le_total η (2 * π / 3) with hη | hη
  · have key := n51_gh_quad_left (φ := ψ) (g := g) (x₀ := 2 * π / 3) (x₁ := 0) (k := 3 / 100)
      (hcont.mono (Icc_subset_Icc le_rfl (by linarith)))
      (fun σ hσ ↦ hd σ ⟨hσ.1, by linarith [hσ.2]⟩) (fun σ hσ ↦ ?_) ⟨h0, hη⟩
    · simp only [hψ] at key; linarith
    have hc := n62_g_L_chord hσ.1.le hσ.2.le
    have e : Real.log 2 * (1 - 3 * σ / (2 * π)) =
        3 * Real.log 2 / (2 * π) * (2 * π / 3 - σ) := by field_simp
    have h33 : 33 / 100 ≤ 3 * Real.log 2 / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hy : 0 ≤ 2 * π / 3 - σ := by linarith [hσ.2]
    simp only [hg]
    nlinarith [mul_le_mul_of_nonneg_right h33 hy, mul_le_mul_of_nonneg_right hτ1 hy]
  · have key := n51_gh_quad_right (φ := ψ) (g := g) (x₀ := 2 * π / 3) (x₁ := π) (k := 3 / 100)
      (hcont.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun σ hσ ↦ hd σ ⟨by linarith [hσ.1], hσ.2⟩) (fun σ hσ ↦ ?_) ⟨hη, h1⟩
    · simp only [hψ] at key; linarith
    have ht := n62_g_L_tangent hσ.1.le hσ.2
    have h3 : (1.7 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hy : 0 ≤ σ - 2 * π / 3 := by linarith [hσ.1]
    simp only [hg]
    nlinarith [mul_le_mul_of_nonneg_right hτ1 hy, mul_le_mul_of_nonneg_right h3.le hy]

/-! ### `Γ₃`: the positive real axis -/

/-- `V′(r) = −r + iπ − log(1 + e^r)` for real `r`. -/
lemma n62_g_V1_real (r : ℝ) :
    (n51_gV1 (1 / 2) (r : ℂ)).re = -r - Real.log (1 + Real.exp r) ∧
      (n51_gV1 (1 / 2) (r : ℂ)).im = π := by
  have hlog : Complex.log (1 + cexp (r : ℂ)) = ((Real.log (1 + Real.exp r) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.ofReal_log (by positivity)]
  simp only [n51_gV1, hlog]
  constructor
  · simp
  · simp; ring

/-- **`Γ₃`**: `H_τ(r) ≤ H_τ(0) − πr` for `r ≥ 0`, `τ ≥ 0`. -/
theorem n62_g_G3 {τ : ℝ} (hτ0 : 0 ≤ τ) {r : ℝ} (hr : 0 ≤ r) :
    n62_g_H τ (r : ℂ) ≤ n62_g_H τ 0 - π * r := by
  have hpi := Real.pi_pos
  have hd : ∀ ρ : ℝ, HasDerivAt (fun σ : ℝ ↦ n62_g_H τ (σ : ℂ))
      (-π + τ * (-ρ - Real.log (1 + Real.exp ρ))) ρ := by
    intro ρ
    have h := (n51_gV_hasDeriv (1 / 2) (w := (ρ : ℂ)) (by simp [hpi])).comp_ofReal
    have := n62_g_re_im_deriv h τ
    obtain ⟨e1, e2⟩ := n62_g_V1_real ρ
    rw [e1, e2] at this
    exact this
  set ψ : ℝ → ℝ := fun σ ↦ n62_g_H τ (σ : ℂ) + π * σ
  have hψ : ∀ ρ : ℝ, HasDerivAt ψ (-π + τ * (-ρ - Real.log (1 + Real.exp ρ)) + π * 1) ρ :=
    fun ρ ↦ (hd ρ).add ((hasDerivAt_id' ρ).const_mul π)
  have hanti : AntitoneOn ψ (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun σ _ ↦ (hψ σ).continuousAt.continuousWithinAt)
      (fun σ _ ↦ (hψ σ).hasDerivWithinAt) fun σ hσ ↦ ?_
    rw [interior_Ici] at hσ
    have hl : 0 < Real.log (1 + Real.exp σ) := Real.log_pos (by linarith [Real.exp_pos σ])
    have : 0 ≤ τ * (σ + Real.log (1 + Real.exp σ)) := mul_nonneg hτ0 (by linarith [hσ.out])
    linarith
  have := hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) hr hr
  simp only [ψ, Complex.ofReal_zero, mul_zero, add_zero] at this
  linarith

/-! ### `Γ₁`: the ray `iπ + ρd` -/

/-- `V(iπ + ρd) = V(iπ) + (−ρ²/4 + i(√3/4)ρ²) + Li₂(e^{ρd}) − Li₂(1)`. -/
lemma n62_g_V_G1 (ρ : ℝ) :
    n51_gV (1 / 2) (π * I + ρ * n62_g_d) = n51_gV (1 / 2) (π * I) +
      ((-(ρ ^ 2 / 4) : ℝ) + ((Real.sqrt 3 / 4 * ρ ^ 2 : ℝ) : ℂ) * I) +
      (Li2c (cexp (ρ * n62_g_d)) - Li2c 1) := by
  have h1 : -cexp (π * I + ρ * n62_g_d) = cexp (ρ * n62_g_d) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have h0 : -cexp (π * I) = 1 := by rw [Complex.exp_pi_mul_I]; ring
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  rw [n51_gV, n51_gV, h1, h0]
  simp only [n62_g_d]
  push_cast
  linear_combination (-(ρ : ℂ) ^ 2 / 8) * h3 + (-(ρ : ℂ) ^ 2 / 8) * I_sq

/-- **`Γ₁`**: `H_τ(iπ + ρd) ≤ H_τ(iπ) − (√3/8)ρ²` for `ρ ≥ 0`, `τ ≥ 0`. -/
theorem n62_g_G1 {τ : ℝ} (hτ0 : 0 ≤ τ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    n62_g_H τ (π * I + ρ * n62_g_d) ≤ n62_g_H τ (π * I) - Real.sqrt 3 / 8 * ρ ^ 2 := by
  have hpi := Real.pi_pos
  have h3 : (1.7 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  set z := cexp (ρ * n62_g_d) with hz
  have hzre : (ρ * n62_g_d).re = -(ρ * (Real.sqrt 3 / 2)) := by
    simp [n62_g_d_re, n62_g_d_im]
  have hzim : (ρ * n62_g_d).im = ρ / 2 := by simp [n62_g_d_re, n62_g_d_im]; ring
  have hzn : ‖z‖ ≤ 1 := by
    rw [hz, Complex.norm_exp, hzre, Real.exp_le_one_iff]
    have : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  have hL := n53_vl_norm_le hzn
  have hre : (Li2c z).re ≤ π ^ 2 / 6 := (re_le_norm _).trans hL
  have him : -(Li2c z).im ≤ (Real.sqrt 3 / 8) * ρ ^ 2 := by
    rcases le_total ρ (2 * π) with h | h
    · have : 0 ≤ (Li2c z).im := by
        refine n62_g_Li2c_im_nonneg hzn ?_
        rw [hz, Complex.exp_im, hzim]
        exact mul_nonneg (Real.exp_pos _).le
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      nlinarith
    · have h1 : -(Li2c z).im ≤ π ^ 2 / 6 :=
        (neg_le_abs _).trans ((abs_im_le_norm _).trans hL)
      nlinarith
  have hV := n62_g_V_G1 ρ
  rw [n53_vl_one] at hV
  unfold n62_g_H
  rw [hV]
  simp only [add_im, add_re, ofReal_re, ofReal_im, mul_im, mul_re, I_re, I_im, sub_re, sub_im,
    mul_zero, mul_one, sub_zero, zero_add, add_zero]
  nlinarith [mul_nonneg hτ0 (sq_nonneg ρ), mul_le_mul_of_nonneg_left (sub_nonpos.2 hre) hτ0]

/-! ### (L1) on `Γ` -/

lemma n62_g_w0 : Complex.log (cexp (2 * π * I / 3)) = ((2 * π / 3 : ℝ) : ℂ) * I := by
  rw [n51_gm_half_log]; push_cast; ring

/-- **(L1) on `Γ`**: `H_τ(γ(s)) − H_τ(w₀) ≤ −c·min(s², |s|)` for all `s` and `0 ≤ τ ≤ 1/5`,
`c = 1/100`. -/
theorem n62_g_height : ∃ c > 0, ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 / 5 → ∀ s : ℝ,
    n62_g_H τ (n62_g_gam s) - n62_g_H τ (Complex.log (cexp (2 * π * I / 3))) ≤
      -(c * min (s ^ 2) |s|) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  have h3 : (1.7 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨1 / 100, by norm_num, fun τ hτ0 hτ1 s ↦ ?_⟩
  rw [n62_g_w0]
  have hm1 : min (s ^ 2) |s| ≤ s ^ 2 := min_le_left _ _
  have hm2 : min (s ^ 2) |s| ≤ |s| := min_le_right _ _
  rcases le_or_gt s (-(π / 3)) with h1 | h1
  · -- `Γ₁`
    set ρ := -(π / 3) - s with hρ
    have hρ0 : 0 ≤ ρ := by linarith
    rw [(n62_g_gam_G1 h1).1, ← hρ]
    have a1 := n62_g_G1 hτ0 hρ0
    have a2 := n62_g_G2 hτ1 hpi.le le_rfl
    have hs : |s| = π / 3 + ρ := by rw [abs_of_neg (by linarith)]; linarith
    have hm3 : min (s ^ 2) |s| ≤ π / 3 + ρ := hm2.trans hs.le
    have e : (π - 2 * π / 3) ^ 2 = π ^ 2 / 9 := by ring
    rw [e] at a2
    have k1 : -(3 / 200 * (π ^ 2 / 9)) - Real.sqrt 3 / 8 * ρ ^ 2 ≤ -(1 / 100 * (π / 3 + ρ)) := by
      nlinarith [sq_nonneg (ρ - 1 / 40), mul_le_mul_of_nonneg_right h3.le (sq_nonneg ρ)]
    linarith
  rcases le_or_gt s (2 * π / 3) with h2 | h2
  · -- `Γ₂`
    rw [(n62_g_gam_G2 h1 h2).1]
    have a2 := n62_g_G2 hτ1 (η := 2 * π / 3 - s) (by linarith) (by linarith)
    have e : (2 * π / 3 - s - 2 * π / 3) ^ 2 = s ^ 2 := by ring
    rw [e] at a2
    nlinarith [sq_nonneg s]
  · -- `Γ₃`
    set r := s - 2 * π / 3 with hr
    rw [(n62_g_gam_G3 h2).1, ← hr]
    have a3 := n62_g_G3 hτ0 (r := r) (by linarith)
    have a2 := n62_g_G2 hτ1 (η := 0) le_rfl hpi.le
    rw [Complex.ofReal_zero, zero_mul] at a2
    have hs : |s| = r + 2 * π / 3 := by rw [abs_of_pos (by linarith)]; linarith
    have hm3 : min (s ^ 2) |s| ≤ r + 2 * π / 3 := hm2.trans hs.le
    have e : (0 - 2 * π / 3) ^ 2 = 4 * π ^ 2 / 9 := by ring
    rw [e] at a2
    have k1 : -(3 / 200 * (4 * π ^ 2 / 9)) - π * r ≤ -(1 / 100 * (r + 2 * π / 3)) := by
      nlinarith
    linarith

/-- **(L1) for complex `t`** on `Γ`, in the form of Laplace's lemma: for `x ≠ 0` with
`0 ≤ 5·Im x ≤ Re x` (that is `0 ≤ arg x ≤ arctan(1/5)`),
`Re((V(γ(s)) − V(w₀))·|t|/t) ≤ −c·min(s², |s|)`, `t = −2πix`. -/
theorem n62_g_L1 : ∃ c > 0, ∀ x : ℂ, x ≠ 0 → 0 ≤ x.im → 5 * x.im ≤ x.re → ∀ s : ℝ,
    ((n51_gV (1 / 2) (n62_g_gam s) - n51_gV (1 / 2) (Complex.log (cexp (2 * π * I / 3)))) *
      (((‖(-2 * π * I * x : ℂ)‖ : ℝ) : ℂ) / (-2 * π * I * x))).re ≤
      -(c * min (s ^ 2) |s|) := by
  obtain ⟨c, hc, hH⟩ := n62_g_height
  refine ⟨c / 2, by positivity, fun x hx0 hxi hxr s ↦ ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hre : 0 < x.re := by
    rcases lt_or_eq_of_le hxi with h | h
    · linarith
    · rcases lt_or_eq_of_le (show 0 ≤ x.re by linarith) with h' | h'
      · exact h'
      · exact absurd (Complex.ext h'.symm h.symm) hx0
  have hnx : ‖x‖ ≤ 2 * x.re := by
    have := Complex.norm_le_abs_re_add_abs_im x
    rw [abs_of_pos hre, abs_of_nonneg hxi] at this
    linarith
  set z := n51_gV (1 / 2) (n62_g_gam s) - n51_gV (1 / 2) (Complex.log (cexp (2 * π * I / 3)))
  have hτ := hH (x.im / x.re) (div_nonneg hxi hre.le)
    (by rw [div_le_iff₀ hre]; linarith) s
  unfold n62_g_H at hτ
  rw [n54_s_u hx0]
  have e2 : (z * ((x.im + x.re * I) / ((‖x‖ : ℝ) : ℂ))).re =
      (x.im * z.re - x.re * z.im) / ‖x‖ := by
    rw [mul_div_assoc', Complex.div_ofReal_re]
    simp only [mul_re, add_re, add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im]
    ring
  rw [e2, div_le_iff₀ hn]
  have hz : x.im * z.re - x.re * z.im ≤ -(c * min (s ^ 2) |s|) * x.re := by
    have : -z.im + x.im / x.re * z.re ≤ -(c * min (s ^ 2) |s|) := by
      simp only [z, sub_im, sub_re]; linarith
    have h2 := mul_le_mul_of_nonneg_left this hre.le
    have h4 : x.re * (x.im / x.re * z.re) = x.im * z.re := by field_simp
    rw [mul_add, h4] at h2
    linarith
  have hm : 0 ≤ min (s ^ 2) |s| := le_min (sq_nonneg s) (abs_nonneg s)
  nlinarith [mul_le_mul_of_nonneg_left hnx (mul_nonneg hc.le hm)]

end MockTheta.N62
