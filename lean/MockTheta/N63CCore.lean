module

public import MockTheta.N63CLocal
public import QSeries.Analytic.LaplaceMethod
public import MockTheta.N51GrowMain
import Mathlib.Tactic

/-!
# v252 Theorem 279, Step 2: the uniform Laplace step on the `−45°` lines

Real `0 < x`, `b = √x`, `β = 2πb`, `t = −2πix`, `I(u) = n29_FI δ x u` (`0 < δ < π/4`),
`V_eff = n63_c_Veff α`, `V2 = n63_c_V2`, `d = n63_c_d = e^{−iπ/4}`.

A pair `(α, w₀)` is *admissible* if `|α| ≤ 2`, `−2.75 ≤ Re w₀ + Im w₀ ≤ −¼`, `|w₀| ≤ 4`,
`|Re w₀| ≥ 0.38`, `|Im w₀| ≤ 3.3` and `V_eff′(w₀) = 0` (`n63_c_V1 α w₀ = 0`). This covers the
four cases A–D of v252 Step 1 for `a ∈ (0, 0.02]` and `a ∈ [0.98, 1)`.

* `n63_c_line_adm`: the points of `w₀ + ℝd` are admissible for the derivative lemmas, the
  hypothesis of `n63_c_V2_left` holds on the left part, and (L2) applies at every point;
* `n63_c_core`: **v252 Theorem 279, Step 2, with uniform constants**: there are `K`, `x₁ > 0`
  such that for every admissible `(α, w₀)`, every `0 < δ < π/4` and `0 < x ≤ x₁`,
  `|I(α/b) − M| ≤ K·x·|M|`, `M = (1/β)·d·(2πt/(−V2(w₀)d²))^{1/2}·e^{V_eff(w₀)/t}`.
  Proof: the contour shift `n63_c_shift`, (L1) `n63_c_L1` (`H″ ≤ −1/10`), the Taylor bound
  `n63_c_taylor`, (L2) `n63_c_L2`, the local expansion `n63_c_local`, and Laplace's method
  `QSeries.Analytic.laplace_method_rel` (all constants absolute).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N51
  MockTheta.N53 QSeries.Analytic

lemma n63_c_line_coord (w₀ : ℂ) (s : ℝ) :
    (w₀ + s * n63_c_d).re = w₀.re + s * (Real.sqrt 2 / 2) ∧
    (w₀ + s * n63_c_d).im = w₀.im - s * (Real.sqrt 2 / 2) := by
  constructor
  · simp [n63_c_d_re, n63_c_d_im]
  · simp [n63_c_d_re, n63_c_d_im]; ring

/-- The points of the line. -/
theorem n63_c_line_adm {w₀ : ℂ} (hη1 : -2.75 ≤ w₀.re + w₀.im) (hη2 : w₀.re + w₀.im ≤ -1 / 4)
    (s : ℝ) :
    ((w₀ + s * n63_c_d).re ≠ 0 ∨ |(w₀ + s * n63_c_d).im| < π) ∧
    ((w₀ + s * n63_c_d).re ≤ 0 →
      -0.93 ≤ Real.cos (w₀ + s * n63_c_d).im ∨ (w₀ + s * n63_c_d).re ≤ -1) ∧
    (((w₀ + s * n63_c_d).re ≤ 0 ∧ -π ≤ (w₀ + s * n63_c_d).im) ∨
      (0 < (w₀ + s * n63_c_d).re ∧ (w₀ + s * n63_c_d).im ≤ π ∧
        -π + 0.39 ≤ (w₀ + s * n63_c_d).re + (w₀ + s * n63_c_d).im)) ∧
    (0 < (w₀ + s * n63_c_d).re ∨ -π < (w₀ + s * n63_c_d).im) := by
  have hpi := Real.pi_gt_d2
  obtain ⟨e1, e2⟩ := n63_c_line_coord w₀ s
  set w := w₀ + s * n63_c_d
  have hs : w.re + w.im = w₀.re + w₀.im := by rw [e1, e2]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : w.re = 0
    · right; rw [h, zero_add] at hs; rw [hs, abs_lt]; constructor <;> linarith
    · left; exact h
  · intro h
    by_cases h1 : w.re ≤ -1
    · right; exact h1
    · left; push Not at h1
      exact n63_c_cos_ge (by linarith) (by linarith)
  · rcases le_or_gt w.re 0 with h | h
    · left; exact ⟨h, by linarith⟩
    · right; exact ⟨h, by linarith, by linarith⟩
  · rcases le_or_gt w.re 0 with h | h
    · right; linarith
    · left; exact h

lemma n63_c_V2_norm {w : ℂ} (h : 0.38 ≤ |w.re|) : ‖n63_c_V2 w‖ ≤ 6 := by
  have hq : ∀ u : ℂ, ‖u‖ ≤ 0.7 → ‖u / (1 + u)‖ ≤ 3 := by
    intro u hu
    have h1 : 0.3 ≤ ‖1 + u‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-u)
      rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
    rw [norm_div, div_le_iff₀ (by linarith)]; linarith
  have he : Real.exp (-0.38) ≤ 0.7 := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.38)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have : (0.7 : ℝ)⁻¹ ≤ 1 + 0.38 + 0.38 ^ 2 / 2 := by norm_num
    linarith
  unfold n63_c_V2
  split_ifs with hr
  · have hu : ‖cexp w‖ ≤ 0.7 := by
      rw [Complex.norm_exp]; rw [abs_of_nonpos hr] at h
      exact (Real.exp_le_exp.2 (by linarith)).trans he
    calc ‖-1 - cexp w / (1 + cexp w)‖ ≤ ‖(-1 : ℂ)‖ + ‖cexp w / (1 + cexp w)‖ := norm_sub_le _ _
      _ ≤ 1 + 3 := by rw [norm_neg, norm_one]; linarith [hq _ hu]
      _ ≤ 6 := by norm_num
  · push Not at hr
    have hu : ‖cexp (-w)‖ ≤ 0.7 := by
      rw [Complex.norm_exp]; rw [abs_of_pos hr] at h
      exact (Real.exp_le_exp.2 (by simp; linarith)).trans he
    calc ‖-2 + cexp (-w) / (1 + cexp (-w))‖ ≤ ‖(-2 : ℂ)‖ + ‖cexp (-w) / (1 + cexp (-w))‖ :=
          norm_add_le _ _
      _ ≤ 2 + 3 := by
          have h3 := hq _ hu
          have : ‖(-2 : ℂ)‖ = 2 := by norm_num
          rw [this]; linarith
      _ ≤ 6 := by norm_num

lemma n63_c_V2_ne {w : ℂ} (h : w.re ≤ 0 → -0.93 ≤ Real.cos w.im ∨ w.re ≤ -1) :
    n63_c_V2 w ≠ 0 := by
  intro h0
  unfold n63_c_V2 at h0
  split_ifs at h0 with hr
  · have := n63_c_V2_left hr (h hr); rw [h0] at this; norm_num at this
  · have := n63_c_V2_right (not_le.1 hr); rw [h0] at this; norm_num at this

set_option maxHeartbeats 2000000 in
-- one long Laplace estimate with many local definitions (as `N53.n53_l_core`)
/-- **The uniform Laplace step on `L₄₅(w₀)`.** -/
theorem n63_c_core :
    ∃ K x₁ : ℝ, 0 < x₁ ∧ ∀ (α : ℝ) (w₀ : ℂ), |α| ≤ 2 → -2.75 ≤ w₀.re + w₀.im →
      w₀.re + w₀.im ≤ -1 / 4 → ‖w₀‖ ≤ 4 → 0.38 ≤ |w₀.re| → |w₀.im| ≤ 3.3 →
      n63_c_V1 α w₀ = 0 → ∀ δ : ℝ, 0 < δ → δ < π / 4 → ∀ x : ℝ, 0 < x → x ≤ x₁ →
        ‖n29_FI δ x ((α : ℂ) / z9_b x) - 1 / (2 * π * z9_b x) * n63_c_d *
            ((2 * π * (-2 * π * I * x) / (-(n63_c_V2 w₀ * n63_c_d ^ 2))) ^ (1 / 2 : ℂ) *
              cexp (n63_c_Veff α w₀ / (-2 * π * I * x)))‖ ≤
          K * x * ‖1 / (2 * π * z9_b x) * n63_c_d *
            ((2 * π * (-2 * π * I * x) / (-(n63_c_V2 w₀ * n63_c_d ^ 2))) ^ (1 / 2 : ℂ) *
              cexp (n63_c_Veff α w₀ / (-2 * π * I * x)))‖ := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_d2
  obtain ⟨CL, hCL, hL2⟩ := n63_c_L2 (by norm_num : (0 : ℝ) < 0.39)
  obtain ⟨Cl, hCl, hloc⟩ := n63_c_local
  set Cb := CL * Real.exp (4 * CL) + CL + Cl with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_method_rel (c := 1 / 20) (r := 0.1)
    (C₄ := 2 * 100 / 0.3 ^ 4) (Φ3 := 100 / 0.3 ^ 3) (C := Cb) (A := 6) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hCb0 (by norm_num)
  refine ⟨2 * π * |K|, min (1 / 4) (T₀ / (2 * π)), lt_min (by norm_num) (by positivity),
    fun α w₀ hα hη1 hη2 hw₀ hre him hcrit δ hδ hδ4 x hx hx₁ ↦ ?_⟩
  have hx4 : x ≤ 1 / 4 := hx₁.trans (min_le_left _ _)
  have hxT : x ≤ T₀ / (2 * π) := hx₁.trans (min_le_right _ _)
  set t : ℂ := -2 * π * I * (x : ℂ) with ht
  have htn : ‖t‖ = 2 * π * x := n63_c_norm_t hx
  have ht0 : t ≠ 0 := by rw [← norm_pos_iff, htn]; positivity
  have htT : ‖t‖ ≤ T₀ := by rw [htn]; rw [le_div_iff₀ (by positivity)] at hxT; linarith
  have htu : (((‖t‖ : ℝ) : ℂ) / t) = I := n51_gm_t_u hx
  set d := n63_c_d with hd
  set V : ℝ → ℂ := fun s ↦ n63_c_Veff α (w₀ + s * d) with hV
  set f : ℝ → ℂ := fun s ↦ n51_gE x ((α : ℂ) / z9_b x) (w₀ + s * d) with hf
  set V0 := n63_c_Veff α w₀ with hV0
  set A2 := n63_c_V2 w₀ * d ^ 2 with hA2
  have hadm := n63_c_line_adm hη1 hη2
  have hd2 : d ^ 2 = -I := n63_c_d_sq
  have hA2n : ‖A2‖ ≤ 6 := by
    rw [hA2, norm_mul, hd2, norm_neg, Complex.norm_I, mul_one]; exact n63_c_V2_norm hre
  have hA2ne : A2 ≠ 0 := by
    rw [hA2, hd2]
    refine mul_ne_zero (n63_c_V2_ne ?_) (neg_ne_zero.2 I_ne_zero)
    have := (hadm 0).2.1; simpa using this
  obtain ⟨A3, hA3, hTay⟩ := n63_c_taylor hα hw₀ hre hcrit
  -- continuity
  have hline : Continuous fun s : ℝ ↦ w₀ + (s : ℂ) * d := by fun_prop
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun s ↦
    ContinuousAt.comp (g := n63_c_Veff α) (f := fun s : ℝ ↦ w₀ + (s : ℂ) * d)
      (n63_c_hasDerivAt_Veff α (hadm s).1).continuousAt hline.continuousAt
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun s ↦
    ContinuousAt.comp (g := n51_gE x ((α : ℂ) / z9_b x)) (f := fun s : ℝ ↦ w₀ + (s : ℂ) * d)
      (n51_gc_cont hx _ (hadm s).2.2.2) hline.continuousAt
  have hTay' : ∀ s : ℝ, |s| ≤ 0.1 → ‖V s - V0 - A2 / 2 * s ^ 2 - A3 * s ^ 3‖ ≤
      2 * 100 / 0.3 ^ 4 * s ^ 4 := by
    intro s hs
    have := hTay s (by linarith)
    simp only [hV, hA2]
    convert this using 3
  have hL1 : ∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(1 / 20 * min (s ^ 2) |s|) := by
    intro s
    rw [htu, mul_I_re]
    have h := n63_c_L1 α hcrit (by rw [abs_lt]; constructor <;> linarith)
      (fun σ hσ ↦ (hadm σ).2.1 hσ) s
    have hm : min (s ^ 2) |s| ≤ s ^ 2 := min_le_left _ _
    simp only [hV, hV0, sub_im]
    nlinarith
  have hfb : ∀ s : ℝ, ‖f s‖ ≤ Cb * Real.exp (Cb * |s|) * ‖cexp (V s / t)‖ := by
    intro s
    have hn : ‖w₀ + s * d‖ ≤ 4 + |s| := by
      calc ‖w₀ + s * d‖ ≤ ‖w₀‖ + ‖(s : ℂ) * d‖ := norm_add_le _ _
        _ = ‖w₀‖ + |s| := by rw [norm_mul, hd, n63_c_d_norm, mul_one, Complex.norm_real,
              Real.norm_eq_abs]
        _ ≤ 4 + |s| := by linarith
    refine (hL2 x hx hx4 α _ (hadm s).2.2.1).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc CL * Real.exp (CL * ‖w₀ + s * d‖) ≤ CL * Real.exp (CL * (4 + |s|)) := by
          gcongr
      _ = CL * Real.exp (4 * CL) * Real.exp (CL * |s|) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ Cb * Real.exp (Cb * |s|) := by
          have h1 : CL * Real.exp (4 * CL) ≤ Cb := by
            have := Real.exp_pos (4 * CL); rw [hCb]; nlinarith
          have h2 : CL ≤ Cb := by
            have := Real.exp_pos (4 * CL); rw [hCb]; nlinarith [mul_nonneg hCL this.le]
          gcongr
  have hfl : ∀ s : ℝ, |s| ≤ 0.1 → ‖f s - cexp (V s / t)‖ ≤ Cb * ‖t‖ * ‖cexp (V s / t)‖ := by
    intro s hs
    obtain ⟨e1, e2⟩ := n63_c_line_coord w₀ s
    have hsq : Real.sqrt 2 / 2 ≤ 1 := by
      have : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    have hs1 : |s * (Real.sqrt 2 / 2)| ≤ 0.1 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 2 / 2)]
      nlinarith [abs_nonneg s]
    have hre' : 1 / 4 ≤ |(w₀ + s * d).re| := by
      rw [hd, e1]
      have := abs_add_le (w₀.re + s * (Real.sqrt 2 / 2)) (-(s * (Real.sqrt 2 / 2)))
      rw [add_neg_cancel_right, abs_neg] at this
      linarith
    have him' : |(w₀ + s * d).im| ≤ 3 * π := by
      rw [hd, e2]
      have := abs_sub (w₀.im) (s * (Real.sqrt 2 / 2))
      linarith
    refine (hloc x hx hx4 α _ hre' him').trans ?_
    have : Cl ≤ Cb := by have := Real.exp_pos (4 * CL); rw [hCb]; nlinarith [mul_nonneg hCL this.le]
    gcongr
  obtain ⟨-, hb⟩ := hK t ht0 htT V0 A2 A3 V f hA2ne hA2n hA3 hVc.measurable
    hfc.aestronglyMeasurable hTay' hL1 hfb hfl
  -- the contour identity
  obtain ⟨-, hI⟩ := n63_c_shift hx hx4 hδ hδ4 hα (by norm_num : (0 : ℝ) < 0.39)
    (by linarith) (by linarith : -π + 0.39 ≤ w₀.re + w₀.im) (by linarith)
  have hI' : n29_FI δ x ((α : ℂ) / z9_b x) = 1 / (2 * π * z9_b x) * d * ∫ s, f s := by
    rw [hI, ← hd]
    have : (fun s : ℝ ↦ n51_gE x ((α : ℂ) / z9_b x) (w₀ + s * d) * d) =
        fun s ↦ d * f s := by funext s; simp only [hf]; ring
    rw [this, integral_const_mul]; ring
  set M0 := (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t)
  rw [hI', ← mul_sub, norm_mul, norm_mul (1 / (2 * π * z9_b x) * d)]
  set N := ‖1 / (2 * π * z9_b x) * d‖
  have hN : 0 ≤ N := norm_nonneg _
  rw [htn] at hb
  have hK' : K * (2 * π * x) * ‖M0‖ ≤ 2 * π * |K| * x * ‖M0‖ := by
    have : 0 ≤ ‖M0‖ := norm_nonneg _
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * x) this)
      (sub_nonneg.2 (le_abs_self K))]
  calc N * ‖(∫ s, f s) - M0‖ ≤ N * (2 * π * |K| * x * ‖M0‖) :=
        mul_le_mul_of_nonneg_left (hb.trans hK') hN
    _ = _ := by ring

end MockTheta.N63
