module

public import MockTheta.N53Base
public import MockTheta.N49F
public import MockTheta.N46G0
public import MockTheta.Z8U
public import MockTheta.LemmaP187c
import Mathlib.Tactic

/-!
# v252 §1, §4: facts about `Li₂ = Li2c` and the potential `V` used for Lemma P342 and Thm 280

`Li₂ = V189.Li2c` (principal branch, on the cut `[1, ∞)` the value from below),
`V(w) = V_{a−1}(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)` (`n53_V`).

* `n53_vl_im_nonneg`: `Im Li₂(z) ≥ 0` for `Im z ≥ 0`, `z ∉ (1, ∞)`;
  `n53_vl_im_real`: `Li₂(x)` is real for real `x ≤ 1`;
* `n53_vl_ofReal`: `Li₂(x) = Li2R(x)` for real `|x| ≤ 1`; `n53_vl_norm_le`: `|Li₂(z)| ≤ π²/6` on
  the closed unit disc;
* `n53_vl_hasDerivAt_V`: `V′(w) = −w − 2πi(a − 1) − log(1 + e^w)` where `1 + e^w ∉ (−∞, 0]`;
* `n53_vl_tendsto_cut`: `η ↦ Li₂(−e^{r + iη})` is continuous from the left at `η = π`;
  `n53_vl_continuousOn_vert`: it is continuous on `[0, π]`;
* `n53_vl_cut_eq`: on the cut, `Li₂(e^r) = π²/3 − r²/2 − iπr − Li₂(e^{−r})` for `r ≥ 0`
  (the reflection formula as `Im w → π⁻`);
* `n53_vl_norm_exp_sub_one`: `|e^z − 1| ≤ e^{|z|} − 1`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N53

open MockTheta.V189 MockTheta.N46

/-! ### Sign and reality of `Im Li₂` -/

/-- `Im Li₂(z) ≥ 0` for `Im z ≥ 0` off the cut. -/
theorem n53_vl_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) (h1 : z.im = 0 → z.re ≤ 1) :
    0 ≤ (Li2c z).im := by
  rw [Li2c]
  by_cases hI : IntervalIntegrable (fun t : ℝ ↦ z * fL ((t : ℂ) * z)) volume 0 1
  · have h := intervalIntegral.intervalIntegral_im hI
    simp only [RCLike.im_to_complex] at h
    rw [← h]
    refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
    rcases eq_or_ne ((t : ℂ) * z) 0 with h0 | h0
    · have hz0 : z = 0 ∨ (t : ℂ) = 0 := by
        rcases mul_eq_zero.1 h0 with h | h
        · exact Or.inr h
        · exact Or.inl h
      rw [h0, fL_zero]
      rcases hz0 with h | h
      · simp [h]
      · simp only [mul_one]; exact hz
    have ht0 : (t : ℂ) ≠ 0 := left_ne_zero_of_mul h0
    have htp : 0 < t := lt_of_le_of_ne ht.1 (fun h ↦ ht0 (by rw [← h]; simp))
    rw [fL_eq h0]
    have e : z * (-Complex.log (1 - (t : ℂ) * z) / ((t : ℂ) * z)) =
        -Complex.log (1 - (t : ℂ) * z) / (t : ℂ) := by
      have hz0 : z ≠ 0 := right_ne_zero_of_mul h0
      field_simp
    rw [e, neg_div, neg_im, Complex.div_ofReal_im, Complex.log_im, ← neg_div]
    refine div_nonneg ?_ htp.le
    have him : (1 - (t : ℂ) * z).im = -(t * z.im) := by simp
    rcases hz.lt_or_eq with hlt | heq
    · have : (1 - (t : ℂ) * z).im < 0 := by rw [him]; nlinarith
      linarith [(Complex.arg_neg_iff).2 this]
    · have hre : 0 ≤ (1 - (t : ℂ) * z).re := by
        have := h1 heq.symm
        simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        nlinarith [ht.2]
      have hz' : (1 - (t : ℂ) * z) = (((1 - (t : ℂ) * z).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [← heq]
      rw [hz', Complex.arg_ofReal_of_nonneg hre]; simp
  · rw [intervalIntegral.integral_undef hI]; simp

/-- `Li₂(x)` is real for real `x ≤ 1`. -/
theorem n53_vl_im_real {x : ℝ} (hx : x ≤ 1) : (Li2c x).im = 0 :=
  le_antisymm (MockTheta.N49.n49_im_Li2c_nonpos x) (n53_vl_im_nonneg (by simp) (by simpa))

/-- `Li₂(x) = Li2R(x)` for real `|x| ≤ 1`. -/
lemma n53_vl_ofReal {x : ℝ} (hx : |x| ≤ 1) : Li2c x = Li2R x := by
  rw [MockTheta.N49.n49_Li2c_eq_Li2_disc (by rwa [Complex.norm_real, Real.norm_eq_abs]),
    MockTheta.Z8.z8_Li2_ofReal]

/-- `|Li₂(z)| ≤ π²/6` on the closed unit disc. -/
lemma n53_vl_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Li2c z‖ ≤ π ^ 2 / 6 := by
  rw [MockTheta.N49.n49_Li2c_eq_Li2_disc hz]; exact n46_norm_Li2_le hz

/-- `Li₂(1) = π²/6`. -/
lemma n53_vl_one : Li2c 1 = ((π ^ 2 / 6 : ℝ) : ℂ) := by
  have := n53_vl_ofReal (x := 1) (by norm_num)
  rw [Complex.ofReal_one] at this
  rw [this, Li2R_one]

/-! ### The derivative of `V` -/

lemma n53_vl_mem_Uslit {w : ℂ} (hw : 1 + cexp w ∈ slitPlane) : -cexp w ∈ Uslit := by
  change 1 - -cexp w ∈ slitPlane; rwa [sub_neg_eq_add]

/-- `d/dw Li₂(−e^w) = −log(1 + e^w)`. -/
lemma n53_vl_hasDerivAt_Li2exp {w : ℂ} (hw : 1 + cexp w ∈ slitPlane) :
    HasDerivAt (fun w ↦ Li2c (-cexp w)) (-Complex.log (1 + cexp w)) w := by
  have h1 : HasDerivAt (fun w : ℂ ↦ -cexp w) (-cexp w) w := (Complex.hasDerivAt_exp w).neg
  have h2 := (hasDerivAt_Li2c (n53_vl_mem_Uslit hw)).comp w h1
  have hne : -cexp w ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero w)
  have e : fL (-cexp w) * -cexp w = -Complex.log (1 + cexp w) := by
    rw [fL_eq hne, sub_neg_eq_add]; field_simp
  rw [e] at h2
  exact h2

/-- `V′(w) = −w − 2πi(a − 1) − log(1 + e^w)`. -/
theorem n53_vl_hasDerivAt_V (a : ℝ) {w : ℂ} (hw : 1 + cexp w ∈ slitPlane) :
    HasDerivAt (n53_V a) (-w - 2 * π * I * (a - 1) - Complex.log (1 + cexp w)) w := by
  have hq : HasDerivAt (fun w : ℂ ↦ -(w ^ 2 / 2) - 2 * π * I * (a - 1) * w)
      (-w - 2 * π * I * (a - 1)) w := by
    have h1 := ((hasDerivAt_pow 2 w).div_const 2).fun_neg
    have h2 := (hasDerivAt_id' w).const_mul (2 * π * I * (a - 1))
    convert h1.fun_sub h2 using 1
    ring
  have h := hq.fun_add (n53_vl_hasDerivAt_Li2exp hw)
  convert h using 1
  · funext w; rw [n53_V_eq]

lemma n53_vl_continuousAt {z : ℂ} (hz : 1 - z ∈ slitPlane) : ContinuousAt Li2c z :=
  (hasDerivAt_Li2c hz).continuousAt

/-! ### The cut -/

lemma n53_vl_neg_exp_pi (r : ℝ) : -cexp ((r : ℂ) + π * I) = ((Real.exp r : ℝ) : ℂ) := by
  rw [Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_exp]; ring

lemma n53_vl_neg_exp_vert (r η : ℝ) :
    -cexp ((r : ℂ) + η * I) = ((Real.exp r : ℝ) : ℂ) * cexp (-(((π - η : ℝ) : ℂ) * I)) := by
  rw [← n53_vl_neg_exp_pi, neg_mul, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- `η ↦ Li₂(−e^{r + iη})` is continuous from the left at `π` (the boundary value from below
on the cut when `e^r ≥ 1`). -/
theorem n53_vl_tendsto_cut (r : ℝ) :
    Tendsto (fun η : ℝ ↦ Li2c (-cexp ((r : ℂ) + η * I))) (𝓝[<] π)
      (𝓝 (Li2c (-cexp ((r : ℂ) + π * I)))) := by
  rcases lt_or_ge (Real.exp r) 1 with h | h
  · have hc : ContinuousAt Li2c (-cexp ((r : ℂ) + π * I)) := by
      refine n53_vl_continuousAt ?_
      rw [n53_vl_neg_exp_pi, mem_slitPlane_iff]; left
      simp only [sub_re, one_re, ofReal_re, sub_pos]; exact h
    have hf : Continuous fun η : ℝ ↦ -cexp ((r : ℂ) + η * I) := by fun_prop
    exact (hc.tendsto.comp (hf.tendsto π)).mono_left nhdsWithin_le_nhds
  · have h1 : Tendsto (fun η : ℝ ↦ π - η) (𝓝[<] π) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Continuous fun η : ℝ ↦ π - η := by fun_prop
        have := (this.tendsto π).mono_left (nhdsWithin_le_nhds (s := Iio π))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with η hη
        simp only [mem_Ioi, sub_pos]; exact hη
    have h2 := (MockTheta.N49.n49_tendsto_Li2c_cut h).comp h1
    rw [n53_vl_neg_exp_pi]
    refine h2.congr fun η ↦ ?_
    simp only [Function.comp_apply]
    rw [n53_vl_neg_exp_vert]

/-- `η ↦ Li₂(−e^{r + iη})` is continuous on `[0, π]`. -/
theorem n53_vl_continuousOn_vert (r : ℝ) :
    ContinuousOn (fun η : ℝ ↦ Li2c (-cexp ((r : ℂ) + η * I))) (Icc 0 π) := by
  intro η hη
  rcases hη.2.lt_or_eq with hlt | heq
  · have hs : 1 - -cexp ((r : ℂ) + η * I) ∈ slitPlane := by
      rw [sub_neg_eq_add, mem_slitPlane_iff]
      rcases hη.1.lt_or_eq with h0 | h0
      · right
        have : (1 + cexp ((r : ℂ) + η * I)).im = Real.exp r * Real.sin η := by
          rw [Complex.add_im, Complex.exp_im]; simp
        rw [this]
        exact (mul_pos (Real.exp_pos r) (Real.sin_pos_of_pos_of_lt_pi h0 hlt)).ne'
      · left; subst h0
        simp only [ofReal_zero, zero_mul, add_zero, add_re, one_re]
        rw [← Complex.ofReal_exp, Complex.ofReal_re]; linarith [Real.exp_pos r]
    have hf : Continuous fun η : ℝ ↦ -cexp ((r : ℂ) + η * I) := by fun_prop
    exact ((n53_vl_continuousAt hs).comp (f := fun η : ℝ ↦ -cexp ((r : ℂ) + η * I))
      hf.continuousAt).continuousWithinAt
  · subst heq
    have h := n53_vl_tendsto_cut r
    have hI : ContinuousWithinAt (fun η : ℝ ↦ Li2c (-cexp ((r : ℂ) + η * I))) (Iic π) π := by
      rw [← continuousWithinAt_Iio_iff_Iic]; exact h
    exact hI.mono fun x hx ↦ hx.2

/-- On the cut: `Li₂(e^r) = π²/3 − r²/2 − iπr − Li₂(e^{−r})` for `r ≥ 0`. -/
theorem n53_vl_cut_eq {r : ℝ} (hr : 0 ≤ r) :
    Li2c (Real.exp r) = π ^ 2 / 3 - r ^ 2 / 2 - π * r * I - Li2c (Real.exp (-r)) := by
  rcases hr.lt_or_eq with hr | hr
  · -- reflection at `w = r + iη`, `η → π⁻`
    have hev : ∀ᶠ η : ℝ in 𝓝[<] π, Li2c (-cexp ((r : ℂ) + η * I)) =
        -((π : ℂ) ^ 2 / 6) - ((r : ℂ) + η * I) ^ 2 / 2 - Li2c (-cexp (-((r : ℂ) + η * I))) := by
      have : ∀ᶠ η : ℝ in 𝓝[<] π, 0 < η := nhdsWithin_le_nhds (lt_mem_nhds Real.pi_pos)
      filter_upwards [this, self_mem_nhdsWithin] with η h0 h1
      have hw : |((r : ℂ) + η * I).im| < π := by
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]
        rw [abs_of_pos h0]; exact h1
      have := MockTheta.N49.n49_Li2c_reflect hw
      linear_combination this
    have hA := n53_vl_tendsto_cut r
    rw [n53_vl_neg_exp_pi] at hA
    have hB : Tendsto (fun η : ℝ ↦ -((π : ℂ) ^ 2 / 6) - ((r : ℂ) + η * I) ^ 2 / 2 -
        Li2c (-cexp (-((r : ℂ) + η * I)))) (𝓝[<] π)
        (𝓝 (-((π : ℂ) ^ 2 / 6) - ((r : ℂ) + π * I) ^ 2 / 2 - Li2c (Real.exp (-r)))) := by
      have hc : ContinuousAt Li2c ((Real.exp (-r) : ℝ) : ℂ) := by
        refine n53_vl_continuousAt ?_
        rw [mem_slitPlane_iff]; left
        simp only [sub_re, one_re, ofReal_re, sub_pos]
        exact (Real.exp_lt_exp.2 (by linarith : -r < 0)).trans_eq Real.exp_zero
      have hf : Continuous fun η : ℝ ↦ -cexp (-((r : ℂ) + η * I)) := by fun_prop
      have hv : -cexp (-((r : ℂ) + π * I)) = ((Real.exp (-r) : ℝ) : ℂ) := by
        rw [show -((r : ℂ) + π * I) = ((-r : ℝ) : ℂ) + π * I - 2 * π * I by push_cast; ring,
          Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, n53_vl_neg_exp_pi]
      have h3 := (hc.tendsto.comp ((hf.tendsto π).trans (by rw [hv]))).mono_left
        (nhdsWithin_le_nhds (s := Iio π))
      have hq : Continuous fun η : ℝ ↦ -((π : ℂ) ^ 2 / 6) - ((r : ℂ) + η * I) ^ 2 / 2 := by
        fun_prop
      exact ((hq.tendsto π).mono_left nhdsWithin_le_nhds).sub h3
    have := tendsto_nhds_unique hA (hB.congr' (hev.mono fun η h ↦ h.symm))
    rw [this]; ring_nf; rw [I_sq]; ring
  · subst hr
    simp only [Real.exp_zero, neg_zero, Complex.ofReal_one, n53_vl_one]
    push_cast; ring

/-- On the cut: `Im Li₂(e^r) = −πr` for `r ≥ 0`. -/
lemma n53_vl_cut_im {r : ℝ} (hr : 0 ≤ r) : (Li2c (Real.exp r)).im = -(π * r) := by
  rw [n53_vl_cut_eq hr]
  have := n53_vl_im_real (x := Real.exp (-r)) (Real.exp_le_one_iff.2 (by linarith))
  simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, this]
  simp [pow_two]

/-- On the cut: `Re Li₂(e^r) = π²/3 − r²/2 − Li2R(e^{−r})` for `r ≥ 0`. -/
lemma n53_vl_cut_re {r : ℝ} (hr : 0 ≤ r) :
    (Li2c (Real.exp r)).re = π ^ 2 / 3 - r ^ 2 / 2 - Li2R (Real.exp (-r)) := by
  rw [n53_vl_cut_eq hr, n53_vl_ofReal (x := Real.exp (-r))]
  · simp only [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
    norm_num [pow_two]
  · rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (by linarith)

/-! ### `|e^z − 1| ≤ e^{|z|} − 1` -/

theorem n53_vl_norm_exp_sub_one (z : ℂ) : ‖cexp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t : ℝ ↦ cexp ((t : ℂ) * z) - 1) (a := 0) (b := 1)
    (f' := fun t ↦ z * cexp ((t : ℂ) * z)) (B := fun t ↦ Real.exp (t * ‖z‖) - 1)
    (B' := fun t ↦ ‖z‖ * Real.exp (t * ‖z‖))
    (by fun_prop)
    (fun t _ ↦ by
      have h := ((hasDerivAt_id' (t : ℂ)).mul_const z).cexp.comp_ofReal (z := t)
      have h2 := (h.sub_const 1).hasDerivWithinAt (s := Ici t)
      convert h2 using 1
      ring)
    (by simp)
    (fun t ↦ by
      have h := ((hasDerivAt_id' t).mul_const ‖z‖).exp.sub_const 1
      convert h using 1
      ring)
    (fun t ht ↦ by
      rw [norm_mul, Complex.norm_exp]
      gcongr
      have : ((t : ℂ) * z).re = t * z.re := by simp
      rw [this]
      exact mul_le_mul_of_nonneg_left (Complex.re_le_norm z) ht.1)
  have := key (x := 1) ⟨zero_le_one, le_rfl⟩
  simpa using this

end MockTheta.N53
