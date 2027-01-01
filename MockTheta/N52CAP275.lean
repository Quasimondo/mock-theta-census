module

public import MockTheta.LemmaP240
import Mathlib.Tactic

/-!
# v220 Lemma P275 (c): `E⁻(Y; σ) ≤ π²/20`

`E⁻(Y; σ) = −Y²/8 + ½·Re[(π²/6 − Li₂(e^{−Yτ₁}))/τ₁]`, `τ₁ = 1 + iσ` (the first form of v220).
With `Li₂(w) = Σ w^m/m²`, `(π²/6 − Li₂(e^{−Yτ₁}))/τ₁ = Σ_m (1 − e^{−mYτ₁})/(m²τ₁)`, and for
`a ≥ 0`: `Re[(1 − e^{−aτ₁})/τ₁] = (1 − e^{−a}(cos aσ − σ sin aσ))/(1 + σ²) ≤ 1 − e^{−a}` (the
difference times `1 + σ²` vanishes at `a = 0` and has the derivative
`(1 + σ²)e^{−a}(1 − cos aσ) ≥ 0`). So `E⁻(Y; σ) ≤ e(Y) = −Y²/8 + ½(π²/6 − Li₂(e^{−Y}))`;
`e′(Y) = −Y/4 − ½log(1 − e^{−Y})` is `≥ 0` for `Y ≤ 2 log φ` and `≤ 0` after, and
`Li₂(φ^{−2}) = π²/15 − log²φ` (Euler's reflection with `Li₂(1/φ) = π²/10 − log²φ`) gives
`e(2 log φ) = π²/20`.
-/

@[expose] public section

open Complex Real Set

noncomputable section

namespace MockTheta.N52

open MockTheta.V210 MockTheta.V189

/-- `E⁻(Y; σ) = −Y²/8 + ½·Re[(π²/6 − Li₂(e^{−Yτ₁}))/τ₁]`, `τ₁ = 1 + iσ` (v220). -/
def n52_ca_Em (Y σ : ℝ) : ℝ :=
  -Y ^ 2 / 8 + (((π : ℂ) ^ 2 / 6 - Li2 (cexp (-(Y : ℂ) * (1 + σ * I)))) / (1 + σ * I)).re / 2

/-- `e(Y) = E⁻(Y; 0) = −Y²/8 + ½(π²/6 − Li₂(e^{−Y}))`. -/
def n52_ca_e (Y : ℝ) : ℝ := -Y ^ 2 / 8 + (π ^ 2 / 6 - Li2R (Real.exp (-Y))) / 2

/-- `Re[(1 − e^{−aτ₁})/τ₁]` in real terms. -/
lemma n52_ca_re_eq (a σ : ℝ) :
    ((1 - cexp (-(a : ℂ) * (1 + σ * I))) / (1 + σ * I)).re =
      (1 - Real.exp (-a) * (Real.cos (a * σ) - σ * Real.sin (a * σ))) / (1 + σ ^ 2) := by
  have hz : (-(a : ℂ) * (1 + σ * I)) = ((-a : ℝ) : ℂ) + ((-(a * σ) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hz, Complex.exp_add_mul_I, ← ofReal_exp, ← ofReal_cos, ← ofReal_sin]
  have hd : normSq (1 + σ * I) = 1 + σ ^ 2 := by
    rw [normSq_apply]; simp; ring
  rw [Complex.div_re, hd]
  simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, add_re, add_im, ofReal_re,
    ofReal_im, I_re, I_im, Real.cos_neg, Real.sin_neg]
  field_simp
  ring

/-- For `a ≥ 0`: `Re[(1 − e^{−aτ₁})/τ₁] ≤ 1 − e^{−a}`. -/
lemma n52_ca_re_le {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    ((1 - cexp (-(a : ℂ) * (1 + σ * I))) / (1 + σ * I)).re ≤ 1 - Real.exp (-a) := by
  rw [n52_ca_re_eq]
  have hs : 0 < 1 + σ ^ 2 := by positivity
  rw [div_le_iff₀ hs]
  set g : ℝ → ℝ := fun b ↦ (1 + σ ^ 2) * (1 - Real.exp (-b)) - 1 +
    Real.exp (-b) * (Real.cos (b * σ) - σ * Real.sin (b * σ))
  have hd : ∀ b, HasDerivAt g ((1 + σ ^ 2) * Real.exp (-b) * (1 - Real.cos (b * σ))) b := by
    intro b
    have he : HasDerivAt (fun b ↦ Real.exp (-b)) (-Real.exp (-b)) b := by
      simpa using (hasDerivAt_neg b).exp
    have hc : HasDerivAt (fun b ↦ Real.cos (b * σ)) (-Real.sin (b * σ) * σ) b := by
      simpa using ((hasDerivAt_id b).mul_const σ).cos
    have hsn : HasDerivAt (fun b ↦ Real.sin (b * σ)) (Real.cos (b * σ) * σ) b := by
      simpa using ((hasDerivAt_id b).mul_const σ).sin
    have := ((((he.const_sub 1).const_mul (1 + σ ^ 2)).sub_const 1).add
      (he.mul (hc.sub (hsn.const_mul σ))))
    convert this using 1
    simp only [Pi.sub_apply]
    ring
  have hm : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ ↦ (hd x).continuousAt.continuousWithinAt
    · exact fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hd x).deriv]
      have := Real.cos_le_one (x * σ)
      have := Real.exp_pos (-x)
      positivity
  have h0 : g 0 = 0 := by simp [g]
  have := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) ha ha
  rw [h0] at this
  simp only [g] at this
  nlinarith

lemma n52_ca_hasSum_one :
    HasSum (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  simpa using hasSum_Li2R_one

/-- `E⁻(Y; σ) ≤ e(Y)` for `Y ≥ 0`. -/
lemma n52_ca_Em_le_e {Y : ℝ} (hY : 0 ≤ Y) (σ : ℝ) : n52_ca_Em Y σ ≤ n52_ca_e Y := by
  set τ : ℂ := 1 + σ * I
  set w : ℂ := cexp (-(Y : ℂ) * τ)
  have hw : ‖w‖ ≤ 1 := by
    simp only [w, τ, norm_exp]
    simp only [neg_mul, neg_re, mul_re, ofReal_re, add_re, one_re, mul_im, ofReal_im, I_re,
      I_im, add_im, one_im]
    simp only [mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_add]
    exact Real.exp_le_one_iff.2 (by linarith)
  -- the complex series
  have hsw : Summable fun m : ℕ ↦ w ^ (m + 1) / ((m : ℂ) + 1) ^ 2 := by
    refine Summable.of_norm_bounded summable_inv_sq' fun m ↦ ?_
    rw [norm_div, norm_pow, norm_pow]
    have h1 : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
      rw [show (m : ℂ) + 1 = ((m + 1 : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [h1]
    gcongr
    exact pow_le_one₀ (norm_nonneg _) hw
  have h1c : HasSum (fun m : ℕ ↦ (((1 : ℝ) / ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ((π ^ 2 / 6 : ℝ) : ℂ) :=
    (Complex.hasSum_ofReal).2 n52_ca_hasSum_one
  have hC := ((h1c.sub hsw.hasSum).div_const τ)
  have hR := Complex.reCLM.hasSum hC
  -- the real series
  have hx : Real.exp (-Y) ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [Real.exp_pos (-Y)], Real.exp_le_one_iff.2 (by linarith)⟩
  have hsr : Summable fun m : ℕ ↦ Real.exp (-Y) ^ (m + 1) / ((m : ℝ) + 1) ^ 2 := by
    refine Summable.of_norm_bounded summable_inv_sq' fun m ↦ ?_
    have hk : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hk]
    gcongr
    exact pow_le_one₀ (abs_nonneg _) (abs_le.2 hx)
  have hRr := n52_ca_hasSum_one.sub hsr.hasSum
  have hle := hasSum_le (fun m ↦ ?_) hR hRr
  · unfold n52_ca_Em n52_ca_e
    simp only [reCLM_apply] at hle
    have e1 : (((π ^ 2 / 6 : ℝ) : ℂ) - ∑' m : ℕ, w ^ (m + 1) / ((m : ℂ) + 1) ^ 2) / τ =
        ((π : ℂ) ^ 2 / 6 - Li2 w) / τ := by
      rw [Li2]; push_cast; ring
    rw [e1] at hle
    have e2 : ∑' m : ℕ, Real.exp (-Y) ^ (m + 1) / ((m : ℝ) + 1) ^ 2 = Li2R (Real.exp (-Y)) := rfl
    rw [e2] at hle
    linarith
  · simp only [reCLM_apply]
    have hk : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
    have e3 : ((((1 : ℝ) / ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ) - w ^ (m + 1) / ((m : ℂ) + 1) ^ 2) / τ =
        ((1 - cexp (-(((m + 1 : ℕ) : ℝ) * Y : ℝ) * (1 + σ * I))) / (1 + σ * I)) /
          ((((m : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
      have hw' : w ^ (m + 1) = cexp (-(((m + 1 : ℕ) : ℝ) * Y : ℝ) * (1 + σ * I)) := by
        simp only [w, τ]
        rw [← Complex.exp_nat_mul]; push_cast; ring_nf
      rw [hw']
      have : ((m : ℂ) + 1) ^ 2 ≠ 0 := by
        rw [show (m : ℂ) + 1 = ((m + 1 : ℝ) : ℂ) by push_cast; ring]
        exact_mod_cast hk.ne'
      have hτ : (1 + σ * I) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this
      simp only [τ]; push_cast; field_simp
    rw [e3, Complex.div_ofReal_re]
    have hm := n52_ca_re_le (a := ((m + 1 : ℕ) : ℝ) * Y) (by positivity) σ
    have e4 : Real.exp (-Y) ^ (m + 1) = Real.exp (-(((m + 1 : ℕ) : ℝ) * Y)) := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [show (1 : ℝ) / ((m : ℝ) + 1) ^ 2 - Real.exp (-Y) ^ (m + 1) / ((m : ℝ) + 1) ^ 2 =
      (1 - Real.exp (-Y) ^ (m + 1)) / ((m : ℝ) + 1) ^ 2 by ring, e4]
    exact div_le_div_of_nonneg_right hm hk.le

/-- `Li₂(φ^{−2}) = π²/15 − log²φ`. -/
lemma n52_ca_Li2R_goldenRatio_sq :
    Li2R (goldenRatio⁻¹ ^ 2) = π ^ 2 / 15 - Real.log goldenRatio ^ 2 := by
  have hφ := one_lt_goldenRatio
  have hφ0 := goldenRatio_pos
  have hsq := goldenRatio_sq
  have hinv : goldenRatio⁻¹ = goldenRatio - 1 :=
    inv_eq_of_mul_eq_one_right (by linear_combination hsq)
  have h1 : 1 - goldenRatio⁻¹ = goldenRatio⁻¹ ^ 2 := by
    rw [hinv]; nlinarith
  have hi0 : 0 < goldenRatio⁻¹ := inv_pos.2 hφ0
  have hi1 : goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ
  have hr := Li2R_reflection hi0 hi1
  rw [h1, Li2R_inv_gold, Real.log_pow, Real.log_inv] at hr
  push_cast at hr
  linarith

lemma n52_ca_exp_neg_half (Y : ℝ) : Real.exp (-Y) = Real.exp (-(Y / 2)) ^ 2 := by
  rw [← Real.exp_nat_mul]; ring_nf

/-- `e(2 log φ) = π²/20`. -/
lemma n52_ca_e_star : n52_ca_e (2 * Real.log goldenRatio) = π ^ 2 / 20 := by
  have he : Real.exp (-(2 * Real.log goldenRatio)) = goldenRatio⁻¹ ^ 2 := by
    rw [n52_ca_exp_neg_half, show 2 * Real.log goldenRatio / 2 = Real.log goldenRatio by ring,
      Real.exp_neg, Real.exp_log goldenRatio_pos]
  unfold n52_ca_e
  rw [he, n52_ca_Li2R_goldenRatio_sq]
  ring

lemma n52_ca_hasDerivAt_e {Y : ℝ} (hY : 0 < Y) :
    HasDerivAt n52_ca_e (-Y / 4 - Real.log (1 - Real.exp (-Y)) / 2) Y := by
  have hx0 := Real.exp_pos (-Y)
  have hx1 : Real.exp (-Y) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hab : |Real.exp (-Y)| < 1 := by rw [abs_of_pos hx0]; exact hx1
  have he : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-Y)) Y := by
    simpa using (hasDerivAt_neg Y).exp
  have hL := (hasDerivAt_Li2R hab).comp Y he
  have hsq : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 8) (-Y / 4) Y := by
    convert ((hasDerivAt_pow 2 Y).neg).div_const 8 using 1; ring
  have key : HasDerivAt (fun y ↦ -y ^ 2 / 8 + (π ^ 2 / 6 - Li2R (Real.exp (-y))) / 2)
      (-Y / 4 + -(Li2d (Real.exp (-Y)) * -Real.exp (-Y)) / 2) Y :=
    hsq.add ((hL.const_sub (π ^ 2 / 6)).div_const 2)
  have hm := mul_Li2d hab
  rw [show n52_ca_e = fun y ↦ -y ^ 2 / 8 + (π ^ 2 / 6 - Li2R (Real.exp (-y))) / 2 from rfl]
  convert key using 1
  linear_combination -hm / 2

lemma n52_ca_inv_gold : goldenRatio⁻¹ ^ 2 + goldenRatio⁻¹ = 1 := by
  have hφ0 := goldenRatio_pos
  have hsq := goldenRatio_sq
  have hinv : goldenRatio⁻¹ = goldenRatio - 1 :=
    inv_eq_of_mul_eq_one_right (by linear_combination hsq)
  rw [hinv]; nlinarith

lemma n52_ca_deriv_nonneg {Y : ℝ} (hY : 0 < Y) (hY2 : Y ≤ 2 * Real.log goldenRatio) :
    0 ≤ -Y / 4 - Real.log (1 - Real.exp (-Y)) / 2 := by
  set u := Real.exp (-(Y / 2))
  have hu0 : 0 < u := Real.exp_pos _
  have hu : goldenRatio⁻¹ ≤ u := by
    rw [← Real.exp_log (inv_pos.2 goldenRatio_pos), Real.log_inv]
    exact Real.exp_le_exp.2 (by linarith)
  have hg := n52_ca_inv_gold
  have hgi : 0 < goldenRatio⁻¹ := inv_pos.2 goldenRatio_pos
  have h1 : 1 - u ^ 2 ≤ u := by nlinarith
  have hx1 : Real.exp (-Y) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  rw [n52_ca_exp_neg_half] at hx1 ⊢
  have hl := Real.log_le_log (by linarith) h1
  rw [Real.log_exp] at hl
  linarith

lemma n52_ca_deriv_nonpos {Y : ℝ} (hY2 : 2 * Real.log goldenRatio ≤ Y) :
    -Y / 4 - Real.log (1 - Real.exp (-Y)) / 2 ≤ 0 := by
  set u := Real.exp (-(Y / 2))
  have hu0 : 0 < u := Real.exp_pos _
  have hu : u ≤ goldenRatio⁻¹ := by
    rw [← Real.exp_log (inv_pos.2 goldenRatio_pos), Real.log_inv]
    exact Real.exp_le_exp.2 (by linarith)
  have hg := n52_ca_inv_gold
  have hgi : 0 < goldenRatio⁻¹ := inv_pos.2 goldenRatio_pos
  have h1 : u ≤ 1 - u ^ 2 := by nlinarith
  rw [n52_ca_exp_neg_half]
  have hl := Real.log_le_log hu0 h1
  rw [Real.log_exp] at hl
  linarith

lemma n52_ca_contOn_e : ContinuousOn n52_ca_e (Ici 0) := by
  have hc : ContinuousOn (fun Y : ℝ ↦ Li2R (Real.exp (-Y))) (Ici 0) := by
    refine continuousOn_Li2R.comp (by fun_prop) fun Y hY ↦ ?_
    exact ⟨by linarith [Real.exp_pos (-Y)], Real.exp_le_one_iff.2 (by simp at hY; linarith)⟩
  unfold n52_ca_e
  exact (by fun_prop : Continuous fun Y : ℝ ↦ -Y ^ 2 / 8).continuousOn.add
    ((continuousOn_const.sub hc).div_const 2)

/-- `e(Y) ≤ π²/20` for `Y ≥ 0`. -/
lemma n52_ca_e_le {Y : ℝ} (hY : 0 ≤ Y) : n52_ca_e Y ≤ π ^ 2 / 20 := by
  set Ys := 2 * Real.log goldenRatio
  have hYs : 0 < Ys := by have := Real.log_pos one_lt_goldenRatio; positivity
  rw [← n52_ca_e_star]
  rcases le_total Y Ys with h | h
  · have hm : MonotoneOn n52_ca_e (Icc 0 Ys) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Ys) ?_ ?_ ?_
      · exact n52_ca_contOn_e.mono Icc_subset_Ici_self
      · rw [interior_Icc]
        exact fun x hx ↦ (n52_ca_hasDerivAt_e hx.1).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        rw [(n52_ca_hasDerivAt_e hx.1).deriv]
        exact n52_ca_deriv_nonneg hx.1 hx.2.le
    exact hm ⟨hY, h⟩ ⟨hYs.le, le_rfl⟩ h
  · have hm : AntitoneOn n52_ca_e (Ici Ys) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici Ys) ?_ ?_ ?_
      · exact n52_ca_contOn_e.mono (Ici_subset_Ici.2 hYs.le)
      · rw [interior_Ici]
        exact fun x hx ↦
          (n52_ca_hasDerivAt_e (hYs.trans hx)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro x hx
        rw [(n52_ca_hasDerivAt_e (hYs.trans hx)).deriv]
        exact n52_ca_deriv_nonpos (le_of_lt hx)
    exact hm (le_refl Ys) (show Ys ≤ Y from h) h

/-- **Lemma P275 (c)** of v220: `E⁻(Y; σ) ≤ π²/20` for all `Y ≥ 0` and all real `σ`.

[formalises: v220 Lemma P275 (c)]

Scope: `E⁻(Y; σ)` is defined by the first form of v220,
`−Y²/8 + ½·Re[(π²/6 − Li₂(e^{−Yτ₁}))/τ₁]` with `τ₁ = 1 + iσ` and `Li₂(w) = Σ_{m≥1} w^m/m²`
(`V210.Li2`, convergent for `|w| ≤ 1`); the integral form of the text is not used. The proof
compares the series termwise (`Re[(1 − e^{−aτ₁})/τ₁] ≤ 1 − e^{−a}`) instead of the integrands
`log|1 − e^{−xτ₁}| ≥ log(1 − e^{−x})`; the classical value `Li₂(φ^{−2}) = π²/15 − log²φ` is
proved (from `V189.Li2R_inv_gold` and Euler's reflection). Parts (a), (b) are not covered. -/
theorem n52_ca_P275c {Y : ℝ} (hY : 0 ≤ Y) (σ : ℝ) : n52_ca_Em Y σ ≤ π ^ 2 / 20 :=
  (n52_ca_Em_le_e hY σ).trans (n52_ca_e_le hY)

end MockTheta.N52
