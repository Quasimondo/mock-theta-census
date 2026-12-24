module

public import MockTheta.N29Bound
import Mathlib.Tactic

/-!
# Bounds for `Ψ` on the far half of a shifted line (v35 Lemma E′, the far part near `x₀ > 0`)

On the line `y = y₀ + s·e^{−iδ}` the estimate of `n29_core` holds with `Re w ≤ 2π‖b‖‖y₀‖`
instead of `Re w ≤ 0` and with the constant factor `e^{2π‖y₀‖/|b| + πγ₁‖y₀‖}` in the terms of
the finite product (`n33_m_core`). Near a point `a > 0` this gives `C⁻¹ ≤ |Ψ| ≤ C` for
`s ≤ −s₁`, uniformly in `x` (`n33_m_bound_far`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N33

open MockTheta.Z9 MockTheta.N29 QSeries.Analytic

/-- The pointwise estimate on the half-line `y = y₀ + s·e^{−iδ}`, `s ≤ 0`, under explicit
conditions on `x` (and `Im w ≥ 0`, i.e. `N(w) ≥ 0`). -/
theorem n33_m_core {x y₀ : ℂ} {s δ c κ l γ₁ B B' ε : ℝ} (hs : s ≤ 0) (hx : 0 < x.re)
    (hc : 0 < c) (hc1 : c < 1) (hcx : c < (x⁻¹).re) (hκ : 0 < κ)
    (hden : ∀ t : ℝ, κ * Real.exp (l * |t|) ≤ ‖fadDen x c t‖) (hl : π < l)
    (hre : 0 ≤ (z9_b x * cexp (-(δ * I))).re)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ (cexp (-(δ * I)) / z9_b x).re) (hB : ‖z9_b x‖ ≤ B)
    (hB' : ‖(z9_b x)⁻¹‖ ≤ B') (hε : |(x⁻¹).im| ≤ ε) (hεB : ε * B ≤ γ₁ / 2)
    (hN0 : 0 ≤ (n29_w x (y₀ + s * cexp (-(δ * I)))).im) :
    ‖n29_Psi x c (y₀ + s * cexp (-(δ * I)))‖ ≤
        Real.exp (Real.exp (2 * π * B * ‖y₀‖) * (2 / (κ * (l - π))) +
          Real.exp (2 * π * ‖y₀‖ * B' + π * γ₁ * ‖y₀‖) *
            (B / (π * γ₁) + B * ‖y₀‖ + 1 / 2)) ∧
      (Real.exp (2 * π * ‖y₀‖ * B' + π * γ₁ * ‖y₀‖) * Real.exp (-(π * γ₁ * |s|)) ≤ 1 / 2 →
        Real.exp (-(Real.exp (2 * π * B * ‖y₀‖) * (2 / (κ * (l - π)))) -
          2 * (Real.exp (2 * π * ‖y₀‖ * B' + π * γ₁ * ‖y₀‖) *
            (B / (π * γ₁) + B * ‖y₀‖ + 1 / 2))) ≤
          ‖n29_Psi x c (y₀ + s * cexp (-(δ * I)))‖) := by
  have hpi := Real.pi_pos
  have hb := n29_b_ne hx
  have hb2 := n29_b_sq hx
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  set e := cexp (-(δ * I))
  have hne : ‖e‖ = 1 := by
    rw [show e = cexp (((-δ : ℝ) : ℂ) * I) by simp [e], norm_exp_ofReal_mul_I]
  set y : ℂ := y₀ + s * e
  set w := n29_w x y with hwdef
  have hw : w = 2 * π * (z9_b x * y₀) + 2 * π * s * (z9_b x * e) := by
    rw [hwdef, n29_w]; simp only [y]; ring
  have habs : |s| = -s := abs_of_nonpos hs
  have hs' : 0 ≤ -s := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hB'0 : 0 ≤ B' := (norm_nonneg _).trans hB'
  have hy0 : 0 ≤ ‖y₀‖ := norm_nonneg _
  have hy : ‖y‖ ≤ ‖y₀‖ + |s| := by
    calc ‖y‖ ≤ ‖y₀‖ + ‖(s : ℂ) * e‖ := norm_add_le _ _
      _ = ‖y₀‖ + |s| := by rw [norm_mul, hne, mul_one, norm_real, Real.norm_eq_abs]
  have hby0 : (z9_b x * y₀).re ≤ B * ‖y₀‖ := by
    refine (re_le_norm _).trans ?_
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hB hy0
  have hwre : w.re ≤ 2 * π * B * ‖y₀‖ := by
    have e1 : w.re = 2 * π * (z9_b x * y₀).re + 2 * π * s * (z9_b x * e).re := by
      rw [hw]; simp
    rw [e1]; nlinarith [mul_nonneg (mul_nonneg hpi.le hs') hre]
  have hwimB : w.im ≤ 2 * π * B * (‖y₀‖ + |s|) := by
    have h1 : w.im ≤ ‖w‖ := (le_abs_self _).trans (abs_im_le_norm _)
    have h2 : ‖w‖ = 2 * π * (‖z9_b x‖ * ‖y‖) := by
      rw [hwdef, n29_w, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hpi.le,
        Complex.norm_ofNat]; ring
    have h3 : ‖z9_b x‖ * ‖y‖ ≤ B * (‖y₀‖ + |s|) :=
      mul_le_mul hB hy (norm_nonneg _) hB0
    nlinarith
  set N := n29_N w with hN
  obtain ⟨hN1, hN2⟩ := n29_N_spec w
  rw [← hN] at hN1 hN2
  have hN0' : 0 ≤ N := by
    have : (0 : ℝ) ≤ w.im / (2 * π) + 1 / 2 := by
      have : 0 ≤ w.im / (2 * π) := div_nonneg hN0 (by positivity)
      linarith
    exact Int.floor_nonneg.2 this
  have hNs : (N : ℝ) ≤ B * (‖y₀‖ + |s|) + 1 / 2 := by
    have h1 : (N : ℝ) ≤ w.im / (2 * π) + 1 / 2 := Int.floor_le _
    have : w.im / (2 * π) ≤ B * (‖y₀‖ + |s|) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  -- the exponential factor
  set w' := w - 2 * π * I * N
  have hw're : w'.re = w.re := by simp [w']
  have hw'im : |w'.im| ≤ π := by
    rw [show w'.im = w.im - 2 * π * N by simp [w']]; rw [abs_le]; constructor <;> linarith
  have hF := (fadInt_bound (w := w') hc hc1 hcx hκ hden (by linarith)).2
  set A := Real.exp (2 * π * B * ‖y₀‖) * (2 / (κ * (l - π)))
  have hA : ‖fadInt x w' c‖ ≤ A := by
    refine hF.trans ?_
    have h1 : Real.exp (c * w'.re) ≤ Real.exp (2 * π * B * ‖y₀‖) := by
      rw [hw're]; apply Real.exp_le_exp.2
      have h0 : 0 ≤ 2 * π * B * ‖y₀‖ := by positivity
      rcases le_or_gt 0 w.re with hw0 | hw0
      · calc c * w.re ≤ 1 * w.re := mul_le_mul_of_nonneg_right hc1.le hw0
          _ ≤ _ := by linarith
      · nlinarith
    have h2 : 2 / (κ * (l - |w'.im|)) ≤ 2 / (κ * (l - π)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by nlinarith)
      exact mul_le_mul_of_nonneg_left (by linarith) hκ.le
    exact mul_le_mul h1 h2 (div_nonneg (by norm_num) (by nlinarith)) (Real.exp_pos _).le
  have hE1 : ‖cexp (-fadInt x w' c)‖ ≤ Real.exp A := by
    rw [norm_exp]; apply Real.exp_le_exp.2
    have := re_le_norm (-fadInt x w' c); rw [norm_neg] at this; linarith
  have hE2 : Real.exp (-A) ≤ ‖cexp (-fadInt x w' c)‖ := by
    rw [norm_exp]; apply Real.exp_le_exp.2
    have := abs_re_le_norm (fadInt x w' c)
    simp only [neg_re]; linarith [le_abs_self (fadInt x w' c).re]
  -- the factors
  set a := π * γ₁
  have ha : 0 < a := by positivity
  set D := 2 * π * ‖y₀‖ * B' + π * γ₁ * ‖y₀‖
  have hu : ∀ j : ℕ, j < N.toNat →
      ‖cexp ((w - 2 * π * I * (j : ℤ) - π * I) / x)‖ ≤
        Real.exp D * Real.exp (-(a * |s|)) := by
    intro j hj
    have hjN : (j : ℝ) + 1 ≤ N := by
      have : ((j : ℤ) + 1) ≤ N := by omega
      exact_mod_cast this
    rw [norm_exp, ← Real.exp_add]; apply Real.exp_le_exp.2
    have e1 : (w - 2 * π * I * (j : ℤ) - π * I) / x =
        2 * π * (y₀ * (z9_b x)⁻¹) + 2 * π * s * (e / z9_b x) +
          (-(π * I * (2 * j + 1))) * x⁻¹ := by
      have hwx : w / x = 2 * π * (y₀ * (z9_b x)⁻¹) + 2 * π * s * (e / z9_b x) := by
        rw [hwdef, n29_w]
        simp only [y]
        clear_value e
        generalize z9_b x = b at hb hb2 ⊢
        subst hb2
        field_simp
      rw [sub_div, sub_div, hwx]; push_cast; ring
    have e2 : ((-(π * I * (2 * j + 1))) * x⁻¹).re = π * (2 * j + 1) * (x⁻¹).im := by
      simp [mul_re]
    rw [e1, add_re, add_re, e2, show (2 * π * s * (e / z9_b x)).re = 2 * π * s * (e / z9_b x).re
      by simp, show (2 * π * (y₀ * (z9_b x)⁻¹)).re = 2 * π * (y₀ * (z9_b x)⁻¹).re by simp]
    have h0 : (y₀ * (z9_b x)⁻¹).re ≤ ‖y₀‖ * B' := by
      refine (re_le_norm _).trans ?_
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hB' hy0
    have h1 : 2 * π * s * (e / z9_b x).re ≤ 2 * π * s * γ₁ :=
      mul_le_mul_of_nonpos_left hγ (by have := mul_nonneg hpi.le hs'; linarith)
    have h0' : 2 * π * (y₀ * (z9_b x)⁻¹).re ≤ 2 * π * (‖y₀‖ * B') :=
      mul_le_mul_of_nonneg_left h0 (by positivity)
    have hε0 : 0 ≤ ε := (abs_nonneg _).trans hε
    have h2 : π * (2 * j + 1) * (x⁻¹).im ≤ π * (2 * j + 1) * ε :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hε) (by positivity)
    have h3 : (2 * j + 1 : ℝ) ≤ 2 * B * (‖y₀‖ + |s|) := by linarith
    have h4 : π * (2 * j + 1) * ε ≤ π * (2 * B * (‖y₀‖ + |s|)) * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hpi.le) hε0
    have h5 : π * (2 * B * (‖y₀‖ + |s|)) * ε ≤ π * γ₁ * (‖y₀‖ + |s|) := by
      calc _ = 2 * π * (‖y₀‖ + |s|) * (ε * B) := by ring
        _ ≤ 2 * π * (‖y₀‖ + |s|) * (γ₁ / 2) :=
          mul_le_mul_of_nonneg_left hεB (by positivity)
        _ = _ := by ring
    simp only [a, D]; rw [habs] at h4 h5 ⊢; linarith
  set M := Real.exp D * (B / (π * γ₁) + B * ‖y₀‖ + 1 / 2)
  have hsum : ∑ j ∈ Finset.range N.toNat, Real.exp D * Real.exp (-(a * |s|)) ≤ M := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN' : ((N.toNat : ℕ) : ℝ) ≤ B * (‖y₀‖ + |s|) + 1 / 2 := by
      have : ((N.toNat : ℕ) : ℝ) = N := by exact_mod_cast Int.toNat_of_nonneg hN0'
      rw [this]; exact hNs
    have h1 := n29_mul_exp_neg_le ha (abs_nonneg s)
    have h2 : 0 ≤ Real.exp (-(a * |s|)) := (Real.exp_pos _).le
    have h3 : Real.exp (-(a * |s|)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha.le (abs_nonneg s)))
    have hD := Real.exp_pos D
    calc _ ≤ (B * (‖y₀‖ + |s|) + 1 / 2) * (Real.exp D * Real.exp (-(a * |s|))) :=
          mul_le_mul_of_nonneg_right hN' (by positivity)
      _ = Real.exp D * (B * (|s| * Real.exp (-(a * |s|))) +
            (B * ‖y₀‖ + 1 / 2) * Real.exp (-(a * |s|))) := by ring
      _ ≤ Real.exp D * (B * (1 / a) + (B * ‖y₀‖ + 1 / 2) * 1) := by gcongr
      _ = M := by simp only [M, a]; ring
  have hP : n29_Psi x c y = cexp (-fadInt x w' c) *
      ∏ j ∈ Finset.range N.toNat, n29_f x w j := by
    rw [n29_Psi, n29_T, n29_P, if_pos hN0']
  rw [hP, norm_mul, Complex.norm_prod]
  constructor
  · have hprod : ∏ j ∈ Finset.range N.toNat, ‖n29_f x w j‖ ≤ Real.exp M := by
      calc _ ≤ ∏ j ∈ Finset.range N.toNat,
            Real.exp (Real.exp D * Real.exp (-(a * |s|))) := by
            apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            intro j hj
            rw [Finset.mem_range] at hj
            have h1 := hu j hj
            have h2 := Real.add_one_le_exp (Real.exp D * Real.exp (-(a * |s|)))
            have h3 : ‖n29_f x w j‖ ≤ 1 + ‖cexp ((w - 2 * π * I * (j : ℤ) - π * I) / x)‖ := by
              rw [n29_f]; exact (norm_add_le _ _).trans (by rw [norm_one])
            linarith
        _ = Real.exp (∑ j ∈ Finset.range N.toNat, Real.exp D * Real.exp (-(a * |s|))) :=
            (Real.exp_sum _ _).symm
        _ ≤ Real.exp M := Real.exp_le_exp.2 hsum
    rw [Real.exp_add]
    exact mul_le_mul hE1 hprod (by positivity) (Real.exp_pos _).le
  · intro hhalf
    have hprod : Real.exp (-(2 * M)) ≤ ∏ j ∈ Finset.range N.toNat, ‖n29_f x w j‖ := by
      calc Real.exp (-(2 * M)) ≤ Real.exp (-(2 * ∑ j ∈ Finset.range N.toNat,
            Real.exp D * Real.exp (-(a * |s|)))) := Real.exp_le_exp.2 (by linarith)
        _ = ∏ j ∈ Finset.range N.toNat,
            Real.exp (-(2 * (Real.exp D * Real.exp (-(a * |s|))))) := by
            rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        _ ≤ _ := by
            apply Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
            intro j hj
            rw [Finset.mem_range] at hj
            have h1 := hu j hj
            have h2 : ‖cexp ((w - 2 * π * I * (j : ℤ) - π * I) / x)‖ ≤ 1 / 2 := h1.trans hhalf
            have h3 := n29_exp_neg_two_le (norm_nonneg _) h2
            have h4 : 1 - ‖cexp ((w - 2 * π * I * (j : ℤ) - π * I) / x)‖ ≤ ‖n29_f x w j‖ := by
              have := norm_sub_norm_le (1 : ℂ) (-cexp ((w - 2 * π * I * (j : ℤ) - π * I) / x))
              rw [norm_one, norm_neg, sub_neg_eq_add] at this
              exact this
            calc Real.exp (-(2 * (Real.exp D * Real.exp (-(a * |s|)))))
                ≤ Real.exp (-(2 * ‖cexp ((w - 2 * π * I * (j : ℤ) - π * I) / x)‖)) :=
                  Real.exp_le_exp.2 (by linarith)
              _ ≤ _ := h3.trans h4
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul hE2 hprod (Real.exp_pos _).le (norm_nonneg _)

/-- **The far part of Lemma E′ near a point `a > 0`**: on the line `y = y₀ + s·e^{−iδ}`,
`C⁻¹ ≤ |Ψ(y)| ≤ C` for `s ≤ −s₁`, uniformly for `x` near `a`. -/
theorem n33_m_bound_far {a δ c : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδ2 : δ < π / 2) (hc : 0 < c)
    (hc1 : c < 1) (hca : c < ((a : ℂ)⁻¹).re) (y₀ : ℂ) :
    ∃ C > 0, ∃ s₁ : ℝ, 0 ≤ s₁ ∧ ∀ᶠ x in 𝓝 (a : ℂ), ∀ s : ℝ, s ≤ -s₁ →
      C⁻¹ ≤ ‖n29_Psi x c (y₀ + s * cexp (-(δ * I)))‖ ∧
        ‖n29_Psi x c (y₀ + s * cexp (-(δ * I)))‖ ≤ C := by
  have hpi := Real.pi_pos
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  set l := π * (1 + a / 2)
  obtain ⟨r₁, hr₁, κ, hκ, hball⟩ := fadDen_lower (l := l) ha' hc hc1 hca (by
    simp only [ofReal_re, l]; nlinarith)
  have hl : π < l := by simp only [l]; nlinarith
  set sa := Real.sqrt a
  have hsa : 0 < sa := Real.sqrt_pos.2 ha
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ2⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  set γ₁ := Real.cos δ / (2 * sa)
  have hγ₁ : 0 < γ₁ := by positivity
  set B := sa + 1
  set B' := sa⁻¹ + 1
  set ε := γ₁ / (2 * B)
  set η := sa * Real.sin δ / 2
  have hB : 0 < B := by positivity
  have hB' : 0 < B' := by positivity
  have hε : 0 < ε := by positivity
  have hη : 0 < η := by positivity
  have hεB : ε * B ≤ γ₁ / 2 := by simp only [ε]; field_simp; rfl
  set e := cexp (-(δ * I))
  have he : e = cexp (((-δ : ℝ) : ℂ) * I) := by simp [e]
  have hcb : ContinuousAt z9_b (a : ℂ) := (n29_differentiableAt_b ha').continuousAt
  have hb0 := n29_b_real ha
  have hre0 : 0 < (z9_b (a : ℂ) * e).re := by
    rw [hb0, he, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact mul_pos hsa hcos
  have him0 : (z9_b (a : ℂ) * e).im < -η := by
    rw [hb0, he, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [η]; nlinarith [mul_pos hsa hsin]
  have hγ0 : γ₁ < (e / z9_b (a : ℂ)).re := by
    rw [hb0, he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [show ((Real.cos (-δ) : ℂ) + (Real.sin (-δ) : ℂ) * I) / (sa : ℂ) =
      ((Real.cos (-δ) / sa : ℝ) : ℂ) + ((Real.sin (-δ) / sa : ℝ) : ℂ) * I by push_cast; ring]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
      Real.cos_neg, γ₁]
    rw [add_zero, div_lt_div_iff₀ (by positivity) hsa]; nlinarith
  have hB0 : ‖z9_b (a : ℂ)‖ < B := by
    rw [hb0, Complex.norm_real, Real.norm_of_nonneg hsa.le]; simp [B]
  have hB'0 : ‖(z9_b (a : ℂ))⁻¹‖ < B' := by
    rw [hb0, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsa.le]; simp [B']
  have him1 : |((a : ℂ)⁻¹).im| < ε := by
    rw [show ((a : ℂ)⁻¹).im = 0 by simp]; simpa using hε
  have hb0ne : z9_b (a : ℂ) ≠ 0 := n29_b_ne ha'
  have ev1 : ∀ᶠ x in 𝓝 (a : ℂ), 0 < (z9_b x * e).re :=
    ((continuous_re.continuousAt).comp (hcb.mul continuousAt_const)).eventually
      (lt_mem_nhds hre0)
  have ev2 : ∀ᶠ x in 𝓝 (a : ℂ), (z9_b x * e).im < -η :=
    ((continuous_im.continuousAt).comp (hcb.mul continuousAt_const)).eventually
      (gt_mem_nhds him0)
  have ev3 : ∀ᶠ x in 𝓝 (a : ℂ), γ₁ < (e / z9_b x).re :=
    ((continuous_re.continuousAt).comp (continuousAt_const.div hcb hb0ne)).eventually
      (lt_mem_nhds hγ0)
  have ev4 : ∀ᶠ x in 𝓝 (a : ℂ), ‖z9_b x‖ < B :=
    ((continuous_norm.continuousAt).comp hcb).eventually (gt_mem_nhds hB0)
  have ev4' : ∀ᶠ x in 𝓝 (a : ℂ), ‖(z9_b x)⁻¹‖ < B' :=
    ((continuous_norm.continuousAt).comp (hcb.inv₀ hb0ne)).eventually (gt_mem_nhds hB'0)
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have ev5 : ∀ᶠ x in 𝓝 (a : ℂ), |(x⁻¹).im| < ε :=
    ((continuous_abs.continuousAt).comp ((continuous_im.continuousAt).comp
      (continuousAt_inv₀ hane))).eventually (gt_mem_nhds him1)
  have ev6 : ∀ᶠ x in 𝓝 (a : ℂ), x ∈ closedBall (a : ℂ) r₁ := closedBall_mem_nhds _ hr₁
  set A := Real.exp (2 * π * B * ‖y₀‖) * (2 / (κ * (l - π)))
  set D := 2 * π * ‖y₀‖ * B' + π * γ₁ * ‖y₀‖
  set M := Real.exp D * (B / (π * γ₁) + B * ‖y₀‖ + 1 / 2)
  set s₁ := max (B * ‖y₀‖ / η) ((D + Real.log 2) / (π * γ₁))
  have hD : 0 ≤ D := by positivity
  have hs₁0 : 0 ≤ s₁ := le_max_of_le_left (by positivity)
  refine ⟨Real.exp (A + M) + Real.exp (A + 2 * M), by positivity, s₁, hs₁0, ?_⟩
  filter_upwards [ev1, ev2, ev3, ev4, ev4', ev5, ev6] with x h1 h2 h3 h4 h4' h5 h6 s hs
  obtain ⟨hx, hcx, hden⟩ := hball x h6
  have hs0 : s ≤ 0 := by linarith
  have hsabs : s₁ ≤ |s| := by rw [abs_of_nonpos hs0]; linarith
  have hN0 : 0 ≤ (n29_w x (y₀ + s * e)).im := by
    have e1 : (n29_w x (y₀ + s * e)).im =
        2 * π * ((z9_b x * y₀).im + s * (z9_b x * e).im) := by
      rw [n29_w]; simp only [mul_add, add_im]
      rw [show 2 * π * z9_b x * (s * e) = ((2 * π * s : ℝ) : ℂ) * (z9_b x * e) by push_cast; ring,
        show 2 * π * z9_b x * y₀ = ((2 * π : ℝ) : ℂ) * (z9_b x * y₀) by push_cast; ring,
        im_ofReal_mul, im_ofReal_mul]; ring
    have h7 : -(B * ‖y₀‖) ≤ (z9_b x * y₀).im := by
      have := neg_abs_le (z9_b x * y₀).im
      have h8 : |(z9_b x * y₀).im| ≤ B * ‖y₀‖ := by
        refine (abs_im_le_norm _).trans ?_
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right h4.le (norm_nonneg _)
      linarith
    have h9 : B * ‖y₀‖ ≤ |s| * η := by
      have : B * ‖y₀‖ / η ≤ |s| := (le_max_left _ _).trans hsabs
      rwa [div_le_iff₀ hη] at this
    rw [e1, abs_of_nonpos hs0] at *
    nlinarith [mul_le_mul_of_nonpos_left h2.le hs0]
  have core := n33_m_core (y₀ := y₀) (s := s) (δ := δ) hs0 hx hc hc1 hcx hκ hden hl h1.le hγ₁
    h3.le h4.le h4'.le h5.le hεB hN0
  refine ⟨?_, core.1.trans (by linarith [Real.exp_pos (A + 2 * M)])⟩
  have hhalf : Real.exp D * Real.exp (-(π * γ₁ * |s|)) ≤ 1 / 2 := by
    have h7 : D + Real.log 2 ≤ π * γ₁ * |s| := by
      have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hsabs)
        (show 0 ≤ π * γ₁ by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    rw [← Real.exp_add]
    calc Real.exp (D + -(π * γ₁ * |s|)) ≤ Real.exp (-Real.log 2) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  refine le_trans ?_ (core.2 hhalf)
  rw [show -A - 2 * M = -(A + 2 * M) by ring, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_pos (A + M)])

end MockTheta.N33
