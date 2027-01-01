module

public import MockTheta.N53L3
public import MockTheta.N51Dec
public import QSeries.Analytic.LaplaceMethod
import Mathlib.Tactic

/-!
# v258 Lemma P351 (1): the decaying state integral, uniformly for `a` in a compact set

Real `x > 0`, `b = √x`, `t = −2πix`, `I(u) = n29_FI δ x u` (along `e^{−iδ}ℝ`, `0 < δ < π/2`),
`V = n53_Va a` (`V(w) = −w²/2 − 2πiaw + Li₂(−e^w)`), `W₁ = N46.n46_W1 a` the root of
`W² + W = e^{−2πia}` with `Im W₁ < 0`, `w₁ = Log W₁ = n53_w1 a`.

* `n53_l_core`: the proof of v19 Theorem 7 at real `x` (`N51.n51_dec_gen` at `κ = 0`) with all
  constants as hypotheses: given the constants `c` of (L1), `r`, `C₄`, `Φ₃` of the Taylor bound,
  `A ≥ |V″(w₁)|` and `ε ≤ π + η₁` (the distance used in Lemma B (ii)), one `K` and one `x₁`
  serve for every `a`, `W` satisfying them. Laplace's method in the form
  `QSeries.Analytic.laplace_method_rel`, the contour shift `N51.n51_ds_shift`, the integrand
  `N51.n51_dec_ident`, Lemma B (i), (ii) (`N49`).
* `n53_lemmaP351_one`: **v258 Lemma P351 (1)** for `K = [a₁, a₂] ⊂ (0, 1)`: the hypotheses of
  `n53_l_core` hold uniformly on `K` (`n53_l_unif`, `n53_l_eta_le`, `n53_l_L1`, `n53_l_taylor`,
  `n53_l_Bunif`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N53

open MockTheta.V189 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N51 MockTheta.Z9
  QSeries.Analytic

set_option maxHeartbeats 2000000 in
-- one long Laplace estimate with many local definitions (as `N51.n51_dec_gen`)
/-- **Theorem 7 of v19 at real `x` with constants given by hypotheses**: the error constant `K`
and the range `x ≤ x₁` depend only on `c, r, C₄, Φ₃, A, ε`. -/
theorem n53_l_core {c r C₄ Φ3 A ε : ℝ} (hc : 0 < c) (hr : 0 < r) (hC₄ : 0 ≤ C₄)
    (hΦ3 : 0 ≤ Φ3) (hA : 0 < A) (hε : 0 < ε) :
    ∃ K x₁ : ℝ, 0 < x₁ ∧ ∀ (a : ℝ) (W A3 : ℂ), 0 < a → a < 1 →
      W ^ 2 + W = cexp (-(2 * π * I * a)) → W.im < 0 → ε ≤ π + arg W →
      ‖-(1 + 2 * W) / (1 + W)‖ ≤ A → ‖A3‖ ≤ Φ3 →
      (∀ s : ℝ, c * min (s ^ 2) |s| ≤
        (n51_dV a (Complex.log W + s)).im - (n51_dV a (Complex.log W)).im) →
      (∀ s : ℝ, |s| ≤ r → ‖n51_dV a (Complex.log W + s) - n51_dV a (Complex.log W) -
        (-(1 + 2 * W) / (1 + W)) / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4) →
      ∀ δ : ℝ, 0 < δ → δ < π / 2 → ∀ x : ℝ, 0 < x → x ≤ x₁ →
        ‖n29_FI δ x (a / z9_b x) - n51_dM a W x‖ ≤ K * x * ‖n51_dM a W x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C₂, hC₂, hB2⟩ := n49_lemmaB_ii_cone hε
  set C : ℝ := Real.exp (63 * π) + C₂ + 1 with hCdef
  have hE1 := Real.exp_pos (63 * π)
  have hC1 : 1 ≤ C := by simp only [C]; linarith
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_method_rel hc hr hC₄ hΦ3 (by linarith : (0 : ℝ) ≤ C) hA
  refine ⟨K * (2 * π), min (1 / 4) (T₀ / (2 * π)), lt_min (by norm_num) (by positivity),
    fun a W A3 ha0 ha1 hW hWi hεW hA2A hA3 hL1 hTay δ hδ hδ2 x hx hx₁ ↦ ?_⟩
  obtain ⟨hη0, hη1, hη2⟩ := n51_dw_eta ha0 ha1 hW hWi
  have hηn := (n51_dw_arg hWi).2
  set η := arg W with hηdef
  set w₁ := Complex.log W with hw₁
  set A2 : ℂ := -(1 + 2 * W) / (1 + W) with hA2
  have h1W := n51_dw_one_ne hWi
  have h2W : 1 + 2 * W ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hA2ne : A2 ≠ 0 := div_ne_zero (neg_ne_zero.2 h2W) h1W
  have hx4 : x ≤ 1 / 4 := hx₁.trans (min_le_left _ _)
  have hxT : x ≤ T₀ / (2 * π) := hx₁.trans (min_le_right _ _)
  set b := Real.sqrt x with hbdef
  have hb0 : 0 < b := Real.sqrt_pos.2 hx
  have hbb : b * b = x := Real.mul_self_sqrt hx.le
  have hzb : z9_b (x : ℂ) = b := n29_b_real hx
  set u : ℝ := 0 * b + a / b with hu
  set h : ℝ := η / (2 * π * b) with hh
  -- the contour shift
  have hh1 : -(1 / (2 * b)) < h := by
    simp only [h]; rw [neg_lt, ← neg_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hh0 : h < 0 := div_neg_of_neg_of_pos hηn (by positivity)
  have hu0 : 0 < u := by simp only [u]; positivity
  have hhu : 0 < h + u := by
    have e : h + u = (η + 2 * π * a) / (2 * π * b) := by
      simp only [h, u]; field_simp; ring
    rw [e]; exact div_pos (by linarith) (by positivity)
  have h2hu : 2 * h + u < 0 := by
    have e : 2 * h + u = (2 * η + 2 * π * a) / (2 * π * b) := by
      simp only [h, u]; field_simp; ring
    rw [e]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨hGi, hshift⟩ := n51_ds_shift hx hx4 hδ hδ2 hh1 hh0 hu0 hhu h2hu
  have hFI : n29_FI δ x (a / z9_b x) = n29_FI δ x (u : ℂ) := by
    rw [hzb]; congr 1; simp only [u]; push_cast; ring
  -- the change of variables `s' = (r₁ + s)/(2πb)`
  set k : ℝ := 1 / (2 * π * b) with hk
  have hk0 : 0 < k := by positivity
  set r₁ := w₁.re
  set G : ℝ → ℂ := fun s' ↦ n51_dF x u (s' + h * I) with hG
  set f : ℝ → ℂ := fun s ↦ n51_dF x u ((w₁ + s) / (2 * π * b)) with hf
  have hfG : ∀ s : ℝ, f s = G (k * (r₁ + s)) := by
    intro s
    simp only [f, G]
    congr 1
    have hw : w₁ = r₁ + η * I := by
      rw [hηdef, ← Complex.log_im]; exact (Complex.re_add_im w₁).symm
    rw [hw]
    have : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb0.ne'
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    simp only [k, h]; push_cast; field_simp; ring
  have hfi : Integrable f := by
    have := (hGi.comp_mul_left' hk0.ne').comp_add_left r₁
    refine this.congr (Eventually.of_forall fun s ↦ ?_)
    simp only [hfG]
  have hint : ∫ s', G s' = k * ∫ s, f s := by
    have h1 : ∫ s, f s = ∫ s, G (k * s) := by
      simp_rw [hfG]
      exact integral_add_left_eq_self (fun s ↦ G (k * s)) r₁
    rw [h1, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hk0), Complex.real_smul,
      ← mul_assoc]
    have : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk0.ne'
    push_cast; field_simp
  -- the integrand
  set t : ℂ := -2 * π * I * x with ht
  have ht0 : t ≠ 0 := by
    simp only [t]; simp [hpi.ne', hx.ne', I_ne_zero]
  have hnt : ‖t‖ = 2 * π * x := n51_dec_norm_t hx
  set V : ℝ → ℂ := fun s ↦ n51_dV a (w₁ + s) with hV
  have hstrip := n51_dw_strip hWi
  have hfe : ∀ s : ℝ, f s = cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
      cexp (-fadInt x (w₁ + s) (1 / 2)) := fun s ↦ by
    have := n51_dec_ident hx hx4 a 0 (hstrip s)
    rw [show ((0 * Real.sqrt x + a / Real.sqrt x : ℝ) : ℂ) = ((u : ℝ) : ℂ) from rfl] at this
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at this
    exact this
  have hVe : ∀ s : ℝ, cexp (V s / t) =
      cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
        cexp (Li2c (-cexp (w₁ + s)) / t) := by
    intro s; rw [← Complex.exp_add]; congr 1; simp only [V, n51_dV]; ring
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hxn : ‖(x : ℂ)‖ ≤ 1 / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.le]; exact hx4
  have hcone : ‖(x : ℂ)‖ ≤ 2 * (x : ℂ).re := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.le, ofReal_re]; linarith
  have hT : ‖t‖ ≤ T₀ := by
    rw [hnt]; rw [le_div_iff₀ (by positivity)] at hxT; linarith
  have hEx : ∀ s : ℝ, 1 ≤ Real.exp (C * |s|) := fun s ↦
    Real.one_le_exp (by positivity)
  obtain ⟨-, hmain⟩ := hK t ht0 hT (n51_dV a w₁) A2 A3 V f hA2ne hA2A hA3
    (by
      refine Continuous.measurable (continuous_iff_continuousAt.2 fun s ↦ ?_)
      exact (n51_dv_hasDeriv a (hstrip s)).continuousAt.comp
        (f := fun s : ℝ ↦ w₁ + s) (by fun_prop))
    hfi.aestronglyMeasurable
    (fun s hs ↦ hTay s hs)
    (fun s ↦ by
      rw [n51_dec_u hx, mul_I_re, sub_im]
      have := hL1 s
      simp only [V]; linarith)
    (fun s ↦ by
      rw [hfe, norm_mul, hVe, norm_mul]
      have hB := n49_lemmaB_i_cone hx0 hxn hcone (w := w₁ + s) (hstrip s).le
      have hP := norm_nonneg (cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t))
      have hQ := norm_nonneg (cexp (Li2c (-cexp (w₁ + s)) / t))
      calc ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            ‖cexp (-fadInt x (w₁ + s) (1 / 2))‖
          ≤ ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            (Real.exp (63 * π) * ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by gcongr
        _ = Real.exp (63 * π) * 1 *
            (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
              ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by ring
        _ ≤ C * Real.exp (C * |s|) * (‖cexp ((-((w₁ + s) ^ 2 / 2) -
            2 * π * I * a * (w₁ + s)) / t)‖ * ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul (by simp only [C]; linarith)
              (hEx s) zero_le_one (by positivity)) (by positivity))
    (fun s hs ↦ by
      rw [hfe, hVe]
      have e : cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
          cexp (-fadInt x (w₁ + s) (1 / 2)) -
          cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
            cexp (Li2c (-cexp (w₁ + s)) / t) =
          cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
            (cexp (-fadInt x (w₁ + s) (1 / 2)) - cexp (Li2c (-cexp (w₁ + s)) / t)) := by ring
      rw [e]
      have hB := hB2 x hx0 hxn hcone (w₁ + s) (by
        rw [add_im, ofReal_im, add_zero, log_im, abs_of_neg hηn]; linarith)
      have hP := norm_nonneg (cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t))
      have hQ := norm_nonneg (cexp (Li2c (-cexp (w₁ + s)) / t))
      have htn := norm_nonneg t
      calc ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
            (cexp (-fadInt x (w₁ + s) (1 / 2)) - cexp (Li2c (-cexp (w₁ + s)) / t))‖
          = ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            ‖cexp (-fadInt x (w₁ + s) (1 / 2)) - cexp (Li2c (-cexp (w₁ + s)) / t)‖ := by
            rw [norm_mul]
        _ ≤ ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            (C₂ * ‖t‖ * ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by gcongr
        _ ≤ C * ‖t‖ * (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
              ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by
            have : C₂ ≤ C := by simp only [C]; linarith
            have : C₂ * ‖t‖ ≤ C * ‖t‖ := by gcongr
            nlinarith [mul_nonneg hP hQ]
        _ = C * ‖t‖ * ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
              cexp (Li2c (-cexp (w₁ + s)) / t)‖ := by congr 1; exact (norm_mul _ _).symm)
  -- assemble
  have hroot : 2 * π * t / -A2 = 2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W) := by
    simp only [A2, t]; field_simp
  rw [hroot] at hmain
  set M' : ℂ := (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ) *
    cexp (n51_dV a w₁ / t) with hM'
  have hM : n51_dM a W x = (k : ℂ) * M' := by
    simp only [n51_dM, M', k, hzb, t]; push_cast; ring
  rw [hFI, hshift, hint, hM]
  have e : (k : ℂ) * (∫ s, f s) - (k : ℂ) * M' = (k : ℂ) * ((∫ s, f s) - M') := by ring
  rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
  calc k * ‖(∫ s, f s) - M'‖ ≤ k * (K * ‖t‖ * ‖M'‖) := by gcongr
    _ = K * (2 * π) * x * (k * ‖M'‖) := by rw [hnt]; ring

end MockTheta.N53
