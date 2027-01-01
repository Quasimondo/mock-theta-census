module

public import MockTheta.N29Psi
import Mathlib.Tactic

/-!
# Bounds for the continuation `Ψ` of `1/Φ_b` on the half-line `s ≤ 0` (Lemma E of v30)
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N29

open MockTheta.Z9 QSeries.Analytic

lemma n29_exp_neg_two_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : Real.exp (-(2 * t)) ≤ 1 - t := by
  have h := Real.add_one_le_exp (2 * t)
  have hp : 0 < 1 + 2 * t := by linarith
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
  nlinarith

lemma n29_mul_exp_neg_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    t * Real.exp (-(a * t)) ≤ 1 / a := by
  have h := Real.add_one_le_exp (a * t)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) ha]
  nlinarith

/-- The pointwise estimate on the half-line `y = s·e^{−iδ}`, `s ≤ 0`, under explicit
conditions on `x`. -/
theorem n29_core {x : ℂ} {s δ c κ l γ₁ B ε : ℝ} (hs : s ≤ 0) (hx : 0 < x.re) (hc : 0 < c)
    (hc1 : c < 1) (hcx : c < (x⁻¹).re) (hκ : 0 < κ)
    (hden : ∀ t : ℝ, κ * Real.exp (l * |t|) ≤ ‖fadDen x c t‖) (hl : π < l)
    (hre : 0 ≤ (z9_b x * cexp (-(δ * I))).re) (him : (z9_b x * cexp (-(δ * I))).im ≤ 0)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ (cexp (-(δ * I)) / z9_b x).re) (hB : ‖z9_b x‖ ≤ B)
    (hε : |(x⁻¹).im| ≤ ε) (hεB : ε * B ≤ γ₁ / 2) :
    ‖n29_Psi x c (s * cexp (-(δ * I)))‖ ≤
        Real.exp (2 / (κ * (l - π)) + (B / (π * γ₁) + 1)) ∧
      (Real.exp (-(π * γ₁ * |s|)) ≤ 1 / 2 →
        Real.exp (-(2 / (κ * (l - π))) - 2 * (B / (π * γ₁) + 1)) ≤
          ‖n29_Psi x c (s * cexp (-(δ * I)))‖) := by
  have hpi := Real.pi_pos
  have hb := n29_b_ne hx
  have hb2 := n29_b_sq hx
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  set e := cexp (-(δ * I))
  set y : ℂ := s * e
  set w := n29_w x y with hwdef
  have hw : w = 2 * π * s * (z9_b x * e) := by rw [hwdef, n29_w]; ring
  have hwre : w.re = 2 * π * s * (z9_b x * e).re := by rw [hw]; simp
  have hwim : w.im = 2 * π * s * (z9_b x * e).im := by rw [hw]; simp
  have habs : |s| = -s := abs_of_nonpos hs
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have himb : -B ≤ (z9_b x * e).im := by
    have h1 : ‖z9_b x * e‖ = ‖z9_b x‖ := by
      rw [norm_mul, show e = cexp (((-δ : ℝ) : ℂ) * I) by simp [e], norm_exp_ofReal_mul_I,
        mul_one]
    have := abs_im_le_norm (z9_b x * e)
    rw [h1] at this
    linarith [neg_abs_le (z9_b x * e).im]
  have hs' : 0 ≤ -s := by linarith
  have hwre0 : w.re ≤ 0 := by
    rw [hwre]; nlinarith [mul_nonneg (mul_nonneg hpi.le hs') hre]
  have hwim0 : 0 ≤ w.im := by
    rw [hwim]; nlinarith [mul_nonneg (mul_nonneg hpi.le hs') (neg_nonneg.2 him)]
  have hwimB : w.im ≤ 2 * π * |s| * B := by
    have h0 : 0 ≤ (z9_b x * e).im + B := by linarith
    rw [hwim, habs]; nlinarith [mul_nonneg (mul_nonneg hpi.le hs') h0]
  set N := n29_N w with hN
  obtain ⟨hN1, hN2⟩ := n29_N_spec w
  rw [← hN] at hN1 hN2
  have hN0 : 0 ≤ N := by
    have : (0 : ℝ) ≤ w.im / (2 * π) + 1 / 2 := by positivity
    exact Int.floor_nonneg.2 this
  have hNs : (N : ℝ) ≤ |s| * B + 1 / 2 := by
    have h1 : (N : ℝ) ≤ w.im / (2 * π) + 1 / 2 := Int.floor_le _
    have : w.im / (2 * π) ≤ |s| * B := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  -- the exponential factor
  set w' := w - 2 * π * I * N
  have hw're : w'.re = w.re := by simp [w']
  have hw'im : |w'.im| ≤ π := by
    rw [show w'.im = w.im - 2 * π * N by simp [w']]; rw [abs_le]; constructor <;> linarith
  have hF := (fadInt_bound (w := w') hc hc1 hcx hκ hden (by linarith)).2
  set A := 2 / (κ * (l - π))
  have hA : ‖fadInt x w' c‖ ≤ A := by
    refine hF.trans ?_
    have h1 : Real.exp (c * w'.re) ≤ 1 := by
      rw [hw're]; exact Real.exp_le_one_iff.2 (by nlinarith)
    have h2 : 2 / (κ * (l - |w'.im|)) ≤ A := by
      apply div_le_div_of_nonneg_left (by norm_num) (by nlinarith)
      exact mul_le_mul_of_nonneg_left (by linarith) hκ.le
    calc _ ≤ 1 * (2 / (κ * (l - |w'.im|))) :=
          mul_le_mul_of_nonneg_right h1 (by
            apply div_nonneg (by norm_num); nlinarith)
      _ ≤ A := by rw [one_mul]; exact h2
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
  have hu : ∀ j : ℕ, j < N.toNat →
      ‖cexp ((w - 2 * π * I * (j : ℤ) - π * I) / x)‖ ≤ Real.exp (-(a * |s|)) := by
    intro j hj
    have hjN : (j : ℝ) + 1 ≤ N := by
      have : ((j : ℤ) + 1) ≤ N := by omega
      exact_mod_cast this
    rw [norm_exp]; apply Real.exp_le_exp.2
    have e1 : (w - 2 * π * I * (j : ℤ) - π * I) / x =
        2 * π * s * (e / z9_b x) + (-(π * I * (2 * j + 1))) * x⁻¹ := by
      have hxb : x / z9_b x = z9_b x := by
        rw [div_eq_iff hb]; linear_combination -hb2
      rw [div_eq_iff hx0, add_mul, mul_assoc (-(π * I * (2 * j + 1) : ℂ)), inv_mul_cancel₀ hx0,
        mul_one, show 2 * π * s * (e / z9_b x) * x = 2 * π * s * e * (x / z9_b x) by ring, hxb, hw]
      push_cast; ring
    have e2 : ((-(π * I * (2 * j + 1))) * x⁻¹).re = π * (2 * j + 1) * (x⁻¹).im := by
      simp [mul_re]
    rw [e1, add_re, e2, show (2 * π * s * (e / z9_b x)).re = 2 * π * s * (e / z9_b x).re by
      simp]
    have h1 : 2 * π * s * (e / z9_b x).re ≤ 2 * π * s * γ₁ :=
      mul_le_mul_of_nonpos_left hγ (by nlinarith)
    have hε0 : 0 ≤ ε := (abs_nonneg _).trans hε
    have h2 : π * (2 * j + 1) * (x⁻¹).im ≤ π * (2 * j + 1) * ε :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hε) (by positivity)
    have h3 : (2 * j + 1 : ℝ) ≤ 2 * |s| * B := by linarith
    have h4 : π * (2 * j + 1) * ε ≤ π * (2 * |s| * B) * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hpi.le) hε0
    have h5 : π * (2 * |s| * B) * ε ≤ π * |s| * γ₁ := by
      calc _ = 2 * π * |s| * (ε * B) := by ring
        _ ≤ 2 * π * |s| * (γ₁ / 2) :=
          mul_le_mul_of_nonneg_left hεB (by positivity)
        _ = _ := by ring
    simp only [a]; rw [habs] at h4 h5 ⊢; linarith
  set M := B / (π * γ₁) + 1
  have hsum : ∑ j ∈ Finset.range N.toNat, Real.exp (-(a * |s|)) ≤ M := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN' : ((N.toNat : ℕ) : ℝ) ≤ |s| * B + 1 / 2 := by
      have : ((N.toNat : ℕ) : ℝ) = N := by exact_mod_cast Int.toNat_of_nonneg hN0
      rw [this]; exact hNs
    have h1 := n29_mul_exp_neg_le ha (abs_nonneg s)
    have h2 : 0 ≤ Real.exp (-(a * |s|)) := (Real.exp_pos _).le
    have h3 : Real.exp (-(a * |s|)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha.le (abs_nonneg s)))
    calc _ ≤ (|s| * B + 1 / 2) * Real.exp (-(a * |s|)) := mul_le_mul_of_nonneg_right hN' h2
      _ = B * (|s| * Real.exp (-(a * |s|))) + 1 / 2 * Real.exp (-(a * |s|)) := by ring
      _ ≤ B * (1 / a) + 1 / 2 * 1 := by gcongr
      _ ≤ M := by simp only [M, a]; rw [mul_one_div]; linarith
  have hP : n29_Psi x c y = cexp (-fadInt x w' c) *
      ∏ j ∈ Finset.range N.toNat, n29_f x w j := by
    rw [n29_Psi, n29_T, n29_P, if_pos hN0]
  rw [hP, norm_mul, Complex.norm_prod]
  constructor
  · have hprod : ∏ j ∈ Finset.range N.toNat, ‖n29_f x w j‖ ≤ Real.exp M := by
      calc _ ≤ ∏ j ∈ Finset.range N.toNat, Real.exp (Real.exp (-(a * |s|))) := by
            apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            intro j hj
            rw [Finset.mem_range] at hj
            have h1 := hu j hj
            have h2 := Real.add_one_le_exp (Real.exp (-(a * |s|)))
            have h3 : ‖n29_f x w j‖ ≤ 1 + ‖cexp ((w - 2 * π * I * (j : ℤ) - π * I) / x)‖ := by
              rw [n29_f]; exact (norm_add_le _ _).trans (by rw [norm_one])
            linarith
        _ = Real.exp (∑ j ∈ Finset.range N.toNat, Real.exp (-(a * |s|))) :=
            (Real.exp_sum _ _).symm
        _ ≤ Real.exp M := Real.exp_le_exp.2 hsum
    rw [Real.exp_add]
    exact mul_le_mul hE1 hprod (by positivity) (Real.exp_pos _).le
  · intro hhalf
    have hprod : Real.exp (-(2 * M)) ≤ ∏ j ∈ Finset.range N.toNat, ‖n29_f x w j‖ := by
      calc Real.exp (-(2 * M)) ≤
            Real.exp (-(2 * ∑ j ∈ Finset.range N.toNat, Real.exp (-(a * |s|)))) :=
            Real.exp_le_exp.2 (by linarith)
        _ = ∏ j ∈ Finset.range N.toNat, Real.exp (-(2 * Real.exp (-(a * |s|)))) := by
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
            calc Real.exp (-(2 * Real.exp (-(a * |s|))))
                ≤ Real.exp (-(2 * ‖cexp ((w - 2 * π * I * (j : ℤ) - π * I) / x)‖)) :=
                  Real.exp_le_exp.2 (by linarith)
              _ ≤ _ := h3.trans h4
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul hE2 hprod (Real.exp_pos _).le (norm_nonneg _)

lemma n29_b_real {a : ℝ} (ha : 0 < a) : z9_b (a : ℂ) = (Real.sqrt a : ℂ) := by
  rw [z9_b, Complex.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow ha.le]; norm_num

/-- **Lemma E near a point of the positive real axis**, the half-line `s ≤ 0`: `Ψ` is bounded,
and bounded below for `s ≤ −s₀`, uniformly for `x` near `a > 0`. -/
theorem n29_bound_neg {a δ c : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδ2 : δ < π / 2) (hc : 0 < c)
    (hc1 : c < 1) (hca : c < ((a : ℂ)⁻¹).re) :
    ∃ C > 0, ∃ s₀ : ℝ, ∀ᶠ x in 𝓝 (a : ℂ), ∀ s : ℝ, s ≤ 0 →
      ‖n29_Psi x c (s * cexp (-(δ * I)))‖ ≤ C ∧
        (s ≤ -s₀ → C⁻¹ ≤ ‖n29_Psi x c (s * cexp (-(δ * I)))‖) := by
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
  set ε := γ₁ / (2 * B)
  have hB : 0 < B := by positivity
  have hε : 0 < ε := by positivity
  have hεB : ε * B ≤ γ₁ / 2 := by simp only [ε]; field_simp; rfl
  set e := cexp (-(δ * I))
  have he : e = cexp (((-δ : ℝ) : ℂ) * I) := by simp [e]
  have hcb : ContinuousAt z9_b (a : ℂ) := (n29_differentiableAt_b ha').continuousAt
  have hb0 := n29_b_real ha
  have hre0 : 0 < (z9_b (a : ℂ) * e).re := by
    rw [hb0, he, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact mul_pos hsa hcos
  have him0 : (z9_b (a : ℂ) * e).im < 0 := by
    rw [hb0, he, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact mul_pos hsa hsin
  have hγ0 : γ₁ < (e / z9_b (a : ℂ)).re := by
    rw [hb0, he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [show ((Real.cos (-δ) : ℂ) + (Real.sin (-δ) : ℂ) * I) / (sa : ℂ) =
      ((Real.cos (-δ) / sa : ℝ) : ℂ) + ((Real.sin (-δ) / sa : ℝ) : ℂ) * I by push_cast; ring]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
      Real.cos_neg, γ₁]
    rw [add_zero, div_lt_div_iff₀ (by positivity) hsa]; nlinarith
  have hB0 : ‖z9_b (a : ℂ)‖ < B := by
    rw [hb0, Complex.norm_real, Real.norm_of_nonneg hsa.le]; simp [B]
  have him1 : |((a : ℂ)⁻¹).im| < ε := by
    rw [show ((a : ℂ)⁻¹).im = 0 by simp]; simpa using hε
  have ev1 : ∀ᶠ x in 𝓝 (a : ℂ), 0 < (z9_b x * e).re :=
    ((continuous_re.continuousAt).comp (hcb.mul continuousAt_const)).eventually
      (lt_mem_nhds hre0)
  have ev2 : ∀ᶠ x in 𝓝 (a : ℂ), (z9_b x * e).im < 0 :=
    ((continuous_im.continuousAt).comp (hcb.mul continuousAt_const)).eventually
      (gt_mem_nhds him0)
  have hb0ne : z9_b (a : ℂ) ≠ 0 := n29_b_ne ha'
  have ev3 : ∀ᶠ x in 𝓝 (a : ℂ), γ₁ < (e / z9_b x).re :=
    ((continuous_re.continuousAt).comp (continuousAt_const.div hcb hb0ne)).eventually
      (lt_mem_nhds hγ0)
  have ev4 : ∀ᶠ x in 𝓝 (a : ℂ), ‖z9_b x‖ < B :=
    ((continuous_norm.continuousAt).comp hcb).eventually (gt_mem_nhds hB0)
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have ev5 : ∀ᶠ x in 𝓝 (a : ℂ), |(x⁻¹).im| < ε :=
    ((continuous_abs.continuousAt).comp ((continuous_im.continuousAt).comp
      (continuousAt_inv₀ hane))).eventually (gt_mem_nhds him1)
  have ev6 : ∀ᶠ x in 𝓝 (a : ℂ), x ∈ closedBall (a : ℂ) r₁ := closedBall_mem_nhds _ hr₁
  set A := 2 / (κ * (l - π))
  set M := B / (π * γ₁) + 1
  refine ⟨Real.exp (A + M) + Real.exp (A + 2 * M), by positivity,
    Real.log 2 / (π * γ₁), ?_⟩
  filter_upwards [ev1, ev2, ev3, ev4, ev5, ev6] with x h1 h2 h3 h4 h5 h6 s hs
  obtain ⟨hx, hcx, hden⟩ := hball x h6
  have core := n29_core (s := s) (δ := δ) hs hx hc hc1 hcx hκ hden hl h1.le h2.le hγ₁ h3.le
    h4.le h5.le hεB
  refine ⟨core.1.trans (by linarith [Real.exp_pos (A + 2 * M)]), fun hs0 ↦ ?_⟩
  have hhalf : Real.exp (-(π * γ₁ * |s|)) ≤ 1 / 2 := by
    rw [abs_of_nonpos hs]
    have : Real.log 2 ≤ π * γ₁ * -s := by
      have := mul_le_mul_of_nonneg_left (show Real.log 2 / (π * γ₁) ≤ -s by linarith)
        (show 0 ≤ π * γ₁ by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    calc Real.exp (-(π * γ₁ * -s)) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  refine le_trans ?_ (core.2 hhalf)
  rw [show -A - 2 * M = -(A + 2 * M) by ring, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_pos (A + M)])

/-! ### The kernel `1/(1 + e^{2πy/b})` -/

lemma n29_norm_one_add_exp_ge {z : ℂ} {μ : ℝ} (hμ : 0 < μ) (h : μ * |z.im| ≤ |z.re|) :
    min 1 (1 - Real.exp (-(μ * (π / 2)))) ≤ ‖1 + cexp z‖ := by
  have hpi := Real.pi_pos
  rcases lt_or_ge |z.im| (π / 2) with h1 | h1
  · refine (min_le_left _ _).trans ?_
    have hcos : 0 ≤ Real.cos z.im :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [neg_abs_le z.im], by linarith [le_abs_self z.im]⟩
    have : (1 + cexp z).re = 1 + Real.exp z.re * Real.cos z.im := by
      simp [Complex.exp_re]
    calc (1 : ℝ) ≤ (1 + cexp z).re := by rw [this]; nlinarith [Real.exp_pos z.re]
      _ ≤ ‖1 + cexp z‖ := re_le_norm _
  · refine (min_le_right _ _).trans ?_
    have h2 : μ * (π / 2) ≤ |z.re| := (mul_le_mul_of_nonneg_left h1 hμ.le).trans h
    have h3 : |1 - Real.exp z.re| ≤ ‖1 + cexp z‖ := by
      have := abs_norm_sub_norm_le (1 : ℂ) (-cexp z)
      rw [norm_one, norm_neg, Complex.norm_exp, sub_neg_eq_add] at this
      exact this
    refine le_trans ?_ h3
    rcases le_or_gt 0 z.re with h4 | h4
    · rw [abs_of_nonneg h4] at h2
      have h5 : Real.exp (μ * (π / 2)) ≤ Real.exp z.re := Real.exp_le_exp.2 h2
      have h6 : 1 ≤ Real.exp (μ * (π / 2)) := Real.one_le_exp (by positivity)
      have h7 : Real.exp (-(μ * (π / 2))) * Real.exp (μ * (π / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      rw [abs_of_nonpos (by linarith)]
      nlinarith [Real.exp_pos (-(μ * (π / 2)))]
    · rw [abs_of_neg h4] at h2
      have h5 : Real.exp z.re ≤ Real.exp (-(μ * (π / 2))) := Real.exp_le_exp.2 (by linarith)
      have h6 : Real.exp z.re < 1 := Real.exp_lt_one_iff.2 h4
      rw [abs_of_pos (by linarith)]
      linarith

/-- The kernel `1/(1 + e^{2πy/b})` is bounded on the line `y = s·e^{−iδ}`, uniformly for `x`
near `a > 0`. -/
theorem n29_kernel_bound {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδ2 : δ < π / 2) :
    ∃ K > 0, ∀ᶠ x in 𝓝 (a : ℂ), ∀ s : ℝ,
      K⁻¹ ≤ ‖1 + cexp (2 * π * (s * cexp (-(δ * I))) / z9_b x)‖ := by
  have hpi := Real.pi_pos
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  set sa := Real.sqrt a
  have hsa : 0 < sa := Real.sqrt_pos.2 ha
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ2⟩
  set γ₁ := Real.cos δ / (2 * sa)
  have hγ₁ : 0 < γ₁ := by positivity
  set e := cexp (-(δ * I))
  have he : e = cexp (((-δ : ℝ) : ℂ) * I) := by simp [e]
  have hne : ‖e‖ = 1 := by rw [he, norm_exp_ofReal_mul_I]
  have hcb : ContinuousAt z9_b (a : ℂ) := (n29_differentiableAt_b ha').continuousAt
  have hb0 := n29_b_real ha
  have hb0ne : z9_b (a : ℂ) ≠ 0 := n29_b_ne ha'
  have hγ0 : γ₁ < (e / z9_b (a : ℂ)).re := by
    rw [hb0, he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [show ((Real.cos (-δ) : ℂ) + (Real.sin (-δ) : ℂ) * I) / (sa : ℂ) =
      ((Real.cos (-δ) / sa : ℝ) : ℂ) + ((Real.sin (-δ) / sa : ℝ) : ℂ) * I by push_cast; ring]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
      Real.cos_neg, γ₁]
    rw [add_zero, div_lt_div_iff₀ (by positivity) hsa]; nlinarith
  have hn0 : sa / 2 < ‖z9_b (a : ℂ)‖ := by
    rw [hb0, Complex.norm_real, Real.norm_of_nonneg hsa.le]; linarith
  have ev3 : ∀ᶠ x in 𝓝 (a : ℂ), γ₁ < (e / z9_b x).re :=
    ((continuous_re.continuousAt).comp (continuousAt_const.div hcb hb0ne)).eventually
      (lt_mem_nhds hγ0)
  have ev4 : ∀ᶠ x in 𝓝 (a : ℂ), sa / 2 < ‖z9_b x‖ :=
    ((continuous_norm.continuousAt).comp hcb).eventually (lt_mem_nhds hn0)
  set μ := γ₁ * (sa / 2)
  have hμ : 0 < μ := by positivity
  set m := min 1 (1 - Real.exp (-(μ * (π / 2))))
  have hm : 0 < m := lt_min one_pos (by
    have : Real.exp (-(μ * (π / 2))) < 1 := Real.exp_lt_one_iff.2 (by
      have : 0 < μ * (π / 2) := by positivity
      linarith)
    linarith)
  refine ⟨m⁻¹, inv_pos.2 hm, ?_⟩
  filter_upwards [ev3, ev4] with x h3 h4 s
  have hb : z9_b x ≠ 0 := fun h ↦ by rw [h, norm_zero] at h4; linarith
  set z := 2 * π * (s * e) / z9_b x
  have hz : z = ((2 * π * s : ℝ) : ℂ) * (e / z9_b x) := by simp only [z]; push_cast; ring
  have hre : z.re = 2 * π * s * (e / z9_b x).re := by rw [hz, re_ofReal_mul]
  have him : z.im = 2 * π * s * (e / z9_b x).im := by rw [hz, im_ofReal_mul]
  have himb : |(e / z9_b x).im| ≤ 2 / sa := by
    refine (abs_im_le_norm _).trans ?_
    rw [norm_div, hne, div_le_div_iff₀ (by linarith) hsa]; linarith
  have hkey : μ * |z.im| ≤ |z.re| := by
    rw [hre, him, abs_mul (2 * π * s), abs_mul (2 * π * s),
      abs_of_pos (show (0 : ℝ) < (e / z9_b x).re by linarith)]
    have h0 : 0 ≤ |2 * π * s| := abs_nonneg _
    have : μ * |(e / z9_b x).im| ≤ (e / z9_b x).re := by
      calc μ * |(e / z9_b x).im| ≤ μ * (2 / sa) := mul_le_mul_of_nonneg_left himb hμ.le
        _ = γ₁ := by simp only [μ]; field_simp
        _ ≤ _ := h3.le
    nlinarith
  rw [inv_inv]
  exact n29_norm_one_add_exp_ge hμ hkey

end MockTheta.N29
