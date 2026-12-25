module

public import QSeries.Borel.Line
public import QSeries.Borel.Basic
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic

/-!
# Inverse Laplace transforms on vertical lines, via Fourier inversion

With `lineInt G t a = ∫_ℝ e^{t(a+iy)} G(a+iy) dy` (`QSeries.Borel.Line`):

* `fourierInv_line`: the inverse Fourier transform of `ξ ↦ G(a + 2πiξ)` at `u` is
  `(2π)⁻¹·e^{−au}·lineInt G u a`;
* `LineDecay.laplace_lineInt`: **Laplace representation of functions with `|w|⁻²` decay**. If
  `G` is holomorphic on `Re w > b ≥ 0` with `‖G(w)‖ ≤ C/‖w‖²` there, then for `Re s > b` and any
  `a > b`, `G(s) = ∫₀^∞ e^{−st} g(t) dt` (absolutely convergent) with
  `g(t) = (2π)⁻¹·lineInt G t a`. The proof applies Fourier inversion to `ξ ↦ G(Re s + 2πiξ)`,
  whose inverse Fourier transform `e^{−t·Re s}g(t)` vanishes for `t ≤ 0`
  (`LineDecay.lineInt_eq_zero`) and decays exponentially for `t > 0` (move the line to the left);
* `lineInt_inv_sq`: **the inverse Laplace transform of `1/w²`**: `lineInt (w ↦ w⁻²) t a = 2πt`
  for `a > 0`, `t ≥ 0` (Fourier inversion of `t ↦ e^{−at}·max(t, 0)`).
-/

@[expose] public section

open Complex Set Filter MeasureTheory Topology FourierTransform
open scoped Real

noncomputable section

namespace QSeries.Borel

lemma fourierInv_line (G : ℂ → ℂ) (a u : ℝ) :
    𝓕⁻ (fun ξ : ℝ => G (a + ((2 * π * ξ : ℝ) : ℂ) * I)) u =
      (2 * π : ℂ)⁻¹ * cexp (-(a * u)) * lineInt G u a := by
  rw [Real.fourierInv_eq']
  have h := Measure.integral_comp_mul_left
    (fun y : ℝ => cexp (y * u * I) * G (a + y * I)) (2 * π)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul] at *
  have e1 : ∀ v : ℝ, cexp (↑(2 * π * (u * v)) * I) * G (↑a + ↑(2 * π * v) * I) =
      cexp (↑(2 * π * v) * ↑u * I) * G (↑a + ↑(2 * π * v) * I) := by
    intro v; congr 2; push_cast; ring
  simp_rw [e1, h, lineInt]
  have e2 : ∀ y : ℝ, cexp (↑u * (↑a + ↑y * I)) * G (↑a + ↑y * I) =
      cexp (↑u * ↑a) * (cexp (↑y * ↑u * I) * G (↑a + ↑y * I)) := by
    intro y; rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  simp_rw [e2]
  rw [integral_const_mul, abs_of_pos (by positivity), ← mul_assoc, Complex.real_smul]
  have : cexp (-(↑a * ↑u)) * cexp (↑u * ↑a) = 1 := by
    rw [← Complex.exp_add]; ring_nf; simp
  push_cast
  linear_combination (-(2 * ↑π)⁻¹ * ∫ (y : ℝ), cexp (↑y * ↑u * I) * G (↑a + ↑y * I)) * this

lemma continuous_fourier_of_integrable {φ : ℝ → ℂ} (hφ : Integrable φ) : Continuous (𝓕 φ) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hφ

lemma fourier_eq_fourierInv_neg (φ : ℝ → ℂ) (u : ℝ) : 𝓕 φ u = 𝓕⁻ φ (-u) := by
  rw [Real.fourierInv_eq_fourier_neg, neg_neg]

namespace LineDecay

variable {G : ℂ → ℂ} {b C : ℝ}

lemma integrable_G_line (hG : LineDecay G b C) (hb : 0 ≤ b) {a : ℝ} (ha : b < a) :
    Integrable fun y : ℝ => G (a + y * I) :=
  integrable_of_le_inv_sq (by linarith : a ≠ 0) (hG.continuous_line ha).aestronglyMeasurable
    (hG.bound_line hb ha)

/-- **Laplace representation**: `G(s) = ∫₀^∞ e^{−st} g(t) dt` with
`g(t) = (2π)⁻¹ lineInt G t a`. -/
theorem laplace_lineInt (hG : LineDecay G b C) (hb : 0 ≤ b) {s : ℂ} (hs : b < s.re) {a : ℝ}
    (ha : b < a) :
    IntegrableOn (fun t : ℝ => cexp (-(s * t)) * ((2 * π : ℂ)⁻¹ * lineInt G t a)) (Ioi 0) ∧
      G s = ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * ((2 * π : ℂ)⁻¹ * lineInt G t a) := by
  set a₁ := s.re with ha₁
  have hline : ∀ t : ℝ, lineInt G t a = lineInt G t a₁ := fun t => hG.lineInt_eq hb t ha hs
  simp_rw [hline]
  set a₂ := (b + a₁) / 2 with ha₂
  have hba₂ : b < a₂ := by rw [ha₂]; linarith
  have ha₂₁ : a₂ < a₁ := by rw [ha₂]; linarith
  have ha₂p : 0 < a₂ := by linarith
  have hC := hG.C_nonneg
  set φ : ℝ → ℂ := fun ξ => G (a₁ + ((2 * π * ξ : ℝ) : ℂ) * I) with hφ
  have hφc : Continuous φ := (hG.continuous_line hs).comp (continuous_const.mul continuous_id)
  have hφi : Integrable φ := (hG.integrable_G_line hb hs).comp_mul_left' (by positivity)
  set ψ : ℝ → ℂ := 𝓕⁻ φ with hψ
  have hψf : ∀ u, ψ u = (2 * π : ℂ)⁻¹ * cexp (-(a₁ * u)) * lineInt G u a₁ :=
    fun u => fourierInv_line G a₁ u
  have hψ0 : ∀ u : ℝ, u ≤ 0 → ψ u = 0 := by
    intro u hu; rw [hψf, hG.lineInt_eq_zero hb hu hs, mul_zero]
  have hψb : ∀ u : ℝ, ‖ψ u‖ ≤ (C / (2 * a₂)) * Real.exp (-(a₁ - a₂) * u) := by
    intro u
    rcases le_or_gt u 0 with hu | hu
    · rw [hψ0 u hu, norm_zero]; positivity
    rw [hψf, hG.lineInt_eq hb u hs hba₂, norm_mul, norm_mul]
    have h1 : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
      rw [norm_inv]; congr 1; rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h2 : ‖cexp (-(↑a₁ * ↑u))‖ = Real.exp (-(a₁ * u)) := by
      rw [Complex.norm_exp]; congr 1; simp
    rw [h1, h2]
    have h3 := hG.norm_lineInt_le hb hba₂ u
    calc (2 * π)⁻¹ * Real.exp (-(a₁ * u)) * ‖lineInt G u a₂‖
        ≤ (2 * π)⁻¹ * Real.exp (-(a₁ * u)) * (Real.exp (u * a₂) * C * π / a₂) := by
          gcongr
      _ = (C / (2 * a₂)) * (Real.exp (-(a₁ * u)) * Real.exp (u * a₂)) := by
          field_simp
      _ = (C / (2 * a₂)) * Real.exp (-(a₁ - a₂) * u) := by
          rw [← Real.exp_add]; ring_nf
  have hψc : Continuous ψ := by
    have : ψ = fun u => 𝓕 φ (-u) := by
      funext u; rw [fourier_eq_fourierInv_neg, neg_neg]
    rw [this]; exact (continuous_fourier_of_integrable hφi).comp continuous_neg
  have hψi : Integrable ψ := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    constructor
    · exact (integrableOn_zero).congr_fun (fun u hu => (hψ0 u hu).symm) measurableSet_Iic
    · refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (by linarith : 0 < a₁ - a₂)).const_mul
        (C / (2 * a₂))) hψc.aestronglyMeasurable.restrict ?_
      exact Eventually.of_forall fun u => hψb u
  have hFi : Integrable (𝓕 φ) := by
    have : 𝓕 φ = fun u => ψ (-u) := funext fun u => fourier_eq_fourierInv_neg φ u
    rw [this]; exact hψi.comp_neg
  have hinv := hφc.fourier_fourierInv_eq hφi hFi
  set ξ₀ : ℝ := s.im / (2 * π) with hξ₀
  have hφξ : φ ξ₀ = G s := by
    simp only [hφ, hξ₀]
    congr 1
    rw [show 2 * π * (s.im / (2 * π)) = s.im by field_simp]
    exact Complex.re_add_im s
  have hval := congrFun hinv ξ₀
  rw [hφξ, Real.fourier_real_eq_integral_exp_smul] at hval
  have hint : ∀ u : ℝ, u ∈ Ioi (0 : ℝ) →
      cexp (↑(-2 * π * u * ξ₀) * I) • ψ u =
        cexp (-(s * u)) * ((2 * π : ℂ)⁻¹ * lineInt G u a₁) := by
    intro u _
    rw [hψf, smul_eq_mul]
    have : cexp (↑(-2 * π * u * ξ₀) * I) * cexp (-(↑a₁ * ↑u)) = cexp (-(s * u)) := by
      rw [← Complex.exp_add]; congr 1
      conv_rhs => rw [← Complex.re_add_im s]
      rw [hξ₀]; push_cast; field_simp; ring
    linear_combination ((2 * π : ℂ)⁻¹ * lineInt G u a₁) * this
  have hfull : Integrable fun u : ℝ => cexp (↑(-2 * π * u * ξ₀) * I) • ψ u := by
    refine hψi.norm.mono' ?_ (Eventually.of_forall fun u => ?_)
    · exact ((by fun_prop : Continuous fun u : ℝ => cexp (↑(-2 * π * u * ξ₀) * I)).smul
        hψc).aestronglyMeasurable
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  constructor
  · exact (hfull.integrableOn (s := Ioi 0)).congr_fun hint measurableSet_Ioi
  · rw [← hval, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))]
    · exact setIntegral_congr_fun measurableSet_Ioi hint
    · intro u hu
      change _ • ψ u = 0
      rw [hψ0 u (not_lt.1 hu), smul_zero]

end LineDecay

lemma lineDecay_inv_sq : LineDecay (fun w : ℂ => (w ^ 2)⁻¹) 0 1 := by
  refine ⟨fun w hw => ?_, fun w _ => ?_⟩
  · have hw' : 0 < w.re := hw
    have : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw'; exact lt_irrefl _ hw'
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (w ^ 2)⁻¹) w :=
      by fun_prop (disch := exact pow_ne_zero 2 this)
    exact h2.differentiableWithinAt
  · exact le_of_eq (by rw [norm_inv, norm_pow, one_div])

/-- **Inverse Laplace transform of `1/w²`**: `∫ e^{t(a+iy)}(a+iy)⁻² dy = 2πt` for `t ≥ 0`. -/
theorem lineInt_inv_sq {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) :
    lineInt (fun w : ℂ => (w ^ 2)⁻¹) t a = 2 * π * t := by
  set ψ : ℝ → ℂ := fun u => cexp (-(a * u)) * ((max u 0 : ℝ) : ℂ) with hψ
  have hψc : Continuous ψ := by fun_prop
  have hψI : ∀ u : ℝ, u ≤ 0 → ψ u = 0 := by
    intro u hu; simp [hψ, max_eq_right hu]
  have hψO : ∀ u : ℝ, u ∈ Ioi (0 : ℝ) → ψ u = cexp (-((a : ℂ) * u)) * (u : ℂ) ^ 1 := by
    intro u hu; simp [hψ, max_eq_left (le_of_lt (mem_Ioi.1 hu))]
  have hψi : Integrable ψ := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    constructor
    · exact (integrableOn_zero).congr_fun (fun u hu => (hψI u hu).symm) measurableSet_Iic
    · exact (integrableOn_exp_mul_pow (s := (a : ℂ)) (by simpa using ha) 1).congr_fun
        (fun u hu => (hψO u hu).symm) measurableSet_Ioi
  have hF : 𝓕 ψ = fun ξ : ℝ => ((a + ((2 * π * ξ : ℝ) : ℂ) * I) ^ 2)⁻¹ := by
    funext ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hs : 0 < ((a : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I).re := by simpa using ha
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))]
    · rw [setIntegral_congr_fun measurableSet_Ioi (g := fun u : ℝ =>
          cexp (-(((a : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) * u)) * (u : ℂ) ^ 1)]
      · rw [integral_exp_mul_pow hs 1]; simp
      · intro u hu
        dsimp only
        rw [hψO u hu, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
    · intro u hu; rw [hψI u (not_lt.1 hu), smul_zero]
  have hFi : Integrable (𝓕 ψ) := by
    rw [hF]
    exact (lineDecay_inv_sq.integrable_G_line le_rfl ha).comp_mul_left' (by positivity)
  have hinv := congrFun (hψc.fourierInv_fourier_eq hψi hFi) t
  rw [hF] at hinv
  have h2 := fourierInv_line (fun w : ℂ => (w ^ 2)⁻¹) a t
  rw [h2] at hinv
  simp only [hψ, max_eq_left ht] at hinv
  have h1 : cexp (-(↑a * ↑t)) ≠ 0 := Complex.exp_ne_zero _
  have hπ : (2 * π : ℂ) ≠ 0 := by
    have := Real.pi_pos; exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have hππ : (2 * π : ℂ) * (2 * π : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hπ
  have key : cexp (-(↑a * ↑t)) * (lineInt (fun w : ℂ => (w ^ 2)⁻¹) t a - 2 * π * t) = 0 := by
    linear_combination (2 * π : ℂ) * hinv - cexp (-(↑a * ↑t)) *
      lineInt (fun w : ℂ => (w ^ 2)⁻¹) t a * hππ
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h h1
  · exact sub_eq_zero.1 h

end QSeries.Borel
