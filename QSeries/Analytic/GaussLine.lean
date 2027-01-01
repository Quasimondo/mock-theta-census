module

public import QSeries.Analytic.ParamHolo
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# Holomorphy of Gaussian line integrals with parameters

Along a line `y = y₀ + r·e^{−iδ}`, `0 < δ < π/2`, the factor `e^{−πiy² + 2πuy}` decays like
`e^{−π·sin(2δ)·r²}`:

* `gaussLine_norm_le`: `‖e^{−πiy² + 2πuy}‖ ≤ exp(π‖y₀‖² + 2π‖u‖‖y₀‖ + (2π‖y₀‖ + 2π‖u‖)|r|
  − π·sin(2δ)·r²)`;
* `differentiableOn_integral_gaussLine`: if `A(p, r)` is a.e. strongly measurable in `r`,
  holomorphic in the parameter `p ∈ V` (an open subset of a finite-dimensional complex space) and
  bounded by `C·e^{K|r|}`, then `(p, u) ↦ ∫ e^{−πiy² + 2πuy}·A(p, r) dr` is holomorphic on
  `V × ℂ`, and the integrand is integrable.
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

lemma norm_cexp_neg_mul_I (δ : ℝ) : ‖cexp (-(δ * I))‖ = 1 := by
  rw [show -((δ : ℂ) * I) = ((-δ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

/-- `Im(y²) ≤ ‖y₀‖² + 2‖y₀‖|r| − sin(2δ)·r²` on the line `y = y₀ + r·e^{−iδ}`. -/
lemma gaussLine_im_sq_le (y₀ : ℂ) (δ r : ℝ) :
    ((y₀ + r * cexp (-(δ * I))) ^ 2).im ≤
      ‖y₀‖ ^ 2 + 2 * ‖y₀‖ * |r| - Real.sin (2 * δ) * r ^ 2 := by
  have he2 : cexp (-(δ * I)) ^ 2 = cexp (((-(2 * δ)) : ℝ) * I) := by
    rw [← Complex.exp_nat_mul]; push_cast; ring_nf
  have e : (y₀ + r * cexp (-(δ * I))) ^ 2 =
      y₀ ^ 2 + ((2 * r : ℝ) : ℂ) * (y₀ * cexp (-(δ * I))) +
        ((r ^ 2 : ℝ) : ℂ) * cexp (((-(2 * δ)) : ℝ) * I) := by
    rw [← he2]; push_cast; ring
  have h1 : (y₀ ^ 2).im ≤ ‖y₀‖ ^ 2 := by
    have := abs_im_le_norm (y₀ ^ 2); rw [norm_pow] at this
    linarith [le_abs_self (y₀ ^ 2).im]
  have h2 : (y₀ * cexp (-(δ * I))).im ≤ ‖y₀‖ := by
    have := abs_im_le_norm (y₀ * cexp (-(δ * I)))
    rw [norm_mul, norm_cexp_neg_mul_I, mul_one] at this
    linarith [le_abs_self (y₀ * cexp (-(δ * I))).im]
  have h2' : -‖y₀‖ ≤ (y₀ * cexp (-(δ * I))).im := by
    have := abs_im_le_norm (y₀ * cexp (-(δ * I)))
    rw [norm_mul, norm_cexp_neg_mul_I, mul_one] at this
    linarith [neg_abs_le (y₀ * cexp (-(δ * I))).im]
  have h3 : (cexp (((-(2 * δ)) : ℝ) * I)).im = -Real.sin (2 * δ) := by
    rw [exp_ofReal_mul_I_im, Real.sin_neg]
  rw [e, add_im, add_im, im_ofReal_mul, im_ofReal_mul, h3]
  have h4 : 2 * r * (y₀ * cexp (-(δ * I))).im ≤ 2 * ‖y₀‖ * |r| := by
    rcases le_or_gt 0 r with hr | hr
    · rw [abs_of_nonneg hr]; nlinarith
    · rw [abs_of_neg hr]; nlinarith
  nlinarith

/-- The Gaussian factor on the line `y = y₀ + r·e^{−iδ}`. -/
lemma gaussLine_norm_le (y₀ u : ℂ) (δ r : ℝ) :
    ‖cexp (-(π * I * (y₀ + r * cexp (-(δ * I))) ^ 2) + 2 * π * u * (y₀ + r * cexp (-(δ * I))))‖
      ≤ Real.exp (π * ‖y₀‖ ^ 2 + 2 * π * ‖u‖ * ‖y₀‖ + (2 * π * ‖y₀‖ + 2 * π * ‖u‖) * |r| -
        π * Real.sin (2 * δ) * r ^ 2) := by
  have hpi := Real.pi_pos
  set y := y₀ + r * cexp (-(δ * I))
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have hre1 : (-(π * I * y ^ 2)).re = π * (y ^ 2).im := by
    simp only [neg_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hy : ‖y‖ ≤ ‖y₀‖ + |r| := by
    calc ‖y‖ ≤ ‖y₀‖ + ‖(r : ℂ) * cexp (-(δ * I))‖ := norm_add_le _ _
      _ = ‖y₀‖ + |r| := by rw [norm_mul, norm_cexp_neg_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
  have hre2 : (2 * π * u * y).re ≤ 2 * π * ‖u‖ * (‖y₀‖ + |r|) := by
    have h := re_le_norm (2 * π * u * y)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg hpi.le] at h
    have : 2 * π * ‖u‖ * ‖y‖ ≤ 2 * π * ‖u‖ * (‖y₀‖ + |r|) := by gcongr
    linarith
  rw [add_re, hre1]
  have := gaussLine_im_sq_le y₀ δ r
  nlinarith

lemma quad_abs_le {b L t : ℝ} (hb : 0 < b) :
    -(b * t ^ 2) + L * |t| ≤ -(b / 2 * t ^ 2) + L ^ 2 / (2 * b) := by
  have h : 0 ≤ (b * |t| - L) ^ 2 / (2 * b) := by positivity
  have e : (b * |t| - L) ^ 2 / (2 * b) = b / 2 * t ^ 2 - L * |t| + L ^ 2 / (2 * b) := by
    field_simp; rw [← sq_abs t]; ring
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The dominating function of the Gaussian line integrand. -/
lemma gaussLine_dom {y₀ u : ℂ} {δ r C K : ℝ} (hC : 0 ≤ C) {a : ℂ}
    (hA : ‖a‖ ≤ C * Real.exp (K * |r|)) {N : ℝ} (hu : ‖u‖ ≤ N) (hs : 0 < Real.sin (2 * δ)) :
    ‖cexp (-(π * I * (y₀ + r * cexp (-(δ * I))) ^ 2) + 2 * π * u * (y₀ + r * cexp (-(δ * I)))) *
        a‖ ≤
      C * Real.exp (π * ‖y₀‖ ^ 2 + 2 * π * N * ‖y₀‖ +
          (2 * π * ‖y₀‖ + 2 * π * N + |K|) ^ 2 / (2 * (π * Real.sin (2 * δ)))) *
        Real.exp (-(π * Real.sin (2 * δ) / 2) * r ^ 2) := by
  have hpi := Real.pi_pos
  have hb : 0 < π * Real.sin (2 * δ) := mul_pos hpi hs
  rw [norm_mul]
  have hG := gaussLine_norm_le y₀ u δ r
  set L := 2 * π * ‖y₀‖ + 2 * π * N + |K|
  have hq := quad_abs_le (b := π * Real.sin (2 * δ)) (L := L) (t := r) hb
  have hN0 : 0 ≤ N := (norm_nonneg u).trans hu
  have hK : K * |r| ≤ |K| * |r| := mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg r)
  have hy0 : 0 ≤ ‖y₀‖ := norm_nonneg _
  have h1 : 2 * π * ‖u‖ * ‖y₀‖ ≤ 2 * π * N * ‖y₀‖ := by gcongr
  have h2 : (2 * π * ‖y₀‖ + 2 * π * ‖u‖) * |r| ≤ (2 * π * ‖y₀‖ + 2 * π * N) * |r| := by
    gcongr
  calc _ ≤ Real.exp (π * ‖y₀‖ ^ 2 + 2 * π * ‖u‖ * ‖y₀‖ +
          (2 * π * ‖y₀‖ + 2 * π * ‖u‖) * |r| - π * Real.sin (2 * δ) * r ^ 2) *
        (C * Real.exp (K * |r|)) := by gcongr
    _ = C * Real.exp (π * ‖y₀‖ ^ 2 + 2 * π * ‖u‖ * ‖y₀‖ +
          (2 * π * ‖y₀‖ + 2 * π * ‖u‖) * |r| - π * Real.sin (2 * δ) * r ^ 2 + K * |r|) := by
        rw [Real.exp_add]; ring
    _ ≤ C * Real.exp (π * ‖y₀‖ ^ 2 + 2 * π * N * ‖y₀‖ +
          L ^ 2 / (2 * (π * Real.sin (2 * δ))) + -(π * Real.sin (2 * δ) / 2) * r ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
        simp only [L] at hq ⊢
        nlinarith
    _ = _ := by rw [Real.exp_add]; ring

/-- **Holomorphy of a Gaussian line integral**: along `y = y₀ + r·e^{−iδ}`, `0 < δ < π/2`, if
`A(p, r)` is a.e. strongly measurable in `r`, holomorphic in `p` on the open set `V` and
`‖A(p, r)‖ ≤ C·e^{K|r|}`, then `(p, u) ↦ ∫ e^{−πiy² + 2πuy}·A(p, r) dr` is holomorphic on
`V × ℂ`. -/
theorem differentiableOn_integral_gaussLine {V : Set E} (hV : IsOpen V) {A : E → ℝ → ℂ}
    {y₀ : ℂ} {δ C K : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2)
    (hmeas : ∀ p ∈ V, AEStronglyMeasurable (A p) volume)
    (hdiff : ∀ r, ∀ p ∈ V, DifferentiableAt ℂ (fun p' ↦ A p' r) p)
    (hbd : ∀ p ∈ V, ∀ r, ‖A p r‖ ≤ C * Real.exp (K * |r|)) :
    DifferentiableOn ℂ (fun q : E × ℂ ↦ ∫ r : ℝ, cexp (-(π * I * (y₀ + r * cexp (-(δ * I))) ^ 2) +
      2 * π * q.2 * (y₀ + r * cexp (-(δ * I)))) * A q.1 r) (V ×ˢ univ) := by
  have hs : 0 < Real.sin (2 * δ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set e := cexp (-(δ * I))
  refine differentiableOn_integral_of_locally_bounded (hV.prod isOpen_univ) ?_ ?_ ?_
  · rintro ⟨p, u⟩ ⟨hp, -⟩
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul (hmeas p hp)
  · intro r
    rintro ⟨p, u⟩ ⟨hp, -⟩
    have hA := (hdiff r p hp).comp (p, u) (f := fun q : E × ℂ ↦ q.1) differentiableAt_fst
    exact ((by fun_prop : DifferentiableAt ℂ (fun q : E × ℂ ↦ cexp (-(π * I * (y₀ + r * e) ^ 2) +
      2 * π * q.2 * (y₀ + r * e))) (p, u)).mul hA).differentiableWithinAt
  · rintro ⟨p, u⟩ ⟨hp, -⟩
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV p hp
    have hC : 0 ≤ C := by
      have := (norm_nonneg _).trans (hbd p hp 0)
      simpa using this
    refine ⟨min ε 1, lt_min hε one_pos, fun r ↦ C * Real.exp (π * ‖y₀‖ ^ 2 +
      2 * π * (‖u‖ + 1) * ‖y₀‖ + (2 * π * ‖y₀‖ + 2 * π * (‖u‖ + 1) + |K|) ^ 2 /
        (2 * (π * Real.sin (2 * δ)))) * Real.exp (-(π * Real.sin (2 * δ) / 2) * r ^ 2), ?_, ?_⟩
    · exact (integrable_exp_neg_mul_sq (by have := Real.pi_pos; positivity)).const_mul _
    · rintro ⟨p', u'⟩ hy r
      rw [mem_ball, Prod.dist_eq, max_lt_iff] at hy
      have hp' : p' ∈ V := hεV (mem_ball.2 (lt_of_lt_of_le hy.1 (min_le_left _ _)))
      have hu' : ‖u'‖ ≤ ‖u‖ + 1 := by
        have h1 : dist u' u < 1 := lt_of_lt_of_le hy.2 (min_le_right _ _)
        have := norm_le_norm_add_norm_sub' u' u
        rw [← dist_eq_norm] at this
        linarith
      exact gaussLine_dom hC (hbd p' hp' r) hu' hs

/-- The integrand of `differentiableOn_integral_gaussLine` is integrable. -/
theorem integrable_gaussLine {A : ℝ → ℂ} {y₀ u : ℂ} {δ C K : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2)
    (hmeas : AEStronglyMeasurable A volume) (hbd : ∀ r, ‖A r‖ ≤ C * Real.exp (K * |r|)) :
    Integrable (fun r : ℝ ↦ cexp (-(π * I * (y₀ + r * cexp (-(δ * I))) ^ 2) +
      2 * π * u * (y₀ + r * cexp (-(δ * I)))) * A r) := by
  have hs : 0 < Real.sin (2 * δ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hbd 0)
    simpa using this
  have hb : 0 < π * Real.sin (2 * δ) / 2 := by have := Real.pi_pos; positivity
  refine Integrable.mono' ((integrable_exp_neg_mul_sq hb).const_mul
    (C * Real.exp (π * ‖y₀‖ ^ 2 + 2 * π * ‖u‖ * ‖y₀‖ + (2 * π * ‖y₀‖ + 2 * π * ‖u‖ + |K|) ^ 2 /
      (2 * (π * Real.sin (2 * δ)))))) ?_ (Eventually.of_forall fun r ↦
        gaussLine_dom hC (hbd r) le_rfl hs)
  exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hmeas

end QSeries.Analytic
