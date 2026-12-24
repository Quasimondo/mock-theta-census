module

public import MockTheta.N60DP199
public import QSeries.Analytic.SlitPrimitive
import Mathlib.Tactic

/-!
# v192 Lemma P199 (a) for general contours

`(1/2πi)∫_H e^{A/τ+nτ}τ^{j−1/2}dτ = 𝔅^{½}_j(A, n)` for every contour `H` made of the ray
`Im τ = −a` from `−∞` to `x₁ − ia`, any path in the slit plane `ℂ ∖ (−∞, 0]` from `x₁ − ia` to
`x₂ + ib` that is continuous and differentiable off a countable set (a piecewise `C¹` path, with
the integral over it absolutely convergent), and the ray `Im τ = b` from `x₂ + ib` back to `−∞`
(`a, b > 0`, `x₁, x₂` arbitrary) (`n65d_p199_a_gen`).

Proof: the integrand has the primitive `Φ(log τ)` on the slit plane, `Φ` a primitive of the entire
function `e^{Ae^{−w}+ne^w}e^{(j+1/2)w}` (`QSeries.Analytic.exists_slit_primitive`); so the
integral over the middle path and over the pieces that turn the contour into the three-piece
contour of `n60d_p199_a` (with vertical part at `Re τ = max(x₁, x₂, 1)`) are differences of
values of the primitive.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory QSeries.Analytic MockTheta.N60
open scoped Interval

noncomputable section

namespace MockTheta.N65

/-- A primitive of `e^{A/τ+nτ}τ^{j−1/2}` on the slit plane. -/
lemma n65d_g_prim (A : ℂ) (n : ℝ) (j : ℕ) :
    ∃ F : ℂ → ℂ, ∀ z ∈ slitPlane, HasDerivAt F (n60d_g A n j z) z := by
  refine exists_slit_primitive (G := fun w ↦ cexp (A * cexp (-w) + n * cexp w) *
    cexp (((j : ℂ) + 1 / 2) * w)) (by fun_prop) fun z hz ↦ ?_
  have h0 := slitPlane_ne_zero hz
  simp only [n60d_g]
  rw [Complex.exp_neg, exp_log h0, show ((j : ℂ) + 1 / 2) * Complex.log z =
    Complex.log z * (((j : ℂ) - 1 / 2) + 1) by ring, ← cpow_def_of_ne_zero h0,
    cpow_add _ _ h0, cpow_one, div_eq_mul_inv]
  ring

/-- The integrand is integrable on the rays `Im τ = w.im ≠ 0` towards `−∞`. -/
lemma n65d_ray_int (A : ℂ) {n : ℝ} (hn : 0 < n) (j : ℕ) {w : ℂ} (hw : w.im ≠ 0) (c : ℝ) :
    IntegrableOn (fun x : ℝ ↦ n60d_g A n j (x + w)) (Iic c) := by
  simp_rw [n60d_g_eq]
  have hτ : ∀ x : ℝ, (x : ℂ) + w ≠ 0 := fun x h ↦ by
    have := congrArg Complex.im h
    simp only [add_im, ofReal_im, zero_add, zero_im] at this
    exact hw this
  refine (integrableOn_hankelInt_ray hn (1 / 2 - j) hw c).bdd_mul (c := Real.exp (‖A‖ / |w.im|))
    ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    exact Complex.continuous_exp.comp (continuous_const.div (by fun_prop) hτ)
  · refine ae_of_all _ fun x ↦ ?_
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_div]
    have him : |w.im| ≤ ‖(x : ℂ) + w‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + w); simpa using this
    exact div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr hw) him

/-- **Lemma P199 (a)** for general contours: the ray `Im τ = −a` from `−∞` to `x₁ − ia`, a path
`z` in the slit plane from `x₁ − ia` to `x₂ + ib` (continuous, differentiable off a countable
set, the integral over it convergent), and the ray `Im τ = b` back to `−∞`:
`(1/2πi)∫_H e^{A/τ+nτ}τ^{j−1/2}dτ = 𝔅^{½}_j(A, n)`. -/
theorem n65d_p199_a_gen (A : ℂ) {n a b x₁ x₂ s₀ s₁ : ℝ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (j : ℕ) {z z' : ℝ → ℂ} (hzc : ContinuousOn z [[s₀, s₁]]) {C : Set ℝ} (hC : C.Countable)
    (hz : ∀ s ∈ Ioo (min s₀ s₁) (max s₀ s₁) \ C, HasDerivAt z (z' s) s)
    (hzs : ∀ s ∈ [[s₀, s₁]], z s ∈ slitPlane) (h0 : z s₀ = x₁ - a * I) (h1 : z s₁ = x₂ + b * I)
    (hi : IntervalIntegrable (fun s ↦ n60d_g A n j (z s) * z' s) volume s₀ s₁) :
    (2 * π * I)⁻¹ * ((∫ x in Iic x₁, n60d_g A n j (x - a * I)) +
      (∫ s in s₀..s₁, n60d_g A n j (z s) * z' s) - ∫ x in Iic x₂, n60d_g A n j (x + b * I)) =
      n60d_B A n j := by
  obtain ⟨F, hF⟩ := n65d_g_prim A n j
  set B : ℝ := max (max x₁ x₂) 1
  have hB0 : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hx₁ : x₁ ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hx₂ : x₂ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hmid := integral_slit_eq_prim_sub_of_countable hF hzc hC hz hzs hi
  rw [h0, h1] at hmid
  -- the rays
  have hwl : (-(a * I)).im ≠ 0 := by simp [ha.ne']
  have hwu : (b * I).im ≠ 0 := by simp [hb.ne']
  have hl : ∀ c, IntegrableOn (fun x : ℝ ↦ n60d_g A n j (x - a * I)) (Iic c) := fun c ↦ by
    have := n65d_ray_int A hn j hwl c
    simpa [sub_eq_add_neg] using this
  have hu : ∀ c, IntegrableOn (fun x : ℝ ↦ n60d_g A n j (x + b * I)) (Iic c) := fun c ↦
    n65d_ray_int A hn j hwu c
  have hline : ∀ (w : ℂ), w.im ≠ 0 → ∀ c d : ℝ, c ≤ d →
      IntegrableOn (fun x : ℝ ↦ n60d_g A n j (x + w)) (Iic d) →
      ∫ x in c..d, n60d_g A n j (x + w) = F (d + w) - F (c + w) := by
    intro w hw c d hcd hint
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ F (x + w))
      (fun x _ ↦ ?_) ?_
    · have hd : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + w) 1 x := by
        simpa using (hasDerivAt_id (x : ℂ)).comp_ofReal.add_const w
      have h2 := (hF ((x : ℂ) + w) (Or.inr (by simpa using hw))).comp x hd
      rwa [mul_one] at h2
    · exact (hint.mono_set fun x hx ↦
        Set.mem_Iic.mpr ((Set.mem_Icc.mp hx).2.trans (max_le hcd le_rfl))).intervalIntegrable
  have hlow : ∫ x in x₁..B, n60d_g A n j (x - a * I) = F (B - a * I) - F (x₁ - a * I) := by
    have := hline (-(a * I)) hwl x₁ B hx₁ (by simpa [sub_eq_add_neg] using hl B)
    simpa [sub_eq_add_neg] using this
  have hup : ∫ x in x₂..B, n60d_g A n j (x + b * I) = F (B + b * I) - F (x₂ + b * I) :=
    hline (b * I) hwu x₂ B hx₂ (hu B)
  have hvert : ∫ y in (-a)..b, n60d_g A n j (B + y * I) * I = F (B + b * I) - F (B - a * I) := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ F (B + y * I)) (fun y _ ↦ ?_)
      (((n60d_continuous_g_vert A n j hB0).mul continuous_const).intervalIntegrable _ _)).trans ?_
    · have hd : HasDerivAt (fun y : ℝ ↦ (B : ℂ) + y * I) I y := by
        simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).comp_ofReal.const_add (B : ℂ)
      exact (hF ((B : ℂ) + y * I) (Or.inl (by simpa using hB0))).comp y hd
    · simp only [ofReal_neg, neg_mul]
      ring_nf
  have hsl := intervalIntegral.integral_Iic_sub_Iic (hl x₁) (hl B)
  have hsu := intervalIntegral.integral_Iic_sub_Iic (hu x₂) (hu B)
  have hH := n60d_p199_a A hn ha hB0 hb j
  rw [n60d_H] at hH
  rw [← hH]
  congr 1
  linear_combination -hsl + hsu + hmid - hvert - hlow + hup
end MockTheta.N65
