module

public import MockTheta.Z7P194
import Mathlib.Tactic

/-!
# Segments against the Bessel terms `𝔅_j(A, n)` (integer powers of `τ`)

For `t > 0`, `0 ≤ μ ≤ √80` and `R = t(1 + μ²)^{1/2}`, the circle `|τ| = R` through
`t(1 ± iμ)` splits into the segment `τ = t(1 + iσ)`, `|σ| ≤ μ`, and an arc on which `Re τ ≤ t`
(`n77_ab3_circle_split`, the circle split of v190 Lemma P194 with `R ≤ 9t` in the place of
`R ≤ 4t`; the disc `|z − 100t| < 99.5t` still contains the segment). As
`(1/2πi)∮ e^{A/τ+nτ}τ^j dτ = 𝔅_j(A, n)` (`Z7.z7_Bj_eq_bess`), the segment gives
`(t/2π)∫_{−μ}^{μ} e^{A/τ+nτ}τ^j dσ = 𝔅_j(A, n) + O(R^{j+1}e^{a+nt})` when `Re(A/τ) ≤ a` on the arc
(`n77_ab3_seg`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.Z7

lemma n77_ab3_mem_Dt {t : ℝ} (ht : 0 < t) {z : ℂ} (h1 : ‖z‖ ≤ 9 * t) (h2 : t ≤ z.re) :
    z ∈ Dt t := by
  rw [Dt, mem_ball, dist_eq_norm]
  have hsq : ‖z - ((100 * t : ℝ) : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - 200 * t * z.re + 10000 * t ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]; ring
  have h3 : ‖z - ((100 * t : ℝ) : ℂ)‖ ^ 2 < (99.5 * t) ^ 2 := by
    rw [hsq]; nlinarith [norm_nonneg z]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h3

/-- `∮_{|τ|=R} f = ∫_{−μ}^{μ} f(t(1 + iσ))·it dσ + ∫_{θ₀}^{2π−θ₀} f` for `f` holomorphic on
`Re τ > 0`, when `Re^{iθ₀} = t(1 + iμ)` and `R ≤ 9t`. -/
lemma n77_ab3_circle_split {f : ℂ → ℂ} {t μ R θ₀ : ℝ} (ht : 0 < t) (hR : 0 < R)
    (hR9 : R ≤ 9 * t) (hc0 : R * Real.cos θ₀ = t) (hs0 : R * Real.sin θ₀ = μ * t)
    (h0 : 0 ≤ θ₀) (hπ : θ₀ ≤ π)
    (hd : DifferentiableOn ℂ f {z | 0 < z.re}) (hc : ContinuousOn f (sphere 0 R)) :
    (∮ z in C(0, R), f z) =
      (∫ σ in (-μ)..μ, f ((t : ℂ) * (1 + σ * I)) * ((t : ℂ) * I)) +
        ∫ θ in θ₀..(2 * π - θ₀), (circleMap 0 R θ * I) * f (circleMap 0 R θ) := by
  have hR2 : R ^ 2 = t ^ 2 * (1 + μ ^ 2) := by
    linear_combination (R * Real.sin θ₀ + μ * t) * hs0 + (R * Real.cos θ₀ + t) * hc0 -
      R ^ 2 * Real.sin_sq_add_cos_sq θ₀
  have hμ : 0 ≤ μ := by
    have : 0 ≤ R * Real.sin θ₀ := mul_nonneg hR.le (Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ)
    rw [hs0] at this; exact nonneg_of_mul_nonneg_left this ht
  set g : ℝ → ℂ := fun θ ↦ deriv (circleMap 0 R) θ • f (circleMap 0 R θ)
  have hgc : Continuous g := by
    simp only [g, deriv_circleMap, smul_eq_mul]
    exact (continuous_circleMap 0 R).mul continuous_const |>.mul
      (hc.comp_continuous (continuous_circleMap 0 R) fun θ ↦ circleMap_mem_sphere 0 hR.le θ)
  have hper : Function.Periodic g (2 * π) := fun θ ↦ by
    simp only [g, deriv_circleMap, periodic_circleMap 0 R θ]
  have h1 : (∮ z in C(0, R), f z) = ∫ θ in (-θ₀)..(-θ₀ + 2 * π), g θ := by
    rw [circleIntegral]
    have := hper.intervalIntegral_add_eq 0 (-θ₀)
    rw [zero_add] at this
    exact this
  have hgi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦ hgc.intervalIntegrable a b
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hgi _ θ₀) (hgi _ _),
    show -θ₀ + 2 * π = 2 * π - θ₀ by ring]
  have hpos : circleMap 0 R θ₀ = (t : ℂ) * (1 + μ * I) := by
    rw [circleMap, zero_add, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin,
      show (t : ℂ) * (1 + μ * I) = ((R * Real.cos θ₀ : ℝ) : ℂ) + ((R * Real.sin θ₀ : ℝ) : ℂ) * I by
        rw [hc0, hs0]; push_cast; ring]
    push_cast; ring
  have hneg : circleMap 0 R (-θ₀) = (t : ℂ) * (1 + (-μ : ℝ) * I) := by
    rw [circleMap, zero_add, ofReal_neg, Complex.exp_mul_I, ← ofReal_neg, ← ofReal_cos,
      ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      show (t : ℂ) * (1 + (-μ : ℝ) * I) =
        ((R * Real.cos θ₀ : ℝ) : ℂ) - ((R * Real.sin θ₀ : ℝ) : ℂ) * I by
        rw [hc0, hs0]; push_cast; ring]
    push_cast; ring
  congr 1
  · obtain ⟨P, hP⟩ := (hd.mono fun z hz ↦ Dt_re hz : DifferentiableOn ℂ f (Dt t)).isExactOn_ball
    have harc : ∫ θ in (-θ₀)..θ₀, g θ = P (circleMap 0 R θ₀) - P (circleMap 0 R (-θ₀)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ ↦ P (circleMap 0 R θ)) (fun θ hθ ↦ ?_) (hgi _ _)
      have hθ' : |θ| ≤ θ₀ := by
        rw [uIcc_of_le (by linarith)] at hθ; exact abs_le.2 hθ
      have hmem : circleMap 0 R θ ∈ Dt t := by
        refine n77_ab3_mem_Dt ht ?_ ?_
        · rw [norm_circleMap_zero, abs_of_pos hR]; exact hR9
        · rw [circleMap, zero_add, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
          simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im]
          have hc : Real.cos θ₀ ≤ Real.cos θ := by
            rw [← Real.cos_abs θ]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hπ hθ'
          nlinarith
      have h := (hP _ hmem).comp θ (hasDerivAt_circleMap 0 R θ)
      simp only [g, deriv_circleMap, smul_eq_mul]
      exact h.congr_deriv (by ring)
    have hseg : ∫ σ in (-μ)..μ, f ((t : ℂ) * (1 + σ * I)) * ((t : ℂ) * I) =
        P ((t : ℂ) * (1 + μ * I)) - P ((t : ℂ) * (1 + (-μ : ℝ) * I)) := by
      have hmem : ∀ σ ∈ [[-μ, μ]], (t : ℂ) * (1 + σ * I) ∈ Dt t := fun σ hσ ↦ by
        rw [uIcc_of_le (by linarith)] at hσ
        refine n77_ab3_mem_Dt ht ?_ (by simp)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        have hn : ‖(1 : ℂ) + σ * I‖ ^ 2 = 1 + σ ^ 2 := by
          rw [Complex.sq_norm, normSq_apply]; simp; ring
        have hσ2 : σ ^ 2 ≤ μ ^ 2 := by nlinarith [hσ.1, hσ.2]
        have h4 : t ^ 2 * (1 + μ ^ 2) ≤ (9 * t) ^ 2 := by
          rw [← hR2]; exact pow_le_pow_left₀ hR.le hR9 2
        have : (t * ‖(1 : ℂ) + σ * I‖) ^ 2 ≤ (9 * t) ^ 2 := by
          rw [mul_pow, hn]; nlinarith
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun σ : ℝ ↦ P ((t : ℂ) * (1 + (σ : ℂ) * I))) (fun σ hσ ↦ ?_) ?_
      · have hl : HasDerivAt (fun σ : ℝ ↦ (t : ℂ) * (1 + (σ : ℂ) * I)) ((t : ℂ) * I) σ := by
          have := ((hasDerivAt_id (σ : ℂ)).mul_const I).const_add 1 |>.const_mul (t : ℂ)
          simpa using this.comp_ofReal
        exact (hP _ (hmem σ hσ)).comp σ hl
      · refine ContinuousOn.intervalIntegrable fun σ hσ ↦ ?_
        have hfz : ContinuousAt f ((t : ℂ) * (1 + σ * I)) :=
          (hd.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
            (Dt_re (hmem σ hσ)))).continuousAt
        exact ((hfz.comp (f := fun σ : ℝ ↦ (t : ℂ) * (1 + (σ : ℂ) * I))
          (by fun_prop)).mul continuousAt_const).continuousWithinAt
    rw [harc, hseg, hpos, hneg]
  · simp only [g, deriv_circleMap, smul_eq_mul]

/-- **The segment against `𝔅_j(A, n)`**: with `R = t(1 + μ²)^{1/2}` and `Re(A/z) ≤ a` on the
arc `|z| = R`, `Re z ≤ t`:
`|(t/2π)∫_{−μ}^{μ} e^{A/τ+nτ}τ^j dσ − 𝔅_j(A, n)| ≤ R^{j+1}e^{a+nt}`. -/
theorem n77_ab3_seg (A : ℂ) {n : ℝ} (hn : 0 ≤ n) (j : ℕ) {t μ a : ℝ} (ht : 0 < t)
    (hμ : 0 ≤ μ) (hμ80 : μ ^ 2 ≤ 80)
    (hA : ∀ z : ℂ, ‖z‖ = t * √(1 + μ ^ 2) → z.re ≤ t → (A / z).re ≤ a) :
    ‖((t / (2 * π) : ℝ) : ℂ) * (∫ σ in (-μ)..μ, bI A n j ((t : ℂ) * (1 + σ * I))) -
        z7_bess A n j‖ ≤ (t * √(1 + μ ^ 2)) ^ (j + 1) * Real.exp (a + n * t) := by
  set R := t * √(1 + μ ^ 2)
  have hs1 : 1 ≤ √(1 + μ ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  have hR : 0 < R := by positivity
  have hR9 : R ≤ 9 * t := by
    have : √(1 + μ ^ 2) ≤ 9 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
    simp only [R]; nlinarith
  set x : ℝ := 1 / √(1 + μ ^ 2)
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [div_le_one (by positivity)]; exact hs1
  set θ₀ := Real.arccos x
  have hc0 : R * Real.cos θ₀ = t := by
    rw [Real.cos_arccos (by linarith) hx1]; simp only [R, x]; field_simp
  have hs0 : R * Real.sin θ₀ = μ * t := by
    rw [Real.sin_arccos]
    have hsq : 1 - x ^ 2 = (μ / √(1 + μ ^ 2)) ^ 2 := by
      simp only [x]; rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
    rw [hsq, Real.sqrt_sq (by positivity)]; simp only [R]; field_simp
  have h0 : 0 ≤ θ₀ := Real.arccos_nonneg _
  have hπ : θ₀ ≤ π := Real.arccos_le_pi _
  have hd := differentiableOn_Bj_integrand A n j
  have hsplit := n77_ab3_circle_split (f := bI A n j) ht hR hR9 hc0 hs0 h0 hπ
    (hd.mono fun z hz h ↦ by rw [Set.mem_singleton_iff] at h; rw [h] at hz; simp at hz)
    (hd.continuousOn.mono fun z hz h ↦ by
      rw [Set.mem_singleton_iff] at h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz
      linarith)
  have hB : (∮ z in C(0, R), bI A n j z) = 2 * π * I * z7_bess A n j := by
    rw [← z7_Bj_eq_bess]; unfold bI; exact Bj_radius A n j hR
  have harc := arc_bound (A := A) hn j hR h0 hπ hc0 (a := a) fun θ hθ ↦ by
    refine hA _ ?_ ?_
    · rw [norm_circleMap_zero, abs_of_pos hR]
    · have hre : (circleMap 0 R θ).re = R * Real.cos θ := by
        rw [circleMap, zero_add, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
        simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im]; ring
      rw [hre, ← hc0]
      exact mul_le_mul_of_nonneg_left (cos_le_of_mem_arc h0 hθ) hR.le
  set S := ∫ σ in (-μ)..μ, bI A n j ((t : ℂ) * (1 + σ * I))
  set Arc := ∫ θ in θ₀..(2 * π - θ₀), (circleMap 0 R θ * I) * bI A n j (circleMap 0 R θ)
  have hS : (∫ σ in (-μ)..μ, bI A n j ((t : ℂ) * (1 + σ * I)) * ((t : ℂ) * I)) =
      S * ((t : ℂ) * I) := intervalIntegral.integral_mul_const _ _
  rw [hS, hB] at hsplit
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have he : ((t / (2 * π) : ℝ) : ℂ) * S - z7_bess A n j = -((2 * π * I)⁻¹ * Arc) := by
    have hz : z7_bess A n j = (2 * π * I)⁻¹ * (S * ((t : ℂ) * I) + Arc) := by
      rw [← hsplit]; field_simp
    rw [hz]; push_cast; field_simp; ring
  rw [he, norm_neg, norm_mul, norm_two_pi_I_inv]
  calc (2 * π)⁻¹ * ‖Arc‖ ≤ (2 * π)⁻¹ * (2 * π * (R ^ (j + 1) * Real.exp (a + n * t))) := by
        gcongr
    _ = _ := by field_simp

end MockTheta.N77
