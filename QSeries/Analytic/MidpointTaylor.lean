module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# The midpoint rule with a bound on the second derivative along the line

For `G : ℝ → ℂ` with `G′ = G₁`, `G₁′ = G₂` and `‖G₂‖ ≤ M` on `[a − 1, a + 1]`:

  `‖∫_{a−1}^{a+1} G − 2·G(a)‖ ≤ 2M/3`

(`norm_integral_sub_two_mul_le_midpoint`). The proof: `φ(t) = G(t) − G(a) − (t − a)G₁(a)` has
`‖φ′(t)‖ = ‖G₁(t) − G₁(a)‖ ≤ M|t − a|`, hence `‖φ(t)‖ ≤ M(t − a)²` by the mean value inequality
on the segment between `a` and `t`, and the linear term integrates to `0`.
-/

@[expose] public section

open Complex Set MeasureTheory intervalIntegral

noncomputable section

namespace QSeries.Analytic

/-- **Midpoint rule.** If `G′ = G₁`, `G₁′ = G₂` and `‖G₂‖ ≤ M` on `[a − 1, a + 1]`, then
`‖∫_{a−1}^{a+1} G − 2G(a)‖ ≤ 2M/3`. -/
theorem norm_integral_sub_two_mul_le_midpoint {G G₁ G₂ : ℝ → ℂ} {a M : ℝ}
    (hG : ∀ t ∈ Icc (a - 1) (a + 1), HasDerivAt G (G₁ t) t)
    (hG₁ : ∀ t ∈ Icc (a - 1) (a + 1), HasDerivAt G₁ (G₂ t) t)
    (hM : ∀ t ∈ Icc (a - 1) (a + 1), ‖G₂ t‖ ≤ M) :
    ‖(∫ t in (a - 1)..(a + 1), G t) - 2 * G a‖ ≤ 2 * M / 3 := by
  have ha : a ∈ Icc (a - 1) (a + 1) := ⟨by linarith, by linarith⟩
  -- `‖G₁ t − G₁ a‖ ≤ M|t − a|`
  have h1 : ∀ t ∈ Icc (a - 1) (a + 1), ‖G₁ t - G₁ a‖ ≤ M * |t - a| := by
    intro t ht
    have := (convex_Icc (a - 1) (a + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := G₁) (f' := G₂) (fun x hx ↦ (hG₁ x hx).hasDerivWithinAt) hM ha ht
    simpa [Real.norm_eq_abs] using this
  set φ : ℝ → ℂ := fun t ↦ G t - G a - ((t : ℂ) - a) * G₁ a with hφ
  have hφd : ∀ t ∈ Icc (a - 1) (a + 1), HasDerivAt φ (G₁ t - G₁ a) t := by
    intro t ht
    have h3 : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) - a) * G₁ a) (G₁ a) t := by
      have := ((hasDerivAt_id t).ofReal_comp.sub_const (a : ℂ)).mul_const (G₁ a)
      simpa using this
    exact ((hG t ht).sub_const (G a)).sub h3
  have hφb : ∀ t ∈ Icc (a - 1) (a + 1), ‖φ t‖ ≤ M * (t - a) ^ 2 := by
    intro t ht
    have hsub : uIcc a t ⊆ Icc (a - 1) (a + 1) :=
      (ordConnected_Icc).uIcc_subset ha ht
    have hb : ∀ x ∈ uIcc a t, ‖G₁ x - G₁ a‖ ≤ M * |t - a| := by
      intro x hx
      refine (h1 x (hsub hx)).trans ?_
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ha)
      refine mul_le_mul_of_nonneg_left ?_ hM0
      rcases le_total a t with h | h
      · rw [uIcc_of_le h] at hx
        rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]; linarith [hx.2]
      · rw [uIcc_of_ge h] at hx
        rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]; linarith [hx.1]
    have := (convex_uIcc a t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := fun x ↦ G₁ x - G₁ a)
      (fun x hx ↦ (hφd x (hsub hx)).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
    have hφa : φ a = 0 := by simp [hφ]
    rw [hφa, sub_zero, Real.norm_eq_abs] at this
    calc ‖φ t‖ ≤ M * |t - a| * |t - a| := this
      _ = M * (t - a) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  -- integrability
  have hGc : ContinuousOn G (Icc (a - 1) (a + 1)) := fun t ht ↦
    (hG t ht).continuousAt.continuousWithinAt
  have hGi : IntervalIntegrable G volume (a - 1) (a + 1) :=
    (hGc.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
  have hLi : IntervalIntegrable (fun t : ℝ ↦ ((t : ℂ) - a) * G₁ a) volume (a - 1) (a + 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ ((t : ℂ) - a) * G₁ a).intervalIntegrable _ _
  have hlin : ∫ t in (a - 1)..(a + 1), ((t : ℂ) - a) * G₁ a = 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      (Complex.continuous_ofReal.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_ofReal, integral_id, intervalIntegral.integral_const]
    simp only [real_smul]
    push_cast; ring
  have hint : ∫ t in (a - 1)..(a + 1), φ t = (∫ t in (a - 1)..(a + 1), G t) - 2 * G a := by
    simp only [hφ]
    rw [intervalIntegral.integral_sub (hGi.sub intervalIntegrable_const) hLi, hlin,
      intervalIntegral.integral_sub hGi intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [real_smul]; push_cast; ring
  rw [← hint]
  have hgi : IntervalIntegrable (fun t : ℝ ↦ M * (t - a) ^ 2) volume (a - 1) (a + 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ M * (t - a) ^ 2).intervalIntegrable _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    (Filter.Eventually.of_forall fun t ht ↦ hφb t ⟨ht.1.le, ht.2⟩) hgi).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ 2) a, integral_pow]
  ring

end QSeries.Analytic
