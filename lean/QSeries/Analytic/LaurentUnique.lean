module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Uniqueness of Laurent coefficients

If `Σ_{i∈ℤ} aᵢzⁱ = 0` for every `z` on a circle `|z| = R > 0`, and `Σ_i ‖aᵢ‖Rⁱ < ∞`, then every
`aᵢ = 0` (`laurent_coeff_eq_zero`); so two such Laurent series that agree on the circle have the
same coefficients (`laurent_coeff_eq`). The proof integrates `Σ_i aᵢz^{i−n−1}` over the circle,
term by term.
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Real Metric MeasureTheory TopologicalSpace

/-- **Laurent coefficients of the zero function.** -/
theorem laurent_coeff_eq_zero {a : ℤ → ℂ} {R : ℝ} (hR : 0 < R)
    (hs : Summable fun i ↦ ‖a i‖ * R ^ i)
    (h : ∀ z : ℂ, ‖z‖ = R → HasSum (fun i ↦ a i * z ^ i) 0) (n : ℤ) : a n = 0 := by
  have hc : ∀ θ, circleMap 0 R θ ≠ 0 := fun θ h0 ↦ by
    have := norm_circleMap_zero R θ; rw [h0, norm_zero, abs_of_pos hR] at this
    exact hR.ne' this.symm
  set F : ℤ → C(ℝ, ℂ) := fun i ↦ ⟨fun θ ↦ deriv (circleMap 0 R) θ •
      (a i * circleMap 0 R θ ^ (i - n - 1)), by
    simp only [deriv_circleMap, smul_eq_mul]
    exact ((continuous_circleMap 0 R).mul continuous_const).mul (continuous_const.mul
      ((continuous_circleMap 0 R).zpow₀ _ fun θ ↦ Or.inl (hc θ)))⟩
  have hb : ∀ i θ, ‖F i θ‖ = ‖a i‖ * R ^ i * R ^ (-n) := fun i θ ↦ by
    simp only [F, ContinuousMap.coe_mk, deriv_circleMap, smul_eq_mul, norm_mul, norm_zpow,
      norm_circleMap_zero, abs_of_pos hR, norm_I, mul_one]
    rw [show i - n - 1 = i + (-n) + (-1) by ring, zpow_add₀ hR.ne', zpow_add₀ hR.ne',
      zpow_neg_one]
    field_simp
  have hsum : Summable fun i ↦
      ‖(F i).restrict (⟨Set.uIcc 0 (2 * π), isCompact_uIcc⟩ : Compacts ℝ)‖ := by
    refine (hs.mul_right (R ^ (-n))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    exact (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ (hb i x).le
  have hI := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hsum
  -- the right side: the integrand vanishes
  have hR' : ∫ θ in (0 : ℝ)..2 * π, ∑' i, F i θ = 0 := by
    refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).trans intervalIntegral.integral_zero
    simp only [F, ContinuousMap.coe_mk, smul_eq_mul]
    rw [tsum_mul_left]
    have h0 := (h (circleMap 0 R θ) (by rw [norm_circleMap_zero, abs_of_pos hR])).mul_right
      (circleMap 0 R θ ^ (-n - 1))
    rw [zero_mul] at h0
    rw [(h0.congr_fun fun i ↦ by rw [mul_assoc, ← zpow_add₀ (hc θ)]; ring_nf).tsum_eq, mul_zero]
  -- the left side: only `i = n` contributes
  have hL : ∀ i, ∫ θ in (0 : ℝ)..2 * π, F i θ = if i = n then a n * (2 * π * I) else 0 := by
    intro i
    have e : ∫ θ in (0 : ℝ)..2 * π, F i θ = ∮ z in C(0, R), a i * (z - 0) ^ (i - n - 1) := by
      simp only [circleIntegral, F, ContinuousMap.coe_mk, sub_zero]
    rw [e, circleIntegral.integral_const_mul]
    split_ifs with hin
    · subst hin
      rw [show i - i - 1 = -1 by ring]
      simp only [zpow_neg, zpow_one]
      rw [circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hR)]
    · rw [circleIntegral.integral_sub_zpow_of_ne (by omega), mul_zero]
  rw [hR'] at hI
  have hL' := hI.congr_fun fun i ↦ (hL i).symm
  have h2 := (hasSum_ite_eq n (a n * (2 * π * I))).unique hL'
  have hpi : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  exact (mul_eq_zero.mp h2).resolve_right hpi

/-- **Uniqueness of Laurent coefficients** on a circle `|z| = R > 0`. -/
theorem laurent_coeff_eq {a b : ℤ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : Summable fun i ↦ ‖a i‖ * R ^ i) (hb : Summable fun i ↦ ‖b i‖ * R ^ i)
    (h : ∀ z : ℂ, ‖z‖ = R → ∃ s, HasSum (fun i ↦ a i * z ^ i) s ∧ HasSum (fun i ↦ b i * z ^ i) s)
    (n : ℤ) : a n = b n := by
  have hd := laurent_coeff_eq_zero (a := a - b) hR
    ((ha.add hb).of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ by
      rw [Pi.sub_apply, ← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity))
    (fun z hz ↦ by
      obtain ⟨s, h1, h2⟩ := h z hz
      simpa [sub_mul] using h1.sub h2) n
  exact sub_eq_zero.mp hd

end QSeries.Analytic
