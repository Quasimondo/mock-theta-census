module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic

/-!
# Elementary bounds for holomorphic functions on the unit disc

For `F` holomorphic on `|s| < 1` and `ρ < 1`: `|F(s) − F(0)| ≤ B|s|` on `|s| ≤ ρ`
(`exists_norm_sub_le_mul_norm`), and `|F(s) − F(0)| ≤ B|s|²` if `F′(0) = 0`
(`exists_norm_sub_le_mul_norm_sq`), e.g. for even `F` (`deriv_zero_of_even`). Also
`‖xⁿ − 1‖ ≤ (1 + ‖x − 1‖)ⁿ − 1` (`norm_pow_sub_one_le`) and a positive lower bound for a
continuous function without zeros on a compact set (`exists_pos_le_norm`).
-/

@[expose] public section

open Complex Set Metric Filter Topology

noncomputable section

namespace QSeries.Analytic

/-- The derivative of an even function at `0` vanishes. -/
lemma deriv_zero_of_even {F : ℂ → ℂ} (hF : ∀ s, F (-s) = F s) : deriv F 0 = 0 := by
  have h : deriv (fun s ↦ F (-s)) 0 = -deriv F (-0) := deriv_comp_neg F 0
  simp only [hF, neg_zero] at h
  have h' : deriv (fun s ↦ F s) 0 = deriv F 0 := rfl
  rw [h'] at h
  linear_combination h / 2

/-- `|F(s) − F(0)| ≤ B|s|` for `|s| ≤ ρ < 1`, `F` holomorphic on the unit disc. -/
lemma exists_norm_sub_le_mul_norm {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) {ρ : ℝ}
    (hρ : ρ < 1) : ∃ B : ℝ, ∀ s : ℂ, ‖s‖ ≤ ρ → ‖F s - F 0‖ ≤ B * ‖s‖ := by
  have hU : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  have hd1 : DifferentiableOn ℂ (dslope F 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope hU).2 hF
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hd1.continuousOn.mono hsub)
  refine ⟨B, fun s hs ↦ ?_⟩
  have h1 := sub_smul_dslope F 0 s
  rw [sub_zero, smul_eq_mul] at h1
  rw [← h1, norm_mul, mul_comm]
  gcongr
  exact hB s (mem_closedBall_zero_iff.2 hs)

/-- `|F(s) − F(0)| ≤ B|s|²` for `|s| ≤ ρ < 1`, `F` holomorphic on the unit disc with
`F′(0) = 0`. -/
lemma exists_norm_sub_le_mul_norm_sq {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hF0 : deriv F 0 = 0) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ B : ℝ, ∀ s : ℂ, ‖s‖ ≤ ρ → ‖F s - F 0‖ ≤ B * ‖s‖ ^ 2 := by
  have hU : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  have hd1 : DifferentiableOn ℂ (dslope F 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope hU).2 hF
  have hd2 : DifferentiableOn ℂ (dslope (dslope F 0) 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope hU).2 hd1
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hd2.continuousOn.mono hsub)
  refine ⟨B, fun s hs ↦ ?_⟩
  have h1 := sub_smul_dslope F 0 s
  have h2 := sub_smul_dslope (dslope F 0) 0 s
  rw [dslope_same, hF0, sub_zero, smul_eq_mul] at h2
  rw [sub_zero, smul_eq_mul] at h1
  rw [sub_zero] at h2
  rw [← h1, ← h2, norm_mul, norm_mul, sq, mul_comm B, mul_assoc]
  gcongr
  exact hB s (mem_closedBall_zero_iff.2 hs)

/-- `‖xⁿ − 1‖ ≤ (1 + ‖x − 1‖)ⁿ − 1`. -/
lemma norm_pow_sub_one_le (x : ℂ) (n : ℕ) : ‖x ^ n - 1‖ ≤ (1 + ‖x - 1‖) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : ‖x‖ ≤ 1 + ‖x - 1‖ := by
      calc ‖x‖ = ‖1 + (x - 1)‖ := by ring_nf
        _ ≤ ‖(1 : ℂ)‖ + ‖x - 1‖ := norm_add_le _ _
        _ = 1 + ‖x - 1‖ := by simp
    have e : x ^ (n + 1) - 1 = x * (x ^ n - 1) + (x - 1) := by ring
    rw [e]
    calc ‖x * (x ^ n - 1) + (x - 1)‖ ≤ ‖x‖ * ‖x ^ n - 1‖ + ‖x - 1‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ (1 + ‖x - 1‖) * ((1 + ‖x - 1‖) ^ n - 1) + ‖x - 1‖ := by
          gcongr
      _ = (1 + ‖x - 1‖) ^ (n + 1) - 1 := by ring

/-- A continuous function without zeros on a compact set has `‖f‖ ≥ c > 0` there. -/
lemma exists_pos_le_norm {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℂ} (hf : ContinuousOn f K)
    (h0 : ∀ x ∈ K, f x ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ ‖f x‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hf.norm
  exact ⟨‖f x₀‖, norm_pos_iff.2 (h0 x₀ hx₀), fun x hx ↦ hmin hx⟩

end QSeries.Analytic
