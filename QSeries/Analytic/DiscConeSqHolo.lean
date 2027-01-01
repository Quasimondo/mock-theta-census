module

public import QSeries.Analytic.DiscTsumHolo
public import QSeries.Analytic.EulerSwap
import Mathlib.Tactic

/-!
# Cone series in `h` with denominators `(h²; h²)_j`, holomorphic on the unit disc

* `differentiableOn_tsum_cone_sq`: if `2·C(j, 2) ≤ e(j, m)` for `m < j`, then
  `h ↦ Σ_j Σ_{m<j} h^{e(j,m)}/(h²; h²)_j` is holomorphic on the unit disc (series in `Q^{1/2}`
  over a cone, written in `h = Q^{1/2}`).
-/

@[expose] public section

open Complex Set Filter Topology Metric Finset
open scoped QTheory

noncomputable section

namespace QSeries.Analytic

/-- `Σ_j Σ_{m<j} h^{e(j,m)}/(h²; h²)_j` is holomorphic on the unit disc when
`2·C(j, 2) ≤ e(j, m)` for `m < j`. -/
theorem differentiableOn_tsum_cone_sq (e : ℕ → ℕ → ℕ)
    (he : ∀ j m, m < j → 2 * j.choose 2 ≤ e j m) :
    DifferentiableOn ℂ (fun h : ℂ ↦ ∑' j : ℕ, ∑ m ∈ range j, h ^ e j m / (h ^ 2; h ^ 2)_j)
      (ball 0 1) := by
  have hpd : ∀ j : ℕ, Differentiable ℂ fun h : ℂ ↦ (h ^ 2; h ^ 2)_j := fun j ↦ by
    simp only [qPochhammer]; fun_prop
  have hsq : ∀ h : ℂ, ‖h‖ < 1 → ‖h ^ 2‖ < 1 := fun h hh ↦ by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hh two_ne_zero
  refine differentiableOn_tsum_unitDisc (fun j ↦ ?_) fun ρ hρ0 hρ ↦ ?_
  · refine DifferentiableOn.fun_sum fun m _ h hh ↦ ?_
    exact ((differentiableAt_pow _).div (hpd j h)
      (qPochhammer_self_ne_zero (hsq h (mem_ball_zero_iff.1 hh)) j)).differentiableWithinAt
  have hρ2 : ρ ^ 2 < 1 := pow_lt_one₀ hρ0 hρ two_ne_zero
  have hP := qPochhammerInf_disc_real_pos (sq_nonneg ρ) hρ2
  refine ⟨_, (summable_pow_choose_two_mul_pow_of_nonneg (sq_nonneg ρ) hρ2 2).div_const
    (qPochhammerInf ‖ρ ^ 2‖ ‖ρ ^ 2‖), fun j h hh ↦ ?_⟩
  have h2 : ‖h ^ 2‖ ≤ ρ ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hl := qPochhammerInf_le_norm_qPochhammer_of_norm_le (sq_nonneg ρ) hρ2 h2 j
  have hterm : ∀ m ∈ range j, ‖h ^ e j m / (h ^ 2; h ^ 2)_j‖ ≤
      (ρ ^ 2) ^ j.choose 2 / qPochhammerInf ‖ρ ^ 2‖ ‖ρ ^ 2‖ := by
    intro m hm
    rw [norm_div, norm_pow]
    refine div_le_div₀ (by positivity) ?_ hP hl
    rw [← pow_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) hh _).trans
      (pow_le_pow_of_le_one hρ0 hρ.le (he j m (mem_range.1 hm)))
  calc ‖∑ m ∈ range j, h ^ e j m / (h ^ 2; h ^ 2)_j‖
      ≤ ∑ m ∈ range j, (ρ ^ 2) ^ j.choose 2 / qPochhammerInf ‖ρ ^ 2‖ ‖ρ ^ 2‖ :=
        (norm_sum_le _ _).trans (sum_le_sum hterm)
    _ = j * ((ρ ^ 2) ^ j.choose 2 / qPochhammerInf ‖ρ ^ 2‖ ‖ρ ^ 2‖) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ 2 ^ j * ((ρ ^ 2) ^ j.choose 2 / qPochhammerInf ‖ρ ^ 2‖ ‖ρ ^ 2‖) := by
        gcongr
        exact_mod_cast (Nat.lt_two_pow_self).le
    _ = (ρ ^ 2) ^ j.choose 2 * 2 ^ j / qPochhammerInf ‖ρ ^ 2‖ ‖ρ ^ 2‖ := by ring

end QSeries.Analytic
