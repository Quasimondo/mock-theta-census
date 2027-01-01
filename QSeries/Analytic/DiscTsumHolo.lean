module

public import QSeries.Analytic.QPochhammerJointHolo
import Mathlib.Tactic

/-!
# Series holomorphic on the unit disc

* `differentiableOn_tsum_unitDisc`: a series `Σ fₙ(q)` of functions holomorphic on the unit
  disc with a summable bound `‖fₙ(q)‖ ≤ uₙ(ρ)` on every closed disc `‖q‖ ≤ ρ < 1` is holomorphic
  on the unit disc (Weierstrass, from `differentiableOn_tsum_of_locally_bounded`).
* `norm_pow_div_qPochhammer_disc_le`: `‖qⁿ/(q; q)_j‖ ≤ ρⁿ/(ρ; ρ)_∞` for `‖q‖ ≤ ρ < 1`, any `n`.
* `qPochhammerInf_disc_real_pos`: `(ρ; ρ)_∞ > 0` for `0 ≤ ρ < 1`.
* `differentiableOn_qPochhammerInf_neg`: `q ↦ (−q; q)_∞` is holomorphic on the unit disc, and
  `qPochhammerInf_neg_ne_zero`: it does not vanish there.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped QTheory

noncomputable section

namespace QSeries.Analytic

/-- **Weierstrass on the unit disc.** -/
theorem differentiableOn_tsum_unitDisc {f : ℕ → ℂ → ℂ}
    (hd : ∀ n, DifferentiableOn ℂ (f n) (ball 0 1))
    (hb : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n, ∀ q : ℂ, ‖q‖ ≤ ρ → ‖f n q‖ ≤ u n) :
    DifferentiableOn ℂ (fun q ↦ ∑' n, f n q) (ball 0 1) := by
  refine differentiableOn_tsum_of_locally_bounded fun x hx ↦ ?_
  rw [mem_ball_zero_iff] at hx
  obtain ⟨u, hu, hbu⟩ := hb ((1 + ‖x‖) / 2) (by positivity) (by linarith)
  refine ⟨(1 - ‖x‖) / 2, by linarith, u, hu, fun n ↦ (hd n).mono ?_, fun n y hy ↦ hbu n y ?_⟩
  · intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' y x
    linarith
  · rw [mem_ball, dist_eq_norm] at hy
    have := norm_le_norm_add_norm_sub' y x
    linarith

/-- `(ρ; ρ)_∞ > 0` for `0 ≤ ρ < 1`. -/
theorem qPochhammerInf_disc_real_pos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    0 < qPochhammerInf ‖ρ‖ ‖ρ‖ := by
  have h : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ0]
  have := qPochhammerInf_norm_pos (q := ρ) h
  exact this

/-- `‖qⁿ/(q; q)_j‖ ≤ ρⁿ/(ρ; ρ)_∞` for `‖q‖ ≤ ρ < 1`. -/
theorem norm_pow_div_qPochhammer_disc_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {q : ℂ}
    (hq : ‖q‖ ≤ ρ) (n j : ℕ) : ‖q ^ n / qPochhammer q q j‖ ≤ ρ ^ n / qPochhammerInf ‖ρ‖ ‖ρ‖ := by
  have hP := qPochhammerInf_disc_real_pos hρ0 hρ
  have hl := qPochhammerInf_le_norm_qPochhammer_of_norm_le hρ0 hρ hq j
  rw [norm_div, norm_pow]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hq n) hP hl

/-- `q ↦ (−q; q)_∞` is holomorphic on the unit disc. -/
theorem differentiableOn_qPochhammerInf_neg :
    DifferentiableOn ℂ (fun q : ℂ ↦ qPochhammerInf (-q) q) (ball 0 1) := by
  intro q hq
  rw [mem_ball_zero_iff] at hq
  have h := differentiableAt_qPochhammerInf_prod (a₀ := -q) hq
  have h2 : DifferentiableAt ℂ (fun q : ℂ ↦ (-q, q)) q := by fun_prop
  exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ ↦ qPochhammerInf p.1 p.2)
    (f := fun q : ℂ ↦ (-q, q)) q h h2
    ).differentiableWithinAt

/-- `(−q; q)_∞ ≠ 0` for `‖q‖ < 1`. -/
theorem qPochhammerInf_neg_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : qPochhammerInf (-q) q ≠ 0 := by
  refine qPochhammerInf_ne_zero _ hq fun i h ↦ ?_
  have h1 : ‖-q * q ^ i‖ < 1 := by
    rw [norm_mul, norm_neg, norm_pow]
    calc ‖q‖ * ‖q‖ ^ i ≤ ‖q‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hq.le) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hq
  rw [h, norm_one] at h1
  exact lt_irrefl _ h1

end QSeries.Analytic
