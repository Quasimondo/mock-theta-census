module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic

/-!
# A Taylor remainder bound on a closed disc

* `norm_sub_taylor_le_of_sphere`: if `f` is complex differentiable on the closed disc
  `|z| ≤ R` and `|f| ≤ B` on the circle `|z| = R`, then for `|z| ≤ R/2` and every `K`,
  `|f(z) − Σ_{n<K} f⁽ⁿ⁾(0)zⁿ/n!| ≤ 2B(|z|/R)^K`.

The constant depends on `f` only through `B`, so the bound is uniform over any family of
functions with a common bound on the circle. The proof combines the Taylor series on the open
disc (`Complex.hasSum_taylorSeries_on_ball`) with Cauchy's estimates
(`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`).

Source: `MockTheta/N48Amp.lean` (generalises `taylor_unif` of `MockTheta/LemmaP192b.lean`
from entire functions to functions holomorphic on a closed disc).
-/

@[expose] public section

namespace QSeries.Analytic

open Metric

/-- **Uniform Taylor remainder on a disc**: `f` holomorphic on `|z| ≤ R`, `|f| ≤ B` on
`|z| = R`, `|z| ≤ R/2`: `|f(z) − Σ_{n<K} f⁽ⁿ⁾(0)zⁿ/n!| ≤ 2B(|z|/R)^K`. -/
theorem norm_sub_taylor_le_of_sphere {f : ℂ → ℂ} {R B : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B)
    (K : ℕ) {z : ℂ} (hz : ‖z‖ ≤ R / 2) :
    ‖f z - ∑ n ∈ Finset.range K, iteratedDeriv n f 0 / n.factorial * z ^ n‖ ≤
      2 * B * (‖z‖ / R) ^ K := by
  have hzb : z ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
  have hs := Complex.hasSum_taylorSeries_on_ball (hf.mono ball_subset_closedBall) hzb
  simp only [sub_zero, smul_eq_mul] at hs
  have htail := (hasSum_nat_add_iff' K).2 hs
  have hdc : DiffContOnCl ℂ f (ball 0 R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rwa [closure_ball _ hR.ne']
  have hcoef : ∀ n, ‖iteratedDeriv n f 0‖ ≤ n.factorial * B / R ^ n := fun n ↦
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hdc hB
  set r := ‖z‖ / R
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 2 := by
    simp only [r]; rw [div_le_iff₀ hR]; linarith
  have hg : HasSum (fun n ↦ B * r ^ K * r ^ n) (B * r ^ K * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left _
  have hb : ∀ n, ‖(((n + K).factorial : ℂ))⁻¹ * (z ^ (n + K) * iteratedDeriv (n + K) f 0)‖ ≤
      B * r ^ K * r ^ n := fun n ↦ by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
    have hfac : (0 : ℝ) < (n + K).factorial := by exact_mod_cast Nat.factorial_pos _
    calc ((n + K).factorial : ℝ)⁻¹ * (‖z‖ ^ (n + K) * ‖iteratedDeriv (n + K) f 0‖)
        ≤ ((n + K).factorial : ℝ)⁻¹ * (‖z‖ ^ (n + K) * ((n + K).factorial * B / R ^ (n + K))) := by
          gcongr; exact hcoef _
      _ = B * r ^ K * r ^ n := by simp only [r, div_pow]; field_simp; ring
  have hle := htail.norm_le_of_bounded hg hb
  have e : f z - ∑ n ∈ Finset.range K, iteratedDeriv n f 0 / n.factorial * z ^ n =
      f z - ∑ i ∈ Finset.range K, ((i.factorial : ℂ))⁻¹ * (z ^ i * iteratedDeriv i f 0) := by
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by field_simp
  rw [e]
  refine hle.trans ?_
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (R : ℂ) (by simp [abs_of_pos hR]))
  calc B * r ^ K * (1 - r)⁻¹ ≤ B * r ^ K * 2 := by
        gcongr; rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    _ = 2 * B * r ^ K := by ring

end QSeries.Analytic
