module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic

/-!
# Holomorphy of series in several complex variables

For `E` a normed space over `ℂ` (for example `ℂ × ℂ`):

* `norm_fderiv_le_of_ball`: a Cauchy estimate for the derivative of a function holomorphic and
  bounded on a ball, from the one-variable estimate on complex lines;
* `differentiableOn_tsum_of_locally_bounded`: a series of functions holomorphic on balls, with a
  summable bound on each ball, is holomorphic (Weierstrass's theorem for normally convergent
  series, in several variables).

Mathlib has the one-variable version (`differentiableOn_tsum_of_summable_norm`); the
several-variable one is derived from it through `hasFDerivAt_tsum_of_isPreconnected`.
-/

@[expose] public section

namespace QSeries.Analytic

open Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Cauchy's estimate in a normed space: if `f` is holomorphic on `B(x, r)` and bounded by `M`
there, then `‖Df(x)‖ ≤ 2M/r`. -/
theorem norm_fderiv_le_of_ball {f : E → ℂ} {x : E} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball x r)) (hM : ∀ y ∈ ball x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ 2 * M / r := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_ball_self hr))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set R := r / (2 * ‖v‖) with hR
  have hR0 : 0 < R := by positivity
  set g : ℂ → ℂ := fun t ↦ f (x + t • v) with hg
  have hmem : ∀ t : ℂ, ‖t‖ ≤ R → x + t • v ∈ ball x r := fun t ht ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖t‖ * ‖v‖ ≤ R * ‖v‖ := by gcongr
      _ = r / 2 := by rw [hR]; field_simp
      _ < r := by linarith
  have hgd : DifferentiableOn ℂ g (closedBall 0 R) := fun t ht ↦ by
    have hx : x + t • v ∈ ball x r := hmem t (by simpa using ht)
    have hfa : DifferentiableAt ℂ f (x + t • v) :=
      hd.differentiableAt (isOpen_ball.mem_nhds hx)
    exact (hfa.comp t ((differentiableAt_const _).add
      (differentiableAt_id.smul_const v))).differentiableWithinAt
  have hcl : DiffContOnCl ℂ g (ball 0 R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rwa [closure_ball 0 hR0.ne']
  have hC : ∀ z ∈ sphere (0 : ℂ) R, ‖g z‖ ≤ M := fun z hz ↦
    hM _ (hmem z (by rw [mem_sphere, dist_zero_right] at hz; exact hz.le))
  have hle := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0 hcl hC
  have hfx : HasFDerivAt f (fderiv ℂ f x) x :=
    (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasFDerivAt
  have hline : HasDerivAt (fun t : ℂ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
  have hfx' : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by simpa using hfx
  have hgx : HasDerivAt g (fderiv ℂ f x v) 0 := hfx'.comp_hasDerivAt (0 : ℂ) hline
  rw [hgx.deriv] at hle
  calc ‖fderiv ℂ f x v‖ ≤ M / R := hle
    _ = 2 * M / r * ‖v‖ := by rw [hR]; field_simp

/-- Weierstrass's theorem in several variables: a series of functions that are holomorphic on
balls around the points of `U`, with a summable bound on each such ball, is holomorphic on `U`. -/
theorem differentiableOn_tsum_of_locally_bounded {f : ℕ → E → ℂ} {U : Set E}
    (h : ∀ x ∈ U, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      (∀ n, DifferentiableOn ℂ (f n) (ball x r)) ∧ ∀ n, ∀ y ∈ ball x r, ‖f n y‖ ≤ u n) :
    DifferentiableOn ℂ (fun y ↦ ∑' n, f n y) U := by
  intro x hx
  obtain ⟨r, hr, u, hu, hd, hb⟩ := h x hx
  have hr2 : 0 < r / 2 := by positivity
  have hsub : ∀ y ∈ ball x (r / 2), ball y (r / 2) ⊆ ball x r := fun y hy z hz ↦ by
    rw [mem_ball] at hy hz ⊢
    linarith [dist_triangle z y x]
  have hder : ∀ n y, y ∈ ball x (r / 2) →
      HasFDerivAt (f n) (fderiv ℂ (f n) y) y := fun n y hy ↦
    ((hd n).differentiableAt (isOpen_ball.mem_nhds
      (hsub y hy (mem_ball_self hr2)))).hasFDerivAt
  have hbd : ∀ n y, y ∈ ball x (r / 2) → ‖fderiv ℂ (f n) y‖ ≤ 2 * u n / (r / 2) :=
    fun n y hy ↦ norm_fderiv_le_of_ball hr2 ((hd n).mono (hsub y hy))
      fun z hz ↦ hb n z (hsub y hy hz)
  have hs0 : Summable fun n ↦ f n x :=
    Summable.of_norm_bounded hu fun n ↦ hb n x (mem_ball_self hr)
  have := hasFDerivAt_tsum_of_isPreconnected ((hu.mul_left 2).div_const (r / 2)) isOpen_ball
    (convex_ball x (r / 2)).isPreconnected hder hbd (mem_ball_self hr2) hs0 (mem_ball_self hr2)
  exact this.differentiableAt.differentiableWithinAt

end QSeries.Analytic
