module

public import QSeries.Analytic.EulerExpansion
public import QSeries.Analytic.TsumHolo
import Mathlib.Tactic

/-!
# `(a; q)_∞` is holomorphic in `(a, q)` jointly

* `differentiableAt_qPochhammerInf_prod`: `(a, q) ↦ (a; q)_∞` is holomorphic on `ℂ × {‖q‖ < 1}`
  (Euler's expansion `Σ (−1)ᵏq^{k(k−1)/2}aᵏ/(q; q)_k` and Weierstrass's theorem in several
  variables, `differentiableOn_tsum_of_locally_bounded`).
-/

@[expose] public section

open Complex Set Filter Topology Metric

noncomputable section

namespace QSeries.Analytic

/-- A lower bound for `‖(q; q)_k‖` uniform in `‖q‖ ≤ ρ < 1`: `‖(q; q)_k‖ ≥ (ρ; ρ)_∞`. -/
theorem qPochhammerInf_le_norm_qPochhammer_of_norm_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    {q : ℂ} (hq : ‖q‖ ≤ ρ) (k : ℕ) :
    qPochhammerInf ‖ρ‖ ‖ρ‖ ≤ ‖qPochhammer q q k‖ := by
  have hρn : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ0]
  refine (qPochhammerInf_norm_le_norm_qPochhammer hρn k).trans ?_
  rw [qPochhammer, qPochhammer, norm_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
  have h1 : ρ * ρ ^ i ≤ 1 := mul_pow_le_one' hρ.le hρ0 hρ.le i
  have h2 : ‖q‖ * ‖q‖ ^ i ≤ ρ * ρ ^ i := by gcongr
  rw [Real.norm_of_nonneg (by linarith)]
  have := norm_sub_norm_le (1 : ℂ) (q * q ^ i)
  rw [norm_one, norm_mul, norm_pow] at this
  linarith

/-- Each term `(a, q) ↦ eulerCoeff q k * aᵏ` of Euler's expansion is holomorphic at points with
`‖q‖ < 1`. -/
theorem differentiableAt_eulerCoeff_mul_pow (k : ℕ) {p : ℂ × ℂ} (hp : ‖p.2‖ < 1) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ eulerCoeff p.2 k * p.1 ^ k) p := by
  have hP : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ qPochhammer p.2 p.2 k) p := by
    simp only [qPochhammer]
    induction k with
    | zero => simp
    | succ n ih =>
      simp_rw [Finset.prod_range_succ]
      exact ih.mul (by fun_prop)
  have hN : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ (-1 : ℂ) ^ k * p.2 ^ k.choose 2) p := by
    fun_prop
  have hA : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ p.1 ^ k) p := by fun_prop
  unfold eulerCoeff
  have hI := hP.inv (qPochhammer_self_ne_zero hp k)
  simp_rw [div_eq_mul_inv]
  exact (hN.mul hI).mul hA

/-- `(a, q) ↦ (a; q)_∞` is holomorphic, as a function of two complex variables, at every point
`(a₀, q₀)` with `‖q₀‖ < 1`. -/
theorem differentiableAt_qPochhammerInf_prod {a₀ q₀ : ℂ} (hq₀ : ‖q₀‖ < 1) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ qPochhammerInf p.1 p.2) (a₀, q₀) := by
  set r : ℝ := (1 - ‖q₀‖) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set ρ : ℝ := ‖q₀‖ + r
  set R : ℝ := ‖a₀‖ + r
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by simp only [ρ, hr]; linarith
  set p₀ : ℂ × ℂ := (a₀, q₀)
  have hbd : ∀ y ∈ ball p₀ r, ‖y.2‖ < ρ ∧ ‖y.1‖ < R := fun y hy ↦ by
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hy
    have h1 := norm_le_norm_add_norm_sub' y.2 q₀
    have h2 := norm_le_norm_add_norm_sub' y.1 a₀
    rw [dist_eq_norm] at hy
    rw [dist_eq_norm] at hy
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  set D : ℝ := qPochhammerInf ‖ρ‖ ‖ρ‖
  have hD : 0 < D := qPochhammerInf_norm_pos (q := ρ) (by rwa [Real.norm_of_nonneg hρ0.le])
  set F : ℕ → ℂ × ℂ → ℂ := fun k y ↦ eulerCoeff y.2 k * y.1 ^ k
  have hF : DifferentiableOn ℂ (fun y ↦ ∑' k, F k y) (ball p₀ (r / 2)) := by
    refine differentiableOn_tsum_of_locally_bounded fun x hx ↦ ?_
    have hsub : ball x (r / 2) ⊆ ball p₀ r := fun z hz ↦ by
      rw [mem_ball] at hx hz ⊢
      linarith [dist_triangle z x p₀]
    refine ⟨r / 2, by positivity, fun k ↦ ρ ^ k.choose 2 * R ^ k / D,
      (summable_pow_choose_two_mul_pow hρ0 hρ1 R).div_const D, fun k ↦ ?_, fun k y hy ↦ ?_⟩
    · intro y hy
      exact (differentiableAt_eulerCoeff_mul_pow k
        (((hbd y (hsub hy)).1).trans hρ1)).differentiableWithinAt
    · obtain ⟨hq, ha⟩ := hbd y (hsub hy)
      have hDk := qPochhammerInf_le_norm_qPochhammer_of_norm_le hρ0.le hρ1 hq.le k
      simp only [F, eulerCoeff, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
        one_mul]
      rw [mul_comm, ← mul_div_assoc, mul_comm (‖y.1‖ ^ k)]
      gcongr
  have heq : (fun y ↦ ∑' k, F k y) =ᶠ[𝓝 p₀] fun p : ℂ × ℂ ↦ qPochhammerInf p.1 p.2 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr0)] with y hy
    exact (hasSum_qPochhammerInf_euler' ((hbd y hy).1.trans hρ1) y.1).tsum_eq
  have hr2 : 0 < r / 2 := by positivity
  exact (hF.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr2))).congr_of_eventuallyEq
    heq.symm

end QSeries.Analytic
