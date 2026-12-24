module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Even holomorphic functions are holomorphic functions of the square

* `differentiableOn_even_comp_sqrt`: if `f` is holomorphic and even on the disc `|s| < r`, then
  `g(q) = f(q^{1/2})` (principal root) is holomorphic on `|q| < r²` and `g(s²) = f(s)`.

Away from `q = 0`, `g` agrees near each point with `f ∘ √` or with `f ∘ (i·√(−·))`, one of which
is a composition of holomorphic functions; at `0` the singularity is removable (`g` is
continuous there).
-/

@[expose] public section

open Complex Set Metric Filter Topology

noncomputable section

namespace QSeries.Analytic

variable {f : ℂ → ℂ} {r : ℝ}

lemma evenSq_norm_cpow (q : ℂ) : ‖q ^ (1 / 2 : ℂ)‖ = ‖q‖ ^ (1 / 2 : ℝ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]

lemma evenSq_cpow_sq (q : ℂ) : (q ^ (1 / 2 : ℂ)) ^ 2 = q := by
  have := cpow_nat_inv_pow q (n := 2) two_ne_zero
  rwa [show ((2 : ℕ) : ℂ)⁻¹ = 1 / 2 by norm_num] at this

lemma evenSq_norm_cpow_lt {q : ℂ} (hr : 0 < r) (hq : ‖q‖ < r ^ 2) : ‖q ^ (1 / 2 : ℂ)‖ < r := by
  rw [evenSq_norm_cpow, ← Real.sqrt_eq_rpow]
  calc √‖q‖ < √(r ^ 2) := Real.sqrt_lt_sqrt (norm_nonneg q) hq
    _ = r := Real.sqrt_sq hr.le

/-- An even function takes the same value at any two square roots. -/
lemma evenSq_eq (he : ∀ s ∈ ball (0 : ℂ) r, f (-s) = f s) {s t : ℂ} (hs : s ∈ ball (0 : ℂ) r)
    (hst : s ^ 2 = t ^ 2) : f s = f t := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hst with h | h
  · rw [h]
  · rw [h]; rw [h, mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff] at hs; exact he t hs

/-- **Even holomorphic functions.** If `f` is holomorphic and even on `|s| < r`, then
`q ↦ f(q^{1/2})` is holomorphic on `|q| < r²`, and its value at `s²` is `f(s)`. -/
theorem differentiableOn_even_comp_sqrt (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (he : ∀ s ∈ ball (0 : ℂ) r, f (-s) = f s) :
    DifferentiableOn ℂ (fun q ↦ f (q ^ (1 / 2 : ℂ))) (ball 0 (r ^ 2)) ∧
      ∀ s ∈ ball (0 : ℂ) r, f ((s ^ 2) ^ (1 / 2 : ℂ)) = f s := by
  have hmem : ∀ q ∈ ball (0 : ℂ) (r ^ 2), q ^ (1 / 2 : ℂ) ∈ ball (0 : ℂ) r := fun q hq ↦ by
    rw [mem_ball_zero_iff] at hq ⊢; exact evenSq_norm_cpow_lt hr hq
  have hval : ∀ s ∈ ball (0 : ℂ) r, f ((s ^ 2) ^ (1 / 2 : ℂ)) = f s := by
    intro s hs
    have hs2 : s ^ 2 ∈ ball (0 : ℂ) (r ^ 2) := by
      rw [mem_ball_zero_iff] at hs ⊢
      rw [norm_pow]
      exact pow_lt_pow_left₀ hs (norm_nonneg s) two_ne_zero
    exact evenSq_eq he (hmem _ hs2) (evenSq_cpow_sq _)
  refine ⟨?_, hval⟩
  set g : ℂ → ℂ := fun q ↦ f (q ^ (1 / 2 : ℂ))
  have hball : ball (0 : ℂ) (r ^ 2) ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 (by positivity)
  refine (differentiableOn_compl_singleton_and_continuousAt_iff hball).1 ⟨?_, ?_⟩
  · intro q ⟨hq, hq0⟩
    have hq0 : q ≠ 0 := hq0
    have hU : ball (0 : ℂ) (r ^ 2) ∈ 𝓝 q := isOpen_ball.mem_nhds hq
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hs : q ∈ slitPlane
    · have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) q :=
        (hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ)) hs).hasDerivAt.differentiableAt
      exact (hf.differentiableAt (isOpen_ball.mem_nhds (hmem q hq))).comp q h1
    · -- `−q` is a positive real: use the root `i·√(−q)`
      have hs' : -q ∈ slitPlane := by
        rw [mem_slitPlane_iff] at hs ⊢
        simp only [not_or, not_lt, not_not] at hs
        left
        have : q.re ≠ 0 := fun h ↦ hq0 (Complex.ext h hs.2)
        simp only [neg_re]
        exact neg_pos.2 (lt_of_le_of_ne hs.1 this)
      set k : ℂ → ℂ := fun z ↦ I * (-z) ^ (1 / 2 : ℂ)
      have hk : DifferentiableAt ℂ k q :=
        (differentiableAt_const I).mul
          ((hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ)) hs').hasDerivAt.differentiableAt.comp q
            differentiableAt_id.neg)
      have hkm : ∀ z ∈ ball (0 : ℂ) (r ^ 2), k z ∈ ball (0 : ℂ) r := fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, norm_I, one_mul]
        rw [← mem_ball_zero_iff]
        exact hmem _ (by rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff])
      have hk2 : ∀ z, k z ^ 2 = z := fun z ↦ by
        simp only [k]; rw [mul_pow, I_sq, evenSq_cpow_sq]; ring
      have heq : (fun z ↦ f (k z)) =ᶠ[𝓝 q] g := by
        filter_upwards [hU] with z hz
        exact evenSq_eq he (hkm z hz) (by rw [hk2, evenSq_cpow_sq])
      have hd : DifferentiableAt ℂ (fun z ↦ f (k z)) q :=
        (hf.differentiableAt (isOpen_ball.mem_nhds (hkm q hq))).comp q hk
      exact hd.congr_of_eventuallyEq heq.symm
  · have h0 : (0 : ℂ) ^ (1 / 2 : ℂ) = 0 := zero_cpow (by norm_num)
    have ht : Tendsto (fun q : ℂ ↦ q ^ (1 / 2 : ℂ)) (𝓝 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [evenSq_norm_cpow]
      have hc : ContinuousAt (fun q : ℂ ↦ ‖q‖ ^ (1 / 2 : ℝ)) 0 :=
        continuous_norm.continuousAt.rpow_const (Or.inr (by norm_num))
      simpa using hc.tendsto
    have hfc : ContinuousAt f 0 :=
      (hf.differentiableAt (ball_mem_nhds 0 hr)).continuousAt
    change ContinuousAt g 0
    simp only [ContinuousAt, g, h0]
    exact hfc.tendsto.comp (by rw [← h0] at ht ⊢; simpa [h0] using ht)

end QSeries.Analytic
