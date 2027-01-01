module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-!
# A holomorphic logarithm on a disc

A holomorphic function `P` without zeros on a disc `ball c r` with `P c = 1` has a holomorphic
logarithm `Λ` with `Λ c = 0` and `exp ∘ Λ = P` on the disc (`exists_log_of_ne_zero`): `Λ` is the
primitive of `P'/P` (Morera, `DifferentiableOn.isExactOn_ball`).
-/

@[expose] public section

open Complex Set Metric Filter Topology

noncomputable section

namespace QSeries.Analytic

/-- **Holomorphic logarithm on a disc.** -/
theorem exists_log_of_ne_zero {P : ℂ → ℂ} {c : ℂ} {r : ℝ} (hP : DifferentiableOn ℂ P (ball c r))
    (hP0 : ∀ z ∈ ball c r, P z ≠ 0) (hPc : P c = 1) (hr : 0 < r) :
    ∃ Λ : ℂ → ℂ, Λ c = 0 ∧ DifferentiableOn ℂ Λ (ball c r) ∧
      ∀ z ∈ ball c r, cexp (Λ z) = P z := by
  have hd : DifferentiableOn ℂ (fun z ↦ deriv P z / P z) (ball c r) :=
    (hP.deriv isOpen_ball).div hP hP0
  obtain ⟨Λ, hΛc, hΛ⟩ := (hd.isExactOn_ball).with_val_at c 0
  have hΛd : DifferentiableOn ℂ Λ (ball c r) := fun z hz ↦
    (hΛ z hz).differentiableAt.differentiableWithinAt
  refine ⟨Λ, hΛc, hΛd, ?_⟩
  -- `P·e^{−Λ}` has derivative `0`
  set h : ℂ → ℂ := fun z ↦ P z * cexp (-Λ z)
  have hh : ∀ z ∈ ball c r, HasDerivAt h 0 z := fun z hz ↦ by
    have hPz : HasDerivAt P (deriv P z) z :=
      (hP.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have := hPz.mul ((hΛ z hz).neg.cexp)
    convert this using 1
    have := hP0 z hz
    field_simp
    ring
  have hconst : ∀ z ∈ ball c r, h z = h c := fun z hz ↦
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
      (fun w hw ↦ (hh w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hh w hw).deriv) hz (mem_ball_self hr)
  intro z hz
  have h1 := hconst z hz
  simp only [h, hPc, hΛc, neg_zero, Complex.exp_zero, mul_one] at h1
  have := Complex.exp_ne_zero (Λ z)
  rw [Complex.exp_neg] at h1
  field_simp at h1
  exact h1.symm

end QSeries.Analytic
