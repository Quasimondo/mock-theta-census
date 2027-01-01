module

public import MockTheta.N76MP298
public import MockTheta.N76FP305
import Mathlib.Tactic

/-!
# v232 Lemma P305 with Theorem 240 of v230 proved

`n76_lemP305` with its hypothesis Theorem 240 (b) supplied by `n76_thm240_full`; only
Lemma P304 (b) (`n76_HypP304 Λ`) remains as a hypothesis.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric

noncomputable section

namespace MockTheta.N76

open MockTheta.V210

/-- **Lemma P305** of v232, (a) and (b), with Theorem 240 (b) of v230 proved (`n76_thm240_full`);
the scope is that of `n76_lemP305`.

[formalises: v232 Lemma P305 (given Lemma P304 (b))] -/
theorem n76_lemP305_of_P304 {Λ : ℝ} (hP304 : n76_HypP304 Λ) :
    (∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ t₀ → |σ| ≤ Λ → 1 ≤ J →
      ‖V189.gc 1 ((t : ℂ) * (1 + σ * I)) - ((√(2 / √5) : ℝ) : ℂ) *
          cexp (A0 / ((t : ℂ) * (1 + σ * I))) *
          ∑ j ∈ Finset.range J, V190.aP j * ((t : ℂ) * (1 + σ * I)) ^ j‖ ≤
        C * (√t)⁻¹ * Real.exp (0.032 / t) +
        C * (1 + Real.exp (A0 * (1 / ((t : ℂ) * (1 + σ * I))).re) *
            (J * n76_pMJ J (1 / ((t : ℂ) * (1 + σ * I))).re))) ∧
    ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → |σ| ≤ Λ →
      ‖V189.gc 1 ((t : ℂ) * (1 + σ * I))‖ ≤
        C * (√t)⁻¹ * (Real.exp (A0 * (1 / ((t : ℂ) * (1 + σ * I))).re) +
          Real.exp (0.032 / t)) := by
  obtain ⟨K, -, hK, -⟩ := n76_thm240_full.2.1
  exact n76_lemP305 ⟨K, hK⟩ hP304

end MockTheta.N76
