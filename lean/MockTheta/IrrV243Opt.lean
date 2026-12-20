module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# v243 Lemma P328 (b2): `κ = 1` is the strict optimum

With `D(κ) = δ(2 + κ²/2)` for `κ ≤ 1`, `D(κ) = δ(1 + κ + κ²/2)` for `κ ≥ 1`,
`E(κ) = δ(3/2 + 2κ)`, `β(κ) = E(κ) − D(κ) + δ c₀` and `μ(κ) = E(κ)/β(κ)`:
for `0 ≤ c₀ < 3/4`, `β(1) > 0`, `μ(1) = (7/2)/(1 + c₀)`, and `μ(1) < μ(κ)` for every
`κ > 0`, `κ ≠ 1`, with `β(κ) > 0`.

The proof clears denominators: `E(κ)(1 + c₀) − (7/2)β(κ)/δ` factors as
`(κ − 1)(7κ/4 − 13/4 + 2c₀)` on `(0, 1]` and as `(κ − 1)(7κ/4 + 1/4 + 2c₀)` on `[1, ∞)`.
-/

@[expose] public section

namespace MockTheta.V243

/-- The degree exponent `D(κ)` of v243 Lemma P328 (b1). -/
noncomputable def optD (δ κ : ℝ) : ℝ :=
  if κ ≤ 1 then δ * (2 + κ ^ 2 / 2) else δ * (1 + κ + κ ^ 2 / 2)

/-- The remainder exponent `E(κ)` of v243 Lemma P328 (b1). -/
noncomputable def optE (δ κ : ℝ) : ℝ := δ * (3 / 2 + 2 * κ)

/-- `β(κ) = E(κ) − D(κ) + δ c₀`. -/
noncomputable def optBeta (δ c0 κ : ℝ) : ℝ := optE δ κ - optD δ κ + δ * c0

/-- The irrationality-exponent function `μ(κ) = E(κ)/β(κ)`. -/
noncomputable def optMu (δ c0 κ : ℝ) : ℝ := optE δ κ / optBeta δ c0 κ

lemma optBeta_one (δ c0 : ℝ) : optBeta δ c0 1 = δ * (1 + c0) := by
  simp only [optBeta, optE, optD, le_refl, ite_true]; ring

/-- `μ(1) = (7/2)/(1 + c₀)`. -/
lemma optMu_one {δ c0 : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c0) : optMu δ c0 1 = 7 / 2 / (1 + c0) := by
  rw [optMu, optBeta_one, optE]
  field_simp
  ring

/-- **v243 Lemma P328 (b2).** For `0 ≤ c₀ < 3/4`, `κ = 1` is admissible (`β(1) > 0`), gives
`μ(1) = (7/2)/(1 + c₀)`, and is the unique strict global minimum of `μ` on
`{κ > 0 : β(κ) > 0}`. [formalises: v243 Lemma P328 (b2)] -/
theorem lemmaP328b2 {δ c0 : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c0) (hc3 : c0 < 3 / 4) :
    0 < optBeta δ c0 1 ∧ optMu δ c0 1 = 7 / 2 / (1 + c0) ∧
    ∀ κ, 0 < κ → κ ≠ 1 → 0 < optBeta δ c0 κ → optMu δ c0 1 < optMu δ c0 κ := by
  refine ⟨by rw [optBeta_one]; positivity, optMu_one hδ hc, fun κ hκ h1 hβ ↦ ?_⟩
  rw [optMu_one hδ hc, optMu, lt_div_iff₀ hβ, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  have hE : optE δ κ = δ * (3 / 2 + 2 * κ) := rfl
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have hB : optBeta δ c0 κ = δ * (c0 - 1 / 2 + 2 * κ - κ ^ 2 / 2) := by
      simp only [optBeta, optE, optD, hlt.le, ite_true]; ring
    rw [hB, hE]
    have hf : 0 < (1 - κ) * (13 / 4 - 2 * c0 - 7 * κ / 4) := by
      apply mul_pos <;> linarith
    nlinarith [mul_pos hδ hf]
  · have hB : optBeta δ c0 κ = δ * (1 / 2 + c0 + κ - κ ^ 2 / 2) := by
      simp only [optBeta, optE, optD, not_le.2 hgt, ite_false]; ring
    rw [hB, hE]
    have hf : 0 < (κ - 1) * (7 * κ / 4 + 1 / 4 + 2 * c0) := by
      apply mul_pos <;> linarith
    nlinarith [mul_pos hδ hf]

end MockTheta.V243
