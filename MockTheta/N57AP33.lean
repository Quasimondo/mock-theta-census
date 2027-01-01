module

public import MockTheta.N16P306
public import QSeries.AppellLerch.MordellIntLimit
import Mathlib.Tactic

/-!
# v70 Lemma P33: the Mordell integrals `L(r, α)` for large `|α|`

`L(r, α) = ∫₀^∞ e^{−3αx²/2}·2cosh(3(r − ½)αx)/(2cosh(αx) − 1) dx` (`N16.n16_L`, the Mordell
integral of Theorem 17 of v24). For `Re α > 0` and `r = 1/5, 2/5`:

  `α·L(r, α) = ∫₀^∞ e^{−3y²/(2α)}·[cosh((3r − 2)y) + cosh((3r − 1)y)]/cosh(3y/2) dy`,

`|α·L(r, α)| ≤ C_r` and `α·L(r, α) → C_r` as `|α| → ∞`, where
`C_r = (π/3)[sec((3r − 2)π/3) + sec((3r − 1)π/3)]`. All three hold for every `r` with
`1/6 < r < 5/6` (`n57_lemmaP33_gen`), from `QSeries.AppellLerch.mul_mordellInt_eq`,
`norm_mul_mordellInt_le` and `tendsto_mul_mordellInt` with `a = 3(r − ½)`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N57

open QSeries.AppellLerch N16

/-- `C_r = (π/3)[sec((3r − 2)π/3) + sec((3r − 1)π/3)]`. -/
def n57_C (r : ℝ) : ℝ :=
  π / 3 * (1 / Real.cos ((3 * r - 2) * π / 3) + 1 / Real.cos ((3 * r - 1) * π / 3))

lemma n57_C_eq (r : ℝ) : n57_C r = mordellC (3 * (r - 1 / 2)) := by
  rw [n57_C, mordellC]
  rw [show (2 * (3 * (r - 1 / 2)) + 1) * π / 6 = (3 * r - 1) * π / 3 by ring,
    show (2 * (3 * (r - 1 / 2)) - 1) * π / 6 = (3 * r - 2) * π / 3 by ring]
  ring

lemma n57_kerR_eq (r y : ℝ) : mordellKerR (3 * (r - 1 / 2)) y =
    (Real.cosh ((3 * r - 2) * y) + Real.cosh ((3 * r - 1) * y)) / Real.cosh (3 * y / 2) := by
  rw [mordellKerR, show 3 * (r - 1 / 2) + 1 / 2 = 3 * r - 1 by ring,
    show 3 * (r - 1 / 2) - 1 / 2 = 3 * r - 2 by ring, show 3 / 2 * y = 3 * y / 2 by ring, add_comm]

/-- Lemma P33 of v70 for every `r` with `1/6 < r < 5/6`. -/
theorem n57_lemmaP33_gen {r : ℝ} (hr1 : 1 / 6 < r) (hr2 : r < 5 / 6) :
    (∀ α : ℂ, 0 < α.re → α * n16_L r α = ∫ y in Ioi (0 : ℝ), cexp (-(3 * (y : ℂ) ^ 2 / (2 * α))) *
      (((Real.cosh ((3 * r - 2) * y) + Real.cosh ((3 * r - 1) * y)) /
        Real.cosh (3 * y / 2) : ℝ) : ℂ)) ∧
    (∀ α : ℂ, 0 < α.re → ‖α * n16_L r α‖ ≤ n57_C r) ∧
    Tendsto (fun α : ℂ ↦ α * n16_L r α) (comap (‖·‖) atTop ⊓ 𝓟 {α : ℂ | 0 < α.re})
      (𝓝 (n57_C r : ℂ)) := by
  have ha : |3 * (r - 1 / 2)| < 1 := by rw [abs_lt]; constructor <;> linarith
  refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_, ?_⟩
  · rw [n16_L, mul_mordellInt_eq ha.le hα]
    simp_rw [n57_kerR_eq]
  · rw [n57_C_eq]; exact norm_mul_mordellInt_le ha hα
  · rw [n57_C_eq]; exact tendsto_mul_mordellInt ha

/-- **Lemma P33** of v70: for `Re α > 0` and `r = 1/5, 2/5`,
`α·L(r, α) = ∫₀^∞ e^{−3y²/(2α)}·[cosh((3r − 2)y) + cosh((3r − 1)y)]/cosh(3y/2) dy`, so
`|α·L(r, α)| ≤ C_r` and `α·L(r, α) → C_r` as `|α| → ∞`.

[formalises: v70 Lemma P33]

Scope: `L(r, α) = N16.n16_L r α`, the Mordell integral of Theorem 17 of v24; `C_r = n57_C r`
(with `sec = 1/cos`); "`|α| → ∞`" is the filter `comap ‖·‖ atTop ⊓ 𝓟 {Re α > 0}`. As in the
text; the general form `n57_lemmaP33_gen` covers every `r ∈ (1/6, 5/6)`. -/
theorem n57_lemmaP33 {r : ℝ} (hr : r = 1 / 5 ∨ r = 2 / 5) :
    (∀ α : ℂ, 0 < α.re → α * n16_L r α = ∫ y in Ioi (0 : ℝ), cexp (-(3 * (y : ℂ) ^ 2 / (2 * α))) *
      (((Real.cosh ((3 * r - 2) * y) + Real.cosh ((3 * r - 1) * y)) /
        Real.cosh (3 * y / 2) : ℝ) : ℂ)) ∧
    (∀ α : ℂ, 0 < α.re → ‖α * n16_L r α‖ ≤ n57_C r) ∧
    Tendsto (fun α : ℂ ↦ α * n16_L r α) (comap (‖·‖) atTop ⊓ 𝓟 {α : ℂ | 0 < α.re})
      (𝓝 (n57_C r : ℂ)) := by
  rcases hr with rfl | rfl
  · exact n57_lemmaP33_gen (by norm_num) (by norm_num)
  · exact n57_lemmaP33_gen (by norm_num) (by norm_num)

end MockTheta.N57
