module

public import QSeries.Analytic.SumPathFormula
import Mathlib.Tactic

/-!
# v231 Lemma P301: the summation formula with the kernels `e^{±2πix}/(1 − e^{±2πix})`

The statement of the text, from `QSeries.Analytic.sumPath_hasSum`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N76

open QSeries.Analytic

/-- **Lemma P301** of v231. Let `η > 0` and `f` holomorphic on an open set containing
`{Re x ≥ ½, |Im x| ≤ η}` with `|f(x)| ≤ C/(1 + |x|²)` there; let `0 < η₊, η₋ ≤ η` and
`−η ≤ η₀ ≤ η`. Then `Σ_{j≥1} f(j) = ∫_{Γ(η₀)} f + ∫_{Γ(η₊)} f·e^{2πix}/(1 − e^{2πix})
+ ∫_{Γ(−η₋)} f·e^{−2πix}/(1 − e^{−2πix})`, `Γ(c)` the path from `½` to `½ + ic` and then
along the horizontal half-line to `+∞ + ic`.

Scope: `∫_{Γ(c)} g` is `sumPath_int g c = i∫_0^c g(½ + iy) dy + ∫_{(½, ∞)} g(x + ic) dx` (the
horizontal part a Lebesgue integral over the half-line); "analytic in a neighbourhood" is
`DifferentiableOn ℂ f U` for an open `U` containing the half-strip; the sum is a `HasSum`.
[formalises: v231 Lemma P301] -/
theorem n76_P301 {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {η C : ℝ} (hS : ∀ x : ℂ, 1 / 2 ≤ x.re → |x.im| ≤ η → x ∈ U)
    (hb : ∀ x : ℂ, 1 / 2 ≤ x.re → |x.im| ≤ η → ‖f x‖ ≤ C / (1 + ‖x‖ ^ 2))
    {η₀ ηp ηm : ℝ} (hp : 0 < ηp) (hp' : ηp ≤ η) (hm : 0 < ηm) (hm' : ηm ≤ η)
    (h0 : -η ≤ η₀) (h0' : η₀ ≤ η) :
    HasSum (fun j : ℕ ↦ f ((j : ℂ) + 1))
      (sumPath_int f η₀ +
        sumPath_int (fun x ↦ f x * (cexp (2 * π * I * x) / (1 - cexp (2 * π * I * x)))) ηp +
        sumPath_int (fun x ↦ f x * (cexp (-(2 * π * I * x)) / (1 - cexp (-(2 * π * I * x)))))
          (-ηm)) :=
  sumPath_hasSum hU hf hS hb hp hp' hm hm' (abs_le.2 ⟨h0, h0'⟩)

end MockTheta.N76
