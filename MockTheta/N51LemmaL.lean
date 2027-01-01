module

public import QSeries.Analytic.LaplaceMethod
import Mathlib.Tactic

/-!
# v19 Lemma L: Laplace's method with complex `t`

The tagged form of `QSeries.Analytic.laplace_method_rel`. The contour is parametrised by
`s ∈ ℝ` (on the straight piece through the saddle `w* = w(0)` with direction `d`: `w = w* + s·d`),
and the exponent `V` and the integrand `E` (times `dw/ds`) are functions of `s`.
-/

@[expose] public section

open Complex MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N51

/-- **Lemma L** of v19 (Laplace's method): if, in the contour parameter `s`,
`V(s) = V₀ + A₂s²/2 + A₃s³ + O(s⁴)` near `0` (`A₂ = V″(w*)d²`), (L1)
`Re((V(s) − V₀)·|t|/t) ≤ −c·min(s², |s|)` and (L2) `|E| ≤ C·e^{C|s|}·|e^{V/t}|`,
`E = e^{V/t}(1 + O(|t|))` for `|s| ≤ r`, then
`∫ E ds = (2πt/(−A₂))^{1/2}·e^{V₀/t}·(1 + O(|t|))`, uniformly.

Scope: the contour is parametrised by `s ∈ ℝ`, `w = w* + s·d` near `w*`, and (L1), (L2) are
stated in `s` (a contour of several smooth pieces is reparametrised over `ℝ`, the factor `dw/ds`
put into `E`); `t` complex with `0 < |t| ≤ T₀`, the constants uniform in `V₀`, in `A₂` with
`0 < |A₂| ≤ A` and in `A₃` with `|A₃| ≤ Φ₃`; principal square root, which for `d = 1` is the one
of the text (the text's root is `d·(2πt/(−V″d²))^{1/2}`, with `d` put into `E`).
[formalises: v19 Lemma L] -/
theorem n51_lemmaL {c r C₄ Φ3 C A : ℝ} (hc : 0 < c) (hr : 0 < r) (hC₄ : 0 ≤ C₄)
    (hΦ3 : 0 ≤ Φ3) (hC : 0 ≤ C) (hA : 0 < A) :
    ∃ T₀ > 0, ∃ K : ℝ, ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ T₀ → ∀ (V0 A2 A3 : ℂ) (V f : ℝ → ℂ),
      A2 ≠ 0 → ‖A2‖ ≤ A → ‖A3‖ ≤ Φ3 → Measurable V → AEStronglyMeasurable f →
      (∀ s : ℝ, |s| ≤ r → ‖V s - V0 - A2 / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4) →
      (∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|)) →
      (∀ s : ℝ, ‖f s‖ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖) →
      (∀ s : ℝ, |s| ≤ r → ‖f s - cexp (V s / t)‖ ≤ C * ‖t‖ * ‖cexp (V s / t)‖) →
      Integrable f ∧ ‖(∫ s, f s) - (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t)‖ ≤
        K * ‖t‖ * ‖(2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t)‖ :=
  QSeries.Analytic.laplace_method_rel hc hr hC₄ hΦ3 hC hA

end MockTheta.N51
