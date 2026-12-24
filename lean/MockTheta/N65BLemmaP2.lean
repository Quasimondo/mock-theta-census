module

public import QSeries.Modular.MordellPeriod
import Mathlib.Tactic

/-!
# Lemma P2 (v51): a Mordell integral is a period integral

For real `c` let `ϑ_c(z) = Σ_{n≥0} (−1)ⁿ(n + ½)cos(2πc(n + ½))e^{πi(n+½)²z}`
(`QSeries.Modular.mordellTheta`). For `Im σ > 0` and `|c| < ½`,

  `∫_ℝ e^{πiσw²}·cosh(2πcw)/cosh(πw) dw = 2e^{−πi/4}·∫₀^{i∞} ϑ_c(z)·(z + σ)^{−1/2} dz`

(`n65b_lemmaP2`, from `QSeries.Modular.mordell_eq_period`). The proof in Lean is not the
partial-fraction proof of the text: the transformation of `ϑ_c` on the imaginary axis
(Mathlib's `jacobiTheta₂'_functional_equation`) makes `∫₀^∞ ϑ_c(iy)e^{−πw²y} dy` a sum of
Laplace transforms `∫₀^∞ y^{−3/2}e^{−A/y−By} dy = √(π/A)e^{−2√(AB)}`, i.e. a geometric series
equal to `½·cosh(2πcw)/cosh(πw)`; then Fubini and the Gaussian integral.
-/

@[expose] public section

open Complex Set MeasureTheory QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N65

/-- **Lemma P2** of v51: for `Im σ > 0` and `|c| < ½`,
`∫_ℝ e^{πiσw²}·cosh(2πcw)/cosh(πw) dw = 2e^{−πi/4}·∫₀^{i∞} ϑ_c(z)·(z + σ)^{−1/2} dz`.

Scope: `ϑ_c = QSeries.Modular.mordellTheta c`; the path `0 → i∞` is `z = it`, `t > 0`
(`dz = i dt`), the root is the principal one; the statement is the text's, nothing omitted.

[formalises: v51 Lemma P2] -/
theorem n65b_lemmaP2 {σ : ℂ} (hσ : 0 < σ.im) {c : ℝ} (hc : |c| < 1 / 2) :
    ∫ w : ℝ, cexp (π * I * σ * w ^ 2) *
        ((Real.cosh (2 * π * c * w) / Real.cosh (π * w) : ℝ) : ℂ) =
      2 * cexp (-(π * I / 4)) *
        ∫ t in Ioi (0 : ℝ), I * (I * t + σ) ^ (-(1 / 2 : ℂ)) * mordellTheta c (I * t) :=
  mordell_eq_period hσ hc

end MockTheta.N65

end
