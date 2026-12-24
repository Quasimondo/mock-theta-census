module

public import QSeries.Analytic.DecreasingLaplaceSum
import Mathlib.Tactic

/-!
# v71 Lemma P34: Laplace-type sums with a decreasing density

The statement and proof are generic and live in `QSeries.Analytic.DecreasingLaplaceSum`
(`laplaceSum_exists_max`, `laplaceSum_bounds`); here they are combined into the statement of the
text.
-/

@[expose] public section

open Set MeasureTheory

noncomputable section

namespace MockTheta.N60

open QSeries.Analytic

/-- **Lemma P34** of v71: let `a > 0`, `b` real, `β > 0`, `0 < α ≤ β`, `m ∈ {0, 1}`, and let
`g : (0, ∞) → (0, ∞)` be decreasing with `∫₀^∞ g < ∞` and `g(s) ≤ C₀(1 + log(1/s))` for `s ≤ 1`.
Put `G(ξ) = ∫₀^ξ g`, `Φ(ξ) = −aξ² + G(βξ)/β`, and let `Φ* = Φ(ξ*)` be the maximum of `Φ` on
`ξ ≥ 0`. For `0 < ε ≤ ε₀` and `n ≥ 0` let
`T_n = exp(−aεn² − bεn + Σ_{k=0}^{n−1+m} g((α + kβ)ε))`. Then
`c·ε^κ·e^{Φ*/ε} ≤ T_{n*} ≤ Σ_n T_n ≤ C·ε^{−κ}·e^{Φ*/ε}`, where `n* = ⌊ξ*/ε⌋`.

Scope: `g : ℝ → ℝ` with the hypotheses on `(0, ∞)` (`IntegrableOn g (Ioi 0)` for
`∫₀^∞ g < ∞`), `G = lapG g`, `Φ = lapPhi g a β`, `T_n = lapT g a b α β m ε n`. The existence of
the maximum is proved (first conjunct), and the bounds hold for every maximiser `ξ*` and every
`ε₀ > 0` with `c, C, κ > 0` depending on the data and `ε₀`, together with the convergence of
`Σ T_n`. Nothing of the lemma is left out.

[formalises: v71 Lemma P34] -/
theorem n60_lemmaP34 {g : ℝ → ℝ} {C₀ a b α β : ℝ} {m : ℕ} (hpos : ∀ s, 0 < s → 0 < g s)
    (hanti : AntitoneOn g (Ioi 0)) (hint : IntegrableOn g (Ioi 0))
    (hlog : ∀ s, 0 < s → s ≤ 1 → g s ≤ C₀ * (1 + Real.log (1 / s)))
    (ha : 0 < a) (hα : 0 < α) (hαβ : α ≤ β) (hm : m ≤ 1) :
    (∃ ξs, 0 ≤ ξs ∧ ∀ ξ, 0 ≤ ξ → lapPhi g a β ξ ≤ lapPhi g a β ξs) ∧
    ∀ ξs, 0 ≤ ξs → (∀ ξ, 0 ≤ ξ → lapPhi g a β ξ ≤ lapPhi g a β ξs) → ∀ ε₀ > 0,
      ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
        Summable (lapT g a b α β m ε) ∧
        c * ε ^ κ * Real.exp (lapPhi g a β ξs / ε) ≤ lapT g a b α β m ε ⌊ξs / ε⌋₊ ∧
        lapT g a b α β m ε ⌊ξs / ε⌋₊ ≤ ∑' n, lapT g a b α β m ε n ∧
        ∑' n, lapT g a b α β m ε n ≤ C * ε ^ (-κ) * Real.exp (lapPhi g a β ξs / ε) :=
  ⟨laplaceSum_exists_max hpos hint ha hα hαβ, fun _ hξs hmax _ hε₀ ↦
    laplaceSum_bounds hpos hanti hint hlog ha hα hαβ hm hξs hmax hε₀⟩

end MockTheta.N60
