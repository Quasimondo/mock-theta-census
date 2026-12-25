module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic

/-!
# Analytic implicit and inverse functions in one variable

* `exists_analyticAt_implicit`: the real-analytic implicit function theorem for a scalar
  equation `F(x, y) = F(x₀, y₀)` in two real variables, `F` analytic at `(x₀, y₀)` and
  `∂F/∂y(x₀, y₀) ≠ 0`: there is a function `ψ` analytic at `x₀` with `ψ(x₀) = y₀` and
  `F(x, ψ(x)) = F(x₀, y₀)` near `x₀`. (Mathlib's implicit function theorem for `ContDiff 𝕜 n`
  with `n = ω`, which is analyticity.)
* `analyticAt_of_eventually_leftInverse`: a function `g` with `g(f(x)) = x` near `x₀`, `f`
  analytic at `x₀` with `f′(x₀) ≠ 0`, is analytic at `f(x₀)`.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff

noncomputable section

namespace QSeries.Analytic

/-- **Real-analytic implicit function theorem** (scalar, two variables): if `F : ℝ × ℝ → ℝ` is
analytic at `(x₀, y₀)` and `y ↦ F(x₀, y)` has the derivative `c ≠ 0` at `y₀`, there is `ψ`,
analytic at `x₀`, with `ψ(x₀) = y₀` and `F(x, ψ(x)) = F(x₀, y₀)` for `x` near `x₀`. -/
theorem exists_analyticAt_implicit {F : ℝ × ℝ → ℝ} {x₀ y₀ c : ℝ}
    (hF : AnalyticAt ℝ F (x₀, y₀)) (hc : HasDerivAt (fun y ↦ F (x₀, y)) c y₀) (hc0 : c ≠ 0) :
    ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ x₀ ∧ ψ x₀ = y₀ ∧
      ∀ᶠ x in 𝓝 x₀, F (x, ψ x) = F (x₀, y₀) := by
  have cdf : ContDiffAt ℝ ω F (x₀, y₀) := hF.contDiffAt
  have hd : HasFDerivAt F (fderiv ℝ F (x₀, y₀)) (x₀, y₀) := hF.differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun y ↦ F (x₀, y)) (fderiv ℝ F (x₀, y₀) (0, 1)) y₀ := by
    have : HasDerivAt (fun y : ℝ ↦ ((x₀, y) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) y₀ :=
      (hasDerivAt_const y₀ x₀).prodMk (hasDerivAt_id y₀)
    exact hd.comp_hasDerivAt y₀ this
  have heq : fderiv ℝ F (x₀, y₀) (0, 1) = c := hline.unique hc
  have hinv : (fderiv ℝ F (x₀, y₀) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    have e : fderiv ℝ F (x₀, y₀) ∘L .inr ℝ ℝ ℝ =
        ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc0)) : ℝ →L[ℝ] ℝ) := by
      ext; simp [heq]
    rw [e]; exact ⟨_, rfl⟩
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨cdf.implicitFunction pn hinv, (cdf.contDiffAt_implicitFunction pn hinv).analyticAt,
    cdf.implicitFunction_apply_self pn hinv, cdf.eventually_apply_implicitFunction pn hinv⟩

/-- A left inverse of an analytic function with nonzero derivative is analytic: if `f` is
analytic at `x₀`, `f′(x₀) ≠ 0` and `g(f(x)) = x` near `x₀`, then `g` is analytic at `f(x₀)`. -/
theorem analyticAt_of_eventually_leftInverse {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {f g : 𝕜 → 𝕜} {x₀ : 𝕜} (hf : AnalyticAt 𝕜 f x₀)
    (hf' : deriv f x₀ ≠ 0) (hg : ∀ᶠ x in 𝓝 x₀, g (f x) = x) : AnalyticAt 𝕜 g (f x₀) := by
  rw [← analyticAt_comp_iff_of_deriv_ne_zero hf hf']
  exact analyticAt_id.congr (hg.mono fun x hx ↦ hx.symm)

end QSeries.Analytic
