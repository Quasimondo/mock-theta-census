module

public import QSeries.Analytic.LaplaceLocal
import Mathlib.Tactic

/-!
# v228 Lemma P295: Laplace's method to all orders (classical)

A thin wrapper around `QSeries.Analytic.laplace_local_all_orders`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N76

/-- **Lemma P295** of v228 (classical; Laplace's method on `[−δ, δ]` to all orders). Let
`𝔣, a₀, …, a_{K−1}` be holomorphic on the closed disc `|λ| ≤ δ₁`, `𝔣(0) = 𝔣′(0) = 0`,
`𝔣″(0) = β ≠ 0`. There are `δ* = δ₁/2` and numbers `γ₀ = a₀(0), γ₁, …` depending on `𝔣` and the
`a_k` only such that for `0 < δ ≤ δ*`, `κ > 0`, `C₀ ≥ 0` there is `C` with: if `0 < |τ| ≤ 1`,
`Re(𝔣(λ)/τ) ≥ κλ²/|τ|` for real `|λ| ≤ δ`, and `𝒜` is continuous on `[−δ, δ]` with
`|𝒜(λ) − Σ_{k<K} a_k(λ)τ^k| ≤ C₀|τ|^K` there, then
`∫_{−δ}^{δ} 𝒜·e^{−𝔣/τ} dλ = (2πτ/β)^{1/2}(Σ_{j<K} γ_jτ^j + r)` with `|r| ≤ C|τ|^K`.

Scope: "analytic on the disc" is complex differentiability on the closed disc; the set `T` of
the text is replaced by the conditions at the single `τ` (the constant does not depend on `τ`,
so this is the same statement); the root is the principal one (`cpow`), which has positive real
part here because `Re(β/τ) > 0`; `K ≥ 1`.

[formalises: v228 Lemma P295] -/
theorem n76_P295 {K : ℕ} (hK : 1 ≤ K) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) {f : ℂ → ℂ}
    {a : ℕ → ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.closedBall 0 δ₁))
    (ha : ∀ k < K, DifferentiableOn ℂ (a k) (Metric.closedBall 0 δ₁))
    (hf0 : f 0 = 0) (hf1 : deriv f 0 = 0) {β : ℂ} (hβ : deriv (deriv f) 0 = β) (hβ0 : β ≠ 0) :
    ∃ γ : ℕ → ℂ, γ 0 = a 0 0 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ / 2 → ∀ κ : ℝ, 0 < κ → ∀ C₀ : ℝ,
      0 ≤ C₀ → ∃ C : ℝ, ∀ τ : ℂ, τ ≠ 0 → ‖τ‖ ≤ 1 →
        (∀ l : ℝ, |l| ≤ δ → κ * l ^ 2 / ‖τ‖ ≤ (f l / τ).re) →
        ∀ A : ℝ → ℂ, ContinuousOn A (Icc (-δ) δ) →
        (∀ l : ℝ, |l| ≤ δ → ‖A l - ∑ k ∈ Finset.range K, a k l * τ ^ k‖ ≤ C₀ * ‖τ‖ ^ K) →
        ∃ r : ℂ, (∫ l in (-δ)..δ, A l * cexp (-f l / τ)) =
            (2 * π * τ / β) ^ (1 / 2 : ℂ) * (∑ j ∈ Finset.range K, γ j * τ ^ j + r) ∧
          ‖r‖ ≤ C * ‖τ‖ ^ K :=
  QSeries.Analytic.laplace_local_all_orders hK hδ₁ hf ha hf0 hf1 hβ hβ0

end MockTheta.N76
