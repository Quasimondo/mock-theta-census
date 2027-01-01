module

public import MockTheta.N60EShape
public import QSeries.Modular.WronskianBound
import Mathlib.Tactic

/-!
# Proposition W of v68: the Wronskian bound

For `v = (v₁, …, v_d)` holomorphic on `Im τ > 0` with linearly independent components of the
shapes `q^{λ_j}·ps(q)` and `v(−1/τ) = (−iτ)^k·ρ·v(τ)` (`k` real, `ρ` constant):
`λ₁ + … + λ_d ≤ d(k + d − 1)/12`. This is `QSeries.Modular.wronskian_bound` (generic part:
`QSeries.Analytic.WronskianDet` for the Wronskian, `QSeries.Modular.NormValence` for the valence
bound (V) in real weight).
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N73

/-- **Proposition W** (the Wronskian bound). Let `v = (v₁, …, v_d)ᵀ` be holomorphic on the
half-plane with linearly independent components, `v_j` of the shape `q^{λ_j}·ps(q)`, and
`v(−1/τ) = (−iτ)^k·ρ·v(τ)` with a constant matrix `ρ`. Then `λ₁ + … + λ_d ≤ d(k + d − 1)/12`.

Scope: "`v_j` has the shape `q^{λ_j}·ps(q)`" is `n60e_Shape λ_j 1 v_j`
(`v_j(τ) = e^{2πiλ_jτ}·F_j(q)` on `Im τ > 0`, `F_j` holomorphic on the unit disc; this includes
holomorphy of `v_j`); `λ_j` and
`k` are real; linear independence is over `ℂ` as functions on `Im τ > 0`. The proof follows the
text: `ρ² = 1`, the Wronskian `𝒲 ≢ 0` of weight `K = d(k + d − 1)` in the sense
`|𝒲(−1/τ)| = |τ|^K·|𝒲(τ)|`, and the valence bound (V) in real weight for `|·|`-laws.
[formalises: v68 Proposition W] -/
theorem n73a_propW {d : ℕ} {v : Fin d → ℂ → ℂ} {l : Fin d → ℝ} {k : ℝ}
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hshape : ∀ j, N60.n60e_Shape (l j) 1 (v j))
    (hind : ∀ c : Fin d → ℂ, (∀ τ : ℂ, 0 < τ.im → ∑ j, c j * v j τ = 0) → c = 0)
    (hlaw : ∀ τ : ℂ, 0 < τ.im → ∀ i,
      v i (-1 / τ) = (-I * τ) ^ (k : ℂ) * ∑ j, ρ i j * v j τ) :
    ∑ j, l j ≤ d * (k + d - 1) / 12 := by
  refine QSeries.Modular.wronskian_bound (fun j ↦ ?_) hind hlaw
  obtain ⟨F, hF, hv⟩ := hshape j
  exact ⟨F, hF, fun τ hτ ↦ by
    rw [hv τ hτ, QSeries.Modular.qOf, Nat.cast_one, div_one]⟩

end MockTheta.N73
