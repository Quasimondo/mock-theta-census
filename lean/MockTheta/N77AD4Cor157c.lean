module

public import MockTheta.N77AD4Grow2
public import MockTheta.N77AD2Cor157a
import Mathlib.Tactic

/-!
# v288 Corollary 157 (3), whole

The three statements of (3): the inside growth `n77_ad4_cor157_grow_in`, the outside growths
`n77_ad4_cor157_grow_out` and the limit `𝒞₁⋆(e^{+t}) → −1` from `n77_ad2_cor157_limits`.
-/

@[expose] public section

open Filter Topology Complex Real

noncomputable section

namespace MockTheta.N77

/-- **v288 Corollary 157 (3)**: as `t → 0⁺`,
`𝒞₁(e^{−t}) = √(3π/t)e^{π²/(36t)}(1 + O(t^{1/2}e^{−π²/(36t)}))`,
`𝒞₁(e^{+t}) = (2√2)^{−1}e^{5π²/(36t)}(1 + O(t))`,
`𝒞₁⁽²⁾(e^{+t}) = 3(2√2)^{−1}e^{5π²/(36t)}(1 + O(t))` and
`𝒞₁⋆(e^{+t}) → −1` (`e^{+t}` is `(e^{−t})⁻¹`).

Scope: each `O` holds with one constant on `0 < t ≤ 1/2`; `ω` is any root of `ω² + ω + 1 = 0`.
[formalises: v288 Corollary 157 (part 3)] -/
theorem n77_ad4_cor157_three {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) :
    (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      ‖n77_ad1_C1 (rexp (-t) : ℂ) / ((√(3 * π / t) * rexp (π ^ 2 / (36 * t)) : ℝ) : ℂ) - 1‖ ≤
        C * (√t * rexp (-(π ^ 2 / (36 * t))))) ∧
    (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      ‖n77_ad1_C1 ((rexp (-t) : ℂ))⁻¹ / (n77_ad4_N t : ℂ) - 1‖ ≤ C * t ∧
      ‖n77_ad1_C1two ((rexp (-t) : ℂ))⁻¹ / (3 * (n77_ad4_N t : ℂ)) - 1‖ ≤ C * t) ∧
    Tendsto (fun t : ℝ ↦ n77_ad1_C1star ω ((rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 (-1)) :=
  ⟨n77_ad4_cor157_grow_in, n77_ad4_cor157_grow_out, (n77_ad2_cor157_limits hω).2.2.1⟩

end MockTheta.N77
