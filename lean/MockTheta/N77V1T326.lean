module

public import MockTheta.N21Thm17
import Mathlib.Tactic

/-!
# v283 Theorem 326 on `Re t > 0`

`n77_v1_t326_re`: for `Re t > 0`, `M₀ = B₀ = (60t/π)^{1/2}L(1/5, 10t)`,
`M₁ = B₁ = (60t/π)^{1/2}L(2/5, 10t)`, and the equivalent forms of `J(1/b)`, `J(b + 1/b)`. On
`Re t > 0` the statement is v24 Theorem 17 (`N21.n21_thm17`).
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular MockTheta.N16 MockTheta.N21
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- **v283 Theorem 326 on `Re t > 0`**: `M₀(t) = B₀(t) = (60t/π)^{1/2}L(1/5, 10t)` and
`M₁(t) = B₁(t) = (60t/π)^{1/2}L(2/5, 10t)`; equivalently
`J(1/b) = e^{−πi/4}(√15t/π)q^{−1/60}p^{1/24}L(2/5, 10t)` and
`J(b + 1/b) = e^{−πi/4}(√15t/π)q^{−19/60}p^{1/24}L(1/5, 10t)`.

Scope: only `Re t > 0` (`Im x > 0`, `t = N16.n16_t x`), with `M₁`, `M₀` the kernel integrals
`N21.n21_M x δ 0`, `N21.n21_M x δ 1` for any admissible `δ`; the cut plane `ℂ ∖ (−∞, 0]` and the
ray `t = −i|t|` are not formalised (the kernel integrals are defined for `Im x > 0` only). On
`Re t > 0` the statement is literally v24 Theorem 17, and this is `N21.n21_thm17`, proved from
the transformation laws (Zwegers' method), not by the direct route of the text (Lemmas
P395–P397 and the maximum modulus argument).
[formalises: v283 Theorem 326 (for Re t > 0)] -/
theorem n77_v1_t326_re {x : ℂ} {δ : ℝ} (hx : 0 < x.im) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b x)) :
    n21_M x δ 1 = (60 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (1 / 5) (10 * n16_t x) ∧
    n21_M x δ 0 = (60 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (2 / 5) (10 * n16_t x) ∧
    n21_J x δ (1 / z9_b x) = cexp (-(π * I / 4)) * ((√15 : ℝ) * n16_t x / π) *
      qOf (-x / 60) * qOf (-1 / x / 48) * n16_L (2 / 5) (10 * n16_t x) ∧
    n21_J x δ (z9_b x + 1 / z9_b x) = cexp (-(π * I / 4)) * ((√15 : ℝ) * n16_t x / π) *
      qOf (-19 * x / 60) * qOf (-1 / x / 48) * n16_L (1 / 5) (10 * n16_t x) := by
  obtain ⟨h0, h1, h2, h3⟩ := n21_thm17 hx hδ hδ'
  exact ⟨h1, h0, h2, h3⟩

end MockTheta.N77
