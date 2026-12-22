module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# v89 Lemma P62: the `q`-logarithm

For the operator `L₋₁u = u − (z/B)·σu + (z/B²)·σ²u`, `(σu)(z) = u(z/B)`, of the member `E = −1`:
if `L₋₁u = 0` and `ℓ` is a `q`-logarithm (`σℓ = ℓ + 1`, as `λ(−cz)` by (λ1)), then
`L₋₁[(z∂_z + ℓ)·u] = (z/B²)·σ²u`.
-/

@[expose] public section

namespace MockTheta.V89

/-- `L₋₁u(z) = u(z) − (z/B)·u(z/B) + (z/B²)·u(z/B²)`. -/
noncomputable def ve_L (B : ℂ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  u z - z / B * u (z / B) + z / B ^ 2 * u (z / B ^ 2)

lemma ve_hasDerivAt_comp {u : ℂ → ℂ} {c z : ℂ} (h : DifferentiableAt ℂ u (z / c)) :
    HasDerivAt (fun w ↦ u (w / c)) (deriv u (z / c) * (1 / c)) z := by
  have := h.hasDerivAt.comp z ((hasDerivAt_id z).div_const c)
  simpa [Function.comp_def, one_div] using this

/-- **Lemma P62** (v89): if `L₋₁u = 0` on an open set `U` with `U/B ⊆ U`, `u` holomorphic there,
and `ℓ(z/B) = ℓ(z) + 1` on `U`, then `L₋₁[(z∂_z + ℓ)u] = (z/B²)·u(z/B²)` on `U`.

Scope: `u`, `ℓ` on an open `U ⊆ ℂ` stable under `z ↦ z/B`, `B ≠ 0`; `ℓ` is any function with
`σℓ = ℓ + 1` on `U` (for `ℓ(z) = λ(−cz)` this is (λ1) of v89, which is the only property of `λ`
the proof uses); `u` holomorphic on `U` (in v89 `u` is meromorphic: take `U` off its poles).

[formalises: v89 Lemma P62] -/
theorem lemmaP62 {B : ℂ} (hB : B ≠ 0) {U : Set ℂ} (hU : IsOpen U)
    (hσ : ∀ z ∈ U, z / B ∈ U) {u ℓ : ℂ → ℂ} (hu : DifferentiableOn ℂ u U)
    (hL : ∀ z ∈ U, ve_L B u z = 0) (hℓ : ∀ z ∈ U, ℓ (z / B) = ℓ z + 1) {z : ℂ} (hz : z ∈ U) :
    ve_L B (fun w ↦ w * deriv u w + ℓ w * u w) z = z / B ^ 2 * u (z / B ^ 2) := by
  have hz1 := hσ z hz
  have hz2 : z / B ^ 2 ∈ U := by rw [pow_two, ← div_div]; exact hσ _ hz1
  have d0 := (hu z hz).differentiableAt (hU.mem_nhds hz)
  have d1 := (hu _ hz1).differentiableAt (hU.mem_nhds hz1)
  have d2 := (hu _ hz2).differentiableAt (hU.mem_nhds hz2)
  -- the derivative of `L₋₁u` at `z`
  have hD : HasDerivAt (ve_L B u)
      (deriv u z - (1 / B * u (z / B) + z / B * (deriv u (z / B) * (1 / B))) +
        (1 / B ^ 2 * u (z / B ^ 2) + z / B ^ 2 * (deriv u (z / B ^ 2) * (1 / B ^ 2)))) z := by
    have e1 := HasDerivAt.fun_mul (HasDerivAt.div_const (hasDerivAt_id' z) B)
      (ve_hasDerivAt_comp (c := B) d1)
    have e2 := HasDerivAt.fun_mul (HasDerivAt.div_const (hasDerivAt_id' z) (B ^ 2))
      (ve_hasDerivAt_comp (c := B ^ 2) d2)
    exact HasDerivAt.add (HasDerivAt.fun_sub d0.hasDerivAt e1) e2
  have h0 : HasDerivAt (ve_L B u) 0 z :=
    (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ hL w hw)
  have hd := hD.unique h0
  have l1 := hℓ z hz
  have l2 := hℓ _ hz1
  rw [div_div, ← pow_two] at l2
  have hl := hL z hz
  simp only [ve_L] at hl ⊢
  rw [l2, l1]
  have hB2 : B ^ 2 ≠ 0 := pow_ne_zero 2 hB
  field_simp at hd hl ⊢
  linear_combination z * hd + B ^ 2 * ℓ z * hl

end MockTheta.V89
