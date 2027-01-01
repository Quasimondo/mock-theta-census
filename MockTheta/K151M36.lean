module

public import MockTheta.K156T150
import Mathlib.Tactic

/-!
# Observation M36 (a) of v151: the first row of the kernel is a theta function in `z`

This is the first statement of Theorem 150 of v156.
-/

open PowerSeries Finset Filter Topology
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

@[expose] public section

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- **Observation M36 (a)** (v151): for `k ≥ 1`, `1 ≤ ρ ≤ k` and every integer `d`,
`ξ_{d+2(k−1)} = Q^{d+k−1}·ξ_d`, `ξ_d` the coefficient of `z^d` in `𝒳_{1,ρ}`.

Scope: as `theorem150` (v156): in `K[z, z⁻¹][[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`; `ξ_d` is
`km_ξ k ρ d`, the relation stated in `K((s))` (`km_Lp`). The text says `k ≥ 2` implicitly through
`M(k, k+1)`; here every `k` with `1 ≤ ρ ≤ k`. The words "theta functions of degree `2(k − 1)`"
are the interpretation of the relation and are not stated.

[formalises: v151 Observation M36 (a)] -/
theorem observationM36_a (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k)
    (d : ℤ) : km_Lp (km_ξ (K := K) k ρ (d + 2 * ((k : ℤ) - 1))) =
      ((sL : K⸨X⸩) ^ 2) ^ (d + k - 1) * km_Lp (km_ξ k ρ d) :=
  (theorem150 h2 k ρ hρ1 hρ).1 d

end MockTheta.KM
