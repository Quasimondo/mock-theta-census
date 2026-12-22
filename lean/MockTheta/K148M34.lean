module

public import MockTheta.K145Misc
public import MockTheta.K154Cor29
import Mathlib.Tactic

/-!
# Observation M34 of v148: (b) and the whole observation

(a) is Theorem 144 of v149 (`observationM34_a`), (b) is Corollary 29 (a) of v154.
-/

open PowerSeries Finset
open scoped QTheory PowerSeries.DiscreteTopology

@[expose] public section

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS MockTheta.KM

variable {K : Type*} [Field K]

/-- **Observation M34 (b)** (v148): `Π(z) = E(z)·(S(z) + L(sz) + L(s/z))`, where
`Π(z) = Σ_κ H_κ(z)·Q^{−κ/2}π_κ/(Q)_κ`.

Scope: as `corollary29_a` (v154): in `K[z, z⁻¹][[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`;
`Q^{−κ/2}π_κ` is `km_πs κ`, `S` is `km_S`, `L(sz)`, `L(s/z)` are `Lsz`, `Lszi`; `Π` is the value
of the `HasSum`. The form "coefficient of `z^r` in `S − Π/E` is `g_r`" for `|r| ≤ 12`, and the
closed form of `g_r`, are not stated separately.

[formalises: v148 Observation M34 (b)] -/
theorem observationM34_b (h2 : (2 : K) ≠ 0) :
    HasSum (fun κ ↦ ι (Pinv κ * km_πs κ) * H κ) (E * (km_S + Lsz + Lszi) : ZR K) :=
  corollary29_a h2

/-- **Observation M34** (v148), (a) and (b): `observationM34_a` and `observationM34_b`.

Scope: as the two parts: in `K[z, z⁻¹][[s]]`, `Q = s²`, `K` a field with `2 ≠ 0`; (a) for every
`κ` (the text verifies `κ ≤ 60`), the first of its two forms.

[formalises: v148 Observation M34] -/
theorem observationM34 (h2 : (2 : K) ≠ 0) :
    (∀ κ : ℕ, (uK κ : K⟦X⟧) = -(C (2⁻¹ : K) * (X ^ κ * CT (Θ * (E * (H κ * Lsz)))))) ∧
    HasSum (fun κ ↦ ι (Pinv κ * km_πs κ) * H κ) (E * (km_S + Lsz + Lszi) : ZR K) :=
  ⟨observationM34_a h2, observationM34_b h2⟩

end MockTheta.V152
