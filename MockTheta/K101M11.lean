module

public import MockTheta.K151C27
import Mathlib.Tactic

/-!
# v101 Observation M11 and v102 Observation M13

`R_{k,ℓ} = T_{k,ℓ}` and `R^{(3)}_{k,ℓ} = T^{(3)}_{k,ℓ}` for `k = 2, 3` (M11) and `k = 4, 5` (M13):
the cases of Corollary 27 (b) of v151 (`corollary27`).
-/

open Finset PowerSeries
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- The statement `R_{k,ℓ} = T_{k,ℓ}`, `R^{(3)}_{k,ℓ} = T^{(3)}_{k,ℓ}` for `k = K' + 2` and all
`1 ≤ ℓ ≤ k`, with `T_{k,ℓ} = −𝒩⁻_{(2k+1,β)}`, `T^{(3)}_{k,ℓ} = +𝒩⁻_{(1,β)}`, `β = 2k + 1 − 2ℓ`. -/
def kf_M11 (K : Type*) [Field K] (K' : ℕ) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ K' + 2 →
    ruleB (K := K) K' ℓ 1 =
        -HahnSeries.ofPowerSeries ℤ K
          (NminusG (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ) + 1) (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) ∧
      R3 (K := K) K' ℓ =
        HahnSeries.ofPowerSeries ℤ K (NminusG (K' + 2) 1 (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ))

lemma kf_M11_all (h2 : (2 : K) ≠ 0) (K' : ℕ) : kf_M11 K K' :=
  fun ℓ h1 h ↦ (corollary27 (K := K) h2 K' ℓ h1 h).2.1

/-- **Observation M11** (v101): `R_{2,ℓ} = T_{2,ℓ}` (`ℓ = 1, 2`), `R_{3,ℓ} = T_{3,ℓ}`
(`ℓ = 1, 2, 3`), `R^{(3)}_{2,ℓ} = T^{(3)}_{2,ℓ}`, `R^{(3)}_{3,ℓ} = T^{(3)}_{3,ℓ}`: the ten
identities.

Scope: in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0`; `R_{k,ℓ}` is `ruleB (k − 2) ℓ 1`,
`R^{(3)}_{k,ℓ}` is `R3 (k − 2) ℓ`, and `T_{k,ℓ} = −𝒩⁻_{(2k+1,β)}`,
`T^{(3)}_{k,ℓ} = +𝒩⁻_{(1,β)}` (`NminusG`, §0.8 of the theorems document), as in `corollary27`,
of which this is the case `k = 2, 3`.

[formalises: v101 Observation M11] -/
theorem observationM11 (h2 : (2 : K) ≠ 0) : kf_M11 K 0 ∧ kf_M11 K 1 :=
  ⟨kf_M11_all h2 0, kf_M11_all h2 1⟩

/-- **Observation M13** (v102): `R_{k,ℓ} = T_{k,ℓ}` and `R^{(3)}_{k,ℓ} = T^{(3)}_{k,ℓ}` for
`k = 4, 5` and `1 ≤ ℓ ≤ k`.

Scope: as `observationM11`, the case `k = 4, 5` of `corollary27`.

[formalises: v102 Observation M13] -/
theorem observationM13 (h2 : (2 : K) ≠ 0) : kf_M11 K 2 ∧ kf_M11 K 3 :=
  ⟨kf_M11_all h2 2, kf_M11_all h2 3⟩

end MockTheta.V152
