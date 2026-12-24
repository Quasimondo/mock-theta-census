module

public import MockTheta.Corollary23
import Mathlib.Tactic

/-!
# v143: Theorem 140 (a) and the collapse of Corollary 20

Both are cases of results formalised for every `k = K' + 2`: Observation M29 (`observationM29`,
Theorem 143 (b) of v146) and Corollary 23 (a) (`corollary23_a_whole`).
-/

open Finset PowerSeries
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-- **Theorem 140 (a)** (v143): for `k = 2`, Observation M29 (a) and (b) hold for all `ℓ, s, κ`.

Scope: in `K((s))`, `Q = s²`, over any field `K`; `k = 2` is `K' = 0`, `ℓ = 1, 2`; (a) in the form
`M29a`, (b) with `T³_ℓ[s, κ]` as `T3` and `κ ≥ 1` written `κ + 1`, as in `observationM29`.
Proved as the case `k = 2` of Observation M29 for every `k` (Theorem 143 of v146), not by the
monomial computation of v143.

[formalises: v143 Theorem 140 (a)] -/
theorem theorem140_a (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ 2) :
    M29a K 0 ℓ ∧ ∀ s κ : ℕ,
      (-1 : K⸨X⸩) ^ (s + 1) * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_s) * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
          T3 ℓ 0 s (κ + 1) =
        ∑ ρ ∈ Icc (1 : ℤ) 2,
          sL ^ (((s : ℤ) ^ 2 + ((κ : ℤ) + 1) ^ 2 - 6 * ((κ : ℤ) + 1) + (ℓ : ℤ) ^ 2 + 2 * ℓ
            - 2 * ℓ * ρ + 2 * ρ - 4 + 1) / 2) *
            Xq 2 s ℓ ρ * Xt 2 κ 1 (3 - ρ) := by
  have h := observationM29 (K := K) 0 ℓ hℓ hℓk
  refine ⟨h.1, fun s κ ↦ ?_⟩
  rw [h.2 s κ]
  norm_num

/-- **Corollary 20** (v143), the collapse: `R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}·𝔐_ρ` and
`R^{(3)}_{k,ℓ} = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ`.

Scope: in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0`, `k = K' + 2`, `1 ≤ ℓ ≤ k`; `R_{k,ℓ}` is
`ruleB K' ℓ 1`, `R^{(3)}_{k,ℓ}` is `R3 K' ℓ`, `C_{ℓ,ρ}` is `Cm`, `𝔐_ρ` is `frakN k 1 ρ`, `𝔐³_ρ` is
`frakM3 k 0 ρ` (the form of Theorem 148, weight `φ₁ = x`). From `corollary23_a_whole`. The
determinant `det C = Q^{k(k−1)/4}` is `corollary20_det`, the whole corollary `corollary20_whole`
(both in `K143Det.lean`, from the Macdonald identity of type `C_k`).

[formalises: v143 Corollary 20 (collapse)] -/
theorem corollary20_collapse (h2 : (2 : K) ≠ 0) (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) :
    ruleB K' ℓ 1 = ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) 1 ρ ∧
    R3 K' ℓ = -sL * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) 0 ρ :=
  ⟨(corollary23_a_whole h2 K' ℓ hℓ1 hℓ).1.1, (corollary23_a_whole h2 K' ℓ hℓ1 hℓ).2.1⟩

end MockTheta.V152
