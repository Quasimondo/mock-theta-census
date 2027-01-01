module

public import MockTheta.K143T140
public import MockTheta.K143T140b
public import MockTheta.K142T138
import Mathlib.Tactic

/-!
# Theorem 140 (v143), whole

Part (a) is `theorem140_a` (`K143T140.lean`); part (b), M29 (a) for `k = 4` and the four weights,
is `kf_theorem140_b` (`K143T140b.lean`). Missing there were the closed forms of the monomials
`η_{ℓ,ρ}` of Observation M28: `η_{ℓ,1} = (−1)^{ℓ−1}Q^{ℓ(ℓ−1)/2}`,
`η_{ℓ,2} = (−1)^ℓQ^{(ℓ−2)(ℓ−3)/2}`, `η_{ℓ,3} = (−1)^ℓQ^{(ℓ−1)(ℓ−2)/2}`,
`η_{ℓ,4} = (−1)^ℓQ^{(ℓ−2)(ℓ−5)/2}`. They are checked here against the table `kf_eta` of
Theorem 138 (`(Q)∞·Λ_{ℓ,j} = η_{ℓ,j}·N(ρ_j, 2ℓ)`), and the three are combined.
-/

@[expose] public section

open Finset PowerSeries
open scoped QTheory LaurentSeries

namespace MockTheta.K2T140

open MockTheta.V152 MockTheta.K4 MockTheta.ZS MockTheta.RS MockTheta.V73

/-- The closed form of `η_{ℓ,j}` of v143 (Theorem 140 (b)). -/
noncomputable def k2_eta {F : Type*} [Field F] (Q : F) (ℓ : ℕ) : ℕ → F
  | 1 => (-1) ^ (ℓ + 1) * Q ^ (((ℓ : ℤ) * (ℓ - 1)) / 2)
  | 2 => (-1) ^ ℓ * Q ^ ((((ℓ : ℤ) - 2) * (ℓ - 3)) / 2)
  | 3 => (-1) ^ ℓ * Q ^ ((((ℓ : ℤ) - 1) * (ℓ - 2)) / 2)
  | 4 => (-1) ^ ℓ * Q ^ ((((ℓ : ℤ) - 2) * (ℓ - 5)) / 2)
  | _ => 0

/-- The closed forms agree with the table of Observation M28 (a) (`kf_eta`). -/
lemma k2_eta_eq {F : Type*} [Field F] (Q : F) (ℓ j : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 4)
    (hj1 : 1 ≤ j) (hj : j ≤ 4) : kf_eta Q ℓ j = k2_eta Q ℓ j := by
  interval_cases ℓ <;> interval_cases j <;> norm_num [kf_eta, k2_eta]

/-- **Theorem 140** (v143), whole: (a) for `k = 2`, Observation M29 (a) and (b) hold for all
`ℓ, s, κ`; (b) for `k = 4`, Observation M29 (a) holds for all `ℓ, s, κ`; for all `i ≥ 0`,
`K(i, 0) = X̃_{2i}(1, 1)`, `J(i, 0) = −X̃_{2i}(1, 3)`, `U_i = X̃_{2i+1}(1, 2)`,
`V_i − (1 + Q)U_i = X̃_{2i+1}(1, 4)`; and the monomials of Observation M28,
`(Q)∞·Λ_{ℓ,j} = η_{ℓ,j}·N(ρ_j, 2ℓ)`, are `η_{ℓ,1} = (−1)^{ℓ−1}Q^{ℓ(ℓ−1)/2}`,
`η_{ℓ,2} = (−1)^ℓQ^{(ℓ−2)(ℓ−3)/2}`, `η_{ℓ,3} = (−1)^ℓQ^{(ℓ−1)(ℓ−2)/2}`,
`η_{ℓ,4} = (−1)^ℓQ^{(ℓ−2)(ℓ−5)/2}` (`ρ_j = 1, 3, 2, 4`).

Scope: (a) and M29 (a) for `k = 4` in `K((s))`, `Q = s²`, over any field `K`, as in
`theorem140_a`, `kf_theorem140_b` (proved for every `k` by Theorem 143 of v146, not from Theorems
131, 132, 136, 137 as in the text); the weights over any field with `Q ≠ 0`; the `η` statement for
every base `q` of `K⸨X⸩` (`IsBase q e`), with `Λ_{ℓ,j}` and `N` as in `kf_theorem138`, for
`1 ≤ ℓ, j ≤ 4`.

[formalises: v143 Theorem 140] -/
theorem theorem140 {K F : Type*} [Field K] [Field F] :
    (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 2 →
      M29a K 0 ℓ ∧ ∀ s κ : ℕ,
        (-1 : K⸨X⸩) ^ (s + 1) * HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_s) *
          HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) * T3 (K := K) ℓ 0 s (κ + 1) =
          ∑ ρ ∈ Icc (1 : ℤ) 2,
            sL ^ (((s : ℤ) ^ 2 + ((κ : ℤ) + 1) ^ 2 - 6 * ((κ : ℤ) + 1) + (ℓ : ℤ) ^ 2 + 2 * ℓ
              - 2 * ℓ * ρ + 2 * ρ - 4 + 1) / 2) * Xq 2 s ℓ ρ * Xt 2 κ 1 (3 - ρ)) ∧
    ((∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 4 → M29a K 2 ℓ) ∧
      (∀ Q : F, Q ≠ 0 → ∀ i : ℕ,
        kf_K Q i 0 = kf_X Q⁻¹ (2 * i) 1 1 ∧ kf_Jm Q i 0 = -kf_X Q⁻¹ (2 * i) 1 3 ∧
        kf_Ko Q i 0 = kf_X Q⁻¹ (2 * i + 1) 1 2 ∧
        kf_Ko Q i 1 - (1 + Q) * kf_Ko Q i 0 = kf_X Q⁻¹ (2 * i + 1) 1 4) ∧
      (∀ (q : K⸨X⸩) (e : ℤ), IsBase q e → ∀ ℓ j : ℕ, 1 ≤ ℓ → ℓ ≤ 4 →
        1 ≤ j → j ≤ 4 →
          (q; q)_∞ * kf_Lam q ℓ j = k2_eta q ℓ j * kf_N q (kf_rho j) (2 * ℓ))) :=
  ⟨fun ℓ h1 h2 ↦ theorem140_a ℓ h1 h2, fun ℓ h1 h4 ↦ m29a 2 ℓ h1 h4,
    fun Q hQ i ↦ theorem140_b_weights Q hQ i,
    fun q _ hB ℓ j h1 h4 hj1 hj4 ↦ by
      rw [kf_theorem138 hB ℓ j h1 h4 hj1 hj4, k2_eta_eq q ℓ j h1 h4 hj1 hj4]⟩

end MockTheta.K2T140
