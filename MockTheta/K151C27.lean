module

public import MockTheta.Corollary28
public import MockTheta.Corollary23
import Mathlib.Tactic

/-!
# Corollary 27 of v151: the rules of `F₁`, `A₃`, `F₃` are negative cone sums, for every `k`

From Corollary 21 of v144 and Theorem 146 of v151, in the form of Observation M15
(`observationM15`, Corollary 28 of v153) at the rows `B_{2k+1}` (`r = 1`), `A₃` (`n = 1`) and
`A₁ = F₃` (`n = 0`), where the polynomial parts vanish.
-/

open Finset PowerSeries
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

lemma kf_gamma_zero : (γ 0 : K⟦X⟧) = 0 := by simp [γ]

lemma kf_Ico_empty (ℓ n k : ℕ) (h : ℓ + n ≤ k + 1) :
    ∑ i ∈ Ico 1 (ℓ + n - k), (sL : K⸨X⸩) ^ (2 * (i * (ℓ + n - k - i))) = 0 := by
  rw [Ico_eq_empty (by omega), sum_empty]

/-- **Corollary 27** (v151). Let `k = K' + 2 ≥ 2`, `1 ≤ ℓ ≤ k`, `β = 2k + 1 − 2ℓ`.
(a) `rule(F₁(k, ℓ)) = −𝒩⁻_{(2k+1,β)}`, `rule(A₃(k, ℓ)) = +𝒩⁻_{(3,β)}`,
`rule(F₃(k, ℓ)) = +𝒩⁻_{(1,β)}`.
(b) Observation M11 for every `k`: `R_{k,ℓ} = T_{k,ℓ} = −𝒩⁻_{(2k+1,β)}` and
`R^{(3)}_{k,ℓ} = T^{(3)}_{k,ℓ} = +𝒩⁻_{(1,β)}`.
(c) Observation M15 for `B_{2k+1} = F₁`, `A₃`, `A₁ = F₃` (the polynomial parts are `0`), and
Observation M30 (b) for these three rows (the collapsed forms equal the same cone sums).

Scope: in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0`; the rules as in `Rule.lean` (`ruleB`,
`ruleA`) with the weights `ψ₁ = 1` (`F₁ = B_{2k+1}`), `φ₃ = 1` (`A₃`), `φ₁ = x` (`A₁ = F₃`) at
`q = 1/Q`; `R_{k,ℓ}` is `ruleB K' ℓ 1`, `R^{(3)}_{k,ℓ}` is `R3`; `𝒩⁻` is `NminusG`. `T_{k,ℓ}`,
`T^{(3)}_{k,ℓ}` are not separate definitions: they are `−𝒩⁻_{(2k+1,β)}`, `+𝒩⁻_{(1,β)}` by §0.8 of
the theorems document, so (b) is stated with these right sides.

[formalises: v151 Corollary 27] -/
theorem corollary27 (h2 : (2 : K) ≠ 0) (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) :
    (ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) =
        -𝓛 (NminusG (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ) + 1) (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) ∧
      ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) =
        𝓛 (NminusG (K' + 2) 3 (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) ∧
      ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0) =
        𝓛 (NminusG (K' + 2) 1 (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ))) ∧
    (ruleB K' ℓ 1 =
        -𝓛 (NminusG (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ) + 1) (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) ∧
      R3 K' ℓ = 𝓛 (NminusG (K' + 2) 1 (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ))) ∧
    (∑ ρ ∈ Icc 1 (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM (K' + 2) 1 ρ =
        -𝓛 (NminusG (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ) + 1) (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) ∧
      -sL * ∑ ρ ∈ Icc 1 (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) 1 ρ =
        𝓛 (NminusG (K' + 2) 3 (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) ∧
      -sL * ∑ ρ ∈ Icc 1 (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) 0 ρ =
        𝓛 (NminusG (K' + 2) 1 (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ))) := by
  obtain ⟨⟨hB, hA⟩, -, hM, hM3⟩ := corollary28 (K := K) h2 K' ℓ hℓ1 hℓ
  have hB1 := hB 1 le_rfl (by omega)
  have hA1 := hA 1 (by omega)
  have hA0 := hA 0 (by omega)
  have hM1 := hM 1 le_rfl (by omega)
  have hM31 := hM3 1 (by omega)
  have hM30 := hM3 0 (by omega)
  rw [Ico_eq_empty (by omega), sum_empty, sub_zero,
    show 2 * ((1 : ℕ) : ℤ) + 1 = 3 by norm_num] at hA1 hM31
  rw [Ico_eq_empty (by omega), sum_empty, sub_zero,
    show 2 * ((0 : ℕ) : ℤ) + 1 = 1 by norm_num] at hA0 hM30
  rw [show 1 - ℓ = 0 by omega, kf_gamma_zero, map_zero, add_zero,
    show 2 * ((K' + 2 : ℕ) : ℤ) + 3 - 2 * ((1 : ℕ) : ℤ) = 2 * ((K' + 2 : ℕ) : ℤ) + 1 by
      push_cast; ring] at hB1 hM1
  have hR : ruleB K' ℓ 1 = ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) := by
    rw [psiV_one]
  have hR3 : R3 K' ℓ = ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0) := by
    rw [R3, phiV_zero]
  exact ⟨⟨hB1, hA1, hA0⟩, ⟨hR.trans hB1, hR3.trans hA0⟩, hM1, hM31, hM30⟩

end MockTheta.V152
