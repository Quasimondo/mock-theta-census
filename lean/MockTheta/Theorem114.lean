module

public import MockTheta.Theorem111
import Mathlib.Tactic

/-!
# Theorem 114 (v105): the collapse for `k = 2`, `α = 3`

`A₃` is the series of `F₃` with the factor `qⁿ` removed, so at `q = 1/Q` its rule puts `Q^j u_j`
where the rule of `F₃` puts `Q^{j−1}u_{j−1}`. In the double sum `R^{(3)}_{2,ℓ}` of Theorem 111
(`R3`), whose terms carry `u_{−κ}` with `κ ≥ 1`, this is the substitution
`u_{−κ} ↦ Q·u_{−κ+1}` (`RA3`). With `𝔴₊ = Σ_{i≥0} Q^{i²−2i}u_{−2i}/(Q)_{2i}`,
`𝔴₋ = Σ_{i≥0} Q^{i²−i}u_{−2i−1}/(Q)_{2i+1}`, Theorem 111 gives
`rule(A₃(2, 1)) = z₀₁𝔴₊ − Q⁻¹z₀₀𝔴₋` and `rule(A₃(2, 2)) = −z₁₀𝔴₊ + z₁₁𝔴₋`.
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V105

open Theorem31 PropN V107 V104

variable {K : Type*} [Field K]

variable (u : ℕ → K⸨X⸩)

/-- The terms of `rule(A₃(2, ℓ))`: those of `R^{(3)}_{2,ℓ}` (`TR3`) with `Q·u_{j−c}` in place of
`u_{j−c−1}`. -/
noncomputable def TA3 (χ : ℕ) (x : ℕ × ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (((x.1 : ℤ) + 1 - χ) * (2 * x.1 + 1 - χ) - ((x.1 : ℤ) + 1 - χ) ^ 2) /
    (pp; pp)_(2 * x.1 + 1 - χ) *
    ((-1) ^ x.2 * qChoose (pp : K⸨X⸩) (2 * x.1 + 1 - χ) x.2 *
      (pp : K⸨X⸩) ^ (((x.2.choose 2 : ℕ) : ℤ) + (2 - ((x.1 : ℤ) + 1 - χ)) * x.2 -
        (2 * x.1 + 1 - χ) - 1) * (pp * u (2 * x.1 + 1 - χ - x.2)))

/-- `rule(A₃(2, ℓ))`, `χ = ℓ − 1`, summed over the outer index first. -/
noncomputable def RA3 (χ : ℕ) : K⸨X⸩ :=
  -∑' m : ℕ, ∑ j ∈ range (2 * m + 1 - χ + 1), TA3 u χ (m, j)

/-- `𝔴₊ = Σ_{i≥0} Q^{i²−2i}u_{−2i}/(Q)_{2i}`. -/
noncomputable def wP : K⸨X⸩ :=
  ∑' i : ℕ, (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - 2 * i) * u (2 * i) / (pp; pp)_(2 * i)

/-- `𝔴₋ = Σ_{i≥0} Q^{i²−i}u_{−2i−1}/(Q)_{2i+1}`. -/
noncomputable def wM : K⸨X⸩ :=
  ∑' i : ℕ, (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - i) * u (2 * i + 1) / (pp; pp)_(2 * i + 1)

/-- The substituted sequence `κ ↦ Q·u_{−κ+1}` (its value at `κ = 0` is not used). -/
noncomputable def shiftU (κ : ℕ) : K⸨X⸩ := pp * u (κ - 1)

variable {u}

lemma RA3_eq (χ : ℕ) : RA3 u χ = R3 (shiftU u) χ := by
  simp only [RA3, R3, TA3, TR3, shiftU]
  congr 1
  refine tsum_congr fun m ↦ sum_congr rfl fun j _ ↦ ?_
  rw [show 2 * m + 1 - χ + 1 - j - 1 = 2 * m + 1 - χ - j by omega]

lemma v_shiftU (hu : ∀ κ, Valued.v (u κ) ≤ 1) (κ : ℕ) : Valued.v (shiftU u κ) ≤ 1 := by
  rw [shiftU, map_mul]
  exact mul_le_one' v_pp_lt_one.le (hu _)

lemma vP_shiftU : vP (shiftU u) = pp * wM u := by
  rw [vP, wM, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [shiftU, show 2 * i + 2 - 1 = 2 * i + 1 by omega, show (i : ℤ) * (i - 1) = i ^ 2 - i by ring]
  ring

lemma vM_shiftU : vM (shiftU u) = pp ^ 2 * wP u := by
  rw [vM, wP, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [shiftU, show 2 * i + 1 - 1 = 2 * i by omega,
    show ((i : ℤ) - 1) ^ 2 = (i ^ 2 - 2 * i) + 1 by ring, zpow_add_one₀ pp_ne_zero]
  ring

/-- **Theorem 114** (v105): the collapse for `k = 2`, `α = 3`,
`rule(A₃(2, 1)) = z₀₁𝔴₊ − Q⁻¹z₀₀𝔴₋` and `rule(A₃(2, 2)) = −z₁₀𝔴₊ + z₁₁𝔴₋`.

Scope: in `K⸨X⸩` (`K` any field) with `Q = X` (`pp`), for any sequence `u` (`u κ` in place of
`u_{−κ}`) with `v(u κ) ≤ 1`, sums in the `X`-adic topology. `rule(A₃(2, ℓ))` is the double sum
`RA3 u (ℓ−1)`: the double sum `R^{(3)}_{2,ℓ}` of Theorem 111 (as quoted there from v101 §1) with
`Q^j u_j` in place of `Q^{j−1}u_{j−1}`, as in the proof (`RA3_eq`). That the `u_j` are the
lattice values, and the identification with `𝒩⁻` (Observation M15), are not part of this
statement.

[formalises: v105 Theorem 114] -/
theorem theorem114 (hu : ∀ κ, Valued.v (u κ) ≤ 1) :
    RA3 u 0 = zR 0 1 * wP u - (pp : K⸨X⸩) ^ (-1 : ℤ) * zR 0 0 * wM u ∧
    RA3 u 1 = -(zR 1 0 * wP u) + zR 1 1 * wM u := by
  have h := theorem111 (v_shiftU hu)
  rw [vP_shiftU, vM_shiftU] at h
  have hp : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  rw [RA3_eq, RA3_eq, h.2.2.1, h.2.2.2]
  simp only [zpow_neg, zpow_ofNat]
  constructor <;> field_simp <;> ring

end MockTheta.V105
