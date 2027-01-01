module

public import MockTheta.Kronecker
public import MockTheta.LemmaP130
import Mathlib.Tactic

/-!
# Theorem 103 (v96) by power series (v201 §4)

With Lemma P130 of v149 (`y₀ = 2P₁`, `y₁ = 2Q·P₃`) Theorem 213 gives `P₁ = −½A′₀` and
`P₃ = −½A′₋₁`, and `A′₀ = (Q)∞·Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1}`: the identity of Theorem 103 of v96,
there proved through the period relations of the Maass forms.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-- The double sum `Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1}`, over `(a − 1, b − 1)`. -/
lemma hasSum_double :
    HasSum (fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * ((p.1 + 1) * (p.2 + 1))) * Pinv (p.1 + p.2 + 1))
      (∑' N : ℕ, Pinv N * Ωp ((N : ℤ) + 0)) := by
  have hs : Summable (fun p : ℕ × ℕ ↦
      (X : K⟦X⟧) ^ (2 * ((p.1 + 1) * (p.2 + 1))) * Pinv (p.1 + p.2 + 1)) :=
    summable_of_dvd' tendsto_add_cofinite fun p ↦
      dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _
  have h := hasSum_antidiag hs.hasSum
  have h0 := hasSum_Ap (K := K) 0
  rw [← hasSum_nat_add_iff' 1] at h0
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_add, sub_eq_add_neg] at h0
  rw [show (Ωp 0 : K⟦X⟧) = 0 from rfl, mul_zero, neg_zero, add_zero] at h0
  suffices e : (fun n : ℕ ↦ Pinv (n + 1) * Ωp (((n + 1 : ℕ) : ℤ) + 0)) =
      (fun n ↦ ∑ p ∈ antidiagonal n,
        (X : K⟦X⟧) ^ (2 * ((p.1 + 1) * (p.2 + 1))) * Pinv (p.1 + p.2 + 1)) by
    rw [e] at h0
    rw [h0.unique h]; exact hs.hasSum
  funext n
  rw [add_zero]
  change Pinv (n + 1) * ∑ a ∈ range (n + 1), (X : K⟦X⟧) ^ (2 * ((a + 1) * (n + 1 - a))) = _
  rw [mul_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun a ha ↦ ?_
  have := mem_range.mp ha
  rw [show a + (n - a) + 1 = n + 1 by omega, show n - a + 1 = n + 1 - a by omega, mul_comm]

/-- **Theorem 103** (v96): `P₁ = −½(Q)∞·Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1}` and `P₃ = −½A′₋₁`.

Scope: in `K[[s]]` (`K` a field with `2 ≠ 0`), `Q = s²`; `P₁ = 𝒩⁻_{(3,1)}`, `P₃ = 𝒩⁻_{(1,1)}` the
cone sums as in Lemma P130 (`Nminus`); stated as `2P₁ = −(Q)∞·D`, `D` the double sum (a
`HasSum` over `(a − 1, b − 1) ∈ ℕ²`), and `2P₃ = −A′₋₁` with `A′₋₁` as `Ap (-1)` (Lemma P207 of
v195). v96 writes the second as `P₃ = −Q⁻¹Ĝ(−1/Q)` with the double sum `Ĝ` of Theorem 94 (b) of
v92; that `Ĝ(−1/Q) = ½Q·A′₋₁` (Lemma P80 of v102) is `lemmaP80`, and v96's form is
`theorem103_v96` (`MockTheta/LemmaP80.lean`). The proof is that of
v201 (Theorem 213 with Lemma P130 of v149), not the analytic one of v96.

[formalises: v96 Theorem 103] -/
theorem theorem103 (h2 : (2 : K) ≠ 0) :
    (∃ D : K⟦X⟧, HasSum (fun p : ℕ × ℕ ↦
        (X : K⟦X⟧) ^ (2 * ((p.1 + 1) * (p.2 + 1))) * Pinv (p.1 + p.2 + 1)) D ∧
      2 * (Nminus 3 1 : K⟦X⟧) = -(PQ * D)) ∧
    2 * (Nminus 1 1 : K⟦X⟧) = -Ap (-1) := by
  refine ⟨⟨_, hasSum_double, ?_⟩, ?_⟩
  · rw [← (lemmaP130_α (K := K) h2).2, theorem213 h2 0, Ap]
    simp
  · have h := theorem213 (K := K) h2 1
    rw [(lemmaP130_β (K := K) h2).2] at h
    simp only [mul_one, Nat.cast_one] at h
    exact mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) (by linear_combination h)

/-- **Lemma P217** of v201, (a) and (b): `Σ_κ y_κ/(Q)_κ = 0` and `Σ_κ Q^κ·A′_{−κ}/(Q)_κ = 0`.

Scope: as in its parts: in `K[[s]]` (`K` a field with `2 ≠ 0`, which (a) needs), `Q = s²`,
`y_κ = yt κ`, `A′` as `Ap`, `1/(Q)_κ` as `Pinv κ`, the sums in the coefficientwise topology
(`lemmaP217_a`, `lemmaP217_b`).

[formalises: v201 Lemma P217] -/
theorem lemmaP217 (h2 : (2 : K) ≠ 0) :
    HasSum (fun κ : ℕ ↦ (yt κ * Pinv κ : K⟦X⟧)) 0 ∧
      HasSum (fun κ : ℕ ↦ (X ^ (2 * κ) * Ap (-(κ : ℤ)) * Pinv κ : K⟦X⟧)) 0 :=
  ⟨lemmaP217_a h2, lemmaP217_b⟩

end MockTheta.ZS
