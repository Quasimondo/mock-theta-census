module

public import MockTheta.LemmaP130
import Mathlib.Tactic

/-!
# Corollary 24 (i) of v148: the lattice values of `k = 1` as theta sums

`u_{−κ} = −½·Q^{κ/2}·Σ_m [κ; m]·Σ_{a,b≥0} Q^{ab+n/2}·θ_{n+κ−2m}`, `n = a + b + 1`; from Theorem 144
of v149 by expanding `L(sz)` and `H_κ`.
-/

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

@[expose] public section

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-- `CT[ΘE·z^m·L(sz)] = Σ_{a,b≥0} Q^{ab}sⁿθ_{n+m}`, `n = a + b + 1`. -/
lemma kf_hasSum_CT_z_Lsz2 (m : ℤ) : HasSum (fun p : ℕ × ℕ ↦
    (X : K⟦X⟧) ^ (2 * p.1 * p.2 + (p.1 + p.2 + 1)) * θN (((p.1 + p.2 + 1 : ℕ) : ℤ) + m))
    (CT (Θ * (E * (z m * Lsz)))) := by
  have hs : Summable (fun p : ℕ × ℕ ↦
      (X : K⟦X⟧) ^ (2 * p.1 * p.2 + (p.1 + p.2 + 1)) * θN (((p.1 + p.2 + 1 : ℕ) : ℤ) + m)) :=
    summable_of_dvd' tendsto_add_cofinite fun p ↦
      (pow_dvd_pow _ (by omega : p.1 + p.2 ≤ _)).trans (dvd_mul_right _ _)
  have h1 := hasSum_antidiag hs.hasSum
  have h2 := (hasSum_nat_add_iff' 1).2 (hasSum_CT_z_Lsz (K := K) m)
  simp only [range_one, sum_singleton, γ, range_zero, sum_empty, zero_mul, sub_zero] at h2
  have h3 : HasSum (fun n ↦ ∑ p ∈ antidiagonal n,
      (X : K⟦X⟧) ^ (2 * p.1 * p.2 + (p.1 + p.2 + 1)) * θN (((p.1 + p.2 + 1 : ℕ) : ℤ) + m))
      (CT (Θ * (E * (z m * Lsz)))) := by
    convert h2 using 1
    funext n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      (X : K⟦X⟧) ^ (2 * a * b + (a + b + 1)) * θN (((a + b + 1 : ℕ) : ℤ) + m)),
      Finset.sum_mul, Finset.sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [show j + (n - j) + 1 = n + 1 by omega, show n + 1 - 1 - j = n - j by omega,
      show 2 * j * (n - j) + (n + 1) = 2 * (j * (n - j)) + (n + 1) by ring, pow_add]
  rw [h3.unique h1]
  exact hs.hasSum

/-- `CT[ΘE·H_κ·L(sz)] = Σ_m [κ; m]·CT[ΘE·z^{κ−2m}·L(sz)]`. -/
lemma kf_CT_H_Lsz (κ : ℕ) : (CT (Θ * (E * (H κ * Lsz))) : K⟦X⟧) =
    ∑ m ∈ range (κ + 1), qChoose (X ^ 2 : K⟦X⟧) κ m *
      CT (Θ * (E * (z ((κ : ℤ) - 2 * m) * Lsz))) := by
  rw [H, sum_mul, mul_sum, mul_sum, map_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← CT_ι_mul]
  congr 1
  ring

/-- **Corollary 24 (i)** (v148): for every `κ ≥ 0`,
`u_{−κ} = −½·Q^{κ/2}·Σ_{m=0}^{κ} [κ; m]·Σ_{a,b≥0} Q^{ab+n/2}·θ_{n+κ−2m}` (`n = a + b + 1`); in
particular `2P₁ = Σ_{a,b≥0} Q^{ab+n/2}·θ_n` and
`2Q·P₃ = Σ_{a,b≥0} Q^{ab+(n+1)/2}·(θ_{n+1} + θ_{n−1})`.

Scope: in `K[z, z⁻¹][[s]]`, `Q = s²`, `K` a field with `2 ≠ 0`; `u_{−κ}` is `uK κ` (cone sums and
three-term relation), `θ_N` is `θN` (Lemma P123), `[κ; m]` is `qChoose` at `Q`; the inner double
sum over `(a, b) ∈ ℕ × ℕ` is a `HasSum` whose value is named `CT[ΘE·z^{κ−2m}·L(sz)]`. The two
special cases are Lemma P130 (`lemmaP130`). Part (ii) (the dual sequence) is `corollary24_ii`
in `K148C24b.lean`.

[formalises: v148 Corollary 24 (i)] -/
theorem corollary24_i (h2 : (2 : K) ≠ 0) (κ : ℕ) :
    (∀ m : ℕ, HasSum (fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * p.1 * p.2 + (p.1 + p.2 + 1)) *
      θN (((p.1 + p.2 + 1 : ℕ) : ℤ) + ((κ : ℤ) - 2 * m)))
      (CT (Θ * (E * (z ((κ : ℤ) - 2 * m) * Lsz))))) ∧
    (uK κ : K⟦X⟧) = -(C (2⁻¹ : K) * (X ^ κ * ∑ m ∈ range (κ + 1), qChoose (X ^ 2 : K⟦X⟧) κ m *
      CT (Θ * (E * (z ((κ : ℤ) - 2 * m) * Lsz))))) ∧
    (HasSum (fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * p.1 * p.2 + (p.1 + p.2 + 1)) *
      θN ((p.1 + p.2 + 1 : ℕ) : ℤ)) (2 * Nminus 3 1) ∧
    HasSum (fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * p.1 * p.2 + (p.1 + p.2 + 1) + 1) *
      (θN ((p.1 + p.2 + 1 : ℕ) + 1 : ℤ) + θN ((p.1 + p.2 + 1 : ℕ) - 1 : ℤ)))
      (2 * X ^ 2 * (Nminus 1 1 : K⟦X⟧))) := by
  refine ⟨fun m ↦ kf_hasSum_CT_z_Lsz2 _, ?_, (lemmaP130 h2).1.1, (lemmaP130 h2).2.1⟩
  rw [(theorem144 h2 κ).1, (theorem144 h2 κ).2, kf_CT_H_Lsz]

end MockTheta.ZS
