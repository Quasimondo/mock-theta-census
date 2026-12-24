module

public import MockTheta.K148C24
import Mathlib.Tactic

/-!
# v148 Corollary 24 (ii): the dual sequence of the lattice values

The dual sequence (v147 §1) of `x_κ = u_{−κ}` is defined by
`Q^{−⌊κ/2⌋}·x_κ = Σ_{0≤r≤κ, r≡κ mod 2} x̂_r·[κ; (κ − r)/2]`. From Corollary 24 (i), collecting the
terms `m` and `κ − m`.
-/

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

@[expose] public section

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-- `c_k = CT[ΘE·z^k·L(sz)] = Σ_{a,b≥0} Q^{ab+n/2}θ_{n+k}`. -/
noncomputable def kf_cL (k : ℤ) : K⟦X⟧ := CT (Θ * (E * (z k * Lsz)))

/-- The dual sequence of the lattice values: `û₀ = −½c₀`, `û_r = −½Q^{[r odd]/2}(c_r + c_{−r})`. -/
noncomputable def kf_uhat (r : ℕ) : K⟦X⟧ :=
  if r = 0 then -(C (2⁻¹ : K) * kf_cL 0)
  else -(C (2⁻¹ : K) * (X ^ (r % 2) * (kf_cL r + kf_cL (-(r : ℤ)))))

/-- A sum over `0 ≤ m ≤ κ` of a sequence symmetric under `m ↦ κ − m`, folded onto
`0 ≤ m ≤ ⌊κ/2⌋`. -/
lemma kf_fold (κ : ℕ) (g : ℕ → K⟦X⟧) (hg : ∀ m ≤ κ, g (κ - m) = g m) :
    ∑ m ∈ range (κ + 1), g m =
      ∑ m ∈ range (κ / 2 + 1), (if κ = 2 * m then 1 else 2) * g m := by
  set h := κ / 2 with hh
  have split : ∑ m ∈ range (κ + 1), g m =
      ∑ m ∈ range (h + 1), g m + ∑ m ∈ range (κ - h), g m := by
    rw [show κ + 1 = (h + 1) + (κ - h) by omega, sum_range_add]
    congr 1
    rw [← sum_range_reflect]
    refine sum_congr rfl fun m hm ↦ ?_
    have := mem_range.mp hm
    rw [← hg _ (by omega)]
    congr 1
    omega
  have w : ∑ m ∈ range (h + 1), (if κ = 2 * m then (1 : K⟦X⟧) else 2) * g m =
      2 * ∑ m ∈ range (h + 1), g m - ∑ m ∈ range (h + 1), if κ = 2 * m then g m else 0 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> ring
  have hs : ∑ m ∈ range (h + 1), (if κ = 2 * m then g m else 0) =
      if κ = 2 * h then g h else 0 :=
    sum_eq_single h (fun m _ hm ↦ by rw [ite_eq_right (by omega)])
      (fun hn ↦ absurd (mem_range.mpr (Nat.lt_succ_self h)) hn)
  rw [split, w, hs]
  rcases Nat.even_or_odd κ with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [show κ - h = h by omega, ite_eq_left (by omega), sum_range_succ (fun m ↦ g m) h]
    ring
  · rw [show κ - h = h + 1 by omega, ite_eq_right (by omega)]
    ring

lemma kf_uK_dual (h2 : (2 : K) ≠ 0) (κ : ℕ) :
    (uK κ : K⟦X⟧) = X ^ (2 * (κ / 2)) *
      ∑ m ∈ range (κ / 2 + 1), kf_uhat (κ - 2 * m) * qChoose (X ^ 2 : K⟦X⟧) κ m := by
  have hu := (corollary24_i (K := K) h2 κ).2.1
  set S := ∑ m ∈ range (κ + 1), qChoose (X ^ 2 : K⟦X⟧) κ m *
    CT (Θ * (E * (z ((κ : ℤ) - 2 * m) * Lsz))) with hS
  set g : ℕ → K⟦X⟧ := fun m ↦ qChoose (X ^ 2 : K⟦X⟧) κ m *
    (kf_cL ((κ : ℤ) - 2 * m) + kf_cL (-((κ : ℤ) - 2 * m))) with hg
  have h2S : 2 * S = ∑ m ∈ range (κ + 1), g m := by
    have hr : S = ∑ m ∈ range (κ + 1), qChoose (X ^ 2 : K⟦X⟧) κ m *
        kf_cL (-((κ : ℤ) - 2 * m)) := by
      rw [hS, ← sum_range_reflect]
      refine sum_congr rfl fun m hm ↦ ?_
      have := mem_range.mp hm
      rw [show κ + 1 - 1 - m = κ - m by omega, qChoose_symm (by omega), kf_cL]
      congr 4
      push_cast [show m ≤ κ by omega]
      ring
    rw [two_mul]
    nth_rw 2 [hr]
    rw [hS, ← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [hg, kf_cL, mul_add]
  have hsym : ∀ m ≤ κ, g (κ - m) = g m := fun m hm ↦ by
    simp only [hg]
    rw [qChoose_symm hm, show ((κ - m : ℕ) : ℤ) = κ - m by push_cast [hm]; ring]
    rw [show (κ : ℤ) - 2 * (κ - m) = -((κ : ℤ) - 2 * m) by ring, neg_neg, add_comm]
  have hF := kf_fold κ g hsym
  have h4 : (C (2⁻¹ : K) : K⟦X⟧) = C (4⁻¹ : K) * 2 := by
    rw [show (2 : K⟦X⟧) = C (2 : K) from (map_ofNat C 2).symm, ← map_mul]
    congr 1
    rw [show (4 : K) = 2 * 2 by norm_num, mul_inv, mul_assoc, inv_mul_cancel₀ h2, mul_one]
  have hX : (X : K⟦X⟧) ^ κ = X ^ (2 * (κ / 2)) * X ^ (κ % 2) := by
    rw [← pow_add, Nat.div_add_mod]
  rw [hu, h4, mul_assoc, mul_left_comm 2, h2S, hF, hX, mul_sum, mul_sum, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm' := mem_range.mp hm
  have hr : ((κ - 2 * m : ℕ) : ℤ) = (κ : ℤ) - 2 * m := by push_cast [show 2 * m ≤ κ by omega]; ring
  have hmod : (κ - 2 * m) % 2 = κ % 2 := by omega
  simp only [hg, kf_uhat, hr, hmod]
  by_cases h0 : κ = 2 * m
  · rw [ite_eq_left h0, ite_eq_left (by omega), show (κ : ℤ) - 2 * m = 0 by omega, neg_zero,
      show κ % 2 = 0 by omega, pow_zero, h4]
    ring
  · rw [ite_eq_right h0, ite_eq_right (by omega), h4]
    ring

/-- **Corollary 24 (ii)** (v148): the dual sequence of the lattice values (v147 §1), defined by
`Q^{−⌊κ/2⌋}·u_{−κ} = Σ_{0≤r≤κ, r≡κ mod 2} û_r·[κ; (κ − r)/2]`, is
`û₀ = −½·Σ_{a,b≥0} Q^{ab+n/2}θ_n` and, for `r ≥ 1`,
`û_r = −½·Q^{[r odd]/2}·Σ_{a,b≥0} Q^{ab+n/2}(θ_{n+r} + θ_{n−r})` (`n = a + b + 1`).

Scope: in `K[z, z⁻¹][[s]]`, `Q = s²`, `K` a field with `2 ≠ 0`; `u_{−κ}` is `uK κ`, `θ_N` is `θN`,
`[κ; m]` is `qChoose` at `Q`, `Q^{[r odd]/2}` is `s^{r mod 2}`; the defining relation is stated
multiplied by `Q^{⌊κ/2⌋}`, with `r = κ − 2m`, `0 ≤ m ≤ ⌊κ/2⌋`; the double sums over `(a, b)` are
`HasSum`s whose values `c_k` are named `CT[ΘE·z^k·L(sz)]` (`kf_cL k`), and `û_r` is `kf_uhat r`.

[formalises: v148 Corollary 24 (ii)] -/
theorem corollary24_ii (h2 : (2 : K) ≠ 0) :
    (∀ κ : ℕ, (uK κ : K⟦X⟧) = X ^ (2 * (κ / 2)) *
      ∑ m ∈ range (κ / 2 + 1), kf_uhat (κ - 2 * m) * qChoose (X ^ 2 : K⟦X⟧) κ m) ∧
    (∀ k : ℤ, HasSum (fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * p.1 * p.2 + (p.1 + p.2 + 1)) *
      θN (((p.1 + p.2 + 1 : ℕ) : ℤ) + k)) (kf_cL k)) ∧
    kf_uhat (K := K) 0 = -(C (2⁻¹ : K) * kf_cL 0) ∧
    ∀ r : ℕ, 1 ≤ r → kf_uhat (K := K) r = -(C (2⁻¹ : K) * (X ^ (r % 2) * (kf_cL r +
      kf_cL (-(r : ℤ))))) := by
  refine ⟨kf_uK_dual h2, fun k ↦ kf_hasSum_CT_z_Lsz2 k, by simp [kf_uhat], fun r hr ↦ ?_⟩
  simp [kf_uhat, show r ≠ 0 by omega]

/-- **Corollary 24** (v148), (i) and (ii).

Scope: as the two parts (`corollary24_i`, `corollary24_ii`): in `K[z, z⁻¹][[s]]`, `Q = s²`, `K` a
field with `2 ≠ 0`.

[formalises: v148 Corollary 24] -/
theorem corollary24 (h2 : (2 : K) ≠ 0) :
    (∀ κ : ℕ, type_of% (corollary24_i (K := K) h2 κ)) ∧ type_of% (corollary24_ii (K := K) h2) :=
  ⟨corollary24_i h2, corollary24_ii h2⟩

end MockTheta.ZS
