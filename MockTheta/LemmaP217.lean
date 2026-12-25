module

public import MockTheta.LemmaP207iii
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.Topology.Algebra.InfiniteSum.Nonarchimedean
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# The vanishing sums of v201 (Lemma P217)

(b) `Σ_{κ≥0} Q^κ·A′_{−κ}/(Q)_κ = 0`. With `A′_{−κ} = (Q)∞·Σ_N Ω′(N − κ)/(Q)_N` the sum is
`(Q)∞` times the double sum of `F(κ, N) = Q^κ·Ω′(N − κ)/((Q)_κ(Q)_N)`, and
`Q^κ·Ω′(N − κ) = −Q^N·Ω′(κ − N)` (from `Ω′(r) = Q^rγ_r`, `Ω′(−r) = −γ_r`): `F` is antisymmetric
under `(κ, N) ↦ (N, κ)`. This is the cancellation of the proof in v201 (`Q^rγ_r·S(r)` against
`γ_r·Q^rS(r)`), without evaluating the inner sums `c_K` by Lemma P214 (i) of v200.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

lemma Ωp_zero : (Ωp 0 : K⟦X⟧) = 0 := by
  simpa [V152.γ_zero] using Ωp_nat (K := K) 0

/-- `Q^κ·Ω′(N − κ) = −Q^N·Ω′(κ − N)`. -/
lemma Ωp_anti (κ N : ℕ) : (X : K⟦X⟧) ^ (2 * κ) * Ωp ((N : ℤ) + -(κ : ℤ)) =
    -(X ^ (2 * N) * Ωp ((κ : ℤ) + -(N : ℤ))) := by
  have key : ∀ a r : ℕ, (X : K⟦X⟧) ^ (2 * a) * Ωp (((a + r : ℕ) : ℤ) + -(a : ℤ)) =
      -(X ^ (2 * (a + r)) * Ωp ((a : ℤ) + -((a + r : ℕ) : ℤ))) := fun a r ↦ by
    rw [show ((a + r : ℕ) : ℤ) + -(a : ℤ) = (r : ℤ) by push_cast; ring,
      show (a : ℤ) + -((a + r : ℕ) : ℤ) = -(r : ℤ) by push_cast; ring, Ωp_nat]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [V152.γ_zero, Ωp_zero]
    · rw [Ωp_neg r hr]; ring
  rcases le_total κ N with h | h
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    exact key κ r
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [key N r, neg_neg]

/-- The terms of the double sum. -/
noncomputable def F217 (p : ℕ × ℕ) : K⟦X⟧ :=
  X ^ (2 * p.1) * Pinv p.1 * (Pinv p.2 * Ωp ((p.2 : ℤ) + -(p.1 : ℤ)))

lemma F217_swap (p : ℕ × ℕ) : (F217 p.swap : K⟦X⟧) = -F217 p := by
  have h := Ωp_anti (K := K) p.1 p.2
  simp only [F217, Prod.fst_swap, Prod.snd_swap]
  linear_combination (Pinv p.1 * Pinv p.2) * h

lemma X_pow_dvd_F217 (p : ℕ × ℕ) : (X : K⟦X⟧) ^ (p.1 + p.2) ∣ F217 p := by
  have h1 : (X : K⟦X⟧) ^ (2 * p.1 + 2 * ((p.2 : ℤ) + -(p.1 : ℤ)).toNat) ∣ F217 p := by
    rw [pow_add, F217]
    exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_of_dvd_right (X_pow_dvd_Ωp _) _)
  exact (pow_dvd_pow _ (by omega)).trans h1

lemma hasSum_F217 : HasSum (F217 (K := K)) 0 := by
  set G : ℕ × ℕ → K⟦X⟧ := fun p ↦ if p.1 < p.2 then F217 p else 0 with hG
  have hs : Summable G := summable_of_dvd' tendsto_add_cofinite fun p ↦ by
    simp only [hG]; split_ifs
    · exact X_pow_dvd_F217 p
    · exact dvd_zero _
  have h1 := hs.hasSum
  have h2 : HasSum (G ∘ Prod.swap) (∑' p, G p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h1
  have e : (F217 (K := K)) = fun p ↦ G p - (G ∘ Prod.swap) p := by
    funext p
    simp only [hG, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.not_gt]
    · have h0 : F217 (K := K) p = 0 := by
        rw [F217, h, add_neg_cancel, Ωp_zero, mul_zero, mul_zero]
      simp [h, h0]
    · have := F217_swap (K := K) p
      simp [h, h.not_gt]
      linear_combination this
  rw [e, ← sub_self (∑' p, G p)]
  exact h1.sub h2

/-- **Lemma P217 (b)** of v201: `Σ_{κ≥0} Q^κ·A′_{−κ}/(Q)_κ = 0`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `A′` as `Ap`, `1/(Q)_κ` as `Pinv κ`; the whole of
(b). The proof is the antisymmetry of the double sum (`hasSum_F217`), not the evaluation of the
inner sums by Lemma P214 (i) of v200.

[formalises: v201 Lemma P217 (b)] -/
theorem lemmaP217_b : HasSum (fun κ : ℕ ↦ (X ^ (2 * κ) * Ap (-(κ : ℤ)) * Pinv κ : K⟦X⟧)) 0 := by
  have hfib : ∀ κ : ℕ, HasSum (fun N ↦ (F217 (κ, N) : K⟦X⟧))
      (X ^ (2 * κ) * Pinv κ * ∑' N : ℕ, Pinv N * Ωp ((N : ℤ) + -(κ : ℤ))) := fun κ ↦ by
    have := (hasSum_Ap (K := K) (-(κ : ℤ))).mul_left ((X : K⟦X⟧) ^ (2 * κ) * Pinv κ)
    simp only [F217]
    exact this
  have h := (hasSum_F217.prod_fiberwise hfib).mul_left (PQ : K⟦X⟧)
  rw [mul_zero] at h
  convert h using 1
  funext κ
  simp only [Ap]
  ring

end MockTheta.ZS
