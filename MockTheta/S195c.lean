module

public import MockTheta.S195b
public import MockTheta.LemmaP207iii
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.NumberTheory.QTheory.Nonarchimedean
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import RogersRamanujan.Topology.Algebra.TopologicallyNilpotent

/-!
# v195 Lemma P204: the limit of `A_{−κ}`

In `K[[Q]]` (`Q = X`): `A_{−κ} = −2κ + 2·Σ_{i≥1} [1 − (Qⁱ)∞] + O(Q^κ)`. The proof of v195: split
at `N = κ`; for `N ≥ κ` the terms are `Ω(M) + O(Q^κ)`, for `N < κ` Lemma P202 (iii) gives
`(Q^{κ−r+1})∞·(−2 − Ω(r − 1))`, and the two sums `Σ_M Ω(M)` cancel modulo `Q^κ`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.RK

open MockTheta.V206 MockTheta.ZS

variable {K : Type*} [Field K]

/-- `Σ_{i≥1} [1 − (Qⁱ)∞]`, over `i − 1`. -/
noncomputable def rk_D195 : K⟦X⟧ := ∑' i : ℕ, (1 - Pt i)

lemma rk_X_pow_dvd_one_sub_Pt (i : ℕ) : (X : K⟦X⟧) ^ (i + 1) ∣ 1 - Pt i := by
  have := X_pow_dvd_one_sub_pochInf (K := K) (i + 1) 1 X tn_X
  rw [mul_one] at this
  exact (dvd_neg.2 this).trans (by rw [Pt, neg_sub])

lemma rk_summable_D : Summable (fun i : ℕ ↦ (1 - Pt i : K⟦X⟧)) :=
  summable_of_dvd fun i ↦ (pow_dvd_pow _ (Nat.le_succ i)).trans (rk_X_pow_dvd_one_sub_Pt i)

lemma rk_summable_Ω : Summable (fun M : ℕ ↦ (rk_Ω (M : ℤ) : K⟦X⟧)) :=
  summable_of_dvd fun M ↦ by simpa using rk_X_pow_dvd_Ω (K := K) (M : ℤ)

/-- `X^κ ∣ Σ_{i<κ} (1 − (Q^{i+1})∞) − Σ_{i≥0} (1 − (Q^{i+1})∞)`. -/
lemma rk_D_partial (κ : ℕ) :
    (X : K⟦X⟧) ^ κ ∣ rk_D195 - ∑ i ∈ range κ, (1 - Pt i) := by
  have h := (hasSum_nat_add_iff' κ).mpr (rk_summable_D (K := K)).hasSum
  exact X_pow_dvd_of_hasSum h fun i ↦
    (pow_dvd_pow _ (by omega)).trans (rk_X_pow_dvd_one_sub_Pt (i + κ))

/-- **Lemma P204** (v195): `A_{−κ} = −2κ + 2·Σ_{i≥1} [1 − (Qⁱ)∞] + O(Q^κ)` for `κ ≥ 1`.

[formalises: v195 Lemma P204]

Scope: in `K[[Q]]` (`Q = X`), `K` any field; `O(Q^κ)` as divisibility by `Q^κ`; the sum
`Σ_{i≥1} [1 − (Qⁱ)∞]` as it stands (`rk_D195`), as in the text; `A` is `rk_A195`. It holds at
`κ = 0` too. -/
theorem lemmaP204 (κ : ℕ) :
    (X : K⟦X⟧) ^ κ ∣ rk_A195 (-(κ : ℤ)) - (-2 * (κ : K⟦X⟧) + 2 * rk_D195) := by
  set f : ℕ → K⟦X⟧ := fun N ↦ Pt N * rk_Ω ((N : ℤ) + -(κ : ℤ)) with hf
  have hs : Summable f := rk_summable_A195 _
  have hsplit := hs.sum_add_tsum_nat_add κ
  have hA : rk_A195 (-(κ : ℤ)) = ∑' N, f N := rfl
  -- the tail `N = M + κ`
  have htail : (X : K⟦X⟧) ^ κ ∣ ∑' M, f (M + κ) - ∑' M : ℕ, rk_Ω (M : ℤ) := by
    have h := ((summable_nat_add_iff κ).2 hs).hasSum.sub (rk_summable_Ω (K := K)).hasSum
    refine X_pow_dvd_of_hasSum h fun M ↦ ?_
    simp only [hf]
    rw [show ((M + κ : ℕ) : ℤ) + -(κ : ℤ) = (M : ℤ) by push_cast; ring,
      show (Pt (M + κ) * rk_Ω (M : ℤ) - rk_Ω (M : ℤ) : K⟦X⟧) =
        -((1 - Pt (M + κ)) * rk_Ω (M : ℤ)) by ring]
    exact dvd_neg.2 (((pow_dvd_pow _ (by omega)).trans
      (rk_X_pow_dvd_one_sub_Pt (K := K) (M + κ))).mul_right _)
  -- `Σ_{M≥κ} Ω(M)`
  have hΩtail : (X : K⟦X⟧) ^ κ ∣ ∑' M : ℕ, rk_Ω (M : ℤ) - ∑ M ∈ range κ, rk_Ω (M : ℤ) := by
    have h := (hasSum_nat_add_iff' κ).mpr (rk_summable_Ω (K := K)).hasSum
    exact X_pow_dvd_of_hasSum h fun M ↦ by
      simpa using (pow_dvd_pow _ (by omega)).trans (rk_X_pow_dvd_Ω (K := K) ((M + κ : ℕ) : ℤ))
  -- the head `N < κ`, `N = κ − 1 − M`
  have hhead : ∑ N ∈ range κ, f N =
      -2 * ∑ N ∈ range κ, Pt N - ∑ M ∈ range κ, Pt (κ - 1 - M) * rk_Ω (M : ℤ) := by
    rw [← sum_range_reflect f κ, ← sum_range_reflect (fun N ↦ (Pt N : K⟦X⟧)) κ,
      mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun M hM ↦ ?_
    have := mem_range.1 hM
    simp only [hf]
    rw [show ((κ - 1 - M : ℕ) : ℤ) + -(κ : ℤ) = -((M + 1 : ℕ) : ℤ) by omega,
      (lemmaP202 (K := K)).2.2 (M + 1) (by omega),
      show ((M + 1 : ℕ) : ℤ) - 1 = (M : ℤ) by push_cast; ring]
    ring
  have hmid : (X : K⟦X⟧) ^ κ ∣ ∑ M ∈ range κ, Pt (κ - 1 - M) * rk_Ω (M : ℤ) -
      ∑ M ∈ range κ, rk_Ω (M : ℤ) := by
    rw [← sum_sub_distrib]
    refine dvd_sum fun M hM ↦ ?_
    have := mem_range.1 hM
    rw [show (Pt (κ - 1 - M) * rk_Ω (M : ℤ) - rk_Ω (M : ℤ) : K⟦X⟧) =
      -((1 - Pt (κ - 1 - M)) * rk_Ω (M : ℤ)) by ring]
    refine dvd_neg.2 ?_
    have h1 := rk_X_pow_dvd_one_sub_Pt (K := K) (κ - 1 - M)
    have h2 := rk_X_pow_dvd_Ω (K := K) (M : ℤ)
    rw [Int.toNat_natCast] at h2
    have := mul_dvd_mul h1 h2
    rw [← pow_add, show κ - 1 - M + 1 + M = κ by omega] at this
    exact this
  have hD := rk_D_partial (K := K) κ
  have hPt : ∑ N ∈ range κ, (Pt N : K⟦X⟧) = κ - ∑ i ∈ range κ, (1 - Pt i) := by
    rw [sum_sub_distrib]; simp
  rw [hA, ← hsplit, hhead, hPt]
  obtain ⟨a, ha⟩ := htail
  obtain ⟨b, hb⟩ := hΩtail
  obtain ⟨c, hc⟩ := hmid
  obtain ⟨d, hd⟩ := hD
  exact ⟨a + b - c - 2 * d, by linear_combination ha + hb - hc - 2 * hd⟩

end MockTheta.RK
