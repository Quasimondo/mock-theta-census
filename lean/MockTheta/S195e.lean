module

public import MockTheta.S195d
public import MockTheta.S201
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.NumberTheory.QTheory.Nonarchimedean
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import RogersRamanujan.Topology.Algebra.TopologicallyNilpotent

/-!
# v195 Corollary 55 (a): the sum of tails

In `K[[Q]]` (`Q = X`): `Σ_{n≥0} [1/(−Q)_n − 1/(−Q)∞] = −σ*(Q) − 𝔇/(−Q)∞`, as in v195: the terms
are `[(−Q^{n+1})∞ − 1]/(−Q)∞`, Lemma P205 and Lemma P206, and the classical
`Σ_{i≥1} [1 − (Qⁱ)∞] = 𝔇`. The classical identity is pulled back along `s ↦ s²` from
`ZS.sum_PQ_Pinv` (the same identity with `Q = s²`, proved for Lemma P207 (iii)).
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.RK

open MockTheta.V206 MockTheta.ZS

variable {K : Type*} [Field K]

/-- `𝔇 = Σ_{b,c≥1} Q^{bc}`. -/
noncomputable def rk_frakD : K⟦X⟧ := ∑' p : ℕ × ℕ, X ^ ((p.1 + 1) * (p.2 + 1))

lemma rk_ex2_injective : Function.Injective (ex2 (K := K)) := fun f g h ↦ by
  ext n
  have := congrArg (coeff (2 * n)) h
  simpa [ex2, coeff_expand] using this

lemma rk_summable_frakD :
    Summable (fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ ((p.1 + 1) * (p.2 + 1))) :=
  summable_of_dvd' (n := fun p ↦ p.1 + p.2) tendsto_add_cofinite fun p ↦
    pow_dvd_pow _ (by nlinarith)

lemma rk_ex2_frakD : ex2 (rk_frakD : K⟦X⟧) = frakD := by
  have h := hasSum_ex2 (rk_summable_frakD (K := K)).hasSum
  simp only [ex2_X_pow] at h
  exact h.unique (summable_of_dvd' (n := fun p : ℕ × ℕ ↦ p.1 + p.2)
    tendsto_add_cofinite fun p ↦ pow_dvd_pow _ (by nlinarith)).hasSum

lemma rk_ex2_Pt (N : ℕ) : ex2 (Pt N : K⟦X⟧) = PQ * Pinv N := by
  have hX : ex2 (X : K⟦X⟧) = X ^ 2 := by simp
  rw [Pt, map_qPochhammerInf (ex2 (K := K)) continuous_ex2 _ tn_X, ex2_X_pow, hX,
    rk_pochInf_shift]
  rfl

/-- The classical `Σ_{i≥1} [1 − (Qⁱ)∞] = 𝔇`. -/
lemma rk_D195_eq : (rk_D195 : K⟦X⟧) = rk_frakD := by
  refine rk_ex2_injective (eq_of_X_pow_dvd fun m ↦ ?_)
  rw [rk_ex2_frakD]
  obtain ⟨c, hc⟩ := sum_PQ_Pinv (K := K) m
  obtain ⟨d, hd⟩ := rk_D_partial (K := K) m
  have hd' := congrArg ex2 hd
  rw [map_sub, map_sum, map_mul, ex2_X_pow] at hd'
  simp only [map_sub, map_one, rk_ex2_Pt] at hd'
  have hsum : ∑ i ∈ range m, (1 - PQ * Pinv i : K⟦X⟧) = m - ∑ i ∈ range m, PQ * Pinv i := by
    rw [sum_sub_distrib]; simp
  refine (pow_dvd_pow _ (by omega : m ≤ 2 * m)).trans ⟨ex2 d - c, ?_⟩
  linear_combination hd' + hsum - hc

/-- **Corollary 55 (a)** (v195): `Σ_{n≥0} [1/(−Q)_n − 1/(−Q)∞] = −σ*(Q) − 𝔇/(−Q)∞`.

[formalises: v195 Corollary 55 (a)]

Scope: in `K[[Q]]` (`Q = X`), `K` a field with `2 ≠ 0`; stated multiplied by `(−Q)∞`, with the
sum as a `HasSum`; `𝔇 = Σ_{b,c≥1} Q^{bc}` (`rk_frakD`, the geometric expansion of
`Σ Qⁿ/(1 − Qⁿ)`), `σ* = ZS.sigmaStar`. -/
theorem corollary55_a (h2 : (2 : K) ≠ 0) :
    HasSum (fun n : ℕ ↦ (((-(X : K⟦X⟧); X)_n)⁻¹ - ((-(X : K⟦X⟧); X)_∞)⁻¹))
      (((-(X : K⟦X⟧); X)_∞)⁻¹ * (rk_R195 - rk_D195)) ∧
    (-(X : K⟦X⟧); X)_∞ * (((-(X : K⟦X⟧); X)_∞)⁻¹ * (rk_R195 - rk_D195)) =
      -((-(X : K⟦X⟧); X)_∞ * sigmaStar X) - rk_frakD := by
  set P : K⟦X⟧ := (-(X : K⟦X⟧); X)_∞ with hP
  have hP0 : constantCoeff P ≠ 0 := by
    have hu := isUnit_qPochhammerInf (R := K⟦X⟧) (a := -X) (by
      exact tn_of_cc (by simp)) tn_X
    exact (hu.map constantCoeff).ne_zero
  have hPP : P * P⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hP0
  refine ⟨?_, ?_⟩
  · have hterm : ∀ n : ℕ, (((-(X : K⟦X⟧); X)_n)⁻¹ - P⁻¹) =
        P⁻¹ * ((rk_E195 (n + 1) - Pt n) - (1 - Pt n)) := fun n ↦ by
      have hn0 : constantCoeff ((-(X : K⟦X⟧); X)_n) ≠ 0 := by
        rw [map_qPochhammer]; simp [qPochhammer]
      have hsplit : P = (-(X : K⟦X⟧); X)_n * rk_E195 (n + 1) := by
        rw [hP, qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf n tn_X, neg_mul, ← pow_succ']
      have h1 := PowerSeries.mul_inv_cancel _ hn0
      calc _ = P⁻¹ * (P * ((-(X : K⟦X⟧); X)_n)⁻¹) - P⁻¹ := by
              rw [← mul_assoc, mul_comm P⁻¹, hPP, one_mul]
        _ = _ := by
              rw [hsplit, mul_comm ((-(X : K⟦X⟧); X)_n), mul_assoc, h1, mul_one]; ring
    rw [funext hterm]
    exact ((rk_summable_R (K := K)).hasSum.sub (rk_summable_D (K := K)).hasSum).mul_left _
  · rw [← mul_assoc, hPP, one_mul, ← lemmaP205, lemmaP206 h2, ← rk_D195_eq, sigmaStar, rk_CQ]
    ring

end MockTheta.RK
