module

public import MockTheta.N6Cor74
import Mathlib.Tactic

/-!
# v212 Observation M85 (Corollary 74 of v213)

For `A = B = 0` the coefficients of the recipe of v45 (the recipe (S) of v213, `V213.aS`, at
`y = (1 − s)/s`) are those of `exp(Σ_{k≥1} B_{2k}h^{2k−1}Li_{2−2k}(s)/(2k)!)`; at `s = 1/3` the
first three are `1/24`, `1/1152`, `−859/414720`.
-/

@[expose] public section

open Complex PowerSeries

noncomputable section

namespace MockTheta.N75

open MockTheta.V190 MockTheta.V213 MockTheta.N6

lemma n75_c1_bc_one : bc 1 = 1 / 12 := by
  rw [bc, show 2 * 1 = 2 by rfl, bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_two]
  norm_num [Nat.factorial]

lemma n75_c1_bc_two : bc 2 = -1 / 720 := by
  rw [bc, show 2 * 2 = 4 by rfl, bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  norm_num [Nat.factorial]

lemma n75_c1_Lneg_zero_third : Lneg 0 (1 / 3) = 1 / 2 := by
  norm_num [Lneg, DN]

lemma n75_c1_Lneg_two_third : Lneg 2 (1 / 3) = 3 / 2 := by
  norm_num [Lneg, DN, Finset.sum_range_succ]

lemma n75_c1_eE_third :
    coeff 1 (n6_eE (1 / 3)) = 1 / 24 ∧ coeff 2 (n6_eE (1 / 3)) = 1 / 1152 ∧
      coeff 3 (n6_eE (1 / 3)) = -859 / 414720 := by
  have q1 : n6_qE (1 / 3) 1 = 1 / 24 := by
    rw [n6_qE]; norm_num [n75_c1_bc_one, n75_c1_Lneg_zero_third]
  have q2 : n6_qE (1 / 3) 2 = 0 := by rw [n6_qE]; norm_num
  have q3 : n6_qE (1 / 3) 3 = -1 / 480 := by
    rw [n6_qE]; norm_num [n75_c1_bc_two, n75_c1_Lneg_two_third]
  have z : eRec (n6_qE (1 / 3)) 0 = 1 := eRec_zero _
  simp only [n6_coeff_eE]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [eRec_succ, Finset.sum_range_succ, Finset.sum_range_zero, q1, q2, q3, z] <;>
    norm_num

/-- **Observation M85** (v212): for `A = 0` and `B = 0` the coefficients `a₁, a₂, …` of the recipe
of v45 are those of `exp(Σ_{k≥1} B_{2k}·h^{2k−1}·Li_{2−2k}(s)/(2k)!)`; at `s = 1/3`,
`a₁ = 1/24`, `a₂ = 1/1152`, `a₃ = −859/414720`.

Scope: the recipe of v45 is the recipe (S) of v213 (`V213.aS`) at `y = (1 − s)/s`, as in
Corollary 74 of v213 (`N6.n6_corollary74`, the proof); the exponential is `N6.n6_eE s`; stated
for every `s ∈ ℂ ∖ {0, 1}` and every `j`; the values at `s = 1/3` are computed exactly (those at
`s = 3/4, 1/6` and the derivation of the text are not formalised).
[formalises: v212 Observation M85] -/
theorem n75_c1_obsM85 :
    (∀ (j : ℕ) (s : ℂ), s ≠ 0 → s ≠ 1 → aS 0 0 ((1 - s) / s) j = coeff j (n6_eE s)) ∧
    aS 0 0 ((1 - 1 / 3) / (1 / 3)) 1 = 1 / 24 ∧ aS 0 0 ((1 - 1 / 3) / (1 / 3)) 2 = 1 / 1152 ∧
      aS 0 0 ((1 - 1 / 3) / (1 / 3)) 3 = -859 / 414720 := by
  have h := fun j ↦ n6_corollary74 j (s := 1 / 3) (by norm_num) (by norm_num)
  obtain ⟨e1, e2, e3⟩ := n75_c1_eE_third
  exact ⟨fun j s h0 h1 ↦ n6_corollary74 j h0 h1, (h 1).trans e1, (h 2).trans e2, (h 3).trans e3⟩

end MockTheta.N75
