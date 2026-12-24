module

public import MockTheta.Theorem141
import Mathlib.Tactic

/-!
# The rules grouped by `(s, κ)` (towards Theorem 141 (c) of v145)

The term of a tuple of the rule is `Λ_u[W·F]` with `F` the polynomial of the tuple times its
constant factors (`polF`); `Λ_u[W·F] = Σ_κ F_κ·Λ_u[W·xᵏ]` (`Lam_mul_eq_sum`). Grouping the terms of
all tuples by `c − κ = s` and `κ`, where `c = c_{k−1}` is the top binomial index of the tuple, gives

  `rule = Σ_{s,κ} T[s, κ]·Λ_u[W·xᵏ]`,   `T[s, κ] = Σ_{tuples with c = s + κ} F_κ`

(`hasSum_group`). For the rule of `B_α` (`b = 0`, `u_j`) the coefficient `T[s, κ]` is the
`T_ℓ[s, κ]` of v143 (the sum of the terms of `R_{k,ℓ}` with `j = s`, `c − j = κ`, as a
coefficient of `u_{−κ}`), and `Λ_u[W·xᵏ] = Σ_i w_i u_{−κ−i}` is the lattice value of the
weight (v144). The sums are summable families (the bounds of Theorem 141 (a)); `s` and `κ` run
over `ℤ`, and `T[s, κ] = 0` unless `s, κ ≥ 0` (`Tgen_eq_zero`).
-/

@[expose] public section

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- `Λ_u[W·F] = Σ_κ F_κ·Λ_u[W·xᵏ]`. -/
lemma Lam_mul_eq_sum (u : ℤ → K⸨X⸩) (W F : LaurentPolynomial K⸨X⸩) :
    Lam u (W * F) = F.coeff.sum fun κ a ↦ a * Lam u (W * LaurentPolynomial.T κ) := by
  induction F using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, map_add, hp, hq, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _]
  | C_mul_T n a =>
    rw [mul_left_comm, Lam_C_mul, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]

lemma hasSum_Lam_mul (u : ℤ → K⸨X⸩) (W F : LaurentPolynomial K⸨X⸩) :
    HasSum (fun κ : ℤ ↦ F.coeff κ * Lam u (W * LaurentPolynomial.T κ)) (Lam u (W * F)) := by
  rw [Lam_mul_eq_sum, Finsupp.sum]
  exact hasSum_sum_of_ne_finset_zero fun κ hκ ↦ by
    rw [Finsupp.notMem_support_iff.1 hκ, zero_mul]

/-- The polynomial of a tuple times its constant factors: `C(constH)·nPoly c m`. -/
noncomputable def polF (ℓ b K' : ℕ) (e : ℕ → ℕ) : LaurentPolynomial K⸨X⸩ :=
  LaurentPolynomial.C (constH (K := K) ℓ b K' e) * nPoly (cN ℓ b e K') (nN e K')

lemma polF_coeff_eq_zero (ℓ b K' : ℕ) (e : ℕ → ℕ) {κ : ℤ} (h : ¬(0 ≤ κ ∧ κ ≤ cN ℓ b e K')) :
    (polF (K := K) ℓ b K' e).coeff κ = 0 := by
  have := v_coeff_hN_expo (K := K) ℓ b K' e κ
  simp only [h, ↓reduceIte, le_zero_iff, Valuation.zero_iff] at this
  exact this

lemma constH_mul_Lam (ℓ b K' : ℕ) (u : ℤ → K⸨X⸩) (W : LaurentPolynomial K⸨X⸩) (e : ℕ → ℕ) :
    constH ℓ b K' e * Lam u (W * nPoly (cN ℓ b e K') (nN e K')) =
      Lam u (W * polF (K := K) ℓ b K' e) := by
  rw [← Lam_C_mul, mul_left_comm, polF]

/-- The family of the terms `F_κ·Λ_u[W·xᵏ]` of all tuples `d` and all `κ`. -/
noncomputable def gT (ℓ b K' : ℕ) (u : ℤ → K⸨X⸩) (W : LaurentPolynomial K⸨X⸩)
    (p : (Fin (K' + 1) → ℕ) × ℤ) : K⸨X⸩ :=
  (polF (K := K) ℓ b K' (extD p.1)).coeff p.2 * Lam u (W * LaurentPolynomial.T p.2)

lemma nN_le_nN (e : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : nN e i ≤ nN e j :=
  sum_le_sum_of_subset (range_subset_range.2 (by omega))

lemma cN_le (ℓ b K' : ℕ) (e : ℕ → ℕ) :
    cN ℓ b e K' ≤ ((K' : ℤ) + 1) * (2 * nN e K' + 1) := by
  rw [cN]
  have h1 : ∑ r ∈ range (K' + 1), (2 * (nN e r : ℤ) + chiR ℓ r) ≤
      ∑ r ∈ range (K' + 1), (2 * (nN e K' : ℤ) + 1) := by
    refine sum_le_sum fun r hr ↦ ?_
    have : (nN e r : ℤ) ≤ nN e K' := by
      exact_mod_cast nN_le_nN e (Nat.lt_succ_iff.1 (mem_range.1 hr))
    have : chiR ℓ r ≤ 1 := by unfold chiR; split_ifs <;> norm_num
    linarith
  rw [sum_const, card_range, nsmul_eq_mul] at h1
  push_cast at h1
  have : (0 : ℤ) ≤ b * ((K' : ℤ) + 1) := by positivity
  linarith

lemma summable_gT (ℓ b K' : ℕ) (hb : b ≤ 1) {u : ℤ → K⸨X⸩} (hu : ∀ i, Valued.v (u i) ≤ 1)
    (W : LaurentPolynomial K⸨X⸩) : Summable (gT (K := K) ℓ b K' u W) := by
  obtain ⟨δ, hδ⟩ := exists_v_coeff_le W
  have hL : ∀ κ : ℤ, Valued.v (Lam u (W * LaurentPolynomial.T κ)) ≤ exp δ := fun κ ↦
    v_Lam_le hu _ fun j ↦ by
      rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]; exact hδ _
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_)
  set M := (D + δ).toNat + 3 with hM
  set B : ℤ := ((K' : ℤ) + 1) * (2 * M + 1)
  have hfin : ({d : Fin (K' + 1) → ℕ | nN (extD d) K' < M} ×ˢ (Set.Icc 0 B)).Finite :=
    ((Set.Finite.pi (t := fun _ ↦ Set.Iio M) fun _ ↦ Set.finite_Iio M).subset
      fun d hd i _ ↦ (le_nN d i).trans_lt hd).prod (Set.finite_Icc 0 B)
  filter_upwards [hfin.compl_mem_cofinite] with p hp
  obtain ⟨d, κ⟩ := p
  by_cases hc : 0 ≤ κ ∧ κ ≤ cN ℓ b (extD d) K'
  · by_cases hm : M ≤ nN (extD d) K'
    · rw [gT, map_mul]
      calc _ ≤ exp (-((nN (extD d) K' : ℤ) ^ 2 - 2 * nN (extD d) K')) * exp δ :=
            mul_le_mul' (v_coeff_hN ℓ b K' hb (extD d) κ) (hL κ)
        _ ≤ _ := by
          rw [← exp_add, exp_le_exp]
          have h1 : (M : ℤ) ≤ nN (extD d) K' := by exact_mod_cast hm
          have h2 : D + δ + 3 ≤ (M : ℤ) := by omega
          nlinarith
    · exfalso
      push Not at hm
      have hc' := cN_le ℓ b K' (extD d)
      have h1 : (nN (extD d) K' : ℤ) ≤ M := by exact_mod_cast hm.le
      have h2 : κ ≤ B := by
        have : ((K' : ℤ) + 1) * (2 * nN (extD d) K' + 1) ≤ ((K' : ℤ) + 1) * (2 * M + 1) := by
          gcongr
        linarith [hc.2]
      exact hp ⟨hm, hc.1, h2⟩
  · rw [gT, polF_coeff_eq_zero ℓ b K' _ hc, zero_mul, map_zero]; exact zero_le

/-- `T[c, κ] = Σ_{tuples with c_{k−1} = c} F_κ`: for the rule of `B_α` and `c = s + κ` it is the
`T_ℓ[s, κ]` of v143. -/
noncomputable def Tgen (ℓ b K' : ℕ) (c κ : ℤ) : K⸨X⸩ :=
  ∑' d : {d : Fin (K' + 1) → ℕ // cN ℓ b (extD d) K' = c},
    (polF (K := K) ℓ b K' (extD d.1)).coeff κ

lemma Tgen_eq_zero (ℓ b K' : ℕ) {c κ : ℤ} (h : ¬(0 ≤ κ ∧ κ ≤ c)) :
    Tgen (K := K) ℓ b K' c κ = 0 :=
  (tsum_congr fun d ↦ polF_coeff_eq_zero ℓ b K' _ (by rw [d.2]; exact h)).trans tsum_zero

/-- The rules grouped by `(s, κ)`:
`Σ_{tuples} constH·Λ_u[W·polynomial] = Σ_{s,κ} T[s+κ, κ]·Λ_u[W·xᵏ]`, a summable family over
`ℤ × ℤ`. -/
theorem hasSum_group (ℓ b K' : ℕ) (hb : b ≤ 1) {u : ℤ → K⸨X⸩} (hu : ∀ i, Valued.v (u i) ≤ 1)
    (W : LaurentPolynomial K⸨X⸩) :
    HasSum (fun q : ℤ × ℤ ↦
        Tgen (K := K) ℓ b K' (q.1 + q.2) q.2 * Lam u (W * LaurentPolynomial.T q.2))
      (∑' d : Fin (K' + 1) → ℕ, constH ℓ b K' (extD d) *
        Lam u (W * nPoly (cN ℓ b (extD d) K') (nN (extD d) K'))) := by
  have hS := summable_gT (K := K) ℓ b K' hb hu W
  have h1 : HasSum (fun d : Fin (K' + 1) → ℕ ↦ constH ℓ b K' (extD d) *
      Lam u (W * nPoly (cN ℓ b (extD d) K') (nN (extD d) K'))) (∑' p, gT ℓ b K' u W p) := by
    refine hS.hasSum.prod_fiberwise fun d ↦ ?_
    have h := hasSum_Lam_mul u W (polF (K := K) ℓ b K' (extD d))
    rw [← constH_mul_Lam] at h
    exact h
  rw [h1.tsum_eq]
  set φ : (Fin (K' + 1) → ℕ) × ℤ → ℤ × ℤ := fun p ↦ (cN ℓ b (extD p.1) K' - p.2, p.2) with hφ
  convert hS.hasSum.tsum_fiberwise φ using 1
  funext q
  obtain ⟨σ, κ⟩ := q
  let e : {d : Fin (K' + 1) → ℕ // cN ℓ b (extD d) K' = σ + κ} ≃ φ ⁻¹' {(σ, κ)} :=
    { toFun := fun d ↦ ⟨(d.1, κ), by simp [φ, d.2]⟩
      invFun := fun p ↦ ⟨p.1.1, by
        have := p.2
        simp only [Set.mem_preimage, Set.mem_singleton_iff, φ, Prod.ext_iff] at this
        omega⟩
      left_inv := fun d ↦ rfl
      right_inv := fun p ↦ by
        obtain ⟨⟨d, κ'⟩, hp⟩ := p
        have : κ' = κ := by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, φ, Prod.ext_iff] at hp
          exact hp.2
        subst this; rfl }
  rw [← e.tsum_eq, Tgen, ← tsum_mul_right]
  rfl

/-- `rule(B_α)` grouped by `(s, κ)`: `rule = Σ_{s,κ} T_ℓ[s, κ]·Λ_u[W·xᵏ]`. -/
theorem ruleB_group (K' ℓ : ℕ) (W : LaurentPolynomial K⸨X⸩) :
    HasSum (fun q : ℤ × ℤ ↦
        Tgen (K := K) ℓ 0 K' (q.1 + q.2) q.2 * Lam uZ (W * LaurentPolynomial.T q.2))
      (ruleB K' ℓ W) :=
  hasSum_group ℓ 0 K' (by norm_num) v_uZ_le_one W

/-- `rule(A_α)` grouped by `(s, κ)`, with the weight `−x⁻¹W`. -/
theorem ruleA_group (K' ℓ : ℕ) (W : LaurentPolynomial K⸨X⸩) :
    HasSum (fun q : ℤ × ℤ ↦ Tgen (K := K) ℓ 1 K' (q.1 + q.2) q.2 *
        Lam uRA (-LaurentPolynomial.T (-1) * W * LaurentPolynomial.T q.2))
      (ruleA K' ℓ W) :=
  hasSum_group ℓ 1 K' le_rfl v_uRA_le_one _

end MockTheta.V152
