module

public import MockTheta.K143Det
public import MockTheta.K141T136
import Mathlib.Tactic

/-!
# v142: Theorem 139 and Corollary 19, `det Λ = Q⁻¹` for `k = 4`

The case `k = 4` of `kf_det_B` (the Macdonald identity of type `C₄`): with `ρ_j = 1, 3, 2, 4`,
`η_{ℓ,j}·N(ρ_j, 2ℓ)` is a row factor times a column factor times `Q^{−ℓρ_j}N(ρ_j, 2ℓ)`, and the
column order `1, 3, 2, 4` is one transposition.
-/

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

@[expose] public section

namespace MockTheta.K4

open MockTheta.V73 MockTheta.V152 MockTheta.RS MockTheta.KSpec

variable {K : Type*} [Field K]

lemma kf_sL_sq : ((sL : K⸨X⸩) ^ 2) = sp 2 := by
  rw [sL, HahnSeries.ofPowerSeries_X, sp_pow]; rfl

lemma kf_isBase_Q : IsBase ((sL : K⸨X⸩) ^ 2) 2 := by
  have h := isBase_Qt (K := K)
  rwa [Qt_eq, zpow_ofNat] at h

lemma kf_N_eq (ρ σ : ℤ) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 4) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ 4)
    (hσ : σ = 2 * ℓ) :
    kf_N ((sL : K⸨X⸩) ^ 2) ρ σ = HahnSeries.ofPowerSeries ℤ K (Nk 4 ρ (2 * ℓ)) := by
  subst hσ
  rw [kf_N, kf_sL_sq]
  rw [← (kf_hasSum_Nk (K := K) 4 ℓ hℓ1 hℓ ρ hρ1 hρ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [sp_zpow, sp_zpow]
  congr 2

lemma kf_Qinf_eq : (((sL : K⸨X⸩) ^ 2); (sL : K⸨X⸩) ^ 2)_∞ =
    HahnSeries.ofPowerSeries ℤ K (Qinf : K⟦X⟧) := by
  rw [kf_sL_sq, kf_coe_Qinf]

/-- The row factor `(−1)^{ℓ+1} Q^{ℓ(ℓ+1)/2}`. -/
noncomputable def kf_rowF (i : Fin 4) : K⸨X⸩ := (-1) ^ (i : ℕ) * sp (((i : ℤ) + 1) * ((i : ℤ) + 2))

/-- The column factor `ε′(ρ_j) Q^{f(ρ_j)}`. -/
noncomputable def kf_colF : Fin 4 → K⸨X⸩ := ![1, -sp 6, -sp 2, -sp 10]

lemma kf_eta_eq (i j : Fin 4) :
    kf_eta ((sL : K⸨X⸩) ^ 2) ((i : ℕ) + 1) ((j : ℕ) + 1) =
      kf_rowF i * kf_colF j * sp (-2 * ((i : ℤ) + 1) * kf_rho ((j : ℕ) + 1)) := by
  rw [kf_sL_sq]
  fin_cases i <;> fin_cases j <;>
    simp [kf_eta, kf_rho, kf_rowF, kf_colF] <;> norm_num

/-- The column order `ρ_j = 1, 3, 2, 4` as a permutation of `Fin 4`. -/
def kf_sig : Equiv.Perm (Fin 4) := Equiv.swap 1 2

lemma kf_sig_rho (j : Fin 4) : (((kf_sig j : ℕ) : ℤ) + 1) = kf_rho ((j : ℕ) + 1) := by
  fin_cases j <;> rfl

lemma kf_rho_mem (j : Fin 4) : 1 ≤ kf_rho ((j : ℕ) + 1) ∧ kf_rho ((j : ℕ) + 1) ≤ 4 := by
  fin_cases j <;> simp [kf_rho]

lemma kf_entry4 (i j : Fin 4) :
    kf_eta ((sL : K⸨X⸩) ^ 2) ((i : ℕ) + 1) ((j : ℕ) + 1) *
        kf_N ((sL : K⸨X⸩) ^ 2) (kf_rho ((j : ℕ) + 1)) (2 * (((i : ℕ) + 1 : ℕ) : ℤ)) =
      kf_rowF i * (kf_colF j * KSpec.kf_B 4 i (kf_sig j)) := by
  have hi := i.isLt
  rw [kf_eta_eq, kf_N_eq _ _ ((i : ℕ) + 1) (by omega) (by omega) (kf_rho_mem j).1 (kf_rho_mem j).2
    rfl, KSpec.kf_B, kf_sig_rho]
  ring

/-- `det(η_{ℓ,j}·N(ρ_j, 2ℓ)) = Q⁻¹(Q)∞⁴`. -/
theorem kf_det_etaN [CharZero K] :
    (Matrix.of fun i j : Fin 4 ↦ kf_eta ((sL : K⸨X⸩) ^ 2) ((i : ℕ) + 1) ((j : ℕ) + 1) *
        kf_N ((sL : K⸨X⸩) ^ 2) (kf_rho ((j : ℕ) + 1)) (2 * (((i : ℕ) + 1 : ℕ) : ℤ))).det =
      ((sL : K⸨X⸩) ^ 2)⁻¹ * (((sL : K⸨X⸩) ^ 2); (sL : K⸨X⸩) ^ 2)_∞ ^ 4 := by
  have e : (Matrix.of fun i j : Fin 4 ↦ kf_eta ((sL : K⸨X⸩) ^ 2) ((i : ℕ) + 1) ((j : ℕ) + 1) *
        kf_N ((sL : K⸨X⸩) ^ 2) (kf_rho ((j : ℕ) + 1)) (2 * (((i : ℕ) + 1 : ℕ) : ℤ))) =
      Matrix.of fun i j : Fin 4 ↦ kf_rowF i * (Matrix.of fun i j : Fin 4 ↦ kf_colF j *
        ((Matrix.of fun i j : Fin 4 ↦ (KSpec.kf_B 4 i j : K⸨X⸩)).submatrix id kf_sig) i j) i j := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id, kf_entry4]
  rw [e, Matrix.det_mul_column, Matrix.det_mul_row, Matrix.det_permute', KSpec.kf_det_B, kf_sig,
    Equiv.Perm.sign_swap (by decide), kf_Qinf_eq, kf_sL_sq, sp_inv]
  simp only [kf_rowF, Fin.prod_univ_four, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    pow_zero, CharP.cast_eq_zero, zero_add, one_mul, Nat.one_mod, pow_one, Nat.cast_one,
    Int.reduceAdd, Int.reduceMul, neg_mul, mul_neg, HahnSeries.single_mul_single, mul_one,
    Nat.reduceMod, even_two, Even.neg_pow, one_pow, Nat.cast_ofNat, Nat.mod_succ, kf_colF,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_neg, Units.val_neg,
    Units.val_one, Int.reduceNeg, Int.cast_neg, Int.cast_one, prod_range_succ, range_one,
    prod_singleton, Int.reducePow]
  have h : (sp 20 : K⸨X⸩) * sp 20 * sp 18 * sp (-60) = sp (-2) := by
    rw [sp_mul, sp_mul, sp_mul]; norm_num
  linear_combination (HahnSeries.ofPowerSeries ℤ K (Qinf : K⟦X⟧)) ^ 4 * h

local notation "𝐐" => ((sL : K⸨X⸩) ^ 2)

/-- The matrix `Λ = (Λ_{ℓ,j})` of Theorem 136 (c) of v141. -/
noncomputable def kf_LamM : Matrix (Fin 4) (Fin 4) K⸨X⸩ :=
  Matrix.of fun i j ↦ kf_Lam 𝐐 ((i : ℕ) + 1) ((j : ℕ) + 1)

/-- The matrix `(η_{ℓ,j}·N(ρ_j, 2ℓ))`. -/
noncomputable def kf_EtaN : Matrix (Fin 4) (Fin 4) K⸨X⸩ :=
  Matrix.of fun i j ↦ kf_eta 𝐐 ((i : ℕ) + 1) ((j : ℕ) + 1) *
    kf_N 𝐐 (kf_rho ((j : ℕ) + 1)) (2 * (((i : ℕ) + 1 : ℕ) : ℤ))

lemma kf_qq_ne_zero : ((𝐐 : K⸨X⸩); 𝐐)_∞ ≠ 0 := by
  rw [kf_Qinf_eq]; exact kf_Qinf_ne_zero

lemma kf_LamM_eq : (kf_LamM : Matrix (Fin 4) (Fin 4) K⸨X⸩) = ((𝐐 : K⸨X⸩); 𝐐)_∞⁻¹ • kf_EtaN := by
  refine Matrix.ext fun i j ↦ ?_
  have hi := i.isLt; have hj := j.isLt
  simp only [kf_LamM, kf_EtaN, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [eq_inv_mul_iff_mul_eq₀ kf_qq_ne_zero]
  exact kf_theorem138 kf_isBase_Q _ _ (by omega) (by omega) (by omega) (by omega)

/-- **Theorem 139** (v142): `det(Λ_{ℓ,j})_{ℓ,j=1..4} = Q⁻¹`; equivalently
`det(η_{ℓ,j}·N(ρ_j, 2ℓ)) = Q⁻¹·(Q)∞⁴`. This is Observation M28 (b) of v141.

Scope: in `K((s))`, `Q = s²`, `K` a field of characteristic zero; `Λ_{ℓ,j}` is `kf_Lam` (the series
of Theorem 136 (c) of v141), `η_{ℓ,j}` is `kf_eta`, `ρ_j` is `kf_rho`, `N(ρ, σ)` is `kf_N`, all at
the base `Q = s²` (so the identity is one in `K((Q))`), indexed by `Fin 4` as `ℓ = i + 1`,
`j = j + 1`.
Proved from the Macdonald identity of type `C₄` (`kf_det_B` at `k = 4`), not from Rosengren and
Schlosser's determinant form.

[formalises: v142 Theorem 139]
[formalises: v141 Observation M28 (b)] -/
theorem kf_theorem139 [CharZero K] :
    (kf_LamM : Matrix (Fin 4) (Fin 4) K⸨X⸩).det = (𝐐 : K⸨X⸩)⁻¹ ∧
      (kf_EtaN : Matrix (Fin 4) (Fin 4) K⸨X⸩).det = (𝐐 : K⸨X⸩)⁻¹ * ((𝐐 : K⸨X⸩); 𝐐)_∞ ^ 4 := by
  have hE : (kf_EtaN : Matrix (Fin 4) (Fin 4) K⸨X⸩).det = (𝐐 : K⸨X⸩)⁻¹ * ((𝐐 : K⸨X⸩); 𝐐)_∞ ^ 4 :=
    kf_det_etaN
  refine ⟨?_, hE⟩
  rw [kf_LamM_eq, Matrix.det_smul, hE, Fintype.card_fin, inv_pow]
  have := kf_qq_ne_zero (K := K)
  have h2 : (𝐐 : K⸨X⸩) ≠ 0 := pow_ne_zero _ sL_ne_zero
  field_simp

lemma kf_Lam_eq (ℓ j : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 4) (hj1 : 1 ≤ j) (hj : j ≤ 4) :
    kf_Lam (𝐐 : K⸨X⸩) ℓ j = ((𝐐 : K⸨X⸩); 𝐐)_∞⁻¹ * (kf_eta 𝐐 ℓ j * kf_N 𝐐 (kf_rho j) (2 * ℓ)) := by
  rw [eq_inv_mul_iff_mul_eq₀ kf_qq_ne_zero]
  exact kf_theorem138 kf_isBase_Q _ _ hℓ1 hℓ hj1 hj

/-- **Corollary 19** (v142): for `ℓ = 1, …, 4`,
`R_{4,ℓ} = (1/(Q)∞)·Σ_j η_{ℓ,j}N(ρ_j, 2ℓ)·𝔏_j`; the matrix `Λ` of the coefficients has
determinant `Q⁻¹`; and `(𝔏₁, …, 𝔏₄) = Λ⁻¹·(R_{4,1}, …, R_{4,4})` with `Λ⁻¹ = Q·adj Λ`
`= (Q/(Q)∞³)·adj(η_{ℓ,j}N(ρ_j, 2ℓ))`, whose entries are `Q/(Q)∞³` times the `3 × 3` minors, cubic
polynomials in the `N(ρ, 2ℓ)`.

Scope: in `K((s))`, `Q = s²`, `K` a field of characteristic zero; `R_{4,ℓ}` is `ruleB 2 ℓ 1`,
`𝔏_j` is `kf_frakL j`, `Λ` is `kf_LamM`, `(η_{ℓ,j}N(ρ_j, 2ℓ))` is `kf_EtaN`, indexed by `Fin 4`.
From Theorem 136 (c) of v141 (`kf_thm136c`), Theorem 138 (`kf_theorem138`) and Theorem 139
(`kf_theorem139`).

[formalises: v142 Corollary 19] -/
theorem kf_corollary19 [CharZero K] :
    (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 4 → (ruleB 2 ℓ 1 : K⸨X⸩) = (1 / ((𝐐 : K⸨X⸩); 𝐐)_∞) *
      (kf_eta 𝐐 ℓ 1 * kf_N 𝐐 1 (2 * ℓ) * kf_frakL 1 + kf_eta 𝐐 ℓ 2 * kf_N 𝐐 3 (2 * ℓ) * kf_frakL 2 +
        kf_eta 𝐐 ℓ 3 * kf_N 𝐐 2 (2 * ℓ) * kf_frakL 3 +
        kf_eta 𝐐 ℓ 4 * kf_N 𝐐 4 (2 * ℓ) * kf_frakL 4)) ∧
    (kf_LamM : Matrix (Fin 4) (Fin 4) K⸨X⸩).det = (𝐐 : K⸨X⸩)⁻¹ ∧
    (kf_LamM : Matrix (Fin 4) (Fin 4) K⸨X⸩)⁻¹ = (𝐐 : K⸨X⸩) • kf_LamM.adjugate ∧
    (kf_LamM : Matrix (Fin 4) (Fin 4) K⸨X⸩)⁻¹ =
      ((𝐐 : K⸨X⸩) / ((𝐐 : K⸨X⸩); 𝐐)_∞ ^ 3) • kf_EtaN.adjugate ∧
    (fun j : Fin 4 ↦ (kf_frakL ((j : ℕ) + 1) : K⸨X⸩)) =
      (kf_LamM : Matrix (Fin 4) (Fin 4) K⸨X⸩)⁻¹.mulVec
        fun i : Fin 4 ↦ (ruleB 2 ((i : ℕ) + 1) 1 : K⸨X⸩) := by
  have hD := (kf_theorem139 (K := K)).1
  have h2 : (𝐐 : K⸨X⸩) ≠ 0 := pow_ne_zero _ sL_ne_zero
  have hq := kf_qq_ne_zero (K := K)
  have hR : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 4 → (ruleB 2 ℓ 1 : K⸨X⸩) =
      kf_Lam 𝐐 ℓ 1 * kf_frakL 1 + kf_Lam 𝐐 ℓ 2 * kf_frakL 2 + kf_Lam 𝐐 ℓ 3 * kf_frakL 3 +
        kf_Lam 𝐐 ℓ 4 * kf_frakL 4 := fun ℓ h1 h4 ↦ (kf_thm136c ℓ h1 h4).2
  have hinv : (kf_LamM : Matrix (Fin 4) (Fin 4) K⸨X⸩)⁻¹ = (𝐐 : K⸨X⸩) • kf_LamM.adjugate := by
    rw [Matrix.inv_def, hD, Ring.inverse_eq_inv', inv_inv]
  refine ⟨fun ℓ h1 h4 ↦ ?_, hD, hinv, ?_, ?_⟩
  · rw [hR ℓ h1 h4, kf_Lam_eq ℓ 1 h1 h4 le_rfl (by norm_num),
      kf_Lam_eq ℓ 2 h1 h4 (by norm_num) (by norm_num), kf_Lam_eq ℓ 3 h1 h4 (by norm_num)
      (by norm_num), kf_Lam_eq ℓ 4 h1 h4 (by norm_num) le_rfl]
    simp only [kf_rho]
    ring
  · rw [hinv, kf_LamM_eq, Matrix.adjugate_smul, Fintype.card_fin, smul_smul, inv_pow,
      div_eq_mul_inv]
  · have hv : (kf_LamM : Matrix (Fin 4) (Fin 4) K⸨X⸩).mulVec
        (fun j : Fin 4 ↦ (kf_frakL ((j : ℕ) + 1) : K⸨X⸩)) =
          fun i : Fin 4 ↦ (ruleB 2 ((i : ℕ) + 1) 1 : K⸨X⸩) := by
      funext i
      have hi := i.isLt
      rw [hR ((i : ℕ) + 1) (by omega) (by omega)]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, kf_LamM]
    rw [← hv, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (by rw [hD]; exact (inv_ne_zero h2).isUnit), Matrix.one_mulVec]

/-- **Observation M28** (v141): (a) `(Q)∞·Λ_{ℓ,j} = η_{ℓ,j}·N(ρ_j, 2ℓ)` for `ℓ, j = 1, …, 4`, and
(b) `det Λ = Q⁻¹`.

Scope: in `K((s))`, `Q = s²`, `K` a field of characteristic zero; (a) as in `kf_theorem138` at the
base `Q = s²`, (b) as in `kf_theorem139`.

[formalises: v141 Observation M28] -/
theorem kf_observationM28 [CharZero K] :
    (∀ ℓ j : ℕ, 1 ≤ ℓ → ℓ ≤ 4 → 1 ≤ j → j ≤ 4 →
      ((𝐐 : K⸨X⸩); 𝐐)_∞ * kf_Lam 𝐐 ℓ j = kf_eta 𝐐 ℓ j * kf_N 𝐐 (kf_rho j) (2 * ℓ)) ∧
    (kf_LamM : Matrix (Fin 4) (Fin 4) K⸨X⸩).det = (𝐐 : K⸨X⸩)⁻¹ :=
  ⟨fun ℓ j h1 h4 hj1 hj ↦ kf_theorem138 kf_isBase_Q ℓ j h1 h4 hj1 hj, kf_theorem139.1⟩

end MockTheta.K4
