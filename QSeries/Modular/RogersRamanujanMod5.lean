module

public import QSeries.Modular.RogersRamanujanRep
public import QSeries.Modular.IcosahedralWord
import Mathlib.Tactic

/-!
# The Rogers–Ramanujan representation modulo `5`

For the representation `ϱ = rrRho` of `SL₂(ℤ)` (`QSeries.Modular.RogersRamanujanRep`):

* `rrIcoRel`: modulo scalars, `𝒮`, `ϱ(T)` and `E = (0, 1; −1, 0)` satisfy the relations
  `IcoRel` of `QSeries.Modular.IcosahedralWord`; the one that is not formal is
  `𝒮ϱ(T)²𝒮 = λ·ϱ(T)²𝒮Eϱ(T)²` (`rr_r4`);
* `rrRho_eq_smul_eval`: `ϱ(γ) = u·N(γ)`, `|u| = 1`, with the normal form `N(γ)`
  (`ϱ(T)^{ab}E^{ε(d)}` for `5 ∣ c`, `ϱ(T)^{a/c}𝒮E^{ε(c)}ϱ(T)^{d/c}` for `5 ∤ c`);
* `rrRho_congr`: `ϱ(γ)` and `ϱ(γ')` differ by a scalar of absolute value `1` when
  `γ ≡ ±γ' (mod 5)`: modulo scalars, `ϱ` factors through `PSL₂(𝔽₅)`;
* `rrRho_entries`: `ϱ(γ)` is diagonal for `5 ∣ c`, `d ≡ ±1`, antidiagonal for `5 ∣ c`,
  `d ≡ ±2`, and has the absolute values `(2/√5)sin(2π/5)`, `(2/√5)sin(π/5)` of the entries of
  `𝒮` for `c ≡ ±1`, exchanged for `c ≡ ±2 (mod 5)`.
-/

@[expose] public section

open Complex Matrix QSeries.Analytic ModularGroup Matrix.SpecialLinearGroup
open scoped Real MatrixGroups

noncomputable section

namespace QSeries.Modular

/-! ### Unitary matrices modulo scalars -/

/-- The scalar matrices in `U(2)`. -/
def scalarSubgroup : Subgroup (unitaryGroup (Fin 2) ℂ) where
  carrier := {A | ∃ u : ℂ, (A : Matrix (Fin 2) (Fin 2) ℂ) = u • 1}
  mul_mem' := by
    rintro A B ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u * v, by rw [UnitaryGroup.mul_val, hu, hv]; simp [smul_smul, mul_comm]⟩
  one_mem' := ⟨1, by simp⟩
  inv_mem' := by
    rintro A ⟨u, hu⟩
    exact ⟨star u, by rw [UnitaryGroup.inv_val, hu]; simp⟩

instance : scalarSubgroup.Normal where
  conj_mem := by
    rintro A ⟨u, hu⟩ g
    refine ⟨u, ?_⟩
    have hg : (g : Matrix (Fin 2) (Fin 2) ℂ) * star (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      mem_unitaryGroup_iff.1 g.2
    rw [UnitaryGroup.mul_val, UnitaryGroup.mul_val, UnitaryGroup.inv_val, hu]
    simp [hg]

/-- The projection `U(2) → U(2)/scalars`. -/
def prj : unitaryGroup (Fin 2) ℂ →* unitaryGroup (Fin 2) ℂ ⧸ scalarSubgroup :=
  QuotientGroup.mk' scalarSubgroup

lemma prj_eq_iff {X Y : unitaryGroup (Fin 2) ℂ} : prj X = prj Y ↔
    ∃ u : ℂ, (Y : Matrix (Fin 2) (Fin 2) ℂ) = u • (X : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hX : (X : Matrix (Fin 2) (Fin 2) ℂ) * star (X : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    mem_unitaryGroup_iff.1 X.2
  have hX' := UnitaryGroup.star_mul_self X
  rw [prj, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  constructor
  · rintro ⟨u, hu⟩
    rw [UnitaryGroup.mul_val, UnitaryGroup.inv_val] at hu
    refine ⟨u, ?_⟩
    calc (Y : Matrix (Fin 2) (Fin 2) ℂ) = X.1 * star X.1 * Y.1 := by rw [hX, one_mul]
      _ = X.1 * (u • 1) := by rw [mul_assoc, hu]
      _ = u • X.1 := by simp
  · rintro ⟨u, hu⟩
    exact ⟨u, by rw [UnitaryGroup.mul_val, UnitaryGroup.inv_val, hu, mul_smul_comm, hX']⟩

lemma prj_eq_of_smul {X Y : unitaryGroup (Fin 2) ℂ} (u : ℂ)
    (h : (X : Matrix (Fin 2) (Fin 2) ℂ) = u • (Y : Matrix (Fin 2) (Fin 2) ℂ)) :
    prj X = prj Y :=
  (prj_eq_iff.2 ⟨u, h⟩).symm

lemma norm_eq_one_of_smul {X Y : unitaryGroup (Fin 2) ℂ} {u : ℂ}
    (h : (Y : Matrix (Fin 2) (Fin 2) ℂ) = u • (X : Matrix (Fin 2) (Fin 2) ℂ)) : ‖u‖ = 1 := by
  have h1 := unitary_fin_two_cols Y 0
  have h2 := unitary_fin_two_cols X 0
  have e0 : Y 0 0 = u * X 0 0 := by simpa using congrFun (congrFun h 0) 0
  have e1 : Y 1 0 = u * X 1 0 := by simpa using congrFun (congrFun h 1) 0
  rw [e0, e1, norm_mul, norm_mul] at h1
  refine norm_sq_eq_one_iff.1 ?_
  linear_combination h1 - ‖u‖ ^ 2 * h2

/-! ### The matrix `E` and the relations -/

/-- `E = (0, 1; −1, 0)`. -/
def rrEMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

lemma rrEMat_mem : rrEMat ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [rrEMat, Matrix.star_apply]

/-- `E` as a unitary matrix. -/
def rrE : unitaryGroup (Fin 2) ℂ := ⟨rrEMat, rrEMat_mem⟩

lemma rrRhoTMat_pow (n : ℕ) : rrRhoTMat ^ n =
    !![cexp (-(2 * π * I / 60)) ^ n, 0; 0, cexp (2 * π * I * 11 / 60) ^ n] := by
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih => rw [pow_succ, ih, rrRhoTMat, Matrix.mul_fin_two]; simp [pow_succ]

lemma rrE_mul_self : (rrEMat * rrEMat) = (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [rrEMat, Matrix.mul_fin_two, Matrix.one_fin_two]
  simp

lemma rrE_mul_rrS : rrEMat * rrSMat = (-1 : ℂ) • (rrSMat * rrEMat) := by
  rw [rrEMat, rrSMat, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp

lemma rrT_mul_rrE_mul_rrT : rrRhoTMat * rrEMat * rrRhoTMat =
    (cexp (-(2 * π * I / 60)) * cexp (2 * π * I * 11 / 60)) • rrEMat := by
  rw [rrEMat, rrRhoTMat, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp [mul_comm]

/-- `ϱ(T)⁵ = e(−1/12)`. -/
theorem rrRhoTMat_pow_five :
    rrRhoTMat ^ 5 = cexp (-(2 * π * I / 12)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 : cexp (-(2 * π * I / 60)) ^ 5 = cexp (-(2 * π * I / 12)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : cexp (2 * π * I * 11 / 60) ^ 5 = cexp (-(2 * π * I / 12)) := by
    rw [← Complex.exp_nat_mul, show ((5 : ℕ) : ℂ) * (2 * π * I * 11 / 60) =
      -(2 * π * I / 12) + 2 * π * I by push_cast; ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  rw [rrRhoTMat_pow, h1, h2, Matrix.one_fin_two]
  simp

/-! ### The relation `𝒮ϱ(T)²𝒮 = λ·ϱ(T)²𝒮Eϱ(T)²` -/

lemma rrCosA_sq : rrCosA ^ 2 = (5 + √5) / 10 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : (√5 : ℝ) ≠ 0 := by positivity
  have c1 : Real.cos (π / 10) ^ 2 = 1 / 2 + Real.cos (π / 5) / 2 := by
    rw [Real.cos_sq]; congr 3; ring
  rw [rrCosA, mul_pow, div_pow, h5, c1, Real.cos_pi_div_five]
  ring

lemma rrCosB_sq : rrCosB ^ 2 = (5 - √5) / 10 := by
  linear_combination rrCos_sq - rrCosA_sq

lemma rr_r4_generic {A B r w τ σ : ℂ} (h1 : A ^ 2 = (5 + r) / 10) (h2 : B ^ 2 = (5 - r) / 10)
    (h4 : r ^ 2 = 5) (h5 : w ^ 2 + w ^ 3 = -(r + 1) / 2) (h6 : w ^ 5 = 1) (h7 : τ * σ = 1) :
    !![A, B; B, -A] * !![τ, 0; 0, τ * w] ^ 2 * !![A, B; B, -A] =
      (B * (w ^ 3 - 1) * σ ^ 2) • (!![τ, 0; 0, τ * w] ^ 2 * !![A, B; B, -A] *
        !![0, 1; -1, 0] * !![τ, 0; 0, τ * w] ^ 2) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination τ ^ 2 * h1 + τ ^ 2 * (w ^ 2 + w ^ 3 - 1) * h2 +
      τ ^ 2 * (5 - r) / 10 * h5 + τ ^ 2 / 20 * h4 +
      τ ^ 2 * B ^ 2 * (w ^ 3 - 1) * (σ * τ + 1) * h7
  · simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-A * B * τ ^ 2) * h6 +
      (-A * B * τ ^ 2 * (w ^ 3 - 1) * w ^ 2 * (σ * τ + 1)) * h7
  · simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-A * B * τ ^ 2) * h6 +
      (-A * B * τ ^ 2 * (w ^ 3 - 1) * w ^ 2 * (σ * τ + 1)) * h7
  · simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination τ ^ 2 * w ^ 2 * h1 + τ ^ 2 * (1 + w ^ 4 - w ^ 2) * h2 +
      τ ^ 2 * w ^ 2 / 20 * h4 + τ ^ 2 * (5 - r) / 10 * w ^ 2 * h5 +
      (-τ ^ 2 * (5 - r) / 10 - τ ^ 2 * B ^ 2 * w ^ 2) * h6 +
      (-τ ^ 2 * B ^ 2 * (w ^ 3 - 1) * w ^ 4 * (σ * τ + 1)) * h7

lemma rrOmega_sq_add_cube : cexp (2 * π * I / 5) ^ 2 + cexp (2 * π * I / 5) ^ 3 =
    -(((√5 : ℝ) : ℂ) + 1) / 2 := by
  have e2 : cexp (2 * π * I / 5) ^ 2 = cexp (((4 * π / 5 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : cexp (2 * π * I / 5) ^ 3 = cexp (-((4 * π / 5 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (2 * π * I / 5) =
      -((4 * π / 5 : ℝ) : ℂ) * I + 2 * π * I by push_cast; ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  have hc : Real.cos (4 * π / 5) = -((1 + √5) / 4) := by
    rw [show 4 * π / 5 = π - π / 5 by ring, Real.cos_pi_sub, Real.cos_pi_div_five]
  rw [e2, e3, ← Complex.two_cos, ← Complex.ofReal_cos, hc]
  push_cast
  ring

/-- `𝒮ϱ(T)²𝒮 = λ·ϱ(T)²𝒮Eϱ(T)²`. -/
theorem rr_r4 : ∃ lam : ℂ, rrSMat * rrRhoTMat ^ 2 * rrSMat =
    lam • (rrRhoTMat ^ 2 * rrSMat * rrEMat * rrRhoTMat ^ 2) := by
  have h5 : (((√5 : ℝ) : ℂ)) ^ 2 = 5 := by
    have : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    exact_mod_cast this
  have hA : (rrCosA : ℂ) ^ 2 = (5 + ((√5 : ℝ) : ℂ)) / 10 := by
    have := rrCosA_sq; exact_mod_cast this
  have hB : (rrCosB : ℂ) ^ 2 = (5 - ((√5 : ℝ) : ℂ)) / 10 := by
    have := rrCosB_sq; exact_mod_cast this
  have hw5 : cexp (2 * π * I / 5) ^ 5 = 1 := by
    rw [← Complex.exp_nat_mul, show ((5 : ℕ) : ℂ) * (2 * π * I / 5) = 2 * π * I by
      push_cast; ring, Complex.exp_two_pi_mul_I]
  have hτσ : cexp (-(2 * π * I / 60)) * cexp (2 * π * I / 60) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hτ2 : cexp (2 * π * I * 11 / 60) = cexp (-(2 * π * I / 60)) * cexp (2 * π * I / 5) := by
    rw [← Complex.exp_add]; congr 1; ring
  refine ⟨(rrCosB : ℂ) * (cexp (2 * π * I / 5) ^ 3 - 1) * cexp (2 * π * I / 60) ^ 2, ?_⟩
  rw [rrSMat, rrRhoTMat, rrEMat, hτ2]
  exact rr_r4_generic hA hB h5 rrOmega_sq_add_cube hw5 hτσ

/-- Modulo scalars, `𝒮`, `ϱ(T)`, `E` satisfy the relations `IcoRel`. -/
theorem rrIcoRel : IcoRel (prj rrS) (prj rrRhoT) (prj rrE) where
  ss := by rw [← map_mul, rrS_mul_self, map_one]
  ee := by
    rw [← map_mul, ← map_one prj]
    exact prj_eq_of_smul (-1) (by rw [UnitaryGroup.mul_val]; exact rrE_mul_self)
  t5 := by
    rw [← map_pow, ← map_one prj]
    exact prj_eq_of_smul _ (by
      rw [SubmonoidClass.coe_pow]; exact rrRhoTMat_pow_five)
  st3 := by rw [← map_mul, ← map_pow, rrS_mul_rrRhoT_pow_three, map_one]
  es := by
    rw [← map_mul, ← map_mul]
    exact prj_eq_of_smul (-1) (by
      rw [UnitaryGroup.mul_val, UnitaryGroup.mul_val]; exact rrE_mul_rrS)
  tet := by
    rw [← map_mul, ← map_mul]
    exact prj_eq_of_smul _ (by
      rw [UnitaryGroup.mul_val, UnitaryGroup.mul_val]; exact rrT_mul_rrE_mul_rrT)
  r4 := by
    obtain ⟨lam, h⟩ := rr_r4
    simp only [← map_mul, ← map_pow]
    exact prj_eq_of_smul lam (by
      simp only [UnitaryGroup.mul_val, SubmonoidClass.coe_pow]; exact h)

/-! ### The normal form of `ϱ(γ)` -/

/-- **The normal form of `ϱ(γ)`**: `ϱ(γ) = u·N(γ)` with `|u| = 1`, `N(γ) = ϱ(T)^{ab}E^{ε(d)}`
for `5 ∣ c` and `N(γ) = ϱ(T)^{a/c}𝒮E^{ε(c)}ϱ(T)^{d/c}` for `5 ∤ c`. -/
theorem rrRho_eq_smul_eval (g : SL(2, ℤ)) : ∃ u : ℂ, ‖u‖ = 1 ∧
    (rrRho g : Matrix (Fin 2) (Fin 2) ℂ) =
      u • ((IcoCode.eval rrS rrRhoT rrE (IcoCode.ofSL g) : unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := rrIcoRel.map_eq_eval (prj.comp rrRho) (by simp) (by simp) g
  rw [← IcoCode.map_eval prj rrS rrRhoT rrE, MonoidHom.comp_apply] at h
  obtain ⟨u, hu⟩ := prj_eq_iff.1 h.symm
  exact ⟨u, norm_eq_one_of_smul hu, hu⟩

/-- **Modulo scalars, `ϱ` factors through `PSL₂(𝔽₅)`**: if `γ ≡ γ'` or `γ ≡ −γ' (mod 5)`, then
`ϱ(γ) = u·ϱ(γ')` with `|u| = 1`. -/
theorem rrRho_congr {g g' : SL(2, ℤ)}
    (h : (∀ i j, g i j ≡ g' i j [ZMOD 5]) ∨ (∀ i j, g i j ≡ -g' i j [ZMOD 5])) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (rrRho g : Matrix (Fin 2) (Fin 2) ℂ) =
      u • (rrRho g' : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hcode : IcoCode.ofSL g = IcoCode.ofSL g' := by
    rcases h with h | h
    · have e : ∀ i j, ((g i j : ℤ) : ZMod 5) = ((g' i j : ℤ) : ZMod 5) := fun i j ↦
        (ZMod.intCast_eq_intCast_iff _ _ 5).2 (h i j)
      rw [IcoCode.ofSL, IcoCode.ofSL, e, e, e, e]
    · have e : ∀ i j, ((g i j : ℤ) : ZMod 5) = -((g' i j : ℤ) : ZMod 5) := fun i j ↦ by
        have := (ZMod.intCast_eq_intCast_iff _ _ 5).2 (h i j)
        rwa [Int.cast_neg] at this
      rw [IcoCode.ofSL, IcoCode.ofSL, e, e, e, e, IcoCode.ofEntries_neg]
  have := rrIcoRel.map_eq_of_ofSL_eq (prj.comp rrRho) (by simp) (by simp) hcode
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply] at this
  obtain ⟨u, hu⟩ := prj_eq_iff.1 this.symm
  exact ⟨u, norm_eq_one_of_smul hu, hu⟩

/-! ### The entries of `ϱ(γ)` -/

lemma rrCosA_eq : rrCosA = 2 / √5 * Real.sin (2 * π / 5) := by
  rw [rrCosA, ← Real.sin_pi_div_two_sub]; congr 2; ring

lemma rrCosB_eq : rrCosB = 2 / √5 * Real.sin (π / 5) := by
  rw [rrCosB, ← Real.sin_pi_div_two_sub]; congr 2; ring

lemma rrRhoT_pow_val (n : ℕ) :
    ((rrRhoT ^ n : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![cexp (-(2 * π * I / 60)) ^ n, 0; 0, cexp (2 * π * I * 11 / 60) ^ n] := by
  rw [SubmonoidClass.coe_pow]; exact rrRhoTMat_pow n

lemma norm_rrCosA : ‖(rrCosA : ℂ)‖ = rrCosA := by
  rw [Complex.norm_real, Real.norm_of_nonneg rrCosA_pos.le]

lemma norm_rrCosB : ‖(rrCosB : ℂ)‖ = rrCosB := by
  rw [Complex.norm_real, Real.norm_of_nonneg rrCosB_pos.le]

section Shapes

open IcoCode

variable {M : Matrix (Fin 2) (Fin 2) ℂ} {u : ℂ}

lemma shape_B_false (hu : ‖u‖ = 1) (i : ZMod 5)
    (h : M = u • ((eval rrS rrRhoT rrE (.B i false) : unitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)) :
    M 0 1 = 0 ∧ M 1 0 = 0 ∧ ‖M 0 0‖ = 1 ∧ ‖M 1 1‖ = 1 := by
  have e : ((eval rrS rrRhoT rrE (.B i false) : unitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = !![cexp (-(2 * π * I / 60)) ^ i.val, 0;
        0, cexp (2 * π * I * 11 / 60) ^ i.val] := by
    simp only [eval, Bool.false_eq_true, ↓reduceIte, mul_one, rrRhoT_pow_val]
  rw [h, e]
  simp [hu, norm_rrTau1, norm_rrTau2]

lemma shape_B_true (hu : ‖u‖ = 1) (i : ZMod 5)
    (h : M = u • ((eval rrS rrRhoT rrE (.B i true) : unitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)) :
    M 0 0 = 0 ∧ M 1 1 = 0 ∧ ‖M 0 1‖ = 1 ∧ ‖M 1 0‖ = 1 := by
  have e : ((eval rrS rrRhoT rrE (.B i true) : unitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = !![0, cexp (-(2 * π * I / 60)) ^ i.val;
        -cexp (2 * π * I * 11 / 60) ^ i.val, 0] := by
    simp only [eval, ↓reduceIte, UnitaryGroup.mul_val, rrRhoT_pow_val]
    rw [show (rrE : Matrix (Fin 2) (Fin 2) ℂ) = rrEMat from rfl, rrEMat, Matrix.mul_fin_two]
    simp
  rw [h, e]
  simp [hu, norm_rrTau1, norm_rrTau2]

lemma shape_C_false (hu : ‖u‖ = 1) (i j : ZMod 5)
    (h : M = u • ((eval rrS rrRhoT rrE (.C i false j) : unitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)) :
    ‖M 0 0‖ = rrCosA ∧ ‖M 1 1‖ = rrCosA ∧ ‖M 1 0‖ = rrCosB ∧ ‖M 0 1‖ = rrCosB := by
  have e : ((eval rrS rrRhoT rrE (.C i false j) : unitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) =
      !![cexp (-(2 * π * I / 60)) ^ i.val * rrCosA * cexp (-(2 * π * I / 60)) ^ j.val,
        cexp (-(2 * π * I / 60)) ^ i.val * rrCosB * cexp (2 * π * I * 11 / 60) ^ j.val;
        cexp (2 * π * I * 11 / 60) ^ i.val * rrCosB * cexp (-(2 * π * I / 60)) ^ j.val,
        -(cexp (2 * π * I * 11 / 60) ^ i.val * rrCosA * cexp (2 * π * I * 11 / 60) ^ j.val)] := by
    simp only [eval, Bool.false_eq_true, ↓reduceIte, mul_one, UnitaryGroup.mul_val,
      rrRhoT_pow_val]
    rw [show (rrS : Matrix (Fin 2) (Fin 2) ℂ) = rrSMat from rfl, rrSMat, Matrix.mul_fin_two,
      Matrix.mul_fin_two]
    simp
  rw [h, e]
  simp [hu, norm_rrTau1, norm_rrTau2, rrCosA_pos.le, rrCosB_pos.le]

lemma shape_C_true (hu : ‖u‖ = 1) (i j : ZMod 5)
    (h : M = u • ((eval rrS rrRhoT rrE (.C i true j) : unitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)) :
    ‖M 0 0‖ = rrCosB ∧ ‖M 1 1‖ = rrCosB ∧ ‖M 1 0‖ = rrCosA ∧ ‖M 0 1‖ = rrCosA := by
  have e : ((eval rrS rrRhoT rrE (.C i true j) : unitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) =
      !![-(cexp (-(2 * π * I / 60)) ^ i.val * rrCosB * cexp (-(2 * π * I / 60)) ^ j.val),
        cexp (-(2 * π * I / 60)) ^ i.val * rrCosA * cexp (2 * π * I * 11 / 60) ^ j.val;
        cexp (2 * π * I * 11 / 60) ^ i.val * rrCosA * cexp (-(2 * π * I / 60)) ^ j.val,
        cexp (2 * π * I * 11 / 60) ^ i.val * rrCosB * cexp (2 * π * I * 11 / 60) ^ j.val] := by
    simp only [eval, ↓reduceIte, UnitaryGroup.mul_val, rrRhoT_pow_val]
    rw [show (rrS : Matrix (Fin 2) (Fin 2) ℂ) = rrSMat from rfl,
      show (rrE : Matrix (Fin 2) (Fin 2) ℂ) = rrEMat from rfl, rrSMat, rrEMat,
      Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp
  rw [h, e]
  simp [hu, norm_rrTau1, norm_rrTau2, rrCosA_pos.le, rrCosB_pos.le]

end Shapes

lemma zmod_five_of_emod {x k : ℤ} (h : x % 5 = k) : (x : ZMod 5) = (k : ZMod 5) := by
  rw [← ZMod.intCast_mod x 5]
  exact congrArg _ h

/-- **The entries of `ϱ(γ)`**, `γ = (a b; c d)`. If `5 ∣ c`: `ϱ(γ)` is diagonal for
`d ≡ ±1 (mod 5)` and antidiagonal for `d ≡ ±2 (mod 5)`. If `c ≡ ±1 (mod 5)`:
`|ϱ(γ)₁₁| = |ϱ(γ)₂₂| = (2/√5)cos(π/10)` and `|ϱ(γ)₂₁| = |ϱ(γ)₁₂| = (2/√5)cos(3π/10)`; if
`c ≡ ±2 (mod 5)`: the two values exchanged. -/
theorem rrRho_entries (g : SL(2, ℤ)) :
    (g 1 0 % 5 = 0 →
      (g 1 1 % 5 = 1 ∨ g 1 1 % 5 = 4 → rrRho g 0 1 = 0 ∧ rrRho g 1 0 = 0 ∧
        ‖rrRho g 0 0‖ = 1 ∧ ‖rrRho g 1 1‖ = 1) ∧
      (g 1 1 % 5 = 2 ∨ g 1 1 % 5 = 3 → rrRho g 0 0 = 0 ∧ rrRho g 1 1 = 0 ∧
        ‖rrRho g 0 1‖ = 1 ∧ ‖rrRho g 1 0‖ = 1)) ∧
    (g 1 0 % 5 = 1 ∨ g 1 0 % 5 = 4 → ‖rrRho g 0 0‖ = rrCosA ∧ ‖rrRho g 1 1‖ = rrCosA ∧
      ‖rrRho g 1 0‖ = rrCosB ∧ ‖rrRho g 0 1‖ = rrCosB) ∧
    (g 1 0 % 5 = 2 ∨ g 1 0 % 5 = 3 → ‖rrRho g 0 0‖ = rrCosB ∧ ‖rrRho g 1 1‖ = rrCosB ∧
      ‖rrRho g 1 0‖ = rrCosA ∧ ‖rrRho g 0 1‖ = rrCosA) := by
  obtain ⟨u, hu, h⟩ := rrRho_eq_smul_eval g
  rw [IcoCode.ofSL, IcoCode.ofEntries] at h
  refine ⟨fun hc ↦ ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩, fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have hc0 : ((g 1 0 : ℤ) : ZMod 5) = 0 := by rw [zmod_five_of_emod hc]; rfl
    have hd0 : IcoCode.two ((g 1 1 : ℤ) : ZMod 5) = false := by
      rcases hd with hd | hd <;> rw [zmod_five_of_emod hd] <;> decide
    simp only [hc0, ↓reduceIte, hd0] at h
    exact shape_B_false hu _ h
  · have hc0 : ((g 1 0 : ℤ) : ZMod 5) = 0 := by rw [zmod_five_of_emod hc]; rfl
    have hd0 : IcoCode.two ((g 1 1 : ℤ) : ZMod 5) = true := by
      rcases hd with hd | hd <;> rw [zmod_five_of_emod hd] <;> decide
    simp only [hc0, ↓reduceIte, hd0] at h
    exact shape_B_true hu _ h
  · have hc0 : ((g 1 0 : ℤ) : ZMod 5) ≠ 0 := by
      rcases hc with hc | hc <;> rw [zmod_five_of_emod hc] <;> decide
    have hc1 : IcoCode.two ((g 1 0 : ℤ) : ZMod 5) = false := by
      rcases hc with hc | hc <;> rw [zmod_five_of_emod hc] <;> decide
    simp only [hc0, ↓reduceIte, hc1] at h
    exact shape_C_false hu _ _ h
  · have hc0 : ((g 1 0 : ℤ) : ZMod 5) ≠ 0 := by
      rcases hc with hc | hc <;> rw [zmod_five_of_emod hc] <;> decide
    have hc1 : IcoCode.two ((g 1 0 : ℤ) : ZMod 5) = true := by
      rcases hc with hc | hc <;> rw [zmod_five_of_emod hc] <;> decide
    simp only [hc0, ↓reduceIte, hc1] at h
    exact shape_C_true hu _ _ h

/-! ### Powers of `T`, and the words of the descent -/

lemma unitary_inv_val_eq {A : unitaryGroup (Fin 2) ℂ} {Y : Matrix (Fin 2) (Fin 2) ℂ}
    (h : (A : Matrix (Fin 2) (Fin 2) ℂ) * Y = 1) :
    ((A⁻¹ : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = Y := by
  rw [UnitaryGroup.inv_val]
  calc star (A : Matrix (Fin 2) (Fin 2) ℂ) = star A.1 * (A.1 * Y) := by rw [h, mul_one]
    _ = Y := by rw [← mul_assoc, UnitaryGroup.star_mul_self, one_mul]

/-- `ϱ(Tⁿ) = diag(e(−n/60), e(11n/60))` for `n ∈ ℤ`. -/
theorem rrRho_T_zpow (n : ℤ) : (rrRho (T ^ n) : Matrix (Fin 2) (Fin 2) ℂ) =
    !![cexp (-(2 * π * I * n / 60)), 0; 0, cexp (2 * π * I * 11 * n / 60)] := by
  have key : ∀ k : ℕ, ((rrRhoT ^ k : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![cexp (-(2 * π * I * k / 60)), 0; 0, cexp (2 * π * I * 11 * k / 60)] := fun k ↦ by
    rw [rrRhoT_pow_val, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 4 <;> ring_nf
  rw [map_zpow, rrRho_T]
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, key]; simp
  · rw [_root_.zpow_neg, zpow_natCast]
    refine unitary_inv_val_eq ?_
    rw [key, Matrix.mul_fin_two, Matrix.one_fin_two]
    simp only [mul_zero, zero_mul, add_zero, zero_add, ← Complex.exp_add]
    rw [show -(2 * π * I * (k : ℂ) / 60) + -(2 * π * I * ((-(k : ℤ) : ℤ) : ℂ) / 60) = 0 by
      push_cast; ring, show 2 * π * I * 11 * (k : ℂ) / 60 +
      2 * π * I * 11 * ((-(k : ℤ) : ℤ) : ℂ) / 60 = 0 by push_cast; ring, Complex.exp_zero]

/-- `diag(e(−11/60), e(1/60)) = e(−1/6)·ϱ(T)`. -/
lemma rrT_inv_val : ((rrT⁻¹ : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
    cexp (-(2 * π * I / 6)) • (rrRhoT : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 : cexp (-(2 * π * I / 6)) * (cexp (2 * π * I * 11 / 60) * cexp (-(2 * π * I / 60))) =
      1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  have h2 : cexp (-(2 * π * I / 6)) * (cexp (-(2 * π * I / 60)) * cexp (2 * π * I * 11 / 60)) =
      1 := by rw [mul_comm (cexp (-(2 * π * I / 60)))]; exact h1
  refine unitary_inv_val_eq ?_
  rw [show (rrT : Matrix (Fin 2) (Fin 2) ℂ) = rrTMat from rfl,
    show (rrRhoT : Matrix (Fin 2) (Fin 2) ℂ) = rrRhoTMat from rfl, mul_smul_comm, rrTMat,
    rrRhoTMat, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, h2]

/-- A pair `(M, γ)` in the subgroup of `U(2) × SL₂(ℤ)` generated by `(𝒮, S)` and
`(diag(e(−11/60), e(1/60)), T)` (the words of `QSeries.Modular.OddCuspDescent` for the
matrices `rrS`, `rrT`) has `M = u·ϱ(γ)` with `|u| = 1`. -/
theorem rrRho_of_mem_closure {M : unitaryGroup (Fin 2) ℂ} {g : SL(2, ℤ)}
    (h : (M, g) ∈ Subgroup.closure
      ({(rrS, S), (rrT⁻¹, T)} : Set (unitaryGroup (Fin 2) ℂ × SL(2, ℤ)))) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (M : Matrix (Fin 2) (Fin 2) ℂ) =
      u • (rrRho g : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hle : Subgroup.closure
      ({(rrS, S), (rrT⁻¹, T)} : Set (unitaryGroup (Fin 2) ℂ × SL(2, ℤ))) ≤
      (prj.comp (MonoidHom.fst _ _)).eqLocus ((prj.comp rrRho).comp (MonoidHom.snd _ _)) := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · change prj rrS = prj (rrRho S)
      rw [rrRho_S]
    · change prj rrT⁻¹ = prj (rrRho T)
      rw [rrRho_T]
      exact prj_eq_of_smul _ rrT_inv_val
  have h1 : prj M = prj (rrRho g) := hle h
  obtain ⟨u, hu⟩ := prj_eq_iff.1 h1.symm
  exact ⟨u, norm_eq_one_of_smul hu, hu⟩

end QSeries.Modular
