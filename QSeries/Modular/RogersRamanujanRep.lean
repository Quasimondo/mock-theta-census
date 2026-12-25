module

public import QSeries.Modular.RogersRamanujanVector
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Tactic

/-!
# The Rogers–Ramanujan representation of `SL₂(ℤ)`

The vector `W(x) = (g(x), h(x))` of the Rogers–Ramanujan functions `g = q^{−1/60}G`,
`h = q^{11/60}H` satisfies `W(x + 1) = diag(e(−1/60), e(11/60)) W(x)` and `W(−1/x) = 𝒮 W(x)`,
`𝒮 = (2/√5)(sin(2π/5), sin(π/5); sin(π/5), −sin(2π/5))` (`rrS`). The two functions are linearly
independent (`rr_linearIndependent`), so for every `γ ∈ SL₂(ℤ)` there is exactly one matrix
`ϱ(γ)` with `W(γz) = ϱ(γ) W(z)` for all `z` in the upper half-plane, and it is unitary:

* `rrRho : SL(2, ℤ) →* unitaryGroup (Fin 2) ℂ`, with `rrW_smul`, `rrRho_S`, `rrRho_T`,
  `rrRho_neg` (`ϱ(−γ) = ϱ(γ)`), `rrRho_unique`;
* `rrS_mul_self`, `rrS_mul_rrRhoT_pow_three`: `𝒮² = 1`, `(𝒮ϱ(T))³ = 1`;
* `rrRhoT_pow_five`: `ϱ(T)⁵ = e(−1/12)`.
-/

@[expose] public section

open Complex Matrix QSeries.Analytic ModularGroup Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

noncomputable section

namespace QSeries.Modular

/-! ### The vector `(g, h)` and its two laws -/

/-- `W(x) = (g(x), h(x))`. -/
def rrW (x : ℂ) : Fin 2 → ℂ := ![rrG x, rrH x]

/-- `ϱ(T) = diag(e(−1/60), e(11/60))`. -/
def rrRhoTMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![cexp (-(2 * π * I / 60)), 0; 0, cexp (2 * π * I * 11 / 60)]

lemma norm_rrTau1 : ‖cexp (-(2 * π * I / 60))‖ = 1 := by
  rw [show -(2 * π * I / 60) = π * I * ((-1 / 30 : ℝ) : ℂ) by push_cast; ring]
  exact norm_cexp_pi_I_real _

lemma norm_rrTau2 : ‖cexp (2 * π * I * 11 / 60)‖ = 1 := by
  rw [show 2 * π * I * 11 / 60 = π * I * ((11 / 30 : ℝ) : ℂ) by push_cast; ring]
  exact norm_cexp_pi_I_real _

lemma rrRhoTMat_mem : rrRhoTMat ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  have h1 := norm_rrTau1
  have h2 := norm_rrTau2
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [rrRhoTMat, Matrix.star_apply, Complex.mul_conj', h1, h2]

/-- `ϱ(T)` as a unitary matrix. -/
def rrRhoT : unitaryGroup (Fin 2) ℂ := ⟨rrRhoTMat, rrRhoTMat_mem⟩

lemma rrW_add_one (x : ℂ) : rrW (x + 1) = rrRhoTMat *ᵥ rrW x := by
  ext i
  fin_cases i <;>
    simp [rrW, rrRhoTMat, rrG_add_one, rrH_add_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma rrW_S {x : ℂ} (hx : 0 < x.im) : rrW (-1 / x) = rrSMat *ᵥ rrW x := by
  ext i
  fin_cases i
  · simp [rrW, rrSMat, rrG_S_cos hx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [rrW, rrSMat, rrH_S_cos hx, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.mk_one, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one]
    ring

/-! ### Linear independence of `g`, `h` -/

lemma rrCosB_pos : 0 < rrCosB := by
  rw [rrCosB]
  have : 0 < Real.cos (3 * π / 10) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  positivity

lemma rrCosA_pos : 0 < rrCosA := by
  rw [rrCosA]
  have : 0 < Real.cos (π / 10) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  positivity

lemma rrTau_ne : cexp (2 * π * I * 11 / 60) ≠ cexp (-(2 * π * I / 60)) := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hpi : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
  have h1 : (1 : ℂ) = 5 * (n : ℂ) := by
    have : (2 * π * I : ℂ) * (1 - 5 * n) = 0 := by linear_combination 5 * hn
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hpi
    · linear_combination h0
  have h2 : (1 : ℤ) = 5 * n := by exact_mod_cast h1
  omega

/-- `g` and `h` are linearly independent on the upper half-plane. -/
theorem rr_linearIndependent {α β : ℂ}
    (h : ∀ x : ℂ, 0 < x.im → α * rrG x + β * rrH x = 0) : α = 0 ∧ β = 0 := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_rrG_ge
  have hG : rrG I ≠ 0 := by
    have := hL I (by simp)
    exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) this)
  have hI : (0 : ℝ) < (I : ℂ).im := by simp
  have key : ∀ x : ℂ, 0 < x.im → β * rrH x = 0 := fun x hx ↦ by
    have h1 := h x hx
    have h2 := h (x + 1) (by simpa using hx)
    rw [rrG_add_one, rrH_add_one] at h2
    have h3 : (cexp (2 * π * I * 11 / 60) - cexp (-(2 * π * I / 60))) * (β * rrH x) = 0 := by
      linear_combination h2 - cexp (-(2 * π * I / 60)) * h1
    rcases mul_eq_zero.1 h3 with h0 | h0
    · exact absurd (sub_eq_zero.1 h0) rrTau_ne
    · exact h0
  have hα : α = 0 := by
    have h1 := h I hI
    rw [key I hI, add_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right hG
  refine ⟨hα, ?_⟩
  by_contra hβ
  have hH : ∀ x : ℂ, 0 < x.im → rrH x = 0 := fun x hx ↦
    (mul_eq_zero.1 (key x hx)).resolve_left hβ
  have h1 := rrH_S_cos hI
  rw [hH _ (im_neg_inv_pos hI), hH I hI, mul_zero, sub_zero] at h1
  rcases mul_eq_zero.1 h1.symm with h0 | h0
  · exact rrCosB_pos.ne' (by exact_mod_cast h0)
  · exact hG h0

/-- A matrix is determined by its values on the vectors `W(z)`. -/
theorem eq_of_mulVec_rrW {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ z : ℍ, M *ᵥ rrW z = N *ᵥ rrW z) : M = N := by
  have key : ∀ i : Fin 2, M i 0 - N i 0 = 0 ∧ M i 1 - N i 1 = 0 := fun i ↦ by
    refine rr_linearIndependent fun x hx ↦ ?_
    have := congrFun (h ⟨x, hx⟩) i
    simp only [rrW, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, cons_val_zero,
      cons_val_one] at this
    linear_combination this
  ext i j
  fin_cases j
  · exact sub_eq_zero.1 (key i).1
  · exact sub_eq_zero.1 (key i).2

/-! ### The representation -/

lemma rrW_S_smul (z : ℍ) : rrW ((S • z : ℍ) : ℂ) = rrSMat *ᵥ rrW z := by
  rw [modular_S_smul, ← rrW_S z.im_pos]
  congr 1
  simp [neg_div]

lemma rrW_T_smul (z : ℍ) : rrW ((T • z : ℍ) : ℂ) = rrRhoTMat *ᵥ rrW z := by
  rw [modular_T_smul, ← rrW_add_one]
  congr 1
  simp [add_comm]

/-- For every `γ ∈ SL₂(ℤ)` there is a unitary matrix `M` with `W(γz) = M W(z)`. -/
theorem exists_rrRho (g : SL(2, ℤ)) : ∃ M : unitaryGroup (Fin 2) ℂ, ∀ z : ℍ,
    rrW ((g • z : ℍ) : ℂ) = (M : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ rrW z := by
  have hg : g ∈ Subgroup.closure {S, T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | one => exact ⟨1, fun z ↦ by simp⟩
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact ⟨rrS, rrW_S_smul⟩
    · exact ⟨rrRhoT, rrW_T_smul⟩
  | mul g h _ _ ihg ihh =>
    obtain ⟨M, hM⟩ := ihg
    obtain ⟨N, hN⟩ := ihh
    exact ⟨M * N, fun z ↦ by rw [mul_smul, hM, hN, unitary_mul_mulVec]⟩
  | inv g _ ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨M⁻¹, fun z ↦ ?_⟩
    have := hM (g⁻¹ • z)
    rw [smul_inv_smul] at this
    rw [this, unitary_inv_mulVec]

/-- `ϱ(γ)`, as a function. -/
def rrRhoFun (g : SL(2, ℤ)) : unitaryGroup (Fin 2) ℂ := Classical.choose (exists_rrRho g)

lemma rrRhoFun_spec (g : SL(2, ℤ)) (z : ℍ) :
    rrW ((g • z : ℍ) : ℂ) = (rrRhoFun g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ rrW z :=
  Classical.choose_spec (exists_rrRho g) z

lemma rrRhoFun_eq {g : SL(2, ℤ)} {M : unitaryGroup (Fin 2) ℂ}
    (h : ∀ z : ℍ, rrW ((g • z : ℍ) : ℂ) = (M : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ rrW z) :
    rrRhoFun g = M :=
  Subtype.ext (eq_of_mulVec_rrW fun z ↦ by rw [← rrRhoFun_spec, h])

/-- **The Rogers–Ramanujan representation** `ϱ : SL₂(ℤ) → U(2)`: `ϱ(γ)` is the matrix with
`W(γz) = ϱ(γ) W(z)` for `W = (g, h)`. -/
def rrRho : SL(2, ℤ) →* unitaryGroup (Fin 2) ℂ where
  toFun := rrRhoFun
  map_one' := rrRhoFun_eq fun z ↦ by simp
  map_mul' g h := rrRhoFun_eq fun z ↦ by
    rw [mul_smul, rrRhoFun_spec, rrRhoFun_spec, unitary_mul_mulVec]

/-- `W(γz) = ϱ(γ) W(z)`. -/
theorem rrW_smul (g : SL(2, ℤ)) (z : ℍ) :
    rrW ((g • z : ℍ) : ℂ) = (rrRho g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ rrW z :=
  rrRhoFun_spec g z

/-- `ϱ(γ)` is the only matrix `M` with `W(γz) = M W(z)` for all `z`. -/
theorem rrRho_eq_of_law {g : SL(2, ℤ)} {M : unitaryGroup (Fin 2) ℂ}
    (h : ∀ z : ℍ, rrW ((g • z : ℍ) : ℂ) = (M : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ rrW z) :
    rrRho g = M :=
  rrRhoFun_eq h

@[simp] theorem rrRho_S : rrRho S = rrS := rrRho_eq_of_law rrW_S_smul

@[simp] theorem rrRho_T : rrRho T = rrRhoT := rrRho_eq_of_law rrW_T_smul

/-- `ϱ(−γ) = ϱ(γ)`: `ϱ` is a representation of `PSL₂(ℤ)`. -/
@[simp] theorem rrRho_neg (g : SL(2, ℤ)) : rrRho (-g) = rrRho g :=
  rrRho_eq_of_law fun z ↦ by rw [SL_neg_smul, rrW_smul]

theorem rrRho_neg_one : rrRho (-1) = 1 := by rw [rrRho_neg, map_one]

/-- `ϱ` is the only homomorphism `SL₂(ℤ) → U(2)` with `S ↦ 𝒮`, `T ↦ diag(e(−1/60), e(11/60))`. -/
theorem rrRho_unique (ϱ : SL(2, ℤ) →* unitaryGroup (Fin 2) ℂ) (hS : ϱ S = rrS)
    (hT : ϱ T = rrRhoT) : ϱ = rrRho := by
  refine MonoidHom.eq_of_eqOn_top ?_
  rw [← SpecialLinearGroup.SL2Z_generators]
  refine MonoidHom.eqOn_closure ?_
  rintro g (rfl | rfl)
  · rw [hS, rrRho_S]
  · rw [hT, rrRho_T]

/-- `𝒮² = 1`. -/
theorem rrS_mul_self : rrS * rrS = 1 := by
  rw [← rrRho_S, ← map_mul, S_mul_S_eq, rrRho_neg_one]

/-- `(𝒮ϱ(T))³ = 1`. -/
theorem rrS_mul_rrRhoT_pow_three : (rrS * rrRhoT) ^ 3 = 1 := by
  have h : (S * T) ^ 3 = (-1 : SL(2, ℤ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← rrRho_S, ← rrRho_T, ← map_mul, ← map_pow, h, rrRho_neg_one]

end QSeries.Modular
