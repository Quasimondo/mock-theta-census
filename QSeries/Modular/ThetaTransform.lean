module

public import QSeries.Modular.ThetaChar
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic

/-!
# The transformation of `ϑ` and of theta functions with characteristics under `SL₂(ℤ)`

For `γ = (a b; c d) ∈ SL₂(ℤ)` and `τ ∈ ℍ` we write `dnm γ τ = cτ + d`. We prove

* `exists_oddTheta_transform`: there is a nowhere vanishing `J_γ : ℍ → ℂ` with
  `ϑ(z/(cτ + d), γτ) = J_γ(τ) e^{πicz²/(cτ+d)} ϑ(z, τ)` for all `τ ∈ ℍ`, `z ∈ ℂ` (the Jacobi
  form law of `ϑ`, of weight ½ and index ½);
* `exists_thetaChar_transform`: with the same `J_γ`, for all characteristics `(a₀, b₀) ∈ ℂ²`,
  `Θ_{(a₀, b₀)}(γτ) = J_γ(τ) Θ_{(a₀, b₀)γ}(τ)` (`QSeries.Modular.thetaChar`).

The proof is by induction over the generators `S`, `T` of `SL₂(ℤ)` (Mathlib's
`SpecialLinearGroup.SL2Z_generators`): the laws for `S` and `T` are `oddTheta_S`, `oddTheta_T`,
and the law is stable under products (`dnm` is a cocycle and the quadratic exponents add up) and
inverses. The multiplier `J_γ` is not computed: it is the same for every characteristic and
cancels in quotients of equally many theta functions (`QSeries.Modular.ThetaQuotient`).
-/

@[expose] public section

open Complex Real ModularGroup Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped MatrixGroups

noncomputable section

namespace QSeries.Modular

/-- `dnm γ τ = cτ + d` for `γ = (a b; c d) ∈ SL₂(ℤ)`. -/
def dnm (γ : SL(2, ℤ)) (τ : ℂ) : ℂ := (γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)

lemma det_entries (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := γ.2
  rwa [Matrix.det_fin_two] at this

lemma det_entries_complex (γ : SL(2, ℤ)) :
    (γ 0 0 : ℂ) * γ 1 1 - (γ 0 1 : ℂ) * γ 1 0 = 1 := by
  exact_mod_cast det_entries γ

lemma coe_smul_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) = ((γ 0 0 : ℂ) * τ + γ 0 1) / dnm γ τ := by
  rw [coe_specialLinearGroup_apply, dnm]
  simp

lemma dnm_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) : dnm γ τ ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [dnm, add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im] at him
  have hc : γ 1 0 = 0 := by
    have := τ.im_pos
    have h' : ((γ 1 0 : ℤ) : ℝ) * τ.im = 0 := by simpa using him
    exact_mod_cast (mul_eq_zero.1 h').resolve_right this.ne'
  have hd : γ 1 1 = 0 := by
    have hre := congrArg Complex.re h
    simp only [dnm, hc, Int.cast_zero, zero_mul, zero_add, intCast_re, zero_re] at hre
    exact_mod_cast hre
  have := det_entries γ
  rw [hc, hd] at this
  simp at this

lemma mul_entry (g h : SL(2, ℤ)) (i j : Fin 2) :
    (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

lemma inv_entries (g : SL(2, ℤ)) :
    g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp

/-- The cocycle relation `dnm (gh) τ = dnm g (hτ) · dnm h τ`. -/
lemma dnm_mul (g h : SL(2, ℤ)) (τ : ℍ) :
    dnm (g * h) τ = dnm g ((h • τ : ℍ) : ℂ) * dnm h τ := by
  have hh : (h 1 0 : ℂ) * τ + h 1 1 ≠ 0 := dnm_ne_zero h τ
  rw [coe_smul_eq, dnm, dnm, dnm, mul_entry, mul_entry, add_mul, mul_assoc,
    div_mul_cancel₀ _ hh]
  push_cast
  ring

/-- The law of `ϑ` under `γ` with multiplier `J`. -/
def ThetaLaw (γ : SL(2, ℤ)) (J : ℍ → ℂ) : Prop :=
  ∀ (τ : ℍ) (z : ℂ), oddTheta (z / dnm γ τ) ((γ • τ : ℍ) : ℂ) =
    J τ * cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / dnm γ τ) * oddTheta z τ

lemma thetaLaw_S : ThetaLaw S (fun τ ↦ -I * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) := by
  intro τ z
  have h1 : dnm S τ = τ := by simp [dnm]
  have h2 : ((S • τ : ℍ) : ℂ) = -1 / τ := by rw [coe_smul_eq, h1]; simp
  rw [h1, h2, oddTheta_S z τ.ne_zero]
  simp

lemma thetaLaw_T : ThetaLaw T (fun _ ↦ cexp (π * I / 4)) := by
  intro τ z
  have h1 : dnm T τ = 1 := by simp [dnm]
  have h2 : ((T • τ : ℍ) : ℂ) = τ + 1 := by rw [coe_smul_eq, h1]; simp
  rw [h1, h2, div_one, oddTheta_T]
  simp

lemma expo_mul (z u v c1 c2 c12 : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : c1 + c2 * (v * u) = c12 * u) :
    π * I * c1 * (z / u) ^ 2 / v + π * I * c2 * z ^ 2 / u = π * I * c12 * z ^ 2 / (v * u) := by
  calc π * I * c1 * (z / u) ^ 2 / v + π * I * c2 * z ^ 2 / u =
      π * I * z ^ 2 * (c1 + c2 * (v * u)) / (u ^ 2 * v) := by field_simp
    _ = π * I * z ^ 2 * (c12 * u) / (u ^ 2 * v) := by rw [h]
    _ = _ := by field_simp

lemma thetaLaw_mul {g h : SL(2, ℤ)} {Jg Jh : ℍ → ℂ} (hg : ThetaLaw g Jg) (hh : ThetaLaw h Jh) :
    ThetaLaw (g * h) (fun τ ↦ Jg (h • τ) * Jh τ) := by
  intro τ z
  have hdh := dnm_ne_zero h τ
  have hdg := dnm_ne_zero g (h • τ)
  have hc := dnm_mul g h τ
  have hvu : dnm g ((h • τ : ℍ) : ℂ) * dnm h τ =
      (g 1 0 : ℂ) * ((h 0 0 : ℂ) * τ + h 0 1) + (g 1 1 : ℂ) * dnm h τ := by
    rw [coe_smul_eq, dnm, add_mul, mul_assoc, div_mul_cancel₀ _ hdh]
  have hE : cexp (π * I * (g 1 0 : ℂ) * (z / dnm h τ) ^ 2 / dnm g ((h • τ : ℍ) : ℂ)) *
      cexp (π * I * (h 1 0 : ℂ) * z ^ 2 / dnm h τ) =
      cexp (π * I * ((g * h) 1 0 : ℂ) * z ^ 2 / dnm (g * h) τ) := by
    rw [← Complex.exp_add, hc]
    congr 1
    refine expo_mul _ _ _ _ _ _ hdh hdg ?_
    have hdet := det_entries_complex h
    rw [hvu, mul_entry]
    simp only [dnm]
    push_cast
    linear_combination (-(g 1 0 : ℂ)) * hdet
  rw [mul_smul, hc, show z / (dnm g ((h • τ : ℍ) : ℂ) * dnm h τ) =
    z / dnm h τ / dnm g ((h • τ : ℍ) : ℂ) by rw [div_div, mul_comm], hg, hh, ← hc, ← hE]
  ring

lemma thetaLaw_inv {g : SL(2, ℤ)} {J : ℍ → ℂ} (hJ : ∀ τ, J τ ≠ 0) (hg : ThetaLaw g J) :
    ThetaLaw g⁻¹ (fun τ ↦ (J (g⁻¹ • τ))⁻¹) := by
  intro τ z
  set σ : ℍ := g⁻¹ • τ
  have hgσ : g • σ = τ := by simp [σ]
  have hc := dnm_mul g g⁻¹ τ
  rw [mul_inv_cancel, show dnm 1 (τ : ℂ) = 1 by simp [dnm]] at hc
  have hd1 := dnm_ne_zero g⁻¹ τ
  have key := hg σ (z / dnm g⁻¹ τ)
  have e1 : z / dnm g⁻¹ τ / dnm g σ = z := by
    rw [div_div, mul_comm, ← hc, div_one]
  rw [e1, hgσ] at key
  have hdg : dnm g σ = (dnm g⁻¹ τ)⁻¹ := eq_inv_of_mul_eq_one_left hc.symm
  obtain ⟨-, -, h10, -⟩ := inv_entries g
  have hE : cexp (π * I * ((g⁻¹ 1 0 : ℤ) : ℂ) * z ^ 2 / dnm g⁻¹ τ) *
      cexp (π * I * (g 1 0 : ℂ) * (z / dnm g⁻¹ τ) ^ 2 / dnm g σ) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero, hdg, h10]
    congr 1
    field_simp
    push_cast
    ring
  rw [key]
  simp only []
  rw [show (J σ)⁻¹ * cexp (π * I * ((g⁻¹ 1 0 : ℤ) : ℂ) * z ^ 2 / dnm g⁻¹ τ) *
      (J σ * cexp (π * I * (g 1 0 : ℂ) * (z / dnm g⁻¹ τ) ^ 2 / dnm g σ) *
        oddTheta (z / dnm g⁻¹ τ) σ) =
      ((J σ)⁻¹ * J σ) * (cexp (π * I * ((g⁻¹ 1 0 : ℤ) : ℂ) * z ^ 2 / dnm g⁻¹ τ) *
      cexp (π * I * (g 1 0 : ℂ) * (z / dnm g⁻¹ τ) ^ 2 / dnm g σ)) *
        oddTheta (z / dnm g⁻¹ τ) σ by ring, inv_mul_cancel₀ (hJ σ), hE, one_mul, one_mul]

/-- **The transformation law of `ϑ` under `SL₂(ℤ)`**: for every `γ = (a b; c d)` there is a
nowhere vanishing `J : ℍ → ℂ` with `ϑ(z/(cτ + d), γτ) = J(τ) e^{πicz²/(cτ+d)} ϑ(z, τ)`. -/
theorem exists_oddTheta_transform (γ : SL(2, ℤ)) :
    ∃ J : ℍ → ℂ, (∀ τ, J τ ≠ 0) ∧ ThetaLaw γ J := by
  have hγ : γ ∈ Subgroup.closure {S, T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top γ
  induction hγ using Subgroup.closure_induction with
  | one =>
    refine ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, fun τ z ↦ ?_⟩
    simp [dnm]
  | mem g hg =>
    rcases hg with rfl | rfl
    · refine ⟨_, fun τ ↦ ?_, thetaLaw_S⟩
      refine mul_ne_zero (by simp) ?_
      rw [Ne, cpow_eq_zero_iff]
      exact fun h ↦ τ.ne_zero (by simpa using h.1)
    · exact ⟨_, fun _ ↦ Complex.exp_ne_zero _, thetaLaw_T⟩
  | mul g h _ _ ihg ihh =>
    obtain ⟨Jg, hJg, hg⟩ := ihg
    obtain ⟨Jh, hJh, hh⟩ := ihh
    exact ⟨_, fun τ ↦ mul_ne_zero (hJg _) (hJh τ), thetaLaw_mul hg hh⟩
  | inv g _ ih =>
    obtain ⟨J, hJ, hg⟩ := ih
    exact ⟨_, fun τ ↦ inv_ne_zero (hJ _), thetaLaw_inv hJ hg⟩

/-- A law of `ϑ` gives the law of every theta function with characteristic. -/
theorem thetaChar_transform_of_law {γ : SL(2, ℤ)} {J : ℍ → ℂ} (h : ThetaLaw γ J) (a b : ℂ)
    (τ : ℍ) : thetaChar a b ((γ • τ : ℍ) : ℂ) =
      J τ * thetaChar (a * γ 0 0 + b * γ 1 0) (a * γ 0 1 + b * γ 1 1) τ := by
  set z : ℂ := (a * γ 0 0 + b * γ 1 0) * τ + (a * γ 0 1 + b * γ 1 1)
  have hd : (γ 1 0 : ℂ) * τ + γ 1 1 ≠ 0 := dnm_ne_zero γ τ
  have hd' : (τ : ℂ) * γ 1 0 + γ 1 1 ≠ 0 := by rwa [mul_comm]
  have hz : a * ((γ • τ : ℍ) : ℂ) + b = z / dnm γ τ := by
    rw [coe_smul_eq]; simp only [z, dnm]; field_simp; ring
  have hE : cexp (π * I * (a * b + a ^ 2 * ((γ • τ : ℍ) : ℂ))) *
      cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / dnm γ τ) =
      cexp (π * I * ((a * γ 0 0 + b * γ 1 0) * (a * γ 0 1 + b * γ 1 1) +
        (a * γ 0 0 + b * γ 1 0) ^ 2 * τ)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [coe_smul_eq]
    have hdet := det_entries_complex γ
    simp only [z, dnm]
    field_simp
    linear_combination (-a * (a * ((γ 0 0 : ℂ) * τ + γ 0 1) +
      b * ((γ 1 0 : ℂ) * τ + γ 1 1))) * hdet
  rw [thetaChar, hz, h, thetaChar, ← hE]
  ring

/-- **The transformation law of theta functions with characteristics**: for every `γ ∈ SL₂(ℤ)`
there is a nowhere vanishing `J : ℍ → ℂ` such that for all `a, b ∈ ℂ` and `τ ∈ ℍ`,
`Θ_{(a, b)}(γτ) = J(τ) Θ_{(a, b)γ}(τ)`, `(a, b)γ = (a·γ₀₀ + b·γ₁₀, a·γ₀₁ + b·γ₁₁)`. -/
theorem exists_thetaChar_transform (γ : SL(2, ℤ)) :
    ∃ J : ℍ → ℂ, (∀ τ, J τ ≠ 0) ∧ ThetaLaw γ J ∧ ∀ (a b : ℂ) (τ : ℍ),
      thetaChar a b ((γ • τ : ℍ) : ℂ) =
        J τ * thetaChar (a * γ 0 0 + b * γ 1 0) (a * γ 0 1 + b * γ 1 1) τ := by
  obtain ⟨J, hJ, h⟩ := exists_oddTheta_transform γ
  exact ⟨J, hJ, h, thetaChar_transform_of_law h⟩

end QSeries.Modular
