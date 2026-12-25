module

public import QSeries.Indefinite.ThetaHat
public import QSeries.Modular.ThetaTransform
import Mathlib.Tactic

/-!
# The law of `ϑ̂` under `SL₂(ℤ)`

For positive integers `N₁, N₂` and `c₁, c₂` in the negative cone, the completed theta functions
`ϑ̂_{a,b} = ϑ̂^{c₁,c₂}_{a,b}` of `QSeries.Indefinite.ThetaHat` span a space that is stable under
the weight-1 action of `SL₂(ℤ)` (`thetaHat_SL2`): for every `γ = (∗ ∗; c d)` and every pair of
characteristics `(a, b)` there are finitely many coefficients `κᵢ ∈ ℂ` and characteristics
`(aᵢ, bᵢ)` with

  `ϑ̂_{a,b}(γτ) = (cτ + d)·Σᵢ κᵢ ϑ̂_{aᵢ,bᵢ}(τ)`   for all `τ ∈ ℍ`.

The proof is by induction over `S`, `T`, `S⁻¹`, `T⁻¹` (`Subgroup.closure_toSubmonoid`,
`SpecialLinearGroup.SL2Z_generators`), from `thetaHat_S` and `thetaHat_T`, with the cocycle
`QSeries.Modular.dnm_mul`. The coefficients are not made explicit (they are those of the Weil
representation of the discriminant form `A⁻¹ℤ²/ℤ²`, with the characteristics `aᵢ ∈ A⁻¹ℤ² + ℤa + ℤb`
and so on).
-/

@[expose] public section

noncomputable section

open Complex Real ModularGroup Matrix.SpecialLinearGroup QSeries.Modular
open UpperHalfPlane hiding I
open scoped MatrixGroups

namespace QSeries.Indefinite

/-- `ϑ̂` satisfies a weight-1 law under `γ`, with finite linear combinations of `ϑ̂`'s. -/
def HatLaw (N1 N2 : ℕ) (c1 c2 : ℝ × ℝ) (γ : SL(2, ℤ)) : Prop :=
  ∀ a b : ℝ × ℝ, ∃ (ι : Type) (_ : Fintype ι) (κ : ι → ℂ) (a' b' : ι → ℝ × ℝ), ∀ τ : ℍ,
    thetaHat N1 N2 c1 c2 a b ((γ • τ : ℍ) : ℂ) =
      dnm γ τ * ∑ i, κ i * thetaHat N1 N2 c1 c2 (a' i) (b' i) τ

variable {N1 N2 : ℕ} {c1 c2 : ℝ × ℝ}

lemma hatLaw_one : HatLaw N1 N2 c1 c2 1 := by
  intro a b
  refine ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ a, fun _ ↦ b, fun τ ↦ ?_⟩
  simp [dnm]

lemma hatLaw_mul {g h : SL(2, ℤ)} (hg : HatLaw N1 N2 c1 c2 g) (hh : HatLaw N1 N2 c1 c2 h) :
    HatLaw N1 N2 c1 c2 (g * h) := by
  intro a b
  obtain ⟨ι, _, κ, a', b', hι⟩ := hg a b
  choose ι' inst κ' a'' b'' hι' using hh
  refine ⟨Σ i, ι' (a' i) (b' i), inferInstance, fun x ↦ κ x.1 * κ' _ _ x.2,
    fun x ↦ a'' _ _ x.2, fun x ↦ b'' _ _ x.2, fun τ ↦ ?_⟩
  rw [mul_smul, hι, dnm_mul, Fintype.sum_sigma]
  simp_rw [hι', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma hatLaw_S [NeZero N1] [NeZero N2] (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2) :
    HatLaw N1 N2 c1 c2 S := by
  intro a b
  refine ⟨Fin N1 × Fin N2, inferInstance,
    fun _ ↦ -cexp (2 * π * I * Bf N1 N2 a b) / (√((N1 : ℝ) * N2) : ℂ),
    fun x ↦ -b + (((x.1 : ℕ) : ℝ) / N1, ((x.2 : ℕ) : ℝ) / N2), fun _ ↦ a, fun τ ↦ ?_⟩
  have e1 : dnm S τ = τ := by simp [dnm]
  have e2 : ((S • τ : ℍ) : ℂ) = -1 / τ := by rw [coe_smul_eq, e1]; simp
  rw [e1, e2, thetaHat_S N1 N2 h1 h2 a b τ τ.im_pos, Fintype.sum_prod_type, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

lemma hatLaw_S_inv [NeZero N1] [NeZero N2] (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2) :
    HatLaw N1 N2 c1 c2 S⁻¹ := by
  intro a b
  refine ⟨Fin N1 × Fin N2, inferInstance,
    fun _ ↦ cexp (2 * π * I * Bf N1 N2 a b) / (√((N1 : ℝ) * N2) : ℂ),
    fun x ↦ -b + (((x.1 : ℕ) : ℝ) / N1, ((x.2 : ℕ) : ℝ) / N2), fun _ ↦ a, fun τ ↦ ?_⟩
  obtain ⟨i00, i01, i10, i11⟩ := inv_entries S
  have e1 : dnm S⁻¹ τ = -τ := by simp [dnm, i10, i11]
  have e2 : ((S⁻¹ • τ : ℍ) : ℂ) = -1 / τ := by
    rw [coe_smul_eq, e1, i00, i01]; simp [neg_div]
  rw [e1, e2, thetaHat_S N1 N2 h1 h2 a b τ τ.im_pos, Fintype.sum_prod_type, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

lemma hatLaw_T : HatLaw N1 N2 c1 c2 T := by
  intro a b
  refine ⟨Unit, inferInstance,
    fun _ ↦ cexp (-(2 * π * I * (Qf N1 N2 a + Bf N1 N2 a (1 / 2, 1 / 2)))),
    fun _ ↦ a, fun _ ↦ a + b + (1 / 2, 1 / 2), fun τ ↦ ?_⟩
  have e1 : dnm T τ = 1 := by simp [dnm]
  have e2 : ((T • τ : ℍ) : ℂ) = τ + 1 := by rw [coe_smul_eq, e1]; simp
  rw [e1, e2, thetaHat_T]
  simp

lemma hatLaw_T_inv : HatLaw N1 N2 c1 c2 T⁻¹ := by
  intro a b
  refine ⟨Unit, inferInstance,
    fun _ ↦ cexp (2 * π * I * (Qf N1 N2 a + Bf N1 N2 a (1 / 2, 1 / 2))),
    fun _ ↦ a, fun _ ↦ b - a - (1 / 2, 1 / 2), fun τ ↦ ?_⟩
  obtain ⟨i00, i01, i10, i11⟩ := inv_entries T
  have e1 : dnm T⁻¹ τ = 1 := by simp [dnm, i10, i11]
  have e2 : ((T⁻¹ • τ : ℍ) : ℂ) = (τ : ℂ) - 1 := by
    rw [coe_smul_eq, e1, i00, i01]; simp; ring
  have hT := thetaHat_T N1 N2 c1 c2 a (b - a - (1 / 2, 1 / 2)) ((τ : ℂ) - 1)
  rw [sub_add_cancel, show a + (b - a - (1 / 2, 1 / 2)) + (1 / 2, 1 / 2) = b by abel] at hT
  rw [e1, e2, Fintype.sum_unique, hT]
  simp only [one_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  simp

/-- **The `SL₂(ℤ)` law of `ϑ̂`**: for every `γ = (∗ ∗; c d) ∈ SL₂(ℤ)` and all characteristics
`a, b`, `ϑ̂_{a,b}(γτ) = (cτ + d)·Σᵢ κᵢ ϑ̂_{aᵢ,bᵢ}(τ)` for a finite family `(κᵢ, aᵢ, bᵢ)`. -/
theorem thetaHat_SL2 [NeZero N1] [NeZero N2] (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2)
    (γ : SL(2, ℤ)) : HatLaw N1 N2 c1 c2 γ := by
  have hγ : γ ∈ (Subgroup.closure ({S, T} : Set SL(2, ℤ))).toSubmonoid := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top γ
  rw [Subgroup.closure_toSubmonoid] at hγ
  induction hγ using Submonoid.closure_induction with
  | one => exact hatLaw_one
  | mul g h _ _ hg hh => exact hatLaw_mul hg hh
  | mem g hg =>
    rcases hg with hg | hg
    · rcases hg with rfl | rfl
      · exact hatLaw_S h1 h2
      · exact hatLaw_T
    · rw [Set.mem_inv] at hg
      rcases hg with hg | hg
      · rw [← inv_inv g, hg]; exact hatLaw_S_inv h1 h2
      · rw [← inv_inv g, hg]; exact hatLaw_T_inv

end QSeries.Indefinite
