module

public import QSeries.ClassNumber.LambdaHatS
public import QSeries.Modular.E2Transform
import Mathlib.Tactic

/-!
# Weight-2 laws on `SL₂(ℤ)` and `Γ₀(4)` for functions on the upper half-plane

For `f : ℂ → ℂ`, `IsWtTwo f` says `f((aτ + b)/(cτ + d)) = (cτ + d)²f(τ)` for all integers with
`ad − bc = 1` and `Im τ > 0`; `IsWtTwoG4 f` says the same when moreover `4 ∣ c` (`Γ₀(4)`).

* `isWtTwo_of_S_T`: the `S`- and `T`-laws give the law for all of `SL₂(ℤ)` (induction over the
  generators, through Mathlib's slash action);
* `IsWtTwo.shift_half`, `IsWtTwo.comp_four`: if `f` has weight 2 on `SL₂(ℤ)`, then `f(τ + ½)` and
  `f(4τ)` have weight 2 on `Γ₀(4)` (conjugation by `τ ↦ τ + ½` and `τ ↦ 4τ`);
* `isWtTwo_e2Star`: `E₂*(τ) = E₂(τ) − 3/(πv)` has weight 2 on `SL₂(ℤ)`;
* `isWtTwo_psiHat`: the completed series `Ψ̂` of `QSeries.ClassNumber.LambdaHat` has weight 2 on
  `SL₂(ℤ)`;
* linear combinations (`IsWtTwo.add`, `IsWtTwo.const_mul`, …) and
  `isWtTwoG4_iff_Gamma0`: the `Γ₀(4)` law in terms of Mathlib's `CongruenceSubgroup.Gamma0 4`.
-/

@[expose] public section

noncomputable section

open Complex ModularGroup Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm

namespace QSeries.ClassNumber

/-- `f(γτ) = (cτ + d)²f(τ)` for `γ = (a b; c d)` and all `τ ∈ ℍ`. -/
def WtTwoAt (f : ℂ → ℂ) (a b c d : ℤ) : Prop :=
  ∀ τ : ℂ, 0 < τ.im → f ((a * τ + b) / (c * τ + d)) = (c * τ + d) ^ 2 * f τ

/-- Weight 2 on `SL₂(ℤ)`: `f((aτ + b)/(cτ + d)) = (cτ + d)²f(τ)` whenever `ad − bc = 1`. -/
def IsWtTwo (f : ℂ → ℂ) : Prop := ∀ a b c d : ℤ, a * d - b * c = 1 → WtTwoAt f a b c d

/-- Weight 2 on `Γ₀(4)`: `f((aτ + b)/(cτ + d)) = (cτ + d)²f(τ)` whenever `ad − bc = 1`,
`4 ∣ c`. -/
def IsWtTwoG4 (f : ℂ → ℂ) : Prop :=
  ∀ a b c d : ℤ, a * d - b * c = 1 → 4 ∣ c → WtTwoAt f a b c d

/-! ## Linear combinations -/

lemma WtTwoAt.add {f g : ℂ → ℂ} {a b c d : ℤ} (hf : WtTwoAt f a b c d)
    (hg : WtTwoAt g a b c d) : WtTwoAt (fun τ ↦ f τ + g τ) a b c d := fun τ hτ ↦ by
  simp only [hf τ hτ, hg τ hτ]; ring

lemma WtTwoAt.sub {f g : ℂ → ℂ} {a b c d : ℤ} (hf : WtTwoAt f a b c d)
    (hg : WtTwoAt g a b c d) : WtTwoAt (fun τ ↦ f τ - g τ) a b c d := fun τ hτ ↦ by
  simp only [hf τ hτ, hg τ hτ]; ring

lemma WtTwoAt.const_mul {f : ℂ → ℂ} {a b c d : ℤ} (hf : WtTwoAt f a b c d) (k : ℂ) :
    WtTwoAt (fun τ ↦ k * f τ) a b c d := fun τ hτ ↦ by
  simp only [hf τ hτ]; ring

lemma IsWtTwo.add {f g : ℂ → ℂ} (hf : IsWtTwo f) (hg : IsWtTwo g) :
    IsWtTwo (fun τ ↦ f τ + g τ) := fun a b c d h ↦ (hf a b c d h).add (hg a b c d h)

lemma IsWtTwo.sub {f g : ℂ → ℂ} (hf : IsWtTwo f) (hg : IsWtTwo g) :
    IsWtTwo (fun τ ↦ f τ - g τ) := fun a b c d h ↦ (hf a b c d h).sub (hg a b c d h)

lemma IsWtTwo.const_mul {f : ℂ → ℂ} (hf : IsWtTwo f) (k : ℂ) :
    IsWtTwo (fun τ ↦ k * f τ) := fun a b c d h ↦ (hf a b c d h).const_mul k

lemma IsWtTwoG4.add {f g : ℂ → ℂ} (hf : IsWtTwoG4 f) (hg : IsWtTwoG4 g) :
    IsWtTwoG4 (fun τ ↦ f τ + g τ) := fun a b c d h h4 ↦ (hf a b c d h h4).add (hg a b c d h h4)

lemma IsWtTwoG4.sub {f g : ℂ → ℂ} (hf : IsWtTwoG4 f) (hg : IsWtTwoG4 g) :
    IsWtTwoG4 (fun τ ↦ f τ - g τ) := fun a b c d h h4 ↦ (hf a b c d h h4).sub (hg a b c d h h4)

lemma IsWtTwoG4.const_mul {f : ℂ → ℂ} (hf : IsWtTwoG4 f) (k : ℂ) :
    IsWtTwoG4 (fun τ ↦ k * f τ) := fun a b c d h h4 ↦ (hf a b c d h h4).const_mul k

lemma IsWtTwo.isWtTwoG4 {f : ℂ → ℂ} (hf : IsWtTwo f) : IsWtTwoG4 f :=
  fun a b c d h _ ↦ hf a b c d h

/-! ## From `S` and `T` to `SL₂(ℤ)` -/

lemma denom_ne_zero_of_im {a b c d : ℤ} (h : a * d - b * c = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    (c : ℂ) * τ + d ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im, add_re,
    mul_re, sub_zero, zero_re] at him hre
  rcases mul_eq_zero.1 him with hc | hc
  · have hc' : c = 0 := by exact_mod_cast hc
    rw [hc'] at hre h
    have hd : d = 0 := by simpa using hre
    rw [hd] at h; simp at h
  · linarith

/-- **From `S` and `T` to `SL₂(ℤ)`**: if `f(τ + 1) = f(τ)` and `f(−1/τ) = τ²f(τ)` on `ℍ`, then
`f((aτ + b)/(cτ + d)) = (cτ + d)²f(τ)` for every `(a b; c d) ∈ SL₂(ℤ)`. -/
theorem isWtTwo_of_S_T {f : ℂ → ℂ} (hT : ∀ τ : ℂ, 0 < τ.im → f (τ + 1) = f τ)
    (hS : ∀ τ : ℂ, 0 < τ.im → f (-1 / τ) = τ ^ 2 * f τ) : IsWtTwo f := by
  set F : ℍ → ℂ := fun τ ↦ f τ with hF
  have key : ∀ γ : SL(2, ℤ), F ∣[(2 : ℤ)] γ = F := by
    intro γ
    have hγ : γ ∈ Subgroup.closure ({S, T} : Set SL(2, ℤ)) := by
      simp [SpecialLinearGroup.SL2Z_generators]
    induction hγ using Subgroup.closure_induction with
    | one => exact SlashAction.slash_one _ _
    | mem g hg =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      ext τ
      rw [ModularForm.SL_slash_apply]
      have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
      rcases hg with rfl | rfl
      · rw [denom_S, modular_S_smul]
        simp only [hF]
        rw [show (-(τ : ℂ))⁻¹ = -1 / τ by field_simp, hS τ τ.im_pos]
        simp only [zpow_neg, zpow_ofNat]
        field_simp
      · rw [modular_T_smul]
        simp only [hF, coe_vadd, ofReal_one]
        rw [add_comm, hT τ τ.im_pos]
        simp [denom_apply, T]
    | mul g h _ _ hg hh => rw [SlashAction.slash_mul, hg, hh]
    | inv g _ hg =>
      have h1 : (F ∣[(2 : ℤ)] g) ∣[(2 : ℤ)] g⁻¹ = F ∣[(2 : ℤ)] g⁻¹ := by rw [hg]
      rwa [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one, eq_comm] at h1
  intro a b c d hdet τ hτ
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact hdet⟩
  have h := congrFun (key γ) ⟨τ, hτ⟩
  rw [ModularForm.SL_slash_apply, denom_apply] at h
  simp only [hF] at h
  rw [coe_specialLinearGroup_apply] at h
  have hden := denom_ne_zero_of_im hdet hτ
  have h' : f ((a * τ + b) / (c * τ + d)) * ((c * τ + d) ^ 2)⁻¹ = f τ := by simpa [γ] using h
  rw [← h']
  have h2 := pow_ne_zero 2 hden
  generalize f ((a * τ + b) / (c * τ + d)) = X
  field_simp

/-! ## Conjugation into `Γ₀(4)` -/

/-- If `f` has weight 2 on `SL₂(ℤ)`, then `f(τ + ½)` has weight 2 on `Γ₀(4)`: for `4 ∣ c`,
`γτ + ½ = γ'(τ + ½)` with `γ' = (a + c/2, b + (d − a)/2 − c/4; c, d − c/2) ∈ SL₂(ℤ)`. -/
theorem IsWtTwo.shift_half {f : ℂ → ℂ} (hf : IsWtTwo f) : IsWtTwoG4 (fun τ ↦ f (τ + 1 / 2)) := by
  intro a b c d hdet ⟨k, hk⟩ τ hτ
  subst hk
  have hodd : Odd (a * d) := ⟨2 * (b * k), by linear_combination hdet⟩
  obtain ⟨m, hm⟩ : Even (d - a) :=
    (Int.odd_mul.1 hodd).2.sub_odd (Int.odd_mul.1 hodd).1
  obtain rfl : d = a + (m + m) := by linarith
  have hdet' : (a + 2 * k) * (a + (m + m) - 2 * k) - (b + m - k) * (4 * k) = 1 := by
    linear_combination hdet
  have hτ' : 0 < (τ + 1 / 2).im := by simpa using hτ
  have h := hf _ _ _ _ hdet' (τ + 1 / 2) hτ'
  have hden := denom_ne_zero_of_im hdet hτ
  have e1 : (((4 * k : ℤ) : ℂ) * (τ + 1 / 2) + ((a + (m + m) - 2 * k : ℤ) : ℂ)) =
      ((4 * k : ℤ) : ℂ) * τ + ((a + (m + m) : ℤ) : ℂ) := by push_cast; ring
  have e2 : (((a + 2 * k : ℤ) : ℂ) * (τ + 1 / 2) + ((b + m - k : ℤ) : ℂ)) /
      (((4 * k : ℤ) : ℂ) * (τ + 1 / 2) + ((a + (m + m) - 2 * k : ℤ) : ℂ)) =
      (a * τ + b) / (((4 * k : ℤ) : ℂ) * τ + ((a + (m + m) : ℤ) : ℂ)) + 1 / 2 := by
    rw [e1, div_add' _ _ _ hden]
    congr 1; push_cast; ring
  rw [e2, e1] at h
  exact h

/-- If `f` has weight 2 on `SL₂(ℤ)`, then `f(4τ)` has weight 2 on `Γ₀(4)`: for `c = 4k`,
`4γτ = γ'(4τ)` with `γ' = (a, 4b; k, d)`. -/
theorem IsWtTwo.comp_four {f : ℂ → ℂ} (hf : IsWtTwo f) : IsWtTwoG4 (fun τ ↦ f (4 * τ)) := by
  intro a b c d hdet ⟨k, hk⟩ τ hτ
  subst hk
  have hdet' : a * d - (4 * b) * k = 1 := by linear_combination hdet
  have hτ' : 0 < (4 * τ).im := by simp; linarith
  have h := hf _ _ _ _ hdet' (4 * τ) hτ'
  have hden := denom_ne_zero_of_im hdet hτ
  have e1 : ((k : ℂ) * (4 * τ) + d) = ((4 * k : ℤ) : ℂ) * τ + d := by push_cast; ring
  have e2 : ((a : ℂ) * (4 * τ) + ((4 * b : ℤ) : ℂ)) / ((k : ℂ) * (4 * τ) + d) =
      4 * ((a * τ + b) / (((4 * k : ℤ) : ℂ) * τ + d)) := by
    rw [e1]; push_cast; ring
  rw [e2, e1] at h
  exact h

/-- The `Γ₀(4)` law in terms of Mathlib's `Γ₀(4)`: `IsWtTwoG4 f` iff `f(γτ) = (cτ + d)²f(τ)` for
all `γ ∈ CongruenceSubgroup.Gamma0 4` and `τ ∈ ℍ`. -/
theorem isWtTwoG4_iff_Gamma0 (f : ℂ → ℂ) : IsWtTwoG4 f ↔
    ∀ γ ∈ CongruenceSubgroup.Gamma0 4, ∀ τ : ℍ,
      f ((γ • τ : ℍ) : ℂ) = ((γ 1 0 : ℂ) * τ + γ 1 1) ^ 2 * f τ := by
  constructor
  · intro hf γ hγ τ
    rw [CongruenceSubgroup.Gamma0_mem] at hγ
    have h4 : (4 : ℤ) ∣ γ 1 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 4).1
      exact this (by exact_mod_cast hγ)
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have := γ.det_coe; rw [Matrix.det_fin_two] at this; exact this
    rw [coe_specialLinearGroup_apply]
    simpa using hf _ _ _ _ hdet h4 τ τ.im_pos
  · intro hf a b c d hdet h4 τ hτ
    let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact hdet⟩
    have hγ : γ ∈ CongruenceSubgroup.Gamma0 4 := by
      rw [CongruenceSubgroup.Gamma0_mem]
      simp only [γ, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd c 4).2 h4
    have h := hf γ hγ ⟨τ, hτ⟩
    rw [coe_specialLinearGroup_apply] at h
    simpa [γ] using h

/-! ## `E₂*` and `Ψ̂` -/

/-- `E₂*(τ) = E₂(τ) − 3/(πv)`. -/
def e2Star (τ : ℂ) : ℂ := QSeries.Modular.e2C τ - 3 / (π * τ.im)

/-- **`E₂*` has weight 2 on `SL₂(ℤ)`.** -/
theorem isWtTwo_e2Star : IsWtTwo e2Star := by
  refine isWtTwo_of_S_T (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
  · rw [e2Star, e2Star, QSeries.Modular.e2C_add_one hτ]; simp
  · rw [e2Star, e2Star, QSeries.Modular.e2C_neg_inv hτ]
    have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
    have him : (-1 / τ).im = τ.im / Complex.normSq τ := by
      rw [neg_div, neg_im, div_im]; simp
    rw [him]
    have hn : (Complex.normSq τ : ℂ) = τ * (starRingEnd ℂ) τ := Complex.mul_conj τ ▸ rfl
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hv : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
    have hnz : (Complex.normSq τ : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.2 hτ0).ne'
    have hconj : (starRingEnd ℂ) τ = τ - 2 * I * τ.im := by
      apply Complex.ext <;> simp; ring
    push_cast
    rw [hn, hconj]
    field_simp
    ring_nf
    rw [I_sq]
    ring

/-- **`Ψ̂` has weight 2 on `SL₂(ℤ)`.** -/
theorem isWtTwo_psiHat : IsWtTwo psiHat :=
  isWtTwo_of_S_T (fun τ _ ↦ psiHat_add_one τ) (fun τ hτ ↦ psiHat_S τ hτ)

end QSeries.ClassNumber
