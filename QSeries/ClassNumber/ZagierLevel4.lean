module

public import QSeries.ClassNumber.WeightTwo
import Mathlib.Tactic

/-!
# The completed level-1 and level-4 series `Λ̂₁`, `Λ̂`, `Ê` and their weight-2 laws

With `E₂*(τ) = E₂(τ) − 3/(πv)` (`e2Star`) and the completed series `Ψ̂` (`psiHat`):

* `lamHat1`: `Λ̂₁ = −E₂*/24 − Ψ̂/2`, of weight 2 on `SL₂(ℤ)` (`isWtTwo_lamHat1`); its holomorphic
  part is `Λ₁ = Σ_{a,b≥1} min(a, b)q^{ab}` (via `λ(n) + ½Σ_{d∣n}|d − n/d| = σ(n)`);
* `lamHat`: `Λ̂(τ) = (Λ̂₁(τ) − Λ̂₁(τ + ½))/4 + Λ̂₁(4τ)`, of weight 2 on `Γ₀(4)`
  (`isWtTwoG4_lamHat`);
* `eHat`: `Ê(τ) = (E₂*(τ + ½) − E₂*(τ))/144 − E₂*(4τ)/12`, of weight 2 on `Γ₀(4)`
  (`isWtTwoG4_eHat`). Its holomorphic part is `E = −1/12 + Σ_{M odd} σ(M)/3·q^M + Σ 2σ(n)q^{4n}`
  (`= −E₂(τ)/72 + E₂(2τ)/24 − E₂(4τ)/9`, not used here), and `Ê − E = 1/(16πv)`.

The laws on `Γ₀(4)` come from `IsWtTwo.shift_half` and `IsWtTwo.comp_four` (conjugation); no
generators of `Γ₀(4)` are used.
-/

@[expose] public section

noncomputable section

open Complex

namespace QSeries.ClassNumber

/-- `Λ̂₁ = −E₂*/24 − Ψ̂/2`. -/
def lamHat1 (τ : ℂ) : ℂ := -e2Star τ / 24 - psiHat τ / 2

/-- `Λ̂(τ) = (Λ̂₁(τ) − Λ̂₁(τ + ½))/4 + Λ̂₁(4τ)`. -/
def lamHat (τ : ℂ) : ℂ := (lamHat1 τ - lamHat1 (τ + 1 / 2)) / 4 + lamHat1 (4 * τ)

/-- `Ê(τ) = (E₂*(τ + ½) − E₂*(τ))/144 − E₂*(4τ)/12`. -/
def eHat (τ : ℂ) : ℂ := (e2Star (τ + 1 / 2) - e2Star τ) / 144 - e2Star (4 * τ) / 12

/-- **`Λ̂₁` has weight 2 on `SL₂(ℤ)`.** -/
theorem isWtTwo_lamHat1 : IsWtTwo lamHat1 := by
  have h := (isWtTwo_e2Star.const_mul (-1 / 24)).add (isWtTwo_psiHat.const_mul (-1 / 2))
  have e : lamHat1 = fun τ ↦ -1 / 24 * e2Star τ + -1 / 2 * psiHat τ := by
    funext τ; rw [lamHat1]; ring
  rw [e]; exact h

/-- **`Λ̂` has weight 2 on `Γ₀(4)`.** -/
theorem isWtTwoG4_lamHat : IsWtTwoG4 lamHat := by
  have h := ((isWtTwo_lamHat1.isWtTwoG4.sub isWtTwo_lamHat1.shift_half).const_mul (1 / 4)).add
    isWtTwo_lamHat1.comp_four
  have e : lamHat = fun τ ↦ 1 / 4 * (lamHat1 τ - lamHat1 (τ + 1 / 2)) + lamHat1 (4 * τ) := by
    funext τ; rw [lamHat]; ring
  rw [e]; exact h

/-- **`Ê` has weight 2 on `Γ₀(4)`.** -/
theorem isWtTwoG4_eHat : IsWtTwoG4 eHat := by
  have h := ((isWtTwo_e2Star.shift_half.sub isWtTwo_e2Star.isWtTwoG4).const_mul (1 / 144)).sub
    (isWtTwo_e2Star.comp_four.const_mul (1 / 12))
  have e : eHat = fun τ ↦
      1 / 144 * (e2Star (τ + 1 / 2) - e2Star τ) - 1 / 12 * e2Star (4 * τ) := by
    funext τ; rw [eHat]; ring
  rw [e]; exact h

/-- **`Ê − Λ̂` has weight 2 on `Γ₀(4)`.** -/
theorem isWtTwoG4_eHat_sub_lamHat : IsWtTwoG4 fun τ ↦ eHat τ - lamHat τ :=
  isWtTwoG4_eHat.sub isWtTwoG4_lamHat

end QSeries.ClassNumber
