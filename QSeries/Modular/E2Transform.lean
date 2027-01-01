module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic

/-!
# `E₂` as a function on `ℂ` and its law under `z ↦ −1/z`

`e2C z = E₂(z)` for `Im z > 0` (Mathlib's `EisensteinSeries.E2` through
`UpperHalfPlane.ofComplex`).
`e2C_neg_inv`: `E₂(−1/z) = z²E₂(z) + 6z/(πi)`; `e2C_add_one`: `E₂(z + 1) = E₂(z)`.
-/

@[expose] public section

open Complex ModularGroup
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm

noncomputable section

namespace QSeries.Modular

/-- `E₂` on the upper half-plane, extended to `ℂ`. -/
def e2C (z : ℂ) : ℂ := EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)

lemma e2C_coe (z : ℍ) : e2C z = EisensteinSeries.E2 z := by
  rw [e2C, UpperHalfPlane.ofComplex_apply]

/-- **The `S`-law of `E₂`**: `E₂(−1/z) = z²·E₂(z) + 6z/(πi)`. -/
theorem e2C_neg_inv {z : ℂ} (hz : 0 < z.im) :
    e2C (-1 / z) = z ^ 2 * e2C z + 6 * z / (π * I) := by
  set w : ℍ := ⟨z, hz⟩
  have h := congrFun (EisensteinSeries.E2_slash_action S) w
  rw [ModularForm.SL_slash_apply, denom_S, modular_S_smul] at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2_S,
    riemannZeta_two] at h
  have hS : e2C (-1 / z) = EisensteinSeries.E2 (mk (-(w : ℂ))⁻¹ w.im_inv_neg_coe_pos) := by
    rw [← e2C_coe]; congr 1; simp [w, neg_div, inv_neg]
  have hz0 : (z : ℂ) ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hz; exact lt_irrefl _ hz
  have hw : (w : ℂ) = z := rfl
  rw [hS, e2C_coe w]
  generalize EisensteinSeries.E2 (mk (-(w : ℂ))⁻¹ w.im_inv_neg_coe_pos) = X at h ⊢
  generalize EisensteinSeries.E2 w = Y at h ⊢
  rw [hw] at h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [zpow_neg, zpow_ofNat] at h
  field_simp at h ⊢
  linear_combination I * h - 6 * z * I_sq

theorem e2C_add_one {z : ℂ} (hz : 0 < z.im) : e2C (z + 1) = e2C z := by
  set w : ℍ := ⟨z, hz⟩
  have h := EisensteinSeries.E2_T_smul w
  rw [modular_T_smul] at h
  rw [show z + 1 = ((1 : ℝ) +ᵥ w : ℍ) by simp [w, add_comm], e2C_coe, e2C_coe w]
  exact h

end QSeries.Modular
