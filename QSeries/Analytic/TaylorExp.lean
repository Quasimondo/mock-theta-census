module

public import QSeries.Analytic.TaylorCoeffZero
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# The formal exponential and the Taylor series of `exp ∘ Y`

For a commutative `ℂ`-algebra `A` and `F ∈ A⟦X⟧`, `fexp F` is the formal exponential
`Σ_j F^j/j!`, truncated coefficientwise: `[Xᵏ] fexp F = Σ_{j ≤ k} [Xᵏ]F^j/j!`. For `F(0) = 0`
this is `exp F` (the terms `j > k` do not contribute to `[Xᵏ]`); for `F(0) ≠ 0` it is only a
truncation and is not used.

* `map_fexp`: `fexp` commutes with `ℂ`-algebra homomorphisms of the coefficients (e.g. evaluation
  of polynomial coefficients at a point);
* `taylorSer_cexp_comp`: for `Y` analytic at `0` with `Y(0) = 0`, the Taylor series of `e^{Y}` is
  `fexp` of the Taylor series of `Y`;
* `taylorCoeff_comp_const_mul`, `taylorCoeff_cexp_const_mul`: `[xᵏ] f(c·x) = cᵏ·[xᵏ]f` and
  `[xᵏ] e^{cx} = cᵏ/k!`.
-/

@[expose] public section

namespace QSeries.Analytic

open PowerSeries

noncomputable section

variable {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- The formal exponential, coefficientwise truncated: `[Xᵏ] fexp F = Σ_{j ≤ k} [Xᵏ]F^j/j!`. -/
def fexp (F : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun k ↦ ∑ j ∈ Finset.range (k + 1), ((j.factorial : ℂ)⁻¹) • coeff k (F ^ j)

lemma coeff_fexp (F : PowerSeries A) (k : ℕ) :
    coeff k (fexp F) = ∑ j ∈ Finset.range (k + 1), ((j.factorial : ℂ)⁻¹) • coeff k (F ^ j) :=
  coeff_mk _ _

/-- `fexp` commutes with `ℂ`-algebra homomorphisms of the coefficient ring. -/
lemma map_fexp (φ : A →ₐ[ℂ] B) (F : PowerSeries A) :
    PowerSeries.map φ.toRingHom (fexp F) = fexp (PowerSeries.map φ.toRingHom F) := by
  ext k
  simp only [coeff_map, coeff_fexp, map_sum, ← map_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]

/-- `[xᵏ] f(c·x) = cᵏ·[xᵏ]f` for `f` analytic at `0`. -/
lemma taylorCoeff_comp_const_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) (k : ℕ) :
    taylorCoeff (fun x ↦ f (c * x)) k = c ^ k * taylorCoeff f k := by
  have h := taylorCoeff_mul_comp (W := fun _ ↦ 1) (A := f) (Y := fun x ↦ c * x) analyticAt_const
    hf (analyticAt_const.mul analyticAt_id) (by simp) (le_refl k)
  simp only [one_mul] at h
  have hX : taylorSer (fun x : ℂ ↦ x) = X := by simpa using taylorSer_id_pow 1
  rw [h, taylorSer_const, map_one, one_mul,
    taylorSer_const_mul (f := fun x ↦ x) c analyticAt_id, hX, map_sum]
  simp_rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (k + 1)) k, if_pos (Finset.self_mem_range_succ k)]
  ring

/-- `[xᵏ] e^{cx} = cᵏ/k!`. -/
lemma taylorCoeff_cexp_const_mul (c : ℂ) (k : ℕ) :
    taylorCoeff (fun x ↦ Complex.exp (c * x)) k = c ^ k / k.factorial := by
  simp [taylorCoeff, iteratedDeriv_cexp_const_mul]

/-- **Taylor series of `e^{Y}`.** If `Y` is analytic at `0` and `Y(0) = 0`, then
`T(e^{Y}) = fexp T(Y)`, i.e. `[xᵏ] e^{Y} = Σ_{j ≤ k} [xᵏ]T(Y)^j/j!`. -/
theorem taylorSer_cexp_comp {Y : ℂ → ℂ} (hY : AnalyticAt ℂ Y 0) (hY0 : Y 0 = 0) :
    taylorSer (fun x ↦ Complex.exp (Y x)) = fexp (taylorSer Y) := by
  ext k
  have h := taylorCoeff_mul_comp (W := fun _ ↦ 1) (A := Complex.exp) analyticAt_const
    analyticAt_cexp hY hY0 (le_refl k)
  simp only [one_mul] at h
  rw [coeff_taylorSer, h, taylorSer_const, map_one, one_mul, coeff_fexp, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he : taylorCoeff Complex.exp j = (j.factorial : ℂ)⁻¹ := by
    simpa using taylorCoeff_cexp_const_mul 1 j
  rw [coeff_C_mul, smul_eq_mul, he]

end

end QSeries.Analytic
