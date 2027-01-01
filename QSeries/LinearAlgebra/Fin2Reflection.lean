module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# `2 × 2` reflections given by two eigenvectors

A `2 × 2` matrix `A` over a field with `A·v = v`, `A·w = −w` for linearly independent `v`, `w`
(`v₀w₁ − v₁w₀ ≠ 0`) has trace `0`, determinant `−1` and `A² = 1`, and its `(+1)`-eigenspace is
spanned by `v`, its `(−1)`-eigenspace by `w` (`fin2_reflection`).
-/

@[expose] public section

namespace QSeries.LinearAlgebra

open Matrix

variable {K : Type*} [Field K]

lemma fin2_mulVec_eq (A : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) :
    A *ᵥ v = ![A 0 0 * v 0 + A 0 1 * v 1, A 1 0 * v 0 + A 1 1 * v 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A `2 × 2` matrix with eigenvectors `v` (eigenvalue `1`) and `w` (eigenvalue `−1`), linearly
independent, is a reflection: trace `0`, determinant `−1`, square `1`; its `(±1)`-eigenspaces
are the lines through `v` and `w`. -/
theorem fin2_reflection (h2 : (2 : K) ≠ 0) {A : Matrix (Fin 2) (Fin 2) K} {v w : Fin 2 → K}
    (hdet : v 0 * w 1 - v 1 * w 0 ≠ 0) (hv : A *ᵥ v = v) (hw : A *ᵥ w = -w) :
    A.trace = 0 ∧ A.det = -1 ∧ A * A = 1 ∧ (∀ u, A *ᵥ u = u → ∃ c : K, u = c • v) ∧
      ∀ u, A *ᵥ u = -u → ∃ c : K, u = c • w := by
  rw [fin2_mulVec_eq] at hv hw
  have hv0 := congrFun hv 0
  have hv1 := congrFun hv 1
  have hw0 := congrFun hw 0
  have hw1 := congrFun hw 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply] at hv0 hv1 hw0 hw1
  set Δ := v 0 * w 1 - v 1 * w 0 with hΔ
  have e00 : A 0 0 = (v 0 * w 1 + v 1 * w 0) / Δ := by
    field_simp; linear_combination w 1 * hv0 - v 1 * hw0
  have e01 : A 0 1 = -(2 * v 0 * w 0) / Δ := by
    field_simp; linear_combination (-w 0) * hv0 + v 0 * hw0
  have e10 : A 1 0 = 2 * v 1 * w 1 / Δ := by
    field_simp; linear_combination w 1 * hv1 - v 1 * hw1
  have e11 : A 1 1 = -(v 0 * w 1 + v 1 * w 0) / Δ := by
    field_simp; linear_combination (-w 0) * hv1 + v 0 * hw1
  refine ⟨?_, ?_, ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [Matrix.trace_fin_two, e00, e11]; ring
  · rw [Matrix.det_fin_two, e00, e01, e10, e11]; field_simp; ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11] <;> field_simp <;> ring
  · rw [fin2_mulVec_eq] at hu
    have hu0 := congrFun hu 0
    have hu1 := congrFun hu 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hu0 hu1
    rw [e00, e01, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet] at hu0
    rw [e10, e11, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet] at hu1
    have k0 : 2 * (w 0 * (v 1 * u 0 - v 0 * u 1)) = 0 := by rw [hΔ] at hu0; linear_combination hu0
    have k1 : 2 * (w 1 * (v 1 * u 0 - v 0 * u 1)) = 0 := by rw [hΔ] at hu1; linear_combination hu1
    have k : Δ * (v 1 * u 0 - v 0 * u 1) = 0 := by
      have k0' := (mul_eq_zero.1 k0).resolve_left h2
      have k1' := (mul_eq_zero.1 k1).resolve_left h2
      rw [hΔ]; linear_combination v 0 * k1' - v 1 * k0'
    have kX := (mul_eq_zero.1 k).resolve_left hdet
    refine ⟨(u 0 * w 1 - u 1 * w 0) / Δ, ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hdet, hΔ]; linear_combination -(w 0 * kX)
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hdet, hΔ]; linear_combination -(w 1 * kX)
  · rw [fin2_mulVec_eq] at hu
    have hu0 := congrFun hu 0
    have hu1 := congrFun hu 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply] at hu0 hu1
    rw [e00, e01, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet] at hu0
    rw [e10, e11, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet] at hu1
    have k0 : 2 * (v 0 * (w 1 * u 0 - w 0 * u 1)) = 0 := by rw [hΔ] at hu0; linear_combination hu0
    have k1 : 2 * (v 1 * (w 1 * u 0 - w 0 * u 1)) = 0 := by rw [hΔ] at hu1; linear_combination hu1
    have k : Δ * (w 1 * u 0 - w 0 * u 1) = 0 := by
      have k0' := (mul_eq_zero.1 k0).resolve_left h2
      have k1' := (mul_eq_zero.1 k1).resolve_left h2
      rw [hΔ]; linear_combination w 1 * k0' - w 0 * k1'
    have kX := (mul_eq_zero.1 k).resolve_left hdet
    refine ⟨(v 0 * u 1 - v 1 * u 0) / Δ, ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hdet, hΔ]; linear_combination v 0 * kX
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hdet, hΔ]; linear_combination v 1 * kX

end QSeries.LinearAlgebra
