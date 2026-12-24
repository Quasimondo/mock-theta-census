module

public import MockTheta.N58QShift
import Mathlib.Tactic

/-!
# The two difference equations of the reflected matrix `𝐒ᶜ(a, x) = conj 𝐒(−ā, −x̄)` (v31 §2)

For `x ∈ ℂ \ [0, ∞)` (that is `−x ∈ ℂ \ (−∞, 0]`):

* `n58_Sc_A`: `𝐒ᶜ(a + x) = 𝐒ᶜ(a)·𝐀(z)`;
* `n58_Sc_C`: `𝐒ᶜ(a + 1) = 𝐂ᶜ·𝐒ᶜ(a)` with `𝐂ᶜ(a, x) = conj 𝐂(−ā − 1, −x̄)⁻¹ =
  [1, 0, −1; 0, 0, −1; 0, −p³/T, −p⁴/T]` (`n58_Cc`), a function of `p`, `T` only.

Also `n58_Ci`: `𝐂⁻¹ = [1, 0, −1; 0, 0, −1; 0, −T/p, −T]`.
-/

@[expose] public section

open Complex Set
open scoped QTheory Real ComplexConjugate

noncomputable section

namespace MockTheta.N58

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N33 MockTheta.N54 QSeries.Modular
  QSeries.Analytic

/-- `𝐂(a, x)⁻¹ = [1, 0, −1; 0, 0, −1; 0, −T/p, −T]`. -/
def n58_Ci (x a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, -1; 0, 0, -1; 0, -(n27_d_T x a / n21_p x), -n27_d_T x a]

/-- `𝐂ᶜ(a, x) = [1, 0, −1; 0, 0, −1; 0, −p³/T, −p⁴/T]` (v31 §2). -/
def n58_Cc (x a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, -1; 0, 0, -1; 0, -(n21_p x ^ 3 / n27_d_T x a), -(n21_p x ^ 4 / n27_d_T x a)]

lemma n58_T_ne (x a : ℂ) : n27_d_T x a ≠ 0 := mul_ne_zero (n21_p_ne x) (Complex.exp_ne_zero _)

lemma n58_Ci_mul_C (x a : ℂ) : n58_Ci x a * n58_C x a = 1 := by
  have hp := n21_p_ne x
  have hT := n58_T_ne x a
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n58_Ci, n58_C, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> ring

lemma n58_C_mul_Ci (x a : ℂ) : n58_C x a * n58_Ci x a = 1 := by
  have hp := n21_p_ne x
  have hT := n58_T_ne x a
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n58_Ci, n58_C, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> ring

/-- `conj 𝐀(q, z) = 𝐀(q̄, z̄)`. -/
lemma n58_A_conj (q z : ℂ) : (n54_f_A q z).map conj = n54_f_A (conj q) (conj z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [n54_f_A]

lemma n58_conj_p (x : ℂ) : conj (n21_p (-conj x)) = n21_p x := by
  rw [n21_a_p_eq, n21_a_p_eq, n54_f_conj_exp]
  congr 1
  simp [map_div₀]

lemma n58_conj_T {x : ℂ} (hx : x ≠ 0) (a : ℂ) :
    conj (n27_d_T (-conj x) (-conj a - 1)) = n21_p x ^ 4 / n27_d_T x a := by
  rw [n27_d_T, n27_d_T, n21_a_p_eq, n21_a_p_eq, map_mul, n54_f_conj_exp, n54_f_conj_exp,
    ← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  simp [map_div₀, map_ofNat]
  field_simp
  ring

/-- `𝐒ᶜ(a + x) = 𝐒ᶜ(a)·𝐀(z)` for `x ∈ ℂ \ [0, ∞)`. -/
theorem n58_Sc_A {x : ℂ} (hx : -x ∈ slitPlane) (a : ℂ) :
    n54_f_Sc x (a + x) = n54_f_Sc x a * n54_f_A (qOf x) (cexp (2 * π * I * a)) := by
  have h := n58_S_A (n54_f_negconj_slit hx) (-conj a)
  unfold n54_f_Sc
  rw [show -conj (a + x) = -conj a + -conj x by simp; ring, h, Matrix.map_mul, n58_A_conj,
    n54_f_conj_qOf, n54_f_conj_exp]
  congr 3
  · simp
  · simp [map_ofNat]

/-- `𝐒ᶜ(a + 1) = 𝐂ᶜ(a, x)·𝐒ᶜ(a)` for `x ∈ ℂ \ [0, ∞)`. -/
theorem n58_Sc_C {x : ℂ} (hx : -x ∈ slitPlane) (a : ℂ) :
    n54_f_Sc x (a + 1) = n58_Cc x a * n54_f_Sc x a := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have h := n58_S_C (n54_f_negconj_slit hx) (-conj a - 1)
  rw [sub_add_cancel] at h
  have h2 : n33_S (-conj x) (-conj a - 1) =
      n58_Ci (-conj x) (-conj a - 1) * n33_S (-conj x) (-conj a) := by
    rw [h, ← Matrix.mul_assoc, n58_Ci_mul_C, Matrix.one_mul]
  unfold n54_f_Sc
  rw [show -conj (a + 1) = -conj a - 1 by simp; ring, h2, Matrix.map_mul]
  congr 1
  have hp := n58_conj_p x
  have hT := n58_conj_T hx0 a
  have hT0 := n58_T_ne x a
  ext i j
  have hp0 := n21_p_ne x
  fin_cases i <;> fin_cases j <;> simp [n58_Ci, n58_Cc, map_div₀, hp, hT]
  field_simp

end MockTheta.N58
