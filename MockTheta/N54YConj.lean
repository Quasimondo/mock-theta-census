module

public import MockTheta.N37Defs
import Mathlib.Tactic

/-!
# Complex conjugation of the frame `𝐉(P)` (v35 §3)

The coefficients of all series in the frame `𝐉(P)` of v34 are real, so with the reflection
`ρ(a, c₀, x) = (−ā, −c̄₀, −x̄)`: `conj 𝐉(P) = 𝐉(ρP)` (`n54_y_frame_conj`). Also:

* `n54_y_conj_qOf`, `n54_y_conj_cexp2`: `conj e(t) = e(−t̄)`;
* `n54_y_conj_qPoch`, `n54_y_conj_qPochInf`: `conj (a; q)_n = (ā; q̄)_n`, the same for `n = ∞`;
* `n54_y_conj_F`, `n54_y_conj_H`: `conj 𝔉(z, y; q) = 𝔉(z̄, ȳ; q̄)`,
  `conj H(y; e(x)) = H(ȳ; e(−x̄))`;
* `n54_y_frame_shift`: lowering `c₀` by `1` exchanges rows 2 and 3 of the frame.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real QTheory ComplexConjugate

noncomputable section

namespace MockTheta.N54

open MockTheta.Z9 MockTheta.N21 MockTheta.N34 MockTheta.N37 QSeries.Analytic QSeries.Modular

lemma n54_y_cexp_eq {A B : ℂ} (n : ℤ) (h : A = B + n * (2 * π * I)) : cexp A = cexp B := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma n54_y_neg_cexp (A : ℂ) : -cexp A = cexp (A + π * I) := by
  rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring

lemma n54_y_yv_ne (x c₀ : ℂ) : n34_l_yv x c₀ ≠ 0 := by
  unfold n34_l_yv
  exact mul_ne_zero (neg_ne_zero.2 (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)

lemma n54_y_conj_cexp (z : ℂ) : conj (cexp z) = cexp (conj z) := (Complex.exp_conj z).symm

/-- `conj e^{2πit} = e^{2πi(−t̄)}`. -/
lemma n54_y_conj_cexp2 (t : ℂ) : conj (cexp (2 * π * I * t)) = cexp (2 * π * I * -conj t) := by
  rw [n54_y_conj_cexp]; congr 1; simp [conj_ofReal, map_ofNat]

/-- `conj e^{πit} = e^{πi(−t̄)}`. -/
lemma n54_y_conj_cexp1 (t : ℂ) : conj (cexp (π * I * t)) = cexp (π * I * -conj t) := by
  rw [n54_y_conj_cexp]; congr 1; simp [conj_ofReal, map_ofNat]

lemma n54_y_conj_qOf (t : ℂ) : conj (qOf t) = qOf (-conj t) := by
  rw [qOf, qOf, n54_y_conj_cexp2]

lemma n54_y_conj_qPoch (a q : ℂ) (n : ℕ) :
    conj (qPochhammer a q n) = qPochhammer (conj a) (conj q) n := by
  simp [qPochhammer, map_prod]

lemma n54_y_conj_qPochInf {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    conj (qPochhammerInf a q) = qPochhammerInf (conj a) (conj q) := by
  have hq' : ‖conj q‖ < 1 := by rwa [Complex.norm_conj]
  have h1 := ((Complex.continuous_conj.tendsto _).comp
    (tendsto_qPochhammer_qPochhammerInf a hq))
  have h2 := tendsto_qPochhammer_qPochhammerInf (conj a) hq'
  refine tendsto_nhds_unique (h1.congr fun n ↦ ?_) h2
  exact n54_y_conj_qPoch a q n

/-- `conj 𝔉(z, y; q) = 𝔉(z̄, ȳ; q̄)`. -/
lemma n54_y_conj_F (z y q : ℂ) : conj (n37_F z y q) = n37_F (conj z) (conj y) (conj q) := by
  rw [n37_F, n37_F, Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  simp [n54_y_conj_qPoch]

/-- `conj H(y; e(x)) = H(ȳ; e(−x̄))`. -/
lemma n54_y_conj_H (x y : ℂ) : conj (n21_H x y) = n21_H (-conj x) (conj y) := by
  rw [n21_H, n21_H, Complex.conj_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [map_div₀, map_mul, map_pow, n54_y_conj_qOf, n54_y_conj_qPoch, n54_y_conj_qOf]
  congr 3
  simp only [map_div₀, map_mul, map_pow, map_natCast, map_ofNat]
  ring

/-- **The frame has real coefficients**: `conj 𝐉(a, c₀, x) = 𝐉(−ā, −c̄₀, −x̄)`. -/
theorem n54_y_frame_conj (x a c₀ : ℂ) :
    (n37_frame x a c₀).map conj = n37_frame (-conj x) (-conj a) (-conj c₀) := by
  have hz : conj (cexp (2 * π * I * a)) = cexp (2 * π * I * -conj a) := n54_y_conj_cexp2 a
  have hQ : conj (z9_Q x) = z9_Q (-conj x) := n54_y_conj_cexp2 x
  have hy : conj (n34_l_yv x c₀) = n34_l_yv (-conj x) (-conj c₀) := by
    rw [n34_l_yv, n34_l_yv, map_mul, map_neg, hQ, n54_y_conj_cexp2]
  have hz1 : conj (n37_z1 a c₀) = n37_z1 (-conj a) (-conj c₀) := by
    rw [n37_z1, n37_z1, n54_y_conj_cexp1]; congr 2; simp; ring
  have hmu : conj (n37_mu x a c₀) = n37_mu (-conj x) (-conj a) (-conj c₀) := by
    rw [n37_mu, n37_mu, map_mul, map_mul, map_inv₀, hz1, n54_y_conj_qOf, n54_y_conj_cexp]
    congr 3
    · simp [conj_ofReal, map_ofNat]
    · simp [map_ofNat]; ring
  have hh : conj (qOf (x / 2)) = qOf (-conj x / 2) := by
    rw [n54_y_conj_qOf]; congr 1; simp [map_ofNat]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n37_frame, n54_y_conj_F, n54_y_conj_H, hz, hQ, hy, hz1, hmu, hh]

/-- Lowering `c₀` by `1` does not change `y` and exchanges rows 2 and 3 of the frame. -/
theorem n54_y_frame_shift (x a c₀ : ℂ) :
    n37_frame x a (c₀ - 1) = !![1, 0, 0; 0, 0, 1; 0, 1, 0] * n37_frame x a c₀ := by
  have hy : n34_l_yv x (c₀ - 1) = n34_l_yv x c₀ := by
    rw [n34_l_yv, n34_l_yv, show 2 * π * I * (c₀ - 1) = 2 * π * I * c₀ - 2 * π * I by ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hz1 : n37_z1 a (c₀ - 1) = -n37_z1 a c₀ := by
    rw [n37_z1, n37_z1, show π * I * (a - (c₀ - 1)) = π * I * (a - c₀) + π * I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hmu : n37_mu x a (c₀ - 1) = -n37_mu x a c₀ := by
    rw [n37_mu, n37_mu, hz1, show -(2 * π * I * (c₀ - 1)) = -(2 * π * I * c₀) + 2 * π * I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, inv_neg]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n37_frame, hy, hz1, hmu, Matrix.mul_apply, Fin.sum_univ_three]

end MockTheta.N54
