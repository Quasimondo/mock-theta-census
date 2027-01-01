module

public import MockTheta.N33PropE
import Mathlib.Tactic

/-!
# The two frames of v30 under `x → x + 1` and under `γ`

Helpers for Theorem 21 of v30 (`MockTheta/N54FThm21.lean`), notation of `MockTheta.N27`
(`n27_d_Jq` the `q`-frame `𝐉`, `n27_d_Jt` the dual frame `𝐉̃`):

* `n54_f_H_T`: `H(y; e(x + 1)) = ((1 + i)/2)·H(y; q) + ((1 − i)/2)·H(−y; q)` (`Im x > 0`);
* `n54_f_Jq_T`: `𝐉(a; x + 1) = C_T·𝐉(a; x)` (Theorem 21 (T));
* `n54_f_H_two`: `H(y; e(x − 2)) = H(−y; e(x))` (no convergence needed: termwise);
* `n54_f_Jt_E`: if `1/x₂ = 1/x₁ + 2` and `a₂/x₂ = a₁/x₁`, then `𝐉̃(a₂; x₂) = E·𝐉̃(a₁; x₁)`,
  `E = diag(1, 1, −1)` (`p`, `ζ̃`, `T` agree and `p^{1/2}` changes sign).
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N54

open MockTheta.Z9 MockTheta.N21 MockTheta.N20 MockTheta.N27 QSeries.Modular QSeries.Analytic

/-- `C_T = [1, 0, 0; 0, (1+i)/2, (1−i)/2; 0, (1−i)/2, (1+i)/2]` (v30 Theorem 21 (T)). -/
def n54_f_CT : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, (1 + I) / 2, (1 - I) / 2; 0, (1 - I) / 2, (1 + I) / 2]

/-- `E = diag(1, 1, −1)`. -/
def n54_f_E : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0; 0, 0, -1]

lemma n54_f_qOf_int (n : ℤ) : qOf n = 1 := by
  rw [qOf, show 2 * π * I * (n : ℂ) = n * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I]

lemma n54_f_qOf_half : qOf (1 / 2) = -1 := by
  rw [qOf, show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]

lemma n54_f_qOf_neg_half : qOf (-(1 / 2)) = -1 := by
  rw [qOf, show 2 * π * I * (-(1 / 2) : ℂ) = -(π * I) by ring, Complex.exp_neg,
    Complex.exp_pi_mul_I]; norm_num

lemma n54_f_qOf_add_int (y : ℂ) (n : ℤ) : qOf (y + n) = qOf y := by
  rw [qOf_add, n54_f_qOf_int, mul_one]

/-- The terms of `H(y; e(x))`. -/
lemma n54_f_summable_H {x : ℂ} (hx : 0 < x.im) (y : ℂ) :
    Summable fun m : ℕ ↦ y ^ m * qOf (m ^ 2 * x / 4) / (qOf x; qOf x)_m := by
  have hp : ‖cexp (π * I * x)‖ < 1 := by
    rw [show π * I * x = 2 * π * I * (x / 2) by ring]
    exact norm_qOf_lt_one (by simpa using hx)
  refine (n20_summable_hh hp (y * cexp (-(π * I * x / 2)))).congr fun m ↦ ?_
  have e1 : cexp (π * I * x) ^ 2 = qOf x := by
    rw [← Complex.exp_nat_mul, qOf]; congr 1; push_cast; ring
  have e2 : (y * cexp (-(π * I * x / 2))) ^ m * cexp (π * I * x) ^ (m + 1).choose 2 =
      y ^ m * qOf (m ^ 2 * x / 4) := by
    rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add,
      qOf, Nat.cast_choose_two]
    congr 2; push_cast; ring
  rw [e1, e2]

/-- `e(m²/4) = ((1 + i) + (1 − i)(−1)ᵐ)/2`. -/
lemma n54_f_qOf_sq (m : ℕ) :
    qOf (m ^ 2 / 4) = (1 + I) / 2 + (1 - I) / 2 * (-1) ^ m := by
  have h : qOf (m ^ 2 / 4) = I ^ (m ^ 2) := by
    rw [qOf, show 2 * π * I * (m ^ 2 / 4 : ℂ) = ((m ^ 2 : ℕ) : ℂ) * (π / 2 * I) by
      push_cast; ring, Complex.exp_nat_mul, exp_pi_div_two_mul_I]
  rw [h]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring, pow_mul, I_pow_four, pow_mul]; simp; ring
  · rw [show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring, pow_add, pow_mul, I_pow_four,
      (Nat.odd_iff.2 (by omega) : Odd (2 * k + 1)).neg_one_pow]
    simp; ring

/-- `H(y; e(x + 1)) = ((1 + i)/2)·H(y) + ((1 − i)/2)·H(−y)`. -/
lemma n54_f_H_T {x : ℂ} (hx : 0 < x.im) (y : ℂ) :
    n21_H (x + 1) y = (1 + I) / 2 * n21_H x y + (1 - I) / 2 * n21_H x (-y) := by
  have hq : qOf (x + 1) = qOf x := by exact_mod_cast n54_f_qOf_add_int x 1
  unfold n21_H
  rw [← tsum_mul_left, ← tsum_mul_left, ← ((n54_f_summable_H hx y).mul_left _).tsum_add
    ((n54_f_summable_H hx (-y)).mul_left _)]
  refine tsum_congr fun m ↦ ?_
  rw [hq, show (m : ℂ) ^ 2 * (x + 1) / 4 = m ^ 2 * x / 4 + m ^ 2 / 4 by ring, qOf_add,
    n54_f_qOf_sq, neg_pow]
  ring

/-- `μ(a; x + 1) = i·μ(a; x)`. -/
lemma n54_f_mu_T (x a : ℂ) : n27_d_mu (x + 1) a = I * n27_d_mu x a := by
  unfold n27_d_mu
  rw [show -(3 * (x + 1) / 4) = -(3 * x / 4) + -(3 / 4) by ring, qOf_add,
    show qOf (-(3 / 4)) = I by
      rw [qOf, show 2 * π * I * (-(3 / 4) : ℂ) = π / 2 * I - 2 * π * I by ring,
        Complex.exp_sub, exp_pi_div_two_mul_I, Complex.exp_two_pi_mul_I, div_one]]
  ring

/-- **Theorem 21 (T)** of v30: `𝐉(a; x + 1) = C_T·𝐉(a; x)`. -/
theorem n54_f_Jq_T {x : ℂ} (hx : 0 < x.im) (a : ℂ) :
    n27_d_Jq (x + 1) a = n54_f_CT * n27_d_Jq x a := by
  have hq : qOf (x + 1) = qOf x := by exact_mod_cast n54_f_qOf_add_int x 1
  have hq2 : qOf ((x + 1) / 2) = -qOf (x / 2) := by
    rw [show (x + 1) / 2 = x / 2 + 1 / 2 by ring, qOf_add, n54_f_qOf_half]
    ring
  have h1 := n54_f_H_T hx (cexp (π * I * a))
  have h2 := n54_f_H_T hx (-cexp (π * I * a))
  have h3 := n54_f_H_T hx (cexp (π * I * a) * qOf (x / 2))
  have h4 := n54_f_H_T hx (-(cexp (π * I * a) * qOf (x / 2)))
  have hm := n54_f_mu_T x a
  simp only [neg_neg] at h2 h4
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n27_d_Jq, n54_f_CT, Matrix.mul_apply, Fin.sum_univ_three, hq, hq2, h1, h2, h3, h4, hm]
  all_goals ring_nf
  all_goals simp only [I_sq]
  all_goals ring

/-- `H(y; e(x − 2)) = H(−y; e(x))`. -/
lemma n54_f_H_two (x y : ℂ) : n21_H (x - 2) y = n21_H x (-y) := by
  have hq : qOf (x - 2) = qOf x := by
    rw [sub_eq_add_neg]; exact_mod_cast n54_f_qOf_add_int x (-2)
  unfold n21_H
  refine tsum_congr fun m ↦ ?_
  have e : qOf (m ^ 2 * (x - 2) / 4) = qOf (m ^ 2 * x / 4) * (-1) ^ m := by
    rw [show (m : ℂ) ^ 2 * (x - 2) / 4 = m ^ 2 * x / 4 + ((m ^ 2 : ℕ) : ℂ) * (-(1 / 2)) by
      push_cast; ring, qOf_add, ← qOf_pow, n54_f_qOf_neg_half]
    rw [show m ^ 2 = m * m by ring, pow_mul]
    rcases Nat.even_or_odd m with h | h
    · simp [h.neg_one_pow]
    · simp [h.neg_one_pow]
  rw [hq, e, neg_pow]
  ring

lemma n54_f_He_two (x y : ℂ) : n21_He (x - 2) y = n21_He x y := by
  unfold n21_He; rw [n54_f_H_two, n54_f_H_two, neg_neg, add_comm]

lemma n54_f_Ho_two (x y : ℂ) : n21_Ho (x - 2) y = -n21_Ho x y := by
  unfold n21_Ho; rw [n54_f_H_two, n54_f_H_two, neg_neg]; ring

/-- **The dual frame under `T²` in the dual variable**: if `x₁, x₂ ≠ 0`, `1/x₂ = 1/x₁ + 2` and
`a₂/x₂ = a₁/x₁`, then `𝐉̃(a₂; x₂) = E·𝐉̃(a₁; x₁)`. -/
theorem n54_f_Jt_E {x₁ x₂ a₁ a₂ : ℂ} (h1 : 1 / x₂ = 1 / x₁ + 2) (h2 : a₂ / x₂ = a₁ / x₁) :
    n27_d_Jt x₂ a₂ = n54_f_E * n27_d_Jt x₁ a₁ := by
  have hx : -1 / x₂ = -1 / x₁ - 2 := by
    rw [neg_div, neg_div, h1]; ring
  have hp : n21_p x₂ = n21_p x₁ := by
    rw [n21_p, n21_p, hx, show (-1 / x₁ - 2) / 2 = -1 / x₁ / 2 + ((-1 : ℤ) : ℂ) by push_cast; ring,
      n54_f_qOf_add_int]
  have hz : cexp (π * I * a₂ / x₂) = cexp (π * I * a₁ / x₁) := by
    rw [mul_div_assoc, h2, ← mul_div_assoc]
  have hT : n27_d_T x₂ a₂ = n27_d_T x₁ a₁ := by
    rw [n27_d_T, n27_d_T, hp, mul_div_assoc, h2, ← mul_div_assoc]
  have hs : qOf (2⁻¹ * (-1 / x₁ - 2) / 2) = -qOf (2⁻¹ * (-1 / x₁) / 2) := by
    rw [show 2⁻¹ * (-1 / x₁ - 2) / 2 = 2⁻¹ * (-1 / x₁) / 2 + -(1 / 2) by ring, qOf_add,
      n54_f_qOf_neg_half]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n27_d_Jt, n54_f_E, Matrix.mul_apply, Fin.sum_univ_three, hx, hp, hz, hT, hs,
      n54_f_He_two, n54_f_Ho_two]

end MockTheta.N54
