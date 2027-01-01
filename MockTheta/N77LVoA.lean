module

public import MockTheta.R187
public import MockTheta.N75ASeq
public import QSeries.Analytic.KusminLandau
import Mathlib.Tactic

/-!
# The sum `V_{−1}°` at `e(−1/N)` as an alternating sum of cotangents

For `N = 2M + 1` odd and `ζ = e(−1/N)`,
`V_{−1}°(ζ) = 1 + Σ_{r=1}^{N} (−1)^r ζ^{r²}/(1 + ζ^r) = 1/2 − C`,
`C = Σ_{j<M} (−1)^j e(−u_j²/N)·cot(πu_j/N)`, `u_j = j + 1/2` (`n77_ll_Vo_eq`): the terms `r = M − j`
and `r = M + 1 + j` (`r = N/2 ∓ u_j`) combine to `−(−1)^j e(−u_j²/N) cot(πu_j/N)`, and `r = N`
gives `−1/2`.
-/

@[expose] public section

open Finset Complex

noncomputable section

namespace MockTheta.N77

open MockTheta.RK MockTheta.N75 QSeries.Analytic

/-- `u_j = j + 1/2`. -/
def n77_ll_u (j : ℕ) : ℝ := j + 1 / 2

/-- `a_j = (−1)^j e(−u_j²/N)`, `N = 2M + 1`. -/
def n77_ll_ga (M j : ℕ) : ℂ :=
  (-1) ^ j * cexp (-(2 * Real.pi * I * (n77_ll_u j : ℂ) ^ 2 / ((2 * M + 1 : ℕ) : ℂ)))

/-- `w_j = cot(πu_j/N)`, `N = 2M + 1`. -/
def n77_ll_w (M j : ℕ) : ℝ := Real.cot (Real.pi * (n77_ll_u j / (2 * M + 1 : ℕ)))

/-- `ζ = e(−1/N)`. -/
def n77_ll_zeta (N : ℕ) : ℂ := cexp (-(2 * Real.pi * I / (N : ℂ)))

lemma n77_ll_cz_nat (N n : ℕ) :
    rk_cz (n77_ll_zeta N) 0 (n : ℤ) =
      cexp (Real.pi * I * n - 2 * Real.pi * I * (n : ℂ) ^ 2 / N) /
        (1 + cexp (-(2 * Real.pi * I * n / N))) := by
  have h1 : (-1 : ℂ) ^ (n : ℤ) = cexp (Real.pi * I * n) := by
    rw [zpow_natCast, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]; ring_nf
  have h2 : n77_ll_zeta N ^ ((n : ℤ) ^ 2 + 0 * n) =
      cexp (-(2 * Real.pi * I * (n : ℂ) ^ 2 / N)) := by
    rw [zero_mul, add_zero, show (n : ℤ) ^ 2 = ((n ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      n77_ll_zeta, ← Complex.exp_nat_mul]
    push_cast; ring_nf
  have h3 : n77_ll_zeta N ^ (n : ℤ) = cexp (-(2 * Real.pi * I * n / N)) := by
    rw [zpow_natCast, n77_ll_zeta, ← Complex.exp_nat_mul]; ring_nf
  rw [rk_cz, h1, h2, h3, ← Complex.exp_add]; ring_nf

lemma n77_ll_sin_ne (M j : ℕ) (hj : j < M) :
    Real.sin (Real.pi * (n77_ll_u j / (2 * M + 1 : ℕ))) ≠ 0 := by
  have hj' : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
  apply ne_of_gt
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold n77_ll_u; positivity
  · rw [mul_lt_iff_lt_one_right Real.pi_pos, div_lt_one (by positivity)]
    unfold n77_ll_u; push_cast; linarith

lemma n77_ll_pow_neg_one (j : ℕ) : (-1 : ℂ) ^ j = cexp (Real.pi * I * j) := by
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]; ring_nf

lemma n77_ll_term_lo (M j : ℕ) (hj : j < M) :
    rk_cz (n77_ll_zeta (2 * M + 1)) 0 ((M - j : ℕ) : ℤ) =
      n77_ll_ga M j * (I / 2 - (n77_ll_w M j : ℂ) / 2) := by
  have hN : ((2 * M + 1 : ℕ) : ℂ) ≠ 0 := by norm_cast
  have hc := inv_cexp_two_pi_I_sub_one (n77_ll_sin_ne M j hj)
  rw [n77_ll_cz_nat]
  have hn : (((M - j : ℕ) : ℕ) : ℂ) = M - j := by rw [Nat.cast_sub hj.le]
  have hu : (n77_ll_u j : ℂ) = j + 1 / 2 := by unfold n77_ll_u; push_cast; ring
  have he : cexp (Real.pi * I * ((M - j : ℕ) : ℂ) -
      2 * Real.pi * I * (((M - j : ℕ) : ℂ)) ^ 2 / ((2 * M + 1 : ℕ) : ℂ)) =
      I * n77_ll_ga M j := by
    have key : Real.pi * I * ((M - j : ℕ) : ℂ) -
        2 * Real.pi * I * (((M - j : ℕ) : ℂ)) ^ 2 / ((2 * M + 1 : ℕ) : ℂ) =
        Real.pi / 2 * I + Real.pi * I * j +
          -(2 * Real.pi * I * (n77_ll_u j : ℂ) ^ 2 / ((2 * M + 1 : ℕ) : ℂ)) := by
      rw [hn, hu]; push_cast at hN ⊢
      have hX : ((2 * M + 1 : ℂ))⁻¹ * (2 * M + 1) = 1 := inv_mul_cancel₀ hN
      simp only [div_eq_mul_inv]
      linear_combination (Real.pi * I * (4 * j - (2 * M - 1)) / 2) * hX
    rw [key, Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I, n77_ll_ga,
      n77_ll_pow_neg_one]
    ring
  have hd : 1 + cexp (-(2 * Real.pi * I * ((M - j : ℕ) : ℂ) / ((2 * M + 1 : ℕ) : ℂ))) =
      -(cexp (2 * Real.pi * I * ((n77_ll_u j / (2 * M + 1 : ℕ) : ℝ) : ℂ)) - 1) := by
    have key : -(2 * Real.pi * I * ((M - j : ℕ) : ℂ) / ((2 * M + 1 : ℕ) : ℂ)) =
        Real.pi * I + -(2 * Real.pi * I) * (1 : ℕ) +
          2 * Real.pi * I * ((n77_ll_u j / (2 * M + 1 : ℕ) : ℝ) : ℂ) := by
      push_cast; rw [hn, hu]; push_cast at hN ⊢
      have hX : ((2 * M + 1 : ℂ))⁻¹ * (2 * M + 1) = 1 := inv_mul_cancel₀ hN
      simp only [div_eq_mul_inv]
      linear_combination (-(Real.pi * I)) * hX
    rw [key, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
      show -(2 * Real.pi * I) * ((1 : ℕ) : ℂ) = -(2 * Real.pi * I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I]
    ring
  rw [he, hd, div_neg, div_eq_mul_one_div, hc, n77_ll_w]
  linear_combination (n77_ll_ga M j * (Real.cot (Real.pi * (n77_ll_u j / (2 * M + 1 : ℕ))) : ℂ) /
    2) * I_sq

lemma n77_ll_term_hi (M j : ℕ) (hj : j < M) :
    rk_cz (n77_ll_zeta (2 * M + 1)) 0 ((M + 1 + j : ℕ) : ℤ) =
      n77_ll_ga M j * (-I / 2 - (n77_ll_w M j : ℂ) / 2) := by
  have hN : ((2 * M + 1 : ℕ) : ℂ) ≠ 0 := by norm_cast
  have hs : Real.sin (Real.pi * (-(n77_ll_u j / (2 * M + 1 : ℕ)))) ≠ 0 := by
    rw [mul_neg, Real.sin_neg, neg_ne_zero]; exact n77_ll_sin_ne M j hj
  have hc := inv_cexp_two_pi_I_sub_one hs
  have hcot : Real.cot (Real.pi * (-(n77_ll_u j / (2 * M + 1 : ℕ)))) = -n77_ll_w M j := by
    rw [n77_ll_w, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, mul_neg, Real.cos_neg,
      Real.sin_neg, div_neg]
  rw [hcot] at hc
  rw [n77_ll_cz_nat]
  have hu : (n77_ll_u j : ℂ) = j + 1 / 2 := by unfold n77_ll_u; push_cast; ring
  have he : cexp (Real.pi * I * ((M + 1 + j : ℕ) : ℂ) -
      2 * Real.pi * I * (((M + 1 + j : ℕ) : ℂ)) ^ 2 / ((2 * M + 1 : ℕ) : ℂ)) =
      -I * n77_ll_ga M j := by
    have key : Real.pi * I * ((M + 1 + j : ℕ) : ℂ) -
        2 * Real.pi * I * (((M + 1 + j : ℕ) : ℂ)) ^ 2 / ((2 * M + 1 : ℕ) : ℂ) =
        -(Real.pi / 2 * I) + Real.pi * I * j +
          -(2 * Real.pi * I * (n77_ll_u j : ℂ) ^ 2 / ((2 * M + 1 : ℕ) : ℂ)) +
          -((j : ℕ) * (2 * Real.pi * I)) := by
      rw [hu]; push_cast at hN ⊢
      have hX : ((2 * M + 1 : ℂ))⁻¹ * (2 * M + 1) = 1 := inv_mul_cancel₀ hN
      simp only [div_eq_mul_inv]
      linear_combination (-(Real.pi * I * (3 / 2 + M + 2 * j))) * hX
    rw [key, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_neg,
      Complex.exp_neg (_ * _), Complex.exp_pi_div_two_mul_I, Complex.exp_nat_mul_two_pi_mul_I,
      n77_ll_ga, n77_ll_pow_neg_one, Complex.inv_I]
    ring
  have hd : 1 + cexp (-(2 * Real.pi * I * ((M + 1 + j : ℕ) : ℂ) / ((2 * M + 1 : ℕ) : ℂ))) =
      -(cexp (2 * Real.pi * I * ((-(n77_ll_u j / (2 * M + 1 : ℕ)) : ℝ) : ℂ)) - 1) := by
    have key : -(2 * Real.pi * I * ((M + 1 + j : ℕ) : ℂ) / ((2 * M + 1 : ℕ) : ℂ)) =
        Real.pi * I + -(2 * Real.pi * I) * (1 : ℕ) +
          2 * Real.pi * I * ((-(n77_ll_u j / (2 * M + 1 : ℕ)) : ℝ) : ℂ) := by
      push_cast; rw [hu]; push_cast at hN ⊢
      have hX : ((2 * M + 1 : ℂ))⁻¹ * (2 * M + 1) = 1 := inv_mul_cancel₀ hN
      simp only [div_eq_mul_inv]
      linear_combination (-(Real.pi * I)) * hX
    rw [key, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
      show -(2 * Real.pi * I) * ((1 : ℕ) : ℂ) = -(2 * Real.pi * I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I]
    ring
  rw [he, hd, div_neg, div_eq_mul_one_div, hc]
  push_cast
  linear_combination (n77_ll_ga M j * (n77_ll_w M j : ℂ) / 2) * I_sq

lemma n77_ll_term_last (M : ℕ) :
    rk_cz (n77_ll_zeta (2 * M + 1)) 0 ((2 * M + 1 : ℕ) : ℤ) = -1 / 2 := by
  have hN : ((2 * M + 1 : ℕ) : ℂ) ≠ 0 := by norm_cast
  rw [n77_ll_cz_nat]
  have h1 : Real.pi * I * ((2 * M + 1 : ℕ) : ℂ) -
      2 * Real.pi * I * ((2 * M + 1 : ℕ) : ℂ) ^ 2 / ((2 * M + 1 : ℕ) : ℂ) =
      -(((2 * M + 1 : ℕ) : ℂ) * (Real.pi * I)) := by field_simp; ring
  have h2 : -(2 * Real.pi * I * ((2 * M + 1 : ℕ) : ℂ) / ((2 * M + 1 : ℕ) : ℂ)) =
      -(2 * Real.pi * I) := by field_simp
  have hodd : (-1 : ℂ) ^ (2 * M + 1) = -1 := by rw [pow_succ, pow_mul]; simp
  rw [h1, h2, Complex.exp_neg, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_pi_mul_I, hodd,
    Complex.exp_two_pi_mul_I]
  norm_num

/-- For `N = 2M + 1` and `ζ = e(−1/N)`:
`V_{−1}°(ζ) = 1/2 − Σ_{j<M} (−1)^j e(−u_j²/N) cot(πu_j/N)`, `u_j = j + 1/2`. -/
theorem n77_ll_Vo_eq (M : ℕ) :
    rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 0 =
      1 / 2 - ∑ j ∈ range M, n77_ll_ga M j * (n77_ll_w M j : ℂ) := by
  unfold rk_Vo
  rw [sum_range_succ, show ((2 * M : ℕ) : ℤ) + 1 = ((2 * M + 1 : ℕ) : ℤ) by push_cast; ring,
    n77_ll_term_last, show range (2 * M) = range (M + M) by rw [two_mul], sum_range_add,
    ← sum_range_reflect]
  have e1 : ∀ j ∈ range M, rk_cz (n77_ll_zeta (2 * M + 1)) 0 (((M - 1 - j : ℕ) : ℤ) + 1) =
      n77_ll_ga M j * (I / 2 - (n77_ll_w M j : ℂ) / 2) := by
    intro j hj
    rw [mem_range] at hj
    rw [show ((M - 1 - j : ℕ) : ℤ) + 1 = ((M - j : ℕ) : ℤ) by omega, n77_ll_term_lo M j hj]
  have e2 : ∀ j ∈ range M, rk_cz (n77_ll_zeta (2 * M + 1)) 0 (((M + j : ℕ) : ℤ) + 1) =
      n77_ll_ga M j * (-I / 2 - (n77_ll_w M j : ℂ) / 2) := by
    intro j hj
    rw [mem_range] at hj
    rw [show ((M + j : ℕ) : ℤ) + 1 = ((M + 1 + j : ℕ) : ℤ) by push_cast; ring,
      n77_ll_term_hi M j hj]
  rw [sum_congr rfl e1, sum_congr rfl e2, ← sum_add_distrib]
  rw [show ∑ j ∈ range M, n77_ll_ga M j * (n77_ll_w M j : ℂ) =
    -∑ j ∈ range M, (n77_ll_ga M j * (I / 2 - (n77_ll_w M j : ℂ) / 2) +
      n77_ll_ga M j * (-I / 2 - (n77_ll_w M j : ℂ) / 2)) by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ ↦ by ring]
  ring

end MockTheta.N77
