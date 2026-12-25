module

public import MockTheta.N75EP173
public import MockTheta.LemmaP187c
public import QSeries.Analytic.LogCosBound
import Mathlib.Tactic

/-!
# Explicit upper bounds for `R(U; π/5)` and `R(U; π)`

`R(U; Θ) = π²/6 − Re Li₂(e^{−U−iΘ})` has the derivative `g(U) = −½ log(1 − 2e^{−U}cos Θ +
e^{−2U})` (`n75_R_hasDerivAt`), with `g′ ≤ ½` on `U ≥ 0` and `g ≤ −½ log sin²Θ`
(`QSeries/Analytic/LogCosBound.lean`). With `R(0; Θ) = πΘ/2 − Θ²/4`, `g(0) = −log|1 − e^{−iΘ}|`
(`= log φ` for `Θ = π/5`, `= −log 2` for `Θ = π`) and `−½ log sin²(π/5) ≤ 0.5318`:

* `R(U; π/5) ≤ 9π²/100 + 0.48133·U + U²/4` for `U ≥ 0`,
* `R(U; π/5) ≤ 9π²/100 + 0.048133 + 1/400 + 0.5318·(U − 1/10)` for `U ≥ 1/10`,
* `R(U; π) ≤ π²/4 − 0.6931471803·U + U²/4` for `U ≥ 0`.

These replace the grid values of v179 §1 (the bounds on the cells) by closed-form bounds.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic

lemma n75_s_deriv_eq (U Θ : ℝ) :
    -Real.log ‖1 - cexp (-(U : ℂ) - Θ * I)‖ = logCosG (Real.cos Θ) U := by
  unfold logCosG logCosM
  have h := n75_normSq_one_sub_w U Θ
  have e : 1 - 2 * Real.cos Θ * Real.exp (-U) + Real.exp (-U) ^ 2 =
      ‖1 - cexp (-(U : ℂ) - Θ * I)‖ ^ 2 := by rw [h]; ring
  rw [e, Real.log_pow]
  push_cast; ring

lemma n75_s_R_quad {Θ : ℝ} (hc : Real.cos Θ < 1) {U : ℝ} (hU : 0 ≤ U) :
    n75_R U Θ ≤ n75_R 0 Θ + logCosG (Real.cos Θ) 0 * U + U ^ 2 / 4 :=
  le_of_hasDerivAt_logCosG (f := fun U ↦ n75_R U Θ) hc (n75_R_continuousOn Θ)
    (fun U hU ↦ (n75_s_deriv_eq U Θ) ▸ n75_R_hasDerivAt hU Θ) hU

lemma n75_s_R_lin {Θ : ℝ} (hc1 : -1 < Real.cos Θ) (hc : Real.cos Θ < 1) {u₀ U : ℝ}
    (hu : 0 ≤ u₀) (hU : u₀ ≤ U) :
    n75_R U Θ ≤ n75_R u₀ Θ + -Real.log (1 - Real.cos Θ ^ 2) / 2 * (U - u₀) :=
  le_add_mul_of_hasDerivAt_le (f := fun U ↦ n75_R U Θ)
    ((n75_R_continuousOn Θ).mono (Ici_subset_Ici.2 hu))
    (fun U hU ↦ (n75_s_deriv_eq U Θ) ▸ n75_R_hasDerivAt (lt_of_le_of_lt hu hU) Θ)
    (fun U _ ↦ logCosG_le_sup hc1 hc U) hU

lemma n75_s_cos5 : Real.cos (π / 5) = Real.goldenRatio / 2 := by
  rw [Real.cos_pi_div_five, Real.goldenRatio]; ring

lemma n75_s_g05 : logCosG (Real.cos (π / 5)) 0 = Real.log Real.goldenRatio := by
  unfold logCosG logCosM
  rw [n75_s_cos5, neg_zero, Real.exp_zero]
  have hφ := Real.goldenRatio_pos
  have e : 1 - 2 * (Real.goldenRatio / 2) * 1 + 1 ^ 2 = (Real.goldenRatio ^ 2)⁻¹ := by
    have hs := Real.goldenRatio_sq
    refine eq_inv_of_mul_eq_one_left ?_
    nlinarith [hs]
  rw [e, Real.log_inv, Real.log_pow]
  push_cast; ring

lemma n75_s_K5 : -Real.log (1 - Real.cos (π / 5) ^ 2) / 2 ≤ 0.5318 := by
  rw [n75_s_cos5]
  have hφ := MockTheta.V189.gold_bounds
  have hpos : 0 < 1 - (Real.goldenRatio / 2) ^ 2 := by nlinarith
  have hT := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.0636) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at hT
  have hle : Real.exp (-1.0636) ≤ 1 - (Real.goldenRatio / 2) ^ 2 := by
    rw [Real.exp_neg]
    have h1 : (2.8967 : ℝ) ≤ Real.exp 1.0636 := by
      rw [show (1.0636 : ℝ) = 2659 / 2500 by norm_num]
      refine le_trans ?_ hT; norm_num
    calc (Real.exp 1.0636)⁻¹ ≤ (2.8967 : ℝ)⁻¹ := by
          gcongr
      _ ≤ 1 - (Real.goldenRatio / 2) ^ 2 := by nlinarith
  have := (Real.le_log_iff_exp_le hpos).2 hle
  linarith

lemma n75_s_R05 : n75_R 0 (π / 5) = 9 * π ^ 2 / 100 := by
  rw [n75_R_zero (by positivity) (by linarith [Real.pi_pos])]; ring

lemma n75_s_cos5_lt : Real.cos (π / 5) < 1 := by
  rw [n75_s_cos5]; linarith [MockTheta.V189.gold_bounds.2]

lemma n75_s_cos5_gt : -1 < Real.cos (π / 5) := by
  rw [n75_s_cos5]; linarith [Real.goldenRatio_pos]

/-- `R(U; π/5) ≤ 9π²/100 + 0.48133·U + U²/4` for `U ≥ 0`. -/
lemma n75_s_R5_quad {U : ℝ} (hU : 0 ≤ U) :
    n75_R U (π / 5) ≤ 9 * π ^ 2 / 100 + 0.48133 * U + U ^ 2 / 4 := by
  have h := n75_s_R_quad n75_s_cos5_lt hU
  rw [n75_s_R05, n75_s_g05] at h
  have := MockTheta.V189.log_gold_le
  nlinarith

/-- `R(U; π/5) ≤ 9π²/100 + 0.048133 + 1/400 + 0.5318·(U − 1/10)` for `U ≥ 1/10`. -/
lemma n75_s_R5_lin {U : ℝ} (hU : 1 / 10 ≤ U) :
    n75_R U (π / 5) ≤ 9 * π ^ 2 / 100 + 0.048133 + 1 / 400 + 0.5318 * (U - 1 / 10) := by
  have h := n75_s_R_lin n75_s_cos5_gt n75_s_cos5_lt (by norm_num) hU
  have h0 := n75_s_R5_quad (U := 1 / 10) (by norm_num)
  have hK := n75_s_K5
  nlinarith

/-- `R(U; π) ≤ π²/4 − 0.6931471803·U + U²/4` for `U ≥ 0`. -/
lemma n75_s_Rpi_quad {U : ℝ} (hU : 0 ≤ U) :
    n75_R U π ≤ π ^ 2 / 4 - 0.6931471803 * U + U ^ 2 / 4 := by
  have h := n75_s_R_quad (Θ := π) (by rw [Real.cos_pi]; norm_num) hU
  rw [n75_R_zero Real.pi_pos.le (by linarith [Real.pi_pos])] at h
  have hg : logCosG (Real.cos π) 0 = -Real.log 2 := by
    unfold logCosG logCosM
    rw [Real.cos_pi, neg_zero, Real.exp_zero]
    rw [show (1 - 2 * (-1) * 1 + 1 ^ 2 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hg] at h
  have := Real.log_two_gt_d9
  nlinarith

lemma n75_s_Θ03 : n75_Θ0 3 = π / 5 := by unfold n75_Θ0; norm_num

end MockTheta.N75
