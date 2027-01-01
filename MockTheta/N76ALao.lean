module

public import MockTheta.N63GCoef
public import QSeries.Analytic.LaplaceAllOrdersEval
import Mathlib.Tactic

/-!
# The coefficients `c₂`, `c₃` of Lemma P337 as polynomials in the Taylor data

Notation of `QSeries.Analytic.LaplaceAllOrdersGauss`: `c_k = lao_coeff N A₂ A B k` with the
exponent's Taylor coefficients `A j` (`j ≥ 3`), `A₂` and the amplitude's `B m l`.

* `n76_a_lao2`, `n76_a_lao3`: `c₂`, `c₃` at `N = 4` as explicit polynomials in `A 3, …, A 8`,
  `B m l` and `α² = −1/A₂` (17 and 47 monomials), from `lao_coeff_eq_wsum`.
-/

@[expose] public section

open QSeries.Analytic

namespace MockTheta.N76

lemma n76_a_lao2 (A2 : ℂ) (A : ℕ → ℂ) (B : ℕ → ℕ → ℂ) :
    lao_coeff 4 A2 A B 2 =
      3465*A 3^4*B 0 0*(-1 / A2)^6/8 + 315*A 3^3*B 0 1*(-1 / A2)^5/2 + 945*A 3^2*A 4*B 0 0*(-1 /
      A2)^5/2 + 105*A 3^2*B 0 2*(-1 / A2)^4/2 + 15*A 3^2*B 1 0*(-1 / A2)^3/2 + 105*A 3*A 4*B 0
      1*(-1 / A2)^4 + 105*A 3*A 5*B 0 0*(-1 / A2)^4 + 15*A 3*B 0 3*(-1 / A2)^3 + 3*A 3*B 1 1*(-1
      / A2)^2 + 105*A 4^2*B 0 0*(-1 / A2)^4/2 + 15*A 4*B 0 2*(-1 / A2)^3 + 3*A 4*B 1 0*(-1 /
      A2)^2 + 15*A 5*B 0 1*(-1 / A2)^3 + 15*A 6*B 0 0*(-1 / A2)^3 + 3*B 0 4*(-1 / A2)^2 + B 1
      2*(-1 / A2) + B 2 0 := by
  rw [lao_coeff_eq_wsum]
  simp (config := {maxSteps := 4000000}) only [Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte, zero_add, add_zero]
  simp (config := {maxSteps := 4000000}) (disch := decide) only
    [lao_wsum_succ_le (w := id) (hw := fun j ↦ le_refl j), lao_wsum_zero,
    Finset.sum_range_succ, Finset.sum_range_zero, id_eq, Nat.reduceSub, Nat.reduceLeDiff,
    ↓reduceIte, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one]
  norm_num [Nat.factorial, Nat.doubleFactorial]
  ring

lemma n76_a_lao3 (A2 : ℂ) (A : ℕ → ℂ) (B : ℕ → ℕ → ℂ) :
    lao_coeff 4 A2 A B 3 =
      765765*A 3^6*B 0 0*(-1 / A2)^9/16 + 135135*A 3^5*B 0 1*(-1 / A2)^8/8 + 675675*A 3^4*A 4*B
      0 0*(-1 / A2)^8/8 + 45045*A 3^4*B 0 2*(-1 / A2)^7/8 + 3465*A 3^4*B 1 0*(-1 / A2)^6/8 +
      45045*A 3^3*A 4*B 0 1*(-1 / A2)^7/2 + 45045*A 3^3*A 5*B 0 0*(-1 / A2)^7/2 + 3465*A 3^3*B 0
      3*(-1 / A2)^6/2 + 315*A 3^3*B 1 1*(-1 / A2)^5/2 + 135135*A 3^2*A 4^2*B 0 0*(-1 / A2)^7/4 +
      10395*A 3^2*A 4*B 0 2*(-1 / A2)^6/2 + 945*A 3^2*A 4*B 1 0*(-1 / A2)^5/2 + 10395*A 3^2*A
      5*B 0 1*(-1 / A2)^6/2 + 10395*A 3^2*A 6*B 0 0*(-1 / A2)^6/2 + 945*A 3^2*B 0 4*(-1 /
      A2)^5/2 + 105*A 3^2*B 1 2*(-1 / A2)^4/2 + 15*A 3^2*B 2 0*(-1 / A2)^3/2 + 10395*A 3*A 4^2*B
      0 1*(-1 / A2)^6/2 + 10395*A 3*A 4*A 5*B 0 0*(-1 / A2)^6 + 945*A 3*A 4*B 0 3*(-1 / A2)^5 +
      105*A 3*A 4*B 1 1*(-1 / A2)^4 + 945*A 3*A 5*B 0 2*(-1 / A2)^5 + 105*A 3*A 5*B 1 0*(-1 /
      A2)^4 + 945*A 3*A 6*B 0 1*(-1 / A2)^5 + 945*A 3*A 7*B 0 0*(-1 / A2)^5 + 105*A 3*B 0 5*(-1
      / A2)^4 + 15*A 3*B 1 3*(-1 / A2)^3 + 3*A 3*B 2 1*(-1 / A2)^2 + 3465*A 4^3*B 0 0*(-1 /
      A2)^6/2 + 945*A 4^2*B 0 2*(-1 / A2)^5/2 + 105*A 4^2*B 1 0*(-1 / A2)^4/2 + 945*A 4*A 5*B 0
      1*(-1 / A2)^5 + 945*A 4*A 6*B 0 0*(-1 / A2)^5 + 105*A 4*B 0 4*(-1 / A2)^4 + 15*A 4*B 1
      2*(-1 / A2)^3 + 3*A 4*B 2 0*(-1 / A2)^2 + 945*A 5^2*B 0 0*(-1 / A2)^5/2 + 105*A 5*B 0
      3*(-1 / A2)^4 + 15*A 5*B 1 1*(-1 / A2)^3 + 105*A 6*B 0 2*(-1 / A2)^4 + 15*A 6*B 1 0*(-1 /
      A2)^3 + 105*A 7*B 0 1*(-1 / A2)^4 + 105*A 8*B 0 0*(-1 / A2)^4 + 15*B 0 6*(-1 / A2)^3 + 3*B
      1 4*(-1 / A2)^2 + B 2 2*(-1 / A2) + B 3 0 := by
  rw [lao_coeff_eq_wsum]
  simp (config := {maxSteps := 4000000}) only [Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte, zero_add, add_zero]
  simp (config := {maxSteps := 4000000}) (disch := decide) only
    [lao_wsum_succ_le (w := id) (hw := fun j ↦ le_refl j), lao_wsum_zero,
    Finset.sum_range_succ, Finset.sum_range_zero, id_eq, Nat.reduceSub, Nat.reduceLeDiff,
    ↓reduceIte, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one]
  norm_num [Nat.factorial, Nat.doubleFactorial]
  ring

end MockTheta.N76
