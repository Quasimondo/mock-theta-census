module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
# Taylor coefficients of `e^{cz²}` at `0`

* `iteratedDeriv_mul_id_zero`: `(z·u)⁽ⁿ⁺¹⁾(0) = (n + 1)·u⁽ⁿ⁾(0)` for entire `u` (Leibniz);
* `iteratedDeriv_cexp_sq_succ_succ`: for `u(z) = e^{cz²}`, `u⁽ⁿ⁺²⁾(0) = 2c(n + 1)·u⁽ⁿ⁾(0)`;
* `iteratedDeriv_cexp_sq_even`, `iteratedDeriv_cexp_sq_odd`: `u⁽²ᵐ⁾(0) = cᵐ(2m)!/m!` and
  `u⁽²ᵐ⁺¹⁾(0) = 0`.
-/

@[expose] public section

open Complex Finset
open scoped Nat

noncomputable section

namespace QSeries.Analytic

/-- Leibniz at `0`: `(z·u)⁽ⁿ⁺¹⁾(0) = (n + 1)·u⁽ⁿ⁾(0)`. -/
theorem iteratedDeriv_mul_id_zero {u : ℂ → ℂ} (hu : Differentiable ℂ u) (n : ℕ) :
    iteratedDeriv (n + 1) (fun z ↦ z * u z) 0 = (n + 1) * iteratedDeriv n u 0 := by
  have hc : ContDiff ℂ ⊤ u := hu.contDiff
  rw [iteratedDeriv_fun_mul (f := fun z : ℂ ↦ z) contDiff_id.contDiffAt
    (hc.of_le le_top).contDiffAt,
    Finset.sum_eq_single 1]
  · simp [iteratedDeriv_fun_id_zero]
  · intro i _ hi
    rw [iteratedDeriv_fun_id_zero, if_neg hi]; simp
  · intro h; simp at h

lemma differentiable_cexp_sq (c : ℂ) : Differentiable ℂ fun z : ℂ ↦ cexp (c * z ^ 2) := by
  fun_prop

/-- `u⁽ⁿ⁺²⁾(0) = 2c(n + 1)·u⁽ⁿ⁾(0)` for `u(z) = e^{cz²}`. -/
theorem iteratedDeriv_cexp_sq_succ_succ (c : ℂ) (n : ℕ) :
    iteratedDeriv (n + 2) (fun z ↦ cexp (c * z ^ 2)) 0 =
      2 * c * (n + 1) * iteratedDeriv n (fun z ↦ cexp (c * z ^ 2)) 0 := by
  have hd : deriv (fun z ↦ cexp (c * z ^ 2)) = fun z ↦ (2 * c) * (z * cexp (c * z ^ 2)) := by
    funext z
    have : HasDerivAt (fun z ↦ cexp (c * z ^ 2)) (cexp (c * z ^ 2) * (c * (2 * z))) z := by
      have h1 : HasDerivAt (fun z : ℂ ↦ c * z ^ 2) (c * (2 * z)) z := by
        simpa using ((hasDerivAt_pow 2 z).const_mul c)
      exact h1.cexp
    rw [this.deriv]; ring
  rw [show n + 2 = (n + 1) + 1 by ring, iteratedDeriv_succ', hd,
    iteratedDeriv_const_mul_field, iteratedDeriv_mul_id_zero (differentiable_cexp_sq c)]
  push_cast; ring

theorem iteratedDeriv_cexp_sq_odd (c : ℂ) (m : ℕ) :
    iteratedDeriv (2 * m + 1) (fun z ↦ cexp (c * z ^ 2)) 0 = 0 := by
  induction m with
  | zero =>
    have : HasDerivAt (fun z ↦ cexp (c * z ^ 2)) (cexp (c * 0 ^ 2) * (c * (2 * 0))) 0 := by
      have h1 : HasDerivAt (fun z : ℂ ↦ c * z ^ 2) (c * (2 * 0)) 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℂ)).const_mul c)
      exact h1.cexp
    simp [iteratedDeriv_one, this.deriv]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, iteratedDeriv_cexp_sq_succ_succ, ih,
      mul_zero]

theorem iteratedDeriv_cexp_sq_even (c : ℂ) (m : ℕ) :
    iteratedDeriv (2 * m) (fun z ↦ cexp (c * z ^ 2)) 0 = c ^ m * (2 * m)! / m ! := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, iteratedDeriv_cexp_sq_succ_succ, ih,
      Nat.factorial_succ (m), show 2 * m + 2 = (2 * m + 1) + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ]
    have : (m ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    push_cast
    field_simp
    ring

end QSeries.Analytic
