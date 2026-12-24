module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Tactic

/-!
# The `a`-derivative of the theta transformation, sine form

For `Re β > 0` and real `a`,
`Σ_{k≥1} k sin(2πka) e^{−βk²} = π/(2β) · (π/β)^{1/2} · Σ_{n∈ℤ} (n + a) e^{−π²(n+a)²/β}`.
Proof: Mathlib's `jacobiTheta₂'_functional_equation` at `z = a`, `τ = iβ/π`.

* `summable_int_add_mul_exp`: the ℤ-series on the right is summable;
* `hasSum_nat_mul_sin_exp`: the identity.
-/

@[expose] public section

namespace QSeries.Analytic

open Complex
open scoped Real

private lemma thetaDerivSin_tau_im {β : ℂ} (hβ : 0 < β.re) : 0 < (I * β / π).im := by
  have : (I * β / π).im = β.re / π := by
    rw [mul_div_assoc, I_mul_im, div_ofReal_re]
  rw [this]; positivity

private lemma thetaDerivSin_tau_im' {β : ℂ} (hβ : 0 < β.re) : 0 < (-1 / (I * β / π)).im := by
  have h := thetaDerivSin_tau_im hβ
  have hτ0 : I * β / π ≠ 0 := fun h0 ↦ by simp [h0] at h
  rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, neg_div, neg_neg]
  exact div_pos h (normSq_pos.mpr hτ0)

/-- The transformed summand: `e^{−πia²/τ} (θ'_n − 2πia θ_n)(a/τ, −1/τ)` at `τ = iβ/π`. -/
private lemma thetaDerivSin_term {β : ℂ} (hβ : β ≠ 0) (a : ℂ) (n : ℤ) :
    cexp (-π * I * a ^ 2 / (I * β / π)) *
      (jacobiTheta₂'_term n (a / (I * β / π)) (-1 / (I * β / π)) -
        2 * π * I * a * jacobiTheta₂_term n (a / (I * β / π)) (-1 / (I * β / π))) =
      2 * π * I * ((n : ℂ) - a) * cexp (-(π ^ 2 / β) * ((n : ℂ) - a) ^ 2) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold jacobiTheta₂'_term jacobiTheta₂_term
  rw [← sub_mul, mul_left_comm, ← Complex.exp_add]
  have he : -π * I * a ^ 2 / (I * β / π) + (2 * π * I * n * (a / (I * β / π)) +
      π * I * n ^ 2 * (-1 / (I * β / π))) = -(π ^ 2 / β) * ((n : ℂ) - a) ^ 2 := by
    field_simp
    ring
  rw [he]; ring

private lemma thetaDerivSin_summable_g {β : ℂ} (hβ : 0 < β.re) (a : ℂ) :
    Summable (fun n : ℤ ↦ jacobiTheta₂'_term n (a / (I * β / π)) (-1 / (I * β / π)) -
        2 * π * I * a * jacobiTheta₂_term n (a / (I * β / π)) (-1 / (I * β / π))) :=
  (hasSum_jacobiTheta₂'_term _ (thetaDerivSin_tau_im' hβ)).summable.sub
    ((hasSum_jacobiTheta₂_term _ (thetaDerivSin_tau_im' hβ)).summable.mul_left _)

/-- The reflected transformed summand is `−2πi (n + a) e^{−π²(n+a)²/β}`. -/
private lemma thetaDerivSin_term_neg {β : ℂ} (hβ : β ≠ 0) (a : ℂ) (n : ℤ) :
    cexp (-π * I * a ^ 2 / (I * β / π)) *
      (jacobiTheta₂'_term (-n) (a / (I * β / π)) (-1 / (I * β / π)) -
        2 * π * I * a * jacobiTheta₂_term (-n) (a / (I * β / π)) (-1 / (I * β / π))) =
      -(2 * π * I) * (((n : ℂ) + a) * cexp (-(π ^ 2 / β) * ((n : ℂ) + a) ^ 2)) := by
  rw [thetaDerivSin_term hβ]
  have h : ((-n : ℤ) : ℂ) - a = -((n : ℂ) + a) := by push_cast; ring
  rw [h, neg_sq]; ring

/-- The series `Σ_{n∈ℤ} (n + a) e^{−π²(n+a)²/β}` converges for `Re β > 0`. -/
theorem summable_int_add_mul_exp {β : ℂ} (hβ : 0 < β.re) (a : ℂ) :
    Summable (fun n : ℤ ↦ ((n : ℂ) + a) * cexp (-(π ^ 2 / β) * ((n : ℂ) + a) ^ 2)) := by
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hβ
  have hpi : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have hs := (((thetaDerivSin_summable_g hβ a).comp_injective neg_injective).mul_left
    (cexp (-π * I * a ^ 2 / (I * β / π)))).mul_left (-(2 * π * I)⁻¹)
  refine hs.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  rw [thetaDerivSin_term_neg hβ0]
  field_simp

/-- Termwise: the `k` and `−k` terms of `θ'(a, iβ/π)` combine to `−4π k sin(2πka) e^{−βk²}`. -/
private lemma thetaDerivSin_pair {β : ℂ} (a : ℝ) (k : ℕ) :
    jacobiTheta₂'_term ((k + 1 : ℕ) : ℤ) a (I * β / π) +
        jacobiTheta₂'_term (-((k + 1 : ℕ) : ℤ)) a (I * β / π) =
      -(4 * π) * (((k : ℂ) + 1) * (Real.sin (2 * π * ((k : ℝ) + 1) * a) : ℂ) *
        cexp (-β * ((k : ℂ) + 1) ^ 2)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold jacobiTheta₂'_term jacobiTheta₂_term
  push_cast
  set m : ℂ := (k : ℂ) + 1
  have e1 : cexp (2 * π * I * m * a + π * I * m ^ 2 * (I * β / π)) =
      cexp (2 * π * m * a * I) * cexp (-β * m ^ 2) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring_nf; rw [I_sq]; ring
  have e2 : cexp (2 * π * I * -m * a + π * I * (-m) ^ 2 * (I * β / π)) =
      cexp (-(2 * π * m * a) * I) * cexp (-β * m ^ 2) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring_nf; rw [I_sq]; ring
  rw [e1, e2, Complex.sin]
  ring

/-- For `Re β > 0` and real `a`,
`Σ_{k≥0} (k+1) sin(2π(k+1)a) e^{−β(k+1)²} = π/(2β) (π/β)^{1/2} Σ_{n∈ℤ} (n+a) e^{−π²(n+a)²/β}`
(principal power). This is the `a`-derivative of the theta transformation. -/
theorem hasSum_nat_mul_sin_exp {β : ℂ} (hβ : 0 < β.re) (a : ℝ) :
    HasSum (fun k : ℕ ↦ ((k : ℂ) + 1) * (Real.sin (2 * π * ((k : ℝ) + 1) * a) : ℂ) *
        cexp (-β * ((k : ℂ) + 1) ^ 2))
      (π / (2 * β) * (π / β) ^ (1 / 2 : ℂ) *
        ∑' n : ℤ, ((n : ℂ) + a) * cexp (-(π ^ 2 / β) * ((n : ℂ) + a) ^ 2)) := by
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hβ
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hτ := thetaDerivSin_tau_im hβ
  -- the ℕ-form of `θ'(a, τ)`
  have h1 := (hasSum_jacobiTheta₂'_term (a : ℂ) hτ).nat_add_neg
  have h0 : jacobiTheta₂'_term 0 (a : ℂ) (I * β / π) = 0 := by simp [jacobiTheta₂'_term]
  rw [h0, add_zero] at h1
  have h2 := (hasSum_nat_add_iff' 1).mpr h1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero, h0, add_zero,
    sub_zero] at h2
  have h3 : HasSum (fun k : ℕ ↦ ((k : ℂ) + 1) * (Real.sin (2 * π * ((k : ℝ) + 1) * a) : ℂ) *
      cexp (-β * ((k : ℂ) + 1) ^ 2)) (jacobiTheta₂' a (I * β / π) / (-(4 * π))) := by
    have h4 : (-(4 * π) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    convert h2.div_const (-(4 * π)) using 1
    funext k
    have := thetaDerivSin_pair (β := β) a k
    push_cast at this ⊢
    rw [this]; field_simp
  convert h3 using 1
  -- evaluate `θ'(a, τ)` by the functional equation
  set τ : ℂ := I * β / π with hτdef
  set e : ℂ := cexp (-π * I * (a : ℂ) ^ 2 / τ)
  set T : ℂ := ∑' n : ℤ, ((n : ℂ) + a) * cexp (-(π ^ 2 / β) * ((n : ℂ) + a) ^ 2)
  have hsum : e * (jacobiTheta₂' (a / τ) (-1 / τ) - 2 * π * I * a * jacobiTheta₂ (a / τ) (-1 / τ))
      = -(2 * π * I) * T := by
    have hτ' := thetaDerivSin_tau_im' hβ
    rw [jacobiTheta₂', jacobiTheta₂, ← tsum_mul_left,
      ← (hasSum_jacobiTheta₂'_term _ hτ').summable.tsum_sub
        ((hasSum_jacobiTheta₂_term _ hτ').summable.mul_left _), ← tsum_mul_left,
      ← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun n ↦ thetaDerivSin_term_neg hβ0 (a : ℂ) n
  have hIτ : -I * τ = β / π := by
    rw [hτdef]; field_simp; ring_nf; rw [I_sq]; ring
  have hpow : 1 / (β / π) ^ (1 / 2 : ℂ) = (π / β) ^ (1 / 2 : ℂ) := by
    rw [one_div, ← inv_cpow, inv_div]
    rw [Ne, arg_eq_pi_iff, not_and_or, not_lt]
    left; rw [div_ofReal_re]; positivity
  rw [jacobiTheta₂'_functional_equation, hIτ, hpow]
  calc π / (2 * β) * (π / β) ^ (1 / 2 : ℂ) * T
      = (π / β) ^ (1 / 2 : ℂ) / τ * (-(2 * π * I) * T) / -(4 * π) := by
        rw [hτdef]; field_simp; ring_nf
    _ = _ := by rw [← hsum]; ring

end QSeries.Analytic
