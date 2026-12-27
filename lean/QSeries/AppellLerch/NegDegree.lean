module

public import QSeries.AppellLerch.Theta
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Holomorphic functions with a theta-type functional equation of negative degree vanish

For `0 < ‖Q‖ < 1`, `n ≥ 1` and `κ ∈ ℂ`: a holomorphic function `D` on `ℂ ∖ {0}` with
`D(Qx) = κ·xⁿ·D(x)` is identically zero (`eq_zero_of_mul_pow_dilation`).

Proof: for `κ ≠ 0` choose `β` with `βⁿ = κ⁻¹` and `α = −β⁻¹`; then `E(x) = D(x)·j(αx; Q)ⁿ`
satisfies `E(Qx) = E(x)` (`jTheta_mul_q`), so `E` is constant (`eq_of_mul_periodic`), and it
vanishes at `x = α⁻¹`; hence `D = 0` off the countable zero set of `j(αx; Q)` and everywhere by
continuity (`eq_of_eq_off_countable`).

This is the uniqueness step of Hickerson–Mortenson's proof of their Theorem 0.3 (*Hecke-type
double sums, Appell–Lerch sums, and mock theta functions, I*, Proc. LMS 109 (2014), (5.18)–(5.22)).
-/

@[expose] public section

namespace QSeries.AppellLerch

noncomputable section

/-- **Negative degree forces vanishing**: a holomorphic `D` on `ℂ ∖ {0}` with
`D(Qx) = κ·xⁿ·D(x)`, `n ≥ 1`, `0 < ‖Q‖ < 1`, is zero. -/
theorem eq_zero_of_mul_pow_dilation {Q κ : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) {n : ℕ} (hn : 1 ≤ n)
    {D : ℂ → ℂ} (hD : DifferentiableOn ℂ D {0}ᶜ)
    (hfe : ∀ x : ℂ, x ≠ 0 → D (Q * x) = κ * x ^ n * D x) {x : ℂ} (hx : x ≠ 0) : D x = 0 := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · have h := hfe (x / Q) (div_ne_zero hx hQ0)
    rwa [mul_div_cancel₀ x hQ0, zero_mul, zero_mul] at h
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq κ⁻¹ (n := n) (by omega)
  have hβ0 : β ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega)] at hβ; exact inv_ne_zero hκ hβ.symm
  set α : ℂ := -β⁻¹ with hα
  have hα0 : α ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hβ0)
  set E : ℂ → ℂ := fun x ↦ D x * jTheta Q (α * x) ^ n with hE
  have hEd : DifferentiableOn ℂ E {0}ᶜ :=
    hD.mul ((differentiableOn_jTheta_mul hQ hα0).pow n)
  have hper : ∀ x : ℂ, x ≠ 0 → E (Q * x) = E x := by
    intro x hx
    have hαx : α * x ≠ 0 := mul_ne_zero hα0 hx
    simp only [hE]
    rw [hfe x hx, show α * (Q * x) = Q * (α * x) by ring, jTheta_mul_q hQ0 hQ hαx]
    have h1 : (-(jTheta Q (α * x) / (α * x))) ^ n = jTheta Q (α * x) ^ n * (κ * x ^ n)⁻¹ := by
      have e : -(jTheta Q (α * x) / (α * x)) = jTheta Q (α * x) * (β / x) := by
        rw [hα]; field_simp
      rw [e, mul_pow, div_pow, hβ]
      field_simp
    have hκx : κ * x ^ n ≠ 0 := mul_ne_zero hκ (pow_ne_zero _ hx)
    rw [h1]
    field_simp
  have hE0 : ∀ x : ℂ, x ≠ 0 → E x = 0 := by
    intro x hx
    rw [eq_of_mul_periodic hQ0 hQ hEd hper hx,
      ← eq_of_mul_periodic hQ0 hQ hEd hper (inv_ne_zero hα0)]
    simp only [hE, mul_inv_cancel₀ hα0]
    rw [show (1 : ℂ) = Q ^ (0 : ℤ) by simp, jTheta_zpow hQ0 hQ 0, zero_pow (by omega), mul_zero]
  refine eq_of_eq_off_countable (countable_zpow_div Q hα0) hD.continuousOn continuousOn_const
    (fun y hy hyS ↦ ?_) hx
  have hj : jTheta Q (α * y) ≠ 0 := fun h ↦
    hyS ((jTheta_eq_zero_iff hQ0 hQ (mul_ne_zero hα0 hy)).mp h)
  have := hE0 y hy
  simp only [hE] at this
  exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hj)

end

end QSeries.AppellLerch
