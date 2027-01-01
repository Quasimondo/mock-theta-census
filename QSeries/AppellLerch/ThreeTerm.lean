module

public import QSeries.AppellLerch.ZChange
import Mathlib.Tactic

/-!
# Weierstrass' three-term relation for `j(z; q)`

For `q ∈ ℂ`, `0 < |q| < 1`, and `x, z₀, z₁, z₂ ≠ 0` with `zᵢ, xzᵢ ∉ q^ℤ`:

* `jTheta_three_term`: `Σ_cyc z₀·j(z₁/z₀)·j(xz₀z₁)·j(z₂)·j(xz₂) = 0`, the sum of the three
  instances of the change of `z` (`appellLerch_sub`) for the pairs `(z₀, z₁)`, `(z₁, z₂)`,
  `(z₂, z₀)`, which telescopes. With `D = √x`, `A = Dz₁`, `B = Dz₀`, `C = Dz₂` the terms are
  `j(AB)j(A/B)j(CD)j(C/D)`: it is the classical three-term relation with four free parameters.
* `zpow_ne_pow_pow`, `neg_zpow_ne_pow_pow`: for `0 < |q| < 1`, `qᵃ ∉ (q^N)^ℤ` if `N ∤ a`, and
  `−qᵃ ∉ (q^N)^ℤ` (the nondegeneracy conditions for monomial parameters).
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Identities QSeries.Analytic

/-- **Weierstrass' three-term relation**: for `x, zᵢ ≠ 0` with `zᵢ, xzᵢ ∉ q^ℤ`,
`z₀j(z₁/z₀)j(xz₀z₁)j(z₂)j(xz₂) + z₁j(z₂/z₁)j(xz₁z₂)j(z₀)j(xz₀) +
z₂j(z₀/z₂)j(xz₂z₀)j(z₁)j(xz₁) = 0`. -/
theorem jTheta_three_term {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x z₀ z₁ z₂ : ℂ} (hx : x ≠ 0)
    (h0 : z₀ ≠ 0) (h1 : z₁ ≠ 0) (h2 : z₂ ≠ 0) (hz0 : ∀ k : ℤ, z₀ ≠ q ^ k)
    (hz1 : ∀ k : ℤ, z₁ ≠ q ^ k) (hz2 : ∀ k : ℤ, z₂ ≠ q ^ k) (hxz0 : ∀ k : ℤ, x * z₀ ≠ q ^ k)
    (hxz1 : ∀ k : ℤ, x * z₁ ≠ q ^ k) (hxz2 : ∀ k : ℤ, x * z₂ ≠ q ^ k) :
    z₀ * jTheta q (z₁ / z₀) * jTheta q (x * z₀ * z₁) * jTheta q z₂ * jTheta q (x * z₂) +
      z₁ * jTheta q (z₂ / z₁) * jTheta q (x * z₁ * z₂) * jTheta q z₀ * jTheta q (x * z₀) +
      z₂ * jTheta q (z₀ / z₂) * jTheta q (x * z₂ * z₀) * jTheta q z₁ * jTheta q (x * z₁) =
      0 := by
  have hj0 := jTheta_ne_zero hq0 hq h0 hz0
  have hj1 := jTheta_ne_zero hq0 hq h1 hz1
  have hj2 := jTheta_ne_zero hq0 hq h2 hz2
  have hjx0 := jTheta_ne_zero hq0 hq (mul_ne_zero hx h0) hxz0
  have hjx1 := jTheta_ne_zero hq0 hq (mul_ne_zero hx h1) hxz1
  have hjx2 := jTheta_ne_zero hq0 hq (mul_ne_zero hx h2) hxz2
  have hP := pow_ne_zero 3 (qPochhammerInf_self_ne_zero hq)
  have e01 := appellLerch_sub hq0 hq hx h0 h1 hz0 hz1 hxz0 hxz1
  have e12 := appellLerch_sub hq0 hq hx h1 h2 hz1 hz2 hxz1 hxz2
  have e20 := appellLerch_sub hq0 hq hx h2 h0 hz2 hz0 hxz2 hxz0
  have hsum : z₀ * qPochhammerInf q q ^ 3 * jTheta q (z₁ / z₀) * jTheta q (x * z₀ * z₁) /
        (jTheta q z₀ * jTheta q z₁ * jTheta q (x * z₀) * jTheta q (x * z₁)) +
      z₁ * qPochhammerInf q q ^ 3 * jTheta q (z₂ / z₁) * jTheta q (x * z₁ * z₂) /
        (jTheta q z₁ * jTheta q z₂ * jTheta q (x * z₁) * jTheta q (x * z₂)) +
      z₂ * qPochhammerInf q q ^ 3 * jTheta q (z₀ / z₂) * jTheta q (x * z₂ * z₀) /
        (jTheta q z₂ * jTheta q z₀ * jTheta q (x * z₂) * jTheta q (x * z₀)) = 0 := by
    rw [← e01, ← e12, ← e20]; ring
  clear e01 e12 e20
  generalize jTheta q z₀ = a0 at *
  generalize jTheta q z₁ = a1 at *
  generalize jTheta q z₂ = a2 at *
  generalize jTheta q (x * z₀) = b0 at *
  generalize jTheta q (x * z₁) = b1 at *
  generalize jTheta q (x * z₂) = b2 at *
  generalize qPochhammerInf q q ^ 3 = P at *
  generalize jTheta q (z₁ / z₀) = c0 at *
  generalize jTheta q (z₂ / z₁) = c1 at *
  generalize jTheta q (z₀ / z₂) = c2 at *
  generalize jTheta q (x * z₀ * z₁) = d0 at *
  generalize jTheta q (x * z₁ * z₂) = d1 at *
  generalize jTheta q (x * z₂ * z₀) = d2 at *
  field_simp at hsum
  have : P * (z₀ * c0 * d0 * a2 * b2 + z₁ * c1 * d1 * a0 * b0 + z₂ * c2 * d2 * a1 * b1) = 0 := by
    linear_combination hsum
  exact (mul_eq_zero.mp this).resolve_left hP

/-- `qᵃ ∉ (q^N)^ℤ` for `0 < |q| < 1` and `N ∤ a`. -/
theorem zpow_ne_pow_pow {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a : ℤ} {N : ℕ}
    (ha : ¬ (N : ℤ) ∣ a) (k : ℤ) : q ^ a ≠ (q ^ N) ^ k := fun h ↦ by
  have hrn := norm_pos_iff.mpr hq0
  have h1 : ‖q‖ ^ a = ‖q‖ ^ ((N : ℤ) * k) := by
    rw [← norm_zpow, h, zpow_mul, zpow_natCast, norm_zpow, norm_pow]
  exact ha ⟨k, zpow_right_injective₀ hrn hq.ne h1⟩

/-- `−qᵃ ∉ (q^N)^ℤ` for `0 < |q| < 1`. -/
theorem neg_zpow_ne_pow_pow {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a : ℤ) (N : ℕ) (k : ℤ) :
    -q ^ a ≠ (q ^ N) ^ k := fun h ↦ by
  have hrn := norm_pos_iff.mpr hq0
  have h1 : ‖q‖ ^ a = ‖q‖ ^ ((N : ℤ) * k) := by
    rw [← norm_zpow, ← norm_neg, h, zpow_mul, zpow_natCast, norm_zpow, norm_pow]
  have e : a = N * k := zpow_right_injective₀ hrn hq.ne h1
  have h2 : -q ^ a = q ^ a := by rw [h, e, zpow_mul, zpow_natCast]
  exact zpow_ne_zero a hq0 (by linear_combination -h2 / 2)

end QSeries.AppellLerch
