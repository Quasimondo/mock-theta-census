module

public import QSeries.AppellLerch.ZwegersRS
import Mathlib.Tactic

/-!
# Zwegers' Theorem 1.11: the transformation laws of `μ̂`

For Zwegers' completed Appell–Lerch function `μ̂ = zwMuHat` (`μ̂ = μ + (i/2)R(u − v)`) and
`Im τ > 0`, with `s = (−iτ)^{1/2}` (principal branch):

* `zwMuHat_add_one`: `μ̂(u + 1, v) = −μ̂(u, v)`;
* `zwMuHat_add_tau`: `μ̂(u + τ, v) = −e^{2πi(u−v)+πiτ}μ̂(u, v)` (for `u`, `v` off the lattice
  `ℤ + τℤ`);
* `zwMuHat_add_one_right`: `μ̂(u, v + 1) = −μ̂(u, v)` (and `zwMu_add_one_right`);
* `zwMuHat_T`: `μ̂(u, v; τ + 1) = e^{−πi/4}μ̂(u, v; τ)`;
* `zwMuHat_S`: `μ̂(u/τ, v/τ; −1/τ) = −s·e^{−πi(u−v)²/τ}·μ̂(u, v; τ)` (for `u`, `v` off the
  lattice).

These are the elliptic and the `T`, `S` cases of Theorem 1.11 of Zwegers' thesis; the `S`-law
combines `zwMu_S` (Proposition 1.5) with `zwR_S` (Proposition 1.9 (7)): the Mordell integrals
cancel.
-/

@[expose] public section

open Complex Filter Topology Real

namespace QSeries.AppellLerch

/-- `μ̂(u + 1, v) = −μ̂(u, v)`. -/
theorem zwMuHat_add_one (u v τ : ℂ) : zwMuHat (u + 1) v τ = -zwMuHat u v τ := by
  rw [zwMuHat, zwMuHat, zwMu_add_one, show u + 1 - v = u - v + 1 by ring, zwR_add_one]
  ring

/-- `μ̂(u + τ, v) = −e^{2πi(u−v)+πiτ}μ̂(u, v)`. -/
theorem zwMuHat_add_tau {u v τ : ℂ} (hτ : 0 < τ.im) (hu : ZwOff τ u) (hv : ZwOff τ v) :
    zwMuHat (u + τ) v τ = -cexp (2 * π * I * (u - v) + π * I * τ) * zwMuHat u v τ := by
  have hR := zwR_add_tau (u - v) hτ
  have hF : cexp (2 * π * I * (u - v) + π * I * τ) *
      cexp (-(2 * π * I * (u - v)) - π * I * τ) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  have he : cexp (2 * π * I * (u - v) + π * I * τ) * cexp (-(π * I * (u - v)) - π * I * τ / 4) =
      cexp (π * I * (u - v) + 3 * π * I * τ / 4) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [zwMuHat, zwMuHat, zwMu_add_tau hτ hu hv, show u + τ - v = u - v + τ by ring]
  set F := cexp (2 * π * I * (u - v) + π * I * τ)
  linear_combination (I / 2 * F) * hR - (I / 2 * zwR (u - v + τ) τ) * hF + I * he

/-- `μ(u, v + 1) = −μ(u, v)`. -/
theorem zwMu_add_one_right (u v τ : ℂ) : zwMu u (v + 1) τ = -zwMu u v τ := by
  have h : ∀ n : ℤ, cexp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * (v + 1)) =
      cexp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) := by
    intro n
    rw [show π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * (v + 1) =
      (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) + n * (2 * π * I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [zwMu, zwTheta_add_one, h]
  rw [div_neg]
  ring

/-- `μ̂(u, v + 1) = −μ̂(u, v)`. -/
theorem zwMuHat_add_one_right (u v τ : ℂ) : zwMuHat u (v + 1) τ = -zwMuHat u v τ := by
  have h := zwR_add_one (u - v - 1) τ
  rw [sub_add_cancel] at h
  rw [zwMuHat, zwMuHat, zwMu_add_one_right, show u - (v + 1) = u - v - 1 by ring]
  linear_combination (I / 2) * h

/-- **Theorem 1.11**, `T`: `μ̂(u, v; τ + 1) = e^{−πi/4}μ̂(u, v; τ)`. -/
theorem zwMuHat_T (u v τ : ℂ) : zwMuHat u v (τ + 1) = cexp (-(π * I / 4)) * zwMuHat u v τ := by
  rw [zwMuHat, zwMuHat, zwMu_T, zwR_T]
  ring

/-- **Theorem 1.11**, `S` (Zwegers): for `Im τ > 0` and `u`, `v` off the lattice `ℤ + τℤ`,
`μ̂(u/τ, v/τ; −1/τ) = −√(−iτ)·e^{−πi(u−v)²/τ}·μ̂(u, v; τ)`. -/
theorem zwMuHat_S {u v τ : ℂ} (hτ : 0 < τ.im) (hu : ZwOff τ u) (hv : ZwOff τ v) :
    zwMuHat (u / τ) (v / τ) (-1 / τ) =
      -(-I * τ) ^ (1 / 2 : ℂ) * cexp (-(π * I * (u - v) ^ 2 / τ)) * zwMuHat u v τ := by
  have hs := zw_sqrt_ne_zero hτ
  have hM := zwMu_S hτ hu hv
  have hR := zwR_S hτ (u - v)
  have hE : cexp (-(π * I * (u - v) ^ 2 / τ)) * cexp (π * I * (u - v) ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [zwMuHat, zwMuHat, show u / τ - v / τ = (u - v) / τ by ring]
  set s := (-I * τ) ^ (1 / 2 : ℂ)
  set E := cexp (π * I * (u - v) ^ 2 / τ)
  set E' := cexp (-(π * I * (u - v) ^ 2 / τ))
  have hsE : s * E' * (1 / s * E) = 1 := by field_simp; linear_combination hE
  linear_combination (s * E') * hM + (I / 2 * s * E') * hR -
    (zwMu (u / τ) (v / τ) (-1 / τ) + I / 2 * zwR ((u - v) / τ) (-1 / τ)) * hsE

end QSeries.AppellLerch
