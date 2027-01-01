module

public import QSeries.AppellLerch.Theta
public import QSeries.Indefinite.ErrorFunction
import Mathlib.Tactic

/-!
# Zwegers' `ϑ`, `μ` and `R` (thesis, §1.1–1.3), and `μ(u, τ; 2τ)`

* `zwTheta z τ = Σ_{ν∈½+ℤ} e^{πiν²τ + 2πiν(z+½)}`;
* `zwMu u v τ = e^{πiu}/ϑ(v; τ) · Σ_{n∈ℤ} (−1)ⁿe^{πi(n²+n)τ + 2πinv}/(1 − e^{2πinτ + 2πiu})`;
* `zwR u τ = Σ_{ν∈½+ℤ} (sgn ν − E((ν + Im u/Im τ)√(2 Im τ)))(−1)^{ν−½}e^{−πiν²τ − 2πiνu}`,
  with Zwegers' `E(x) = 2∫₀^x e^{−πt²}dt` (`QSeries.Indefinite.erfE`), and
  `zwMuHat u v τ = μ(u, v; τ) + (i/2)R(u − v; τ)`.

All sums are `tsum`s over `ℤ` (`ν = n + ½`). For `q = e^{2πiτ}`, `Im τ > 0`:
`ϑ(τ; 2τ) = −i e^{−πiτ/2} j(q; q²)` with `j(q; q²) = Σ(−1)ⁿq^{n²}` (`zwTheta_two`), and
`μ(u, τ; 2τ) = e^{πiu}/ϑ(τ; 2τ) · Σ (−1)ⁿq^{n²+2n}/(1 − e^{2πiu}q^{2n})` (`zwMu_two`).
-/

@[expose] public section

open Complex Filter Topology Real

noncomputable section

namespace QSeries.AppellLerch

open QSeries.Identities

/-- Zwegers' theta function `ϑ(z; τ) = Σ_{ν∈½+ℤ} e^{πiν²τ + 2πiν(z+½)}`. -/
def zwTheta (z τ : ℂ) : ℂ :=
  ∑' m : ℤ, cexp (π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((m : ℂ) + 1 / 2) * (z + 1 / 2))

/-- Zwegers' Appell–Lerch function `μ(u, v; τ)`. -/
def zwMu (u v τ : ℂ) : ℂ :=
  cexp (π * I * u) / zwTheta v τ * ∑' n : ℤ, (-1) ^ n *
    cexp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
      (1 - cexp (2 * π * I * n * τ + 2 * π * I * u))

/-- `sgn(n + ½)`. -/
def zwSign (n : ℤ) : ℂ := if 0 ≤ n then 1 else -1

/-- Zwegers' `R(u; τ) = Σ_{ν∈½+ℤ} (sgn ν − E((ν + a)√(2 Im τ)))(−1)^{ν−½}e^{−πiν²τ−2πiνu}`,
`a = Im u/Im τ`. -/
def zwR (u τ : ℂ) : ℂ :=
  ∑' n : ℤ, (zwSign n - (QSeries.Indefinite.erfE
      ((n + 1 / 2 + u.im / τ.im) * Real.sqrt (2 * τ.im)) : ℂ)) * (-1) ^ n *
    cexp (-(π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) - 2 * π * I * ((n : ℂ) + 1 / 2) * u)

/-- Zwegers' completion `μ̂(u, v; τ) = μ(u, v; τ) + (i/2)R(u − v; τ)`. -/
def zwMuHat (u v τ : ℂ) : ℂ := zwMu u v τ + I / 2 * zwR (u - v) τ

lemma zw_cexp_zpow (z : ℂ) (k : ℤ) : cexp z ^ k = cexp (k * z) := (exp_int_mul z k).symm

lemma zw_neg_one_zpow_eq_cexp (m : ℤ) : (-1 : ℂ) ^ m = cexp (π * I * m) := by
  rw [show π * I * (m : ℂ) = m * (π * I) by ring, ← zw_cexp_zpow, exp_pi_mul_I]

/-- `ϑ(τ; 2τ) = −i e^{−πiτ/2} j(q; q²)`, `q = e^{2πiτ}`. -/
theorem zwTheta_two {τ : ℂ} (hτ : 0 < τ.im) :
    zwTheta τ (2 * τ) = -I * cexp (-(π * I * τ / 2)) *
      jTheta (cexp (2 * π * I * τ) ^ 2) (cexp (2 * π * I * τ)) := by
  set q := cexp (2 * π * I * τ) with hq
  have hq0 : q ≠ 0 := exp_ne_zero _
  have hq1 : ‖q‖ < 1 := by
    rw [hq, norm_exp]
    have : (2 * π * I * τ).re = -(2 * π * τ.im) := by simp [mul_re, mul_im]
    rw [this, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq1 two_ne_zero
  have hJ := hasSum_jTheta (pow_ne_zero 2 hq0) hq2 hq0
  -- reindex `k = m + 1`
  have hJ' := ((Equiv.addRight (1 : ℤ)).hasSum_iff).mpr hJ
  have key : ∀ m : ℤ, cexp (π * I * ((m : ℂ) + 1 / 2) ^ 2 * (2 * τ) +
      2 * π * I * ((m : ℂ) + 1 / 2) * (τ + 1 / 2)) = -I * cexp (-(π * I * τ / 2)) *
      ((-1) ^ (m + 1) * (q ^ 2) ^ zChoose2 (m + 1) * q ^ (m + 1)) := by
    intro m
    have hz : (zChoose2 (m + 1) : ℂ) * 2 = ((m : ℂ) + 1) * m := by
      have h1 := congrArg (fun z : ℤ ↦ (z : ℂ)) (zChoose2_mul_two (m + 1))
      push_cast at h1
      linear_combination h1
    rw [zw_neg_one_zpow_eq_cexp, ← zpow_natCast q 2, ← zpow_mul, hq, zw_cexp_zpow, zw_cexp_zpow,
      ← exp_neg_pi_div_two_mul_I]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (-(2 * π * I * τ)) * hz
  rw [zwTheta, tsum_congr key, tsum_mul_left]
  congr 1
  exact hJ'.tsum_eq

/-- `μ(u, τ; 2τ) = e^{πiu}/ϑ(τ; 2τ) · Σ_n (−1)ⁿq^{n²+2n}/(1 − e^{2πiu}q^{2n})`,
`q = e^{2πiτ}`. -/
theorem zwMu_two (u τ : ℂ) :
    zwMu u τ (2 * τ) = cexp (π * I * u) / zwTheta τ (2 * τ) * ∑' n : ℤ, (-1) ^ n *
      cexp (2 * π * I * τ) ^ (n ^ 2 + 2 * n) /
        (1 - cexp (2 * π * I * u) * cexp (2 * π * I * τ) ^ (2 * n)) := by
  rw [zwMu]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [zw_cexp_zpow, zw_cexp_zpow, ← Complex.exp_add]
  have hA : π * I * ((n : ℂ) ^ 2 + n) * (2 * τ) + 2 * π * I * n * τ =
      ((n ^ 2 + 2 * n : ℤ) : ℂ) * (2 * π * I * τ) := by push_cast; ring
  have hB : 2 * π * I * n * (2 * τ) + 2 * π * I * u =
      2 * π * I * u + ((2 * n : ℤ) : ℂ) * (2 * π * I * τ) := by push_cast; ring
  rw [hA, hB]

end QSeries.AppellLerch
