module

public import QSeries.AppellLerch.Theta
import Mathlib.Tactic

/-!
# The sum of `1/j` over a `q`-spiral

For `0 < ‖q‖ < 1` in a complete normed field and `z ∉ q^ℤ`, `z ≠ 0`:

`Σ_{n∈ℤ} 1/j(qⁿz; q) = 1` (`hasSum_one_div_jTheta_zpow_mul`).

By `j(qⁿz) = (−1)ⁿq^{−n(n−1)/2}z^{−n}·j(z)` the terms are
`(−1)ⁿq^{n(n−1)/2}zⁿ/j(z)` (`one_div_jTheta_zpow_mul`), and their sum is the Jacobi triple
product for `j(z)` divided by `j(z)`. With `θ₁(x) = j(−x; q)` this is `Σ_n 1/θ₁(yq^{−n}) = 1`,
the statement that the `q`-Laplace sum `Σ_n φ(νq^{−n})/θ₁(νq^{−n}/x)` of the constant `φ = 1`
is `1`.
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Identities QSeries.Analytic

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q z : 𝕜}

/-- `1/j(qⁿz; q) = (−1)ⁿq^{n(n−1)/2}zⁿ/j(z; q)` for `n ∈ ℤ`. -/
theorem one_div_jTheta_zpow_mul (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) (n : ℤ) :
    1 / jTheta q (q ^ n * z) = (-1) ^ n * q ^ zChoose2 n * z ^ n / jTheta q z := by
  rw [jTheta_zpow_mul hq0 hq hz, zpow_neg, zpow_neg, one_div, mul_inv, mul_inv, mul_inv, inv_inv,
    inv_inv, ← inv_zpow, inv_neg_one]
  ring

/-- **The sum of `1/j` over a `q`-spiral**: `Σ_{n∈ℤ} 1/j(qⁿz; q) = 1` for `z ≠ 0` with
`j(z; q) ≠ 0`, i.e. `z ∉ q^ℤ`. -/
theorem hasSum_one_div_jTheta_zpow_mul (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0)
    (hj : jTheta q z ≠ 0) : HasSum (fun n : ℤ ↦ 1 / jTheta q (q ^ n * z)) 1 := by
  have h := (hasSum_jTheta hq0 hq hz).div_const (jTheta q z)
  rw [div_self hj] at h
  exact h.congr_fun fun n ↦ one_div_jTheta_zpow_mul hq0 hq hz n

end QSeries.AppellLerch
