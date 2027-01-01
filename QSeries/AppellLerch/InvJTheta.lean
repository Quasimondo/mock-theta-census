module

public import QSeries.AppellLerch.ZChange
public import QSeries.AppellLerch.Special
public import QSeries.AppellLerch.HalfPeriod
import Mathlib.Tactic

/-!
# The partial fraction expansion of `1/j(x; q)` over `ℂ`

For `q ∈ ℂ`, `0 < |q| < 1`, and `x ≠ 0`, `x ∉ q^ℤ`:

`Σ_{r∈ℤ} (−1)ʳq^{r(r+1)/2}/(1 − xqʳ) = (q; q)∞³/j(x; q)`  (`hasSum_inv_jTheta`)

(classical: the case `b = aq` of Ramanujan's `₁ψ₁` sum).
At `x = −1`: `Σ_{r∈ℤ} (−1)ʳq^{r(r+1)/2}/(1 + qʳ) = (q; q)∞²/(2(−q; q)∞²)`
(`hasSum_inv_jTheta_neg_one`), and in Lambert form

`1 + 4Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}/(1 + qⁿ) = (q; q)∞²/(−q; q)∞² = φ(−q)²`
(`hasSum_lambert_alt_nat`, `one_add_four_mul_tsum_lambert_alt`).

The formal version in `K⸨X⸩` is `QSeries.Identities.hasSum_inv_theta`. Here the proof is: the
left side is the Appell–Lerch series at `z = 1`, whose numerator `Ŝ(u) = alHat q 1 u` is
holomorphic on `ℂ ∖ {0}` and `q`-periodic (`alHat_mul_q` with `j(1) = 0`), hence the constant
`Ŝ(1) = −(q; q)∞³` (`alHat_one_left`).
-/

@[expose] public section

namespace QSeries.AppellLerch

open Filter Topology Finset QSeries.Identities QSeries.Analytic

variable {q : ℂ}

/-- The numerator of the Appell–Lerch series at `z = 1` is constant:
`Ŝ(u) = −(q; q)∞³` for `u ≠ 0`. -/
theorem alHat_one_left (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : ℂ} (hu : u ≠ 0) :
    alHat q 1 u = -qPochhammerInf q q ^ 3 := by
  have h := eq_of_mul_periodic hq0 hq (differentiableOn_alHat hq0 hq one_ne_zero)
    (fun x hx ↦ by
      rw [alHat_mul_q hq0 hq one_ne_zero hx, jTheta_one hq, mul_zero, zero_mul, sub_zero,
        inv_one, one_mul]) hu
  rw [h, alHat_one hq0 hq, neg_one_mul]

/-- **The partial fraction expansion of `1/j`**: for `x ≠ 0`, `x ∉ q^ℤ`,
`Σ_{r∈ℤ} (−1)ʳq^{r(r+1)/2}/(1 − xqʳ) = (q; q)∞³/j(x; q)`. -/
theorem hasSum_inv_jTheta (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0)
    (hxq : ∀ k : ℤ, x ≠ q ^ k) :
    HasSum (fun r : ℤ ↦ (-1) ^ r * q ^ zTri r / (1 - x * q ^ r))
      (qPochhammerInf q q ^ 3 / jTheta q x) := by
  have hxz : ∀ k : ℤ, x * 1 ≠ q ^ k := fun k ↦ by rw [mul_one]; exact hxq k
  have h := hasSum_alTri hq0 hq hx one_ne_zero hxz
  have he := alHat_eq hq0 hq hx one_ne_zero hxz
  rw [mul_one, alHat_one_left hq0 hq hx] at he
  have hj := jTheta_ne_zero hq0 hq hx hxq
  have e : -(1 : ℂ)⁻¹ * alSum x q 1 = qPochhammerInf q q ^ 3 / jTheta q x := by
    rw [eq_div_iff hj, inv_one]
    linear_combination he
  rw [e] at h
  refine h.congr_fun fun r ↦ ?_
  rw [one_zpow, mul_one, mul_one]

/-- `(−q; q)∞ ≠ 0`. -/
theorem qPochhammerInf_neg_ne_zero_of_norm_lt (hq : ‖q‖ < 1) :
    qPochhammerInf (-q) q ≠ 0 := fun h ↦ by
  have h2 := qPochhammerInf_neg_mul_odd hq
  rw [h, zero_mul] at h2
  exact zero_ne_one h2

/-- `Σ_{r∈ℤ} (−1)ʳq^{r(r+1)/2}/(1 + qʳ) = (q; q)∞²/(2(−q; q)∞²)`. -/
theorem hasSum_inv_jTheta_neg_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun r : ℤ ↦ (-1) ^ r * q ^ zTri r / (1 + q ^ r))
      (qPochhammerInf q q ^ 2 / (2 * qPochhammerInf (-q) q ^ 2)) := by
  have h := hasSum_inv_jTheta hq0 hq (by norm_num : (-1 : ℂ) ≠ 0)
    (neg_one_ne_zpow two_ne_zero hq)
  rw [jTheta_neg_one hq] at h
  convert h using 1
  · funext r
    rw [show (1 : ℂ) - -1 * q ^ r = 1 + q ^ r by ring]
  · have hJ := qPochhammerInf_self_ne_zero hq
    have hN := qPochhammerInf_neg_ne_zero_of_norm_lt hq
    field_simp

/-- The Lambert series of `φ(−q)²` over `n ≥ 1`:
`Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}/(1 + qⁿ) = ¼·[(q; q)∞²/(−q; q)∞² − 1]`. -/
theorem hasSum_lambert_alt_nat (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) * q ^ (n + 2).choose 2 / (1 + q ^ (n + 1)))
      ((qPochhammerInf q q ^ 2 / qPochhammerInf (-q) q ^ 2 - 1) / 4) := by
  have h := (hasSum_inv_jTheta_neg_one hq0 hq).nat_add_neg
  have hsym : ∀ r : ℤ, (-1 : ℂ) ^ (-r) * q ^ zTri (-r) / (1 + q ^ (-r)) =
      (-1) ^ r * q ^ zTri r / (1 + q ^ r) := fun r ↦ by
    have hr : q ^ r ≠ 0 := zpow_ne_zero _ hq0
    have e : zTri (-r) = zTri r - r := by
      have h1 := zTri_mul_two (-r); have h2 := zTri_mul_two r
      have : zTri (-r) * 2 = (zTri r - r) * 2 := by linear_combination h1 - h2
      omega
    have e1 : (-1 : ℂ) ^ (-r) = (-1) ^ r := by
      rw [zpow_neg, ← inv_zpow, inv_neg_one]
    rw [e, e1, zpow_sub₀ hq0, zpow_neg,
      show (1 : ℂ) + (q ^ r)⁻¹ = (1 + q ^ r) / q ^ r by
        rw [add_div, div_self hr, one_div, add_comm],
      mul_div_assoc', div_div_div_cancel_right₀ hr]
  have h' : HasSum (fun n : ℕ ↦ 2 * ((-1) ^ (n : ℤ) * q ^ zTri (n : ℤ) / (1 + q ^ (n : ℤ))))
      (qPochhammerInf q q ^ 2 / (2 * qPochhammerInf (-q) q ^ 2) + 1 / 2) := by
    convert h using 1
    · funext n; rw [hsym]; ring
    · simp only [zTri, zero_mul, Int.zero_ediv, zpow_zero, one_add_one_eq_two, one_mul]
  have h3 := ((hasSum_nat_add_iff' 1).mpr h').div_const 2
  have hN := qPochhammerInf_neg_ne_zero_of_norm_lt hq
  convert h3 using 1
  · funext n
    rw [zTri_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
    field_simp
  · simp only [range_one, sum_singleton, Nat.cast_zero, zTri, zero_mul, Int.zero_ediv, zpow_zero,
      one_add_one_eq_two, one_mul]
    field_simp
    ring

/-- **The Lambert series of `φ(−q)²`** (Jacobi's two-squares formula at `−q`, in product form):
`1 + 4Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}/(1 + qⁿ) = (q; q)∞²/(−q; q)∞²`. -/
theorem one_add_four_mul_tsum_lambert_alt (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    1 + 4 * ∑' n : ℕ, (-1) ^ (n + 1) * q ^ (n + 2).choose 2 / (1 + q ^ (n + 1)) =
      qPochhammerInf q q ^ 2 / qPochhammerInf (-q) q ^ 2 := by
  rw [(hasSum_lambert_alt_nat hq0 hq).tsum_eq]
  ring

end QSeries.AppellLerch
