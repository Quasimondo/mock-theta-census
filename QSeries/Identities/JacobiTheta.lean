module

public import QSeries.Identities.Theta
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# The bilateral theta function `j(t; q)` in formal Laurent series

For `q, t ∈ K⸨X⸩`:

* `jacobiJ q t = Σ_{n∈ℤ} (−1)ⁿ q^{n(n−1)/2} tⁿ` and `jacobiThetaOne q x = j(−x; q) =
  Σ_{n∈ℤ} q^{n(n−1)/2} xⁿ` (`jacobiThetaOne_eq`);
* quasi-periodicity `θ(xq^{−n}) = xⁿq^{−n(n+1)/2}θ(x)` for `n ∈ ℤ` (`jacobiThetaOne_shift`);
* the Jacobi triple product `j(t; q) = (q; q)∞(t; q)∞(q/t; q)∞` for `q ≠ 0` topologically
  nilpotent and `t ≠ 0` (`hasSum_jacobiJ`), from `jacobi_triple_product_hasSum'`.

The exponents `n(n−1)/2`, `n(n+1)/2` on `ℤ` are `zChoose2`, `zTri`. Extracted from
`MockTheta.V90P64` (Lemma P64 of v90).
-/

@[expose] public section

open scoped QTheory LaurentSeries

namespace QSeries.Identities

variable {K : Type*} [Field K]

attribute [local instance] nonarchimedeanRing_of_valued strongNonarchimedeanRing_of_valued

/-- `n(n−1)/2` on `ℤ`. -/
def zChoose2 (n : ℤ) : ℤ := n * (n - 1) / 2

/-- `n(n+1)/2` on `ℤ`. -/
def zTri (n : ℤ) : ℤ := n * (n + 1) / 2

theorem zChoose2_mul_two (n : ℤ) : zChoose2 n * 2 = n * (n - 1) :=
  Int.ediv_mul_cancel (even_iff_two_dvd.mp (Int.even_mul_pred_self n))

theorem zTri_mul_two (n : ℤ) : zTri n * 2 = n * (n + 1) :=
  Int.ediv_mul_cancel (even_iff_two_dvd.mp (Int.even_mul_succ_self n))

theorem zTri_neg_sub_one (n : ℤ) : zTri (-n - 1) = zTri n := by
  have h1 := zTri_mul_two (-n - 1); have h2 := zTri_mul_two n
  have : zTri (-n - 1) * 2 = zTri n * 2 := by rw [h1, h2]; ring
  omega

theorem zChoose2_add_shift (k n : ℤ) :
    zChoose2 (k + n) + -n * (k + n) = zChoose2 k + -zTri n := by
  have h1 := zChoose2_mul_two (k + n); have h2 := zChoose2_mul_two k; have h3 := zTri_mul_two n
  have : (zChoose2 (k + n) + -n * (k + n)) * 2 = (zChoose2 k + -zTri n) * 2 := by
    linear_combination h1 - h2 + h3
  omega

theorem zChoose2_natCast (k : ℕ) : zChoose2 k = (k.choose 2 : ℕ) := by
  have h1 := zChoose2_mul_two k
  have h2 : ((k + 2 * k.choose 2 : ℕ) : ℤ) = ((k ^ 2 : ℕ) : ℤ) := by
    rw [add_two_mul_choose_two]
  push_cast at h2
  have : zChoose2 k * 2 = ((k.choose 2 : ℕ) : ℤ) * 2 := by linear_combination h1 - h2
  omega

theorem zChoose2_neg_natCast (k : ℕ) : zChoose2 (-k) = k + (k.choose 2 : ℕ) := by
  have h1 := zChoose2_mul_two (-k)
  have h2 : ((k + 2 * k.choose 2 : ℕ) : ℤ) = ((k ^ 2 : ℕ) : ℤ) := by
    rw [add_two_mul_choose_two]
  push_cast at h2
  have : zChoose2 (-k) * 2 = (k + ((k.choose 2 : ℕ) : ℤ)) * 2 := by linear_combination h1 - h2
  omega

/-- `j(t; q) = Σ_{n∈ℤ} (−1)ⁿq^{n(n−1)/2}tⁿ`. -/
noncomputable def jacobiJ (q t : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℤ, (-1 : K⸨X⸩) ^ n * q ^ zChoose2 n * t ^ n

/-- `θ(x; q) = j(−x; q)`. -/
noncomputable def jacobiThetaOne (q x : K⸨X⸩) : K⸨X⸩ := jacobiJ q (-x)

theorem jacobiThetaOne_eq (q x : K⸨X⸩) :
    jacobiThetaOne q x = ∑' n : ℤ, q ^ zChoose2 n * x ^ n := by
  refine tsum_congr fun n ↦ ?_
  have h1 : ((-1 : K⸨X⸩) ^ n) * (-1) ^ n = 1 := by rw [← mul_zpow]; norm_num
  rw [neg_eq_neg_one_mul x, mul_zpow]
  linear_combination (q ^ zChoose2 n * x ^ n) * h1

/-- Quasi-periodicity: `θ(xq^{−n}) = xⁿq^{−n(n+1)/2}θ(x)` for `n ∈ ℤ`. -/
theorem jacobiThetaOne_shift {q x : K⸨X⸩} (hq0 : q ≠ 0) (hx : x ≠ 0) (n : ℤ) :
    jacobiThetaOne q (x * q ^ (-n)) = x ^ n * q ^ (-zTri n) * jacobiThetaOne q x := by
  rw [jacobiThetaOne_eq, jacobiThetaOne_eq, ← tsum_mul_left, ← (Equiv.addRight n).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.coe_addRight]
  rw [mul_zpow, ← zpow_mul, zpow_add₀ hx]
  calc _ = x ^ k * x ^ n * (q ^ zChoose2 (k + n) * q ^ (-n * (k + n))) := by ring
    _ = _ := by rw [← zpow_add₀ hq0, zChoose2_add_shift, zpow_add₀ hq0]; ring

/-- The Jacobi triple product: `j(t; q) = (q; q)∞(t; q)∞(q/t; q)∞` for `t ≠ 0`. -/
theorem hasSum_jacobiJ {q t : K⸨X⸩} (hq0 : q ≠ 0) (hq : IsTopologicallyNilpotent q)
    (ht : t ≠ 0) : HasSum (fun n : ℤ ↦ (-1 : K⸨X⸩) ^ n * q ^ zChoose2 n * t ^ n)
      ((q; q)_∞ * (t; q)_∞ * (q / t; q)_∞) := by
  have h := jacobi_triple_product_hasSum' hq (show t * (q / t) = q by field_simp)
  convert h using 1
  funext n
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp only [abPow_nat, Int.natAbs_natCast, zpow_natCast, zChoose2_natCast]
    rw [neg_pow t]; ring
  · simp only [abPow_neg_nat, Int.natAbs_neg, Int.natAbs_natCast, zChoose2_neg_natCast, zpow_neg,
      zpow_natCast]
    have h1 : ((-1 : K⸨X⸩) ^ k)⁻¹ = (-1) ^ k := by
      rw [← inv_pow, inv_neg, inv_one]
    rw [neg_pow (q / t), div_pow, h1, zpow_add₀ hq0, zpow_natCast, zpow_natCast]
    field_simp

end QSeries.Identities
