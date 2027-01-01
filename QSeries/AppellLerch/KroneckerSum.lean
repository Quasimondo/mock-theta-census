module

public import QSeries.AppellLerch.ZChange
public import QSeries.AppellLerch.WeierstrassP
public import QSeries.Analytic.DilationVanish
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# Kronecker's formula for the bilateral Lambert-type series

For `q, x, y ∈ ℂ` with `0 < |q| < |x| < 1` and `y ∉ q^ℤ`, `y ≠ 0`:

`Σ_{r∈ℤ} xʳ/(1 − yqʳ) = (q; q)∞³·j(xy; q)/(j(x; q)·j(y; q))`  (`hasSum_kronecker`),

with `j(z; q) = (z; q)∞(q/z; q)∞(q; q)∞` (`jTheta`); the series converges absolutely
(`summable_norm_kronTerm`).

## Proof

`K̂(y) = Σ_r xʳ·j(y)/(1 − q^r y)` (`kronHat`, with the entire functions `jDiv q r` of
`QSeries.AppellLerch.ZChange`) is holomorphic on `ℂ ∖ {0}`, is `j(y)` times the series off
`q^ℤ`, and satisfies `K̂(qy) = −K̂(y)/(xy)`, `K̂(1) = (q; q)∞³`. So
`D(y) = K̂(y) − (q; q)∞³·j(xy)/j(x)` satisfies `D(qy) = −D(y)/(xy)` and vanishes at `1`, hence on
`q^ℤ`; `D = j(y)·g(y)` with `g` holomorphic on `ℂ ∖ {0}` and `x·g(qy) = g(y)`. Since
`|q| < |x| < 1`, `g = 0` (`QSeries.Analytic.eq_zero_of_mul_dilation_eq`).
-/

@[expose] public section

namespace QSeries.AppellLerch

open Filter Topology Finset Set QSeries.Identities QSeries.Analytic

variable {q x : ℂ}

/-- `K̂(y) = Σ_r xʳ·j(y)/(1 − q^r y)`: Kronecker's series times `j(y; q)`. Holomorphic in
`y ≠ 0` for `|q| < |x| < 1`. -/
noncomputable def kronHat (q x y : ℂ) : ℂ := ∑' r : ℤ, x ^ r * jDiv q r y

/-- `x ∉ q^ℤ` for `|q| < |x| < 1`. -/
theorem ne_zpow_of_norm_lt (hq0 : q ≠ 0) (hqx : ‖q‖ < ‖x‖) (hx : ‖x‖ < 1) (k : ℤ) :
    x ≠ q ^ k := fun h ↦ by
  have hr := norm_pos_iff.mpr hq0
  have hq : ‖q‖ < 1 := hqx.trans hx
  have hn : ‖x‖ = ‖q‖ ^ k := by rw [← norm_zpow, ← h]
  rcases le_or_gt k 0 with hk | hk
  · linarith [one_le_zpow_of_nonpos₀ hr hq.le hk]
  · have := zpow_le_zpow_right_of_le_one₀ hr hq.le (show (1 : ℤ) ≤ k by omega)
    rw [zpow_one] at this
    linarith

/-- The weights `|x|ʳ·|q|^{max(−r, 0)}` are summable over `ℤ` for `|q| < |x| < 1`. -/
theorem summable_kronWeight (hq0 : q ≠ 0) (hqx : ‖q‖ < ‖x‖) (hx : ‖x‖ < 1) :
    Summable fun r : ℤ ↦ ‖x‖ ^ r * ‖q‖ ^ (-r).toNat := by
  have hr := norm_pos_iff.mpr hq0
  have hxn : 0 < ‖x‖ := hr.trans hqx
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · refine (summable_geometric_of_lt_one (norm_nonneg x) hx).congr fun n ↦ ?_
    rw [zpow_natCast, show (-(n : ℤ)).toNat = 0 by omega, pow_zero, mul_one]
  · have h : ‖q‖ / ‖x‖ < 1 := (div_lt_one hxn).mpr hqx
    refine ((summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (by positivity) h)).congr fun n ↦ ?_
    rw [show (-(-((n : ℤ) + 1))).toNat = n + 1 by omega, zpow_neg,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, div_pow]
    ring

/-- The bound of the terms of `K̂` on `a ≤ |y| ≤ b`. -/
theorem norm_kronHatTerm_le (hq : ‖q‖ < 1) {a b : ℝ} (ha : 0 < a) {y : ℂ} (h1 : a ≤ ‖y‖)
    (h2 : ‖y‖ ≤ b) (r : ℤ) :
    ‖x ^ r * jDiv q r y‖ ≤ ‖x‖ ^ r * ‖q‖ ^ (-r).toNat *
      ((1 + 1 / a) * Real.exp (b / (1 - ‖q‖)) ^ 2 * Real.exp (‖q‖ / a / (1 - ‖q‖)) ^ 2 *
        ‖qPochhammerInf q q‖) := by
  rw [norm_mul, norm_zpow]
  calc ‖x‖ ^ r * ‖jDiv q r y‖ ≤ ‖x‖ ^ r * ((1 + 1 / a) * Real.exp (b / (1 - ‖q‖)) ^ 2 *
        Real.exp (‖q‖ / a / (1 - ‖q‖)) ^ 2 * ‖qPochhammerInf q q‖ * ‖q‖ ^ (-r).toNat) :=
      mul_le_mul_of_nonneg_left (norm_jDiv_le_pow hq ha h1 h2 r)
        (zpow_nonneg (norm_nonneg x) r)
    _ = _ := by ring

/-- The series of `K̂(y)` converges absolutely for `y ≠ 0`. -/
theorem summable_norm_kronHat (hq0 : q ≠ 0) (hqx : ‖q‖ < ‖x‖) (hx : ‖x‖ < 1) {y : ℂ}
    (hy : y ≠ 0) : Summable fun r : ℤ ↦ ‖x ^ r * jDiv q r y‖ :=
  ((summable_kronWeight hq0 hqx hx).mul_right _).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun r ↦ norm_kronHatTerm_le (hqx.trans hx) (norm_pos_iff.mpr hy) le_rfl le_rfl r

/-- `K̂` is holomorphic on `ℂ ∖ {0}`. -/
theorem differentiableOn_kronHat (hq0 : q ≠ 0) (hqx : ‖q‖ < ‖x‖) (hx : ‖x‖ < 1) :
    DifferentiableOn ℂ (kronHat q x) {0}ᶜ := by
  have hq : ‖q‖ < 1 := hqx.trans hx
  intro u0 hu0
  have hu0' : 0 < ‖u0‖ := norm_pos_iff.mpr hu0
  set U : Set ℂ := {u | ‖u0‖ / 2 < ‖u‖ ∧ ‖u‖ < 2 * ‖u0‖} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hUsub : U ⊆ {0}ᶜ := fun u hu h0 ↦ by
    rw [mem_singleton_iff] at h0
    subst h0
    have := hu.1
    rw [norm_zero] at this
    linarith
  have hd := Complex.differentiableOn_tsum_of_summable_norm (U := U)
    (F := fun (r : ℤ) (u : ℂ) ↦ x ^ r * jDiv q r u)
    ((summable_kronWeight hq0 hqx hx).mul_right _)
    (fun r ↦ (differentiableOn_const _).mul ((differentiableOn_jDiv hq r).mono hUsub)) hUo
    (fun r u hu ↦ norm_kronHatTerm_le (a := ‖u0‖ / 2) (b := 2 * ‖u0‖) hq (by positivity)
      hu.1.le hu.2.le r)
  have hmem : u0 ∈ U := ⟨by linarith, by linarith⟩
  exact ((hd.differentiableAt (hUo.mem_nhds hmem)).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ rfl)).differentiableWithinAt

/-- `Σ_r xʳ/(1 − yqʳ) = K̂(y)/j(y; q)` for `y ∉ q^ℤ`. -/
theorem hasSum_kronTerm (hq0 : q ≠ 0) (hqx : ‖q‖ < ‖x‖) (hx : ‖x‖ < 1) {y : ℂ} (hy0 : y ≠ 0)
    (hy : ∀ k : ℤ, y ≠ q ^ k) :
    HasSum (fun r : ℤ ↦ x ^ r / (1 - y * q ^ r)) (kronHat q x y / jTheta q y) := by
  have hq : ‖q‖ < 1 := hqx.trans hx
  have hj := jTheta_ne_zero hq0 hq hy0 hy
  refine ((summable_norm_kronHat hq0 hqx hx hy0).of_norm.hasSum.div_const
    (jTheta q y)).congr_fun fun r ↦ ?_
  have h1 := one_sub_mul_jDiv hq0 hq r hy0
  have h2 : jDiv q r y ≠ 0 := fun h ↦ hj (by rw [← h1, h, mul_zero])
  rw [← h1, mul_comm y, mul_div_mul_right _ _ h2]

/-- Kronecker's series converges absolutely for `y ∉ q^ℤ`. -/
theorem summable_norm_kronTerm (hq0 : q ≠ 0) (hqx : ‖q‖ < ‖x‖) (hx : ‖x‖ < 1) {y : ℂ}
    (hy0 : y ≠ 0) (hy : ∀ k : ℤ, y ≠ q ^ k) :
    Summable fun r : ℤ ↦ ‖x ^ r / (1 - y * q ^ r)‖ := by
  have hq : ‖q‖ < 1 := hqx.trans hx
  have hj := jTheta_ne_zero hq0 hq hy0 hy
  refine ((summable_norm_kronHat hq0 hqx hx hy0).div_const ‖jTheta q y‖).congr fun r ↦ ?_
  have h1 := one_sub_mul_jDiv hq0 hq r hy0
  have h2 : jDiv q r y ≠ 0 := fun h ↦ hj (by rw [← h1, h, mul_zero])
  rw [← norm_div, ← h1, mul_comm y, mul_div_mul_right _ _ h2]

/-- `K̂(1) = (q; q)∞³`. -/
theorem kronHat_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (x : ℂ) :
    kronHat q x 1 = qPochhammerInf q q ^ 3 := by
  rw [kronHat, tsum_eq_single 0 fun r hr ↦ by rw [jDiv_one_of_ne hq0 hq hr, mul_zero],
    zpow_zero, one_mul, jDiv_zero_one]

/-- `j(qy)/(1 − q^r·qy) = −[j(y)/(1 − q^{r+1}y)]/y`. -/
theorem jDiv_mul_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (r : ℤ) {y : ℂ} (hy : y ≠ 0) :
    jDiv q r (q * y) = -(jDiv q (r + 1) y / y) := by
  have hc : ∀ m : ℤ, ContinuousOn (jDiv q m) {0}ᶜ := fun m ↦
    (differentiableOn_jDiv hq m).continuousOn
  refine eq_of_eq_off_countable (countable_zpow q) (f := fun y ↦ jDiv q r (q * y))
    (g := fun y ↦ -(jDiv q (r + 1) y / y)) ?_ ?_ ?_ hy
  · exact (hc r).comp (continuous_const.mul continuous_id).continuousOn
      fun v hv ↦ mul_ne_zero hq0 hv
  · exact ((hc (r + 1)).div continuousOn_id fun v hv ↦ hv).neg
  · intro v hv hvS
    have hvS' : ∀ k : ℤ, v ≠ q ^ k := fun k hk ↦ hvS ⟨k, hk⟩
    have hj := jTheta_ne_zero hq0 hq hv hvS'
    have h1 := one_sub_mul_jDiv hq0 hq r (mul_ne_zero hq0 hv)
    have h2 := one_sub_mul_jDiv hq0 hq (r + 1) hv
    rw [jTheta_mul_q hq0 hq hv] at h1
    have e : q ^ (r + 1) * v = q ^ r * (q * v) := by rw [zpow_add_one₀ hq0]; ring
    rw [e] at h2
    have h3 : 1 - q ^ r * (q * v) ≠ 0 := fun h ↦ hj (by rw [← h2, h, zero_mul])
    change jDiv q r (q * v) = -(jDiv q (r + 1) v / v)
    have h4 : (1 - q ^ r * (q * v)) * (jDiv q r (q * v) + jDiv q (r + 1) v / v) = 0 := by
      rw [mul_add, h1, ← h2]
      ring
    linear_combination (mul_eq_zero.mp h4).resolve_left h3

/-- `K̂(qy) = −K̂(y)/(xy)`. -/
theorem kronHat_mul_q (hq0 : q ≠ 0) (hqx : ‖q‖ < ‖x‖) (hx : ‖x‖ < 1) {y : ℂ} (hy : y ≠ 0) :
    kronHat q x (q * y) = -(kronHat q x y / (x * y)) := by
  have hq : ‖q‖ < 1 := hqx.trans hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hq0).trans hqx)
  rw [kronHat, kronHat, ← (Equiv.addRight (1 : ℤ)).tsum_eq (fun r ↦ x ^ r * jDiv q r y),
    ← tsum_div_const, ← tsum_neg]
  refine tsum_congr fun r ↦ ?_
  simp only [Equiv.coe_addRight]
  rw [jDiv_mul_q hq0 hq r hy, zpow_add_one₀ hx0]
  field_simp

/-- `K̂(y) = (q; q)∞³·j(xy; q)/j(x; q)` for `y ≠ 0`. -/
theorem kronHat_eq (hq0 : q ≠ 0) (hqx : ‖q‖ < ‖x‖) (hx : ‖x‖ < 1) {y : ℂ} (hy : y ≠ 0) :
    kronHat q x y = qPochhammerInf q q ^ 3 * jTheta q (x * y) / jTheta q x := by
  have hq : ‖q‖ < 1 := hqx.trans hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hq0).trans hqx)
  have hjx := jTheta_ne_zero hq0 hq hx0 (ne_zpow_of_norm_lt hq0 hqx hx)
  set D : ℂ → ℂ := fun y ↦
    kronHat q x y - qPochhammerInf q q ^ 3 * jTheta q (x * y) / jTheta q x with hD
  have hDd : DifferentiableOn ℂ D {0}ᶜ :=
    (differentiableOn_kronHat hq0 hqx hx).sub
      (((differentiableOn_const _).mul (differentiableOn_jTheta_mul hq hx0)).div_const _)
  have hDq : ∀ y : ℂ, y ≠ 0 → D (q * y) = -(x * y)⁻¹ * D y := fun y hy ↦ by
    simp only [hD]
    rw [kronHat_mul_q hq0 hqx hx hy, show x * (q * y) = q * (x * y) by ring,
      jTheta_mul_q hq0 hq (mul_ne_zero hx0 hy)]
    field_simp
    ring
  have hD1 : D 1 = 0 := by
    simp only [hD]
    rw [kronHat_one hq0 hq, mul_one, mul_div_cancel_right₀ _ hjx, sub_self]
  obtain ⟨g, hgd, hg⟩ := exists_eq_jTheta_mul hq0 hq hDd one_ne_zero fun k ↦ by
    have := zero_of_zpow_mul hq0 (f := D) (c := fun y ↦ -(x * y)⁻¹)
      (fun y hy ↦ neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hx0 hy))) hDq k one_ne_zero hD1
    rwa [mul_one, ← div_one (q ^ k)] at this
  have hgc := hgd.continuousOn
  have hgq : ∀ v : ℂ, v ≠ 0 → x * g (q * v) = g v := fun v hv ↦ by
    refine eq_of_eq_off_countable (countable_zpow q) (f := fun v ↦ x * g (q * v)) (g := g)
      (continuousOn_const.mul (hgc.comp (continuous_const.mul continuous_id).continuousOn
        fun v hv ↦ mul_ne_zero hq0 hv)) hgc (fun v hv hvS ↦ ?_) hv
    have hvS' : ∀ k : ℤ, v ≠ q ^ k := fun k hk ↦ hvS ⟨k, hk⟩
    have hj := jTheta_ne_zero hq0 hq hv hvS'
    have e := hg (q * v) (mul_ne_zero hq0 hv)
    rw [hDq v hv, hg v hv, one_mul, one_mul, jTheta_mul_q hq0 hq hv] at e
    change x * g (q * v) = g v
    have h3 : jTheta q v * (x * g (q * v) - g v) = 0 := by
      have e1 : x * v * (-(x * v)⁻¹ * (jTheta q v * g v)) = -(jTheta q v * g v) := by
        field_simp
      have e2 : x * v * (-(jTheta q v / v) * g (q * v)) = -(x * jTheta q v * g (q * v)) := by
        field_simp
      have e3 := congrArg (fun t ↦ x * v * t) e
      simp only [e1, e2] at e3
      linear_combination e3
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hj)
  have hg0 := eq_zero_of_mul_dilation_eq hq0 hqx hx hgd hgq
  have h := hg y hy
  rw [hg0 y hy, mul_zero] at h
  exact sub_eq_zero.mp h

/-- **Kronecker's formula**: for `0 < |q| < |x| < 1` and `y ∉ q^ℤ`,
`Σ_{r∈ℤ} xʳ/(1 − yqʳ) = (q; q)∞³·j(xy; q)/(j(x; q)·j(y; q))`. -/
theorem hasSum_kronecker (hq0 : q ≠ 0) (hqx : ‖q‖ < ‖x‖) (hx : ‖x‖ < 1) {y : ℂ} (hy0 : y ≠ 0)
    (hy : ∀ k : ℤ, y ≠ q ^ k) :
    HasSum (fun r : ℤ ↦ x ^ r / (1 - y * q ^ r))
      (qPochhammerInf q q ^ 3 * jTheta q (x * y) / (jTheta q x * jTheta q y)) := by
  have h := hasSum_kronTerm hq0 hqx hx hy0 hy
  rwa [kronHat_eq hq0 hqx hx hy0, div_div] at h

end QSeries.AppellLerch
