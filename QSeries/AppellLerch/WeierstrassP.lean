module

public import QSeries.AppellLerch.ZChange
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# The Weierstrass-type function `P(ζ; q)` and the Appell–Lerch sum at `x = 1`

For `q ∈ ℂ`, `0 < |q| < 1`:

`P(ζ; q) = −Σ_{k∈ℤ} ζqᵏ/(1 − ζqᵏ)² = −Σ_{k≥0} ζqᵏ/(1 − ζqᵏ)² − Σ_{k≥1} (qᵏ/ζ)/(1 − qᵏ/ζ)²`

(`weierP`, `weierP_eq_nat`), which is `(ζ∂_ζ)² log j(ζ; q)`: a `q`-periodic even function
(`weierP_mul_q`, `weierP_inv`) with double poles on `q^ℤ` (up to the factor `(2πi)²` and an
additive constant it is `−℘`). The classical formula `℘(u) − ℘(v) = −σ(u+v)σ(u−v)/(σ(u)²σ(v)²)`
reads

`P(ζ) − P(z₀) = z₀·(q; q)∞⁶·j(ζ/z₀)·j(z₀ζ)/(j(z₀)²·j(ζ)²)`  (`weierP_sub`),

and with the change of `z` in the Appell–Lerch sum (`appellLerch_one_sub`)

`m(1, q, z₁) − m(1, q, z₀) = [P(z₁) − P(z₀)]/(q; q)∞³`  (`appellLerch_one_sub_eq_weierP`).

The proof of `weierP_sub` is the elliptic-function argument: `P̂ = P·j²` (`weierPHat`) is
holomorphic on `ℂ ∖ {0}`; `W(ζ) = P̂(ζ) − P(z₀)j(ζ)² − z₀(q)∞⁶j(ζ/z₀)j(z₀ζ)/j(z₀)²` satisfies
`W(qζ) = W(ζ)/ζ²`, `W(1/ζ) = W(ζ)/ζ²` and `W(1) = 0`, so `W/j` vanishes on `q^ℤ` too (it is
odd under `ζ ↦ 1/ζ` up to the factor `−1/ζ`), `W/j²` is holomorphic and `q`-periodic, hence
constant, and it vanishes at `z₀`.
-/

@[expose] public section

namespace QSeries.AppellLerch

open Filter Topology Finset Set QSeries.Identities QSeries.Analytic

variable {q : ℂ}

/-- The term `w/(1 − w)²` at `w = ζqᵏ`. -/
noncomputable def wpTerm (q ζ : ℂ) (k : ℤ) : ℂ := ζ * q ^ k / (1 - ζ * q ^ k) ^ 2

/-- `P(ζ; q) = −Σ_{k∈ℤ} ζqᵏ/(1 − ζqᵏ)²`. -/
noncomputable def weierP (q ζ : ℂ) : ℂ := -∑' k : ℤ, wpTerm q ζ k

/-- `P̂(ζ) = P(ζ; q)·j(ζ; q)²`, holomorphic on `ℂ ∖ {0}`. -/
noncomputable def weierPHat (q ζ : ℂ) : ℂ := -∑' k : ℤ, ζ * q ^ k * jDiv q k ζ ^ 2

/-- `Σ_{k∈ℤ} ρ^{|k|}` converges for `0 ≤ ρ < 1`. -/
theorem summable_pow_natAbs {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    Summable fun k : ℤ ↦ ρ ^ k.natAbs := by
  have hg := summable_geometric_of_lt_one hρ0 hρ
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · simpa using hg
  · refine (hg.mul_left ρ).congr fun n ↦ ?_
    rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ, mul_comm]

/-- `ρᵏ·ρ^{2·max(−k, 0)} = ρ^{|k|}`. -/
theorem zpow_mul_pow_toNat {ρ : ℝ} (hρ : 0 < ρ) (k : ℤ) :
    ρ ^ k * ρ ^ (2 * (-k).toNat) = ρ ^ k.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simp
  · rw [neg_neg, Int.toNat_natCast, Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast,
      two_mul, pow_add]
    have := pow_pos hρ n
    field_simp

/-- The constant in the bound of the terms of `P̂` on `a ≤ |ζ| ≤ b`. -/
noncomputable def wpBound (q : ℂ) (a b : ℝ) : ℝ :=
  b * ((1 + 1 / a) * Real.exp (b / (1 - ‖q‖)) ^ 2 *
    Real.exp (‖q‖ / a / (1 - ‖q‖)) ^ 2 * ‖qPochhammerInf q q‖) ^ 2

/-- A bound for the terms of `P̂` on `a ≤ |ζ| ≤ b`. -/
theorem norm_wpHatTerm_le (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a b : ℝ} (ha : 0 < a) {ζ : ℂ}
    (h1 : a ≤ ‖ζ‖) (h2 : ‖ζ‖ ≤ b) (k : ℤ) :
    ‖ζ * q ^ k * jDiv q k ζ ^ 2‖ ≤ wpBound q a b * ‖q‖ ^ k.natAbs := by
  have hr := norm_pos_iff.mpr hq0
  have h := norm_jDiv_le_pow hq ha h1 h2 k
  set C := (1 + 1 / a) * Real.exp (b / (1 - ‖q‖)) ^ 2 *
    Real.exp (‖q‖ / a / (1 - ‖q‖)) ^ 2 * ‖qPochhammerInf q q‖ with hC
  have hC0 : 0 ≤ C := by positivity
  have hb : 0 ≤ b * ‖q‖ ^ k := mul_nonneg ((norm_nonneg ζ).trans h2) (zpow_nonneg hr.le k)
  rw [norm_mul, norm_mul, norm_pow, norm_zpow, wpBound, ← hC, ← zpow_mul_pow_toNat hr k]
  calc ‖ζ‖ * ‖q‖ ^ k * ‖jDiv q k ζ‖ ^ 2 ≤ b * ‖q‖ ^ k * (C * ‖q‖ ^ (-k).toNat) ^ 2 := by
        gcongr
    _ = _ := by rw [pow_mul']; ring

/-- `P̂` is holomorphic on `ℂ ∖ {0}`. -/
theorem differentiableOn_weierPHat (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (weierPHat q) {0}ᶜ := by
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
  have hsum : Summable fun k : ℤ ↦ wpBound q (‖u0‖ / 2) (2 * ‖u0‖) * ‖q‖ ^ k.natAbs :=
    (summable_pow_natAbs (norm_nonneg q) hq).mul_left _
  have hd := Complex.differentiableOn_tsum_of_summable_norm (U := U)
    (F := fun (k : ℤ) (u : ℂ) ↦ u * q ^ k * jDiv q k u ^ 2) hsum
    (fun k ↦ ((differentiableOn_id.mul_const _).mul
      (((differentiableOn_jDiv hq k).mono hUsub).pow 2))) hUo
    (fun k u hu ↦ norm_wpHatTerm_le hq0 hq (by positivity) hu.1.le hu.2.le k)
  have hmem : u0 ∈ U := ⟨by linarith, by linarith⟩
  have := (hd.differentiableAt (hUo.mem_nhds hmem)).neg
  exact (this.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ rfl)).differentiableWithinAt

/-- `1 − qᵏζ ≠ 0` for `ζ ∉ q^ℤ`. -/
theorem one_sub_mul_zpow_ne_zero {ζ : ℂ} (hζ : ∀ k : ℤ, ζ ≠ q ^ k) (k : ℤ) :
    1 - q ^ k * ζ ≠ 0 := fun h ↦ by
  refine hζ (-k) ?_
  rw [zpow_neg]
  exact eq_inv_of_mul_eq_one_right (by linear_combination -h)

/-- The terms of `P̂` are those of `P` times `j(ζ)²`. -/
theorem wpHatTerm_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζ : ∀ k : ℤ, ζ ≠ q ^ k) (k : ℤ) :
    ζ * q ^ k * jDiv q k ζ ^ 2 = wpTerm q ζ k * jTheta q ζ ^ 2 := by
  have h1 : (1 - ζ * q ^ k) * jDiv q k ζ = jTheta q ζ := by
    rw [mul_comm ζ]; exact one_sub_mul_jDiv hq0 hq k hζ0
  have h2 : 1 - ζ * q ^ k ≠ 0 := by
    rw [mul_comm ζ]; exact one_sub_mul_zpow_ne_zero hζ k
  rw [wpTerm, ← h1, mul_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 h2)]
  ring

/-- The series of `P` converges absolutely for `ζ ∉ q^ℤ`. -/
theorem summable_wpTerm (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζ : ∀ k : ℤ, ζ ≠ q ^ k) : Summable (wpTerm q ζ) := by
  have hj := jTheta_ne_zero hq0 hq hζ0 hζ
  have hζn := norm_pos_iff.mpr hζ0
  have hs : Summable fun k : ℤ ↦ ζ * q ^ k * jDiv q k ζ ^ 2 :=
    Summable.of_norm_bounded
      ((summable_pow_natAbs (norm_nonneg q) hq).mul_left (wpBound q ‖ζ‖ ‖ζ‖))
      (norm_wpHatTerm_le hq0 hq hζn le_rfl le_rfl)
  refine (hs.div_const (jTheta q ζ ^ 2)).congr fun k ↦ ?_
  rw [wpHatTerm_eq hq0 hq hζ0 hζ, mul_div_cancel_right₀ _ (pow_ne_zero 2 hj)]

/-- `P̂ = P·j²` off `q^ℤ`. -/
theorem weierPHat_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζ : ∀ k : ℤ, ζ ≠ q ^ k) : weierPHat q ζ = weierP q ζ * jTheta q ζ ^ 2 := by
  rw [weierPHat, weierP, neg_mul, ← tsum_mul_right]
  congr 1
  exact tsum_congr fun k ↦ wpHatTerm_eq hq0 hq hζ0 hζ k

/-- `P(qζ) = P(ζ)`. -/
theorem weierP_mul_q (hq0 : q ≠ 0) (ζ : ℂ) : weierP q (q * ζ) = weierP q ζ := by
  rw [weierP, weierP, ← (Equiv.addRight (1 : ℤ)).tsum_eq (wpTerm q ζ)]
  congr 1
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.coe_addRight, wpTerm, zpow_add_one₀ hq0]
  rw [show q * ζ * q ^ k = ζ * (q ^ k * q) by ring]

/-- `P(1/ζ) = P(ζ)`. -/
theorem weierP_inv (hq0 : q ≠ 0) {ζ : ℂ} (hζ0 : ζ ≠ 0) : weierP q ζ⁻¹ = weierP q ζ := by
  rw [weierP, weierP, ← (Equiv.neg ℤ).tsum_eq (wpTerm q ζ⁻¹)]
  congr 1
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply, wpTerm, zpow_neg]
  set w := ζ * q ^ k with hw
  have hw0 : w ≠ 0 := mul_ne_zero hζ0 (zpow_ne_zero _ hq0)
  have e : ζ⁻¹ * (q ^ k)⁻¹ = w⁻¹ := by rw [hw, mul_inv]
  have h : 1 - w⁻¹ = -(1 - w) / w := by
    rw [neg_div, sub_div, div_self hw0, one_div]; ring
  rw [e, h, div_pow, neg_sq, div_div_eq_mul_div, show w⁻¹ * w ^ 2 = w by field_simp]

/-- The form of `P` with two sums over `ℕ`:
`P(ζ) = −Σ_{k≥0} ζqᵏ/(1 − ζqᵏ)² − Σ_{k≥1} (qᵏ/ζ)/(1 − qᵏ/ζ)²`. -/
theorem weierP_eq_nat (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζ : ∀ k : ℤ, ζ ≠ q ^ k) :
    weierP q ζ = -(∑' k : ℕ, ζ * q ^ k / (1 - ζ * q ^ k) ^ 2) -
      ∑' k : ℕ, q ^ (k + 1) / ζ / (1 - q ^ (k + 1) / ζ) ^ 2 := by
  have hs := summable_wpTerm hq0 hq hζ0 hζ
  have h1 : Summable fun n : ℕ ↦ wpTerm q ζ n :=
    hs.comp_injective Nat.cast_injective
  have h2 : Summable fun n : ℕ ↦ wpTerm q ζ (-((n : ℤ) + 1)) :=
    hs.comp_injective fun a b h ↦ by simpa using h
  have e1 : ∑' n : ℕ, wpTerm q ζ n = ∑' k : ℕ, ζ * q ^ k / (1 - ζ * q ^ k) ^ 2 :=
    tsum_congr fun n ↦ by rw [wpTerm, zpow_natCast]
  have e2 : ∑' n : ℕ, wpTerm q ζ (-((n : ℤ) + 1)) =
      ∑' k : ℕ, q ^ (k + 1) / ζ / (1 - q ^ (k + 1) / ζ) ^ 2 := by
    refine tsum_congr fun n ↦ ?_
    have hqn : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq0
    set w := q ^ (n + 1) / ζ with hw
    have hw0 : w ≠ 0 := div_ne_zero hqn hζ0
    have e : ζ * q ^ (-((n : ℤ) + 1)) = w⁻¹ := by
      rw [hw, inv_div, div_eq_mul_inv, zpow_neg,
        show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have h : 1 - w⁻¹ = -(1 - w) / w := by
      rw [neg_div, sub_div, div_self hw0, one_div]; ring
    rw [wpTerm, e, h, div_pow, neg_sq, div_div_eq_mul_div, show w⁻¹ * w ^ 2 = w by field_simp]
  rw [weierP, tsum_of_nat_of_neg_add_one h1 h2, e1, e2]
  ring

/-- `P̂(1) = −(q; q)∞⁶`. -/
theorem weierPHat_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    weierPHat q 1 = -qPochhammerInf q q ^ 6 := by
  rw [weierPHat, tsum_eq_single 0 fun k hk ↦ by
    rw [jDiv_one_of_ne hq0 hq hk]; ring]
  rw [jDiv_zero_one]; simp; ring

/-- `P̂` is continuous on `ℂ ∖ {0}`. -/
theorem continuousOn_weierPHat (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ContinuousOn (weierPHat q) {0}ᶜ := (differentiableOn_weierPHat hq0 hq).continuousOn

/-- `P̂(qζ) = P̂(ζ)/ζ²`. -/
theorem weierPHat_mul_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {ζ : ℂ} (hζ : ζ ≠ 0) :
    weierPHat q (q * ζ) = weierPHat q ζ / ζ ^ 2 := by
  have hc := continuousOn_weierPHat hq0 hq
  refine eq_of_eq_off_countable (countable_zpow q) (f := fun u ↦ weierPHat q (q * u))
    (g := fun u ↦ weierPHat q u / u ^ 2) ?_ ?_ ?_ hζ
  · exact hc.comp (continuous_const.mul continuous_id).continuousOn fun v hv ↦ mul_ne_zero hq0 hv
  · exact hc.div (continuous_pow 2).continuousOn fun v hv ↦ pow_ne_zero 2 hv
  · intro v hv hvS
    have hvS' : ∀ k : ℤ, v ≠ q ^ k := fun k hk ↦ hvS ⟨k, hk⟩
    have hqv : ∀ k : ℤ, q * v ≠ q ^ k := fun k hk ↦ hvS' (k - 1) (by
      rw [zpow_sub_one₀ hq0, ← hk]; field_simp)
    change weierPHat q (q * v) = weierPHat q v / v ^ 2
    rw [weierPHat_eq hq0 hq (mul_ne_zero hq0 hv) hqv, weierPHat_eq hq0 hq hv hvS',
      weierP_mul_q hq0, jTheta_mul_q hq0 hq hv]
    field_simp

/-- `P̂(1/ζ) = P̂(ζ)/ζ²`. -/
theorem weierPHat_inv (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {ζ : ℂ} (hζ : ζ ≠ 0) :
    weierPHat q ζ⁻¹ = weierPHat q ζ / ζ ^ 2 := by
  have hc := continuousOn_weierPHat hq0 hq
  refine eq_of_eq_off_countable (countable_zpow q) (f := fun u ↦ weierPHat q u⁻¹)
    (g := fun u ↦ weierPHat q u / u ^ 2) ?_ ?_ ?_ hζ
  · exact hc.comp continuousOn_inv₀ fun v hv ↦ inv_ne_zero hv
  · exact hc.div (continuous_pow 2).continuousOn fun v hv ↦ pow_ne_zero 2 hv
  · intro v hv hvS
    have hvS' : ∀ k : ℤ, v ≠ q ^ k := fun k hk ↦ hvS ⟨k, hk⟩
    have hiv : ∀ k : ℤ, v⁻¹ ≠ q ^ k := fun k hk ↦ hvS' (-k) (by rw [zpow_neg, ← hk, inv_inv])
    change weierPHat q v⁻¹ = weierPHat q v / v ^ 2
    rw [weierPHat_eq hq0 hq (inv_ne_zero hv) hiv, weierPHat_eq hq0 hq hv hvS',
      weierP_inv hq0 hv, jTheta_inv hq hv]
    field_simp

/-! ### The difference `P(ζ) − P(z₀)` -/

/-- The function `W` of the proof of `weierP_sub`. -/
noncomputable def wpW (q z₀ ζ : ℂ) : ℂ :=
  weierPHat q ζ - weierP q z₀ * jTheta q ζ ^ 2 -
    z₀ * qPochhammerInf q q ^ 6 / jTheta q z₀ ^ 2 * (jTheta q (ζ / z₀) * jTheta q (z₀ * ζ))

section wp

variable {z₀ : ℂ}

/-- `W` is holomorphic on `ℂ ∖ {0}`. -/
theorem differentiableOn_wpW (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (h0 : z₀ ≠ 0) :
    DifferentiableOn ℂ (wpW q z₀) {0}ᶜ := by
  have hj := differentiableOn_jTheta hq
  have h1 : DifferentiableOn ℂ (fun ζ : ℂ ↦ jTheta q (ζ / z₀)) {0}ᶜ :=
    hj.comp (differentiable_id.div_const _).differentiableOn fun x hx ↦ div_ne_zero hx h0
  have h2 : DifferentiableOn ℂ (fun ζ : ℂ ↦ jTheta q (z₀ * ζ)) {0}ᶜ :=
    differentiableOn_jTheta_mul hq h0
  exact ((differentiableOn_weierPHat hq0 hq).sub ((differentiableOn_const _).mul (hj.pow 2))).sub
    ((differentiableOn_const _).mul (h1.mul h2))

/-- `W(qζ) = W(ζ)/ζ²`. -/
theorem wpW_mul_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (h0 : z₀ ≠ 0) {ζ : ℂ} (hζ : ζ ≠ 0) :
    wpW q z₀ (q * ζ) = wpW q z₀ ζ / ζ ^ 2 := by
  rw [wpW, wpW, weierPHat_mul_q hq0 hq hζ, jTheta_mul_q hq0 hq hζ,
    show q * ζ / z₀ = q * (ζ / z₀) by ring,
    jTheta_mul_q hq0 hq (div_ne_zero hζ h0), mul_left_comm z₀ q ζ,
    jTheta_mul_q hq0 hq (mul_ne_zero h0 hζ)]
  field_simp

/-- `W(1/ζ) = W(ζ)/ζ²`. -/
theorem wpW_inv (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (h0 : z₀ ≠ 0) {ζ : ℂ} (hζ : ζ ≠ 0) :
    wpW q z₀ ζ⁻¹ = wpW q z₀ ζ / ζ ^ 2 := by
  have e1 : jTheta q (ζ⁻¹ / z₀) = -(jTheta q (z₀ * ζ) / (z₀ * ζ)) := by
    rw [← jTheta_inv hq (mul_ne_zero h0 hζ)]; congr 1; field_simp
  have e2 : jTheta q (z₀ * ζ⁻¹) = -(jTheta q (ζ / z₀) / (ζ / z₀)) := by
    rw [← jTheta_inv hq (div_ne_zero hζ h0)]; congr 1; field_simp
  rw [wpW, wpW, weierPHat_inv hq0 hq hζ, jTheta_inv hq hζ, e1, e2]
  field_simp

/-- `W(1) = 0`. -/
theorem wpW_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (h0 : z₀ ≠ 0) (hz0 : ∀ k : ℤ, z₀ ≠ q ^ k) :
    wpW q z₀ 1 = 0 := by
  have hj := jTheta_ne_zero hq0 hq h0 hz0
  rw [wpW, weierPHat_one hq0 hq, jTheta_one hq, one_div, jTheta_inv hq h0, mul_one]
  field_simp
  ring

/-- `W(z₀) = 0`. -/
theorem wpW_self (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (h0 : z₀ ≠ 0) (hz0 : ∀ k : ℤ, z₀ ≠ q ^ k) :
    wpW q z₀ z₀ = 0 := by
  rw [wpW, weierPHat_eq hq0 hq h0 hz0, div_self h0, jTheta_one hq]
  ring

/-- If `f(qx) = −f(x)/x` on `ℂ ∖ {0}` and `f(x) = 0`, then `f(q^k x) = 0`. -/
theorem zero_of_zpow_mul (hq0 : q ≠ 0) {f : ℂ → ℂ} {c : ℂ → ℂ} (hc : ∀ x : ℂ, x ≠ 0 → c x ≠ 0)
    (hf : ∀ x : ℂ, x ≠ 0 → f (q * x) = c x * f x) (k : ℤ) {x : ℂ} (hx : x ≠ 0)
    (h : f x = 0) : f (q ^ k * x) = 0 := by
  induction k using Int.induction_on with
  | zero => simpa using h
  | succ k ih =>
    rw [zpow_add_one₀ hq0, mul_comm (q ^ (k : ℤ)), mul_assoc,
      hf _ (mul_ne_zero (zpow_ne_zero _ hq0) hx), ih, mul_zero]
  | pred k ih =>
    have hk : q ^ (-(k : ℤ) - 1) * x ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hx
    have h2 := hf _ hk
    rw [← mul_assoc, ← zpow_one_add₀ hq0, show 1 + (-(k : ℤ) - 1) = -(k : ℤ) by ring, ih] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left (hc _ hk)

/-- `W = 0` on `ℂ ∖ {0}`. -/
theorem wpW_eq_zero (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (h0 : z₀ ≠ 0) (hz0 : ∀ k : ℤ, z₀ ≠ q ^ k)
    {ζ : ℂ} (hζ : ζ ≠ 0) : wpW q z₀ ζ = 0 := by
  set W := wpW q z₀ with hW
  have hWd : DifferentiableOn ℂ W {0}ᶜ := differentiableOn_wpW hq0 hq h0
  have hjc := (differentiableOn_jTheta hq).continuousOn
  have hmq : ContinuousOn (fun y : ℂ ↦ q * y) {0}ᶜ :=
    (continuous_const.mul continuous_id).continuousOn
  have hmaps : MapsTo (fun y : ℂ ↦ q * y) {0}ᶜ {0}ᶜ := fun v hv ↦ mul_ne_zero hq0 hv
  have hinvmaps : MapsTo (fun y : ℂ ↦ y⁻¹) {0}ᶜ {0}ᶜ := fun v hv ↦ inv_ne_zero hv
  have hjne : ∀ v : ℂ, v ≠ 0 → v ∉ {u : ℂ | ∃ k : ℤ, u = q ^ k} → jTheta q v ≠ 0 :=
    fun v hv hvS ↦ jTheta_ne_zero hq0 hq hv fun k hk ↦ hvS ⟨k, hk⟩
  -- first division
  obtain ⟨g1, hg1d, hg1⟩ := exists_eq_jTheta_mul hq0 hq hWd one_ne_zero fun k ↦ by
    have := zero_of_zpow_mul hq0 (f := W) (c := fun x ↦ (x ^ 2)⁻¹)
      (fun x hx ↦ inv_ne_zero (pow_ne_zero 2 hx))
      (fun x hx ↦ by rw [hW, wpW_mul_q hq0 hq h0 hx]; ring) k one_ne_zero
      (wpW_one hq0 hq h0 hz0)
    rwa [mul_one, ← div_one (q ^ k)] at this
  simp only [one_mul] at hg1
  have hg1c := hg1d.continuousOn
  -- `g₁(1/ζ) = −g₁(ζ)/ζ` and `g₁(qζ) = −g₁(ζ)/ζ`
  have hR1 : ∀ v : ℂ, v ≠ 0 → g1 v⁻¹ = -(g1 v / v) := fun v hv ↦ by
    refine eq_of_eq_off_countable (countable_zpow q) (f := fun v ↦ g1 v⁻¹)
      (g := fun v ↦ -(g1 v / v)) (hg1c.comp continuousOn_inv₀ hinvmaps)
      (hg1c.div continuousOn_id fun x hx ↦ hx).neg (fun v hv hvS ↦ ?_) hv
    have hj := hjne v hv hvS
    have e := hg1 v⁻¹ (inv_ne_zero hv)
    rw [hW, wpW_inv hq0 hq h0 hv, ← hW, hg1 v hv, jTheta_inv hq hv] at e
    change g1 v⁻¹ = -(g1 v / v)
    have h3 : jTheta q v * (g1 v⁻¹ + g1 v / v) =
        v * (jTheta q v * g1 v / v ^ 2 - -(jTheta q v / v) * g1 v⁻¹) := by
      field_simp
      ring
    rw [e, sub_self, mul_zero] at h3
    linear_combination (mul_eq_zero.mp h3).resolve_left hj
  have hR2 : ∀ v : ℂ, v ≠ 0 → g1 (q * v) = -v⁻¹ * g1 v := fun v hv ↦ by
    refine eq_of_eq_off_countable (countable_zpow q) (f := fun v ↦ g1 (q * v))
      (g := fun v ↦ -v⁻¹ * g1 v) (hg1c.comp hmq hmaps)
      ((continuousOn_inv₀.neg).mul hg1c) (fun v hv hvS ↦ ?_) hv
    have hj := hjne v hv hvS
    have e := hg1 (q * v) (mul_ne_zero hq0 hv)
    rw [hW, wpW_mul_q hq0 hq h0 hv, ← hW, hg1 v hv, jTheta_mul_q hq0 hq hv] at e
    change g1 (q * v) = -v⁻¹ * g1 v
    have h3 : jTheta q v * (g1 (q * v) + v⁻¹ * g1 v) =
        v * (jTheta q v * g1 v / v ^ 2 - -(jTheta q v / v) * g1 (q * v)) := by
      field_simp
      ring
    rw [e, sub_self, mul_zero] at h3
    linear_combination (mul_eq_zero.mp h3).resolve_left hj
  have hg11 : g1 1 = 0 := by
    have := hR1 1 one_ne_zero
    rw [inv_one, div_one] at this
    linear_combination this / 2
  -- second division
  obtain ⟨h, hhd, hh⟩ := exists_eq_jTheta_mul hq0 hq hg1d one_ne_zero fun k ↦ by
    have := zero_of_zpow_mul hq0 (f := g1) (c := fun x ↦ -x⁻¹)
      (fun x hx ↦ neg_ne_zero.mpr (inv_ne_zero hx)) hR2 k one_ne_zero hg11
    rwa [mul_one, ← div_one (q ^ k)] at this
  simp only [one_mul] at hh
  have hhc := hhd.continuousOn
  have hper : ∀ v : ℂ, v ≠ 0 → h (q * v) = h v := fun v hv ↦ by
    refine eq_of_eq_off_countable (countable_zpow q) (f := fun v ↦ h (q * v)) (g := h)
      (hhc.comp hmq hmaps) hhc (fun v hv hvS ↦ ?_) hv
    have hj := hjne v hv hvS
    have e := hh (q * v) (mul_ne_zero hq0 hv)
    rw [hR2 v hv, hh v hv, jTheta_mul_q hq0 hq hv] at e
    change h (q * v) = h v
    have h3 : jTheta q v * (h (q * v) - h v) =
        v * (-v⁻¹ * (jTheta q v * h v) - -(jTheta q v / v) * h (q * v)) := by
      field_simp
      ring
    rw [e, sub_self, mul_zero] at h3
    linear_combination (mul_eq_zero.mp h3).resolve_left hj
  have hconst : ∀ v : ℂ, v ≠ 0 → h v = h 1 := fun v hv ↦ eq_of_mul_periodic hq0 hq hhd hper hv
  have hz : h z₀ = 0 := by
    have e := hg1 z₀ h0
    rw [hW, wpW_self hq0 hq h0 hz0, hh z₀ h0] at e
    have hj := jTheta_ne_zero hq0 hq h0 hz0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left hj)).resolve_left hj
  rw [hg1 ζ hζ, hh ζ hζ, hconst ζ hζ, ← hconst z₀ h0, hz, mul_zero, mul_zero]

end wp

/-- **The difference of two values of `P`** (the formula
`℘(u) − ℘(v) = −σ(u+v)σ(u−v)/(σ(u)²σ(v)²)`): for `ζ, z₀ ∉ q^ℤ`,
`P(ζ) − P(z₀) = z₀·(q; q)∞⁶·j(ζ/z₀)·j(z₀ζ)/(j(z₀)²·j(ζ)²)`. -/
theorem weierP_sub (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z₀ ζ : ℂ} (h0 : z₀ ≠ 0) (hζ0 : ζ ≠ 0)
    (hz0 : ∀ k : ℤ, z₀ ≠ q ^ k) (hζ : ∀ k : ℤ, ζ ≠ q ^ k) :
    weierP q ζ - weierP q z₀ =
      z₀ * qPochhammerInf q q ^ 6 * jTheta q (ζ / z₀) * jTheta q (z₀ * ζ) /
        (jTheta q z₀ ^ 2 * jTheta q ζ ^ 2) := by
  have hj0 := jTheta_ne_zero hq0 hq h0 hz0
  have hj := jTheta_ne_zero hq0 hq hζ0 hζ
  have h := wpW_eq_zero hq0 hq h0 hz0 hζ0
  rw [wpW, weierPHat_eq hq0 hq hζ0 hζ] at h
  rw [eq_div_iff (by positivity)]
  field_simp at h
  linear_combination h

/-- **The Appell–Lerch sum at `x = 1` and `P`**: for `z₀, z₁ ∉ q^ℤ`,
`m(1, q, z₁) − m(1, q, z₀) = [P(z₁; q) − P(z₀; q)]/(q; q)∞³`. -/
theorem appellLerch_one_sub_eq_weierP (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z₀ z₁ : ℂ} (h0 : z₀ ≠ 0)
    (h1 : z₁ ≠ 0) (hz0 : ∀ k : ℤ, z₀ ≠ q ^ k) (hz1 : ∀ k : ℤ, z₁ ≠ q ^ k) :
    appellLerch 1 q z₁ - appellLerch 1 q z₀ =
      (weierP q z₁ - weierP q z₀) / qPochhammerInf q q ^ 3 := by
  have hJ := qPochhammerInf_self_ne_zero hq
  rw [appellLerch_one_sub hq0 hq h0 h1 hz0 hz1, weierP_sub hq0 hq h0 h1 hz0 hz1]
  field_simp

end QSeries.AppellLerch
