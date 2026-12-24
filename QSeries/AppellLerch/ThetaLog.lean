module

public import QSeries.AppellLerch.WeierstrassP
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# The logarithmic derivative `L` of `j(ζ; q)` and the Appell–Lerch sum as a function of `z`

For `q ∈ ℂ`, `0 < |q| < 1`:

`L(ζ; q) = −Σ_{k≥0} ζqᵏ/(1 − ζqᵏ) + Σ_{k≥1} (qᵏ/ζ)/(1 − qᵏ/ζ)`  (`thetaL`),

which is `ζ∂_ζ log j(ζ; q)` (the Weierstrass `ζ`-function up to normalisation), and for `x ≠ 0`

`ℓ_x(ζ) = L(ζ) − L(xζ) = −(1 − x)·Σ_{k∈ℤ} ζqᵏ/((1 − ζqᵏ)(1 − xζqᵏ))`
(`thetaEll`, `thetaEll_eq_sub`),

a `q`-periodic function (`thetaEll_mul_q`) with simple poles on `q^ℤ` and `x⁻¹q^ℤ`. The classical
formula `ζ(u) − ζ(u + c) − [ζ(v) − ζ(v + c)] = σ(c)σ(u − v)σ(u + v + c)/(σ(u)σ(u + c)σ(v)σ(v + c))`
reads

`ℓ_x(ζ) − ℓ_x(z₀) = z₀·(q; q)∞³·j(x)·j(ζ/z₀)·j(xz₀ζ)/(j(z₀)·j(xz₀)·j(ζ)·j(xζ))`  (`thetaEll_sub`),

and with the change of `z` in the Appell–Lerch sum (`appellLerch_sub`)

`m(x, q, z₁) − m(x, q, z₀) = [ℓ_x(z₁) − ℓ_x(z₀)]/j(x; q)`  (`appellLerch_sub_eq_thetaEll`):

as a function of `z`, `m(x, q, z)` is a constant plus `ℓ_x(z)/j(x; q)` (for `x → 1` this becomes
`appellLerch_one_sub_eq_weierP`). At the end: the duplication formula
`P(z; q) + P(−z; q) = 4·P(z²; q²)` (`weierP_add_neg`).

The proof of `thetaEll_sub` is the elliptic-function argument of `weierP_sub`:
`ℓ̂ = ℓ_x(ζ)·j(ζ)·j(xζ)` (`thetaEllHat`) is holomorphic on `ℂ ∖ {0}`;
`W(ζ) = ℓ̂(ζ) − ℓ_x(z₀)j(ζ)j(xζ) − κ·j(ζ/z₀)j(xz₀ζ)` satisfies `W(qζ) = W(ζ)/(xζ²)` and vanishes
at `1` and at `1/x`, so `W/(j(ζ)j(xζ))` is holomorphic and `q`-periodic, hence constant, and it
vanishes at `z₀`.
-/

@[expose] public section

namespace QSeries.AppellLerch

open Filter Topology Finset Set QSeries.Identities QSeries.Analytic

variable {q : ℂ}

/-- `L(ζ; q) = −Σ_{k≥0} ζqᵏ/(1 − ζqᵏ) + Σ_{k≥1} (qᵏ/ζ)/(1 − qᵏ/ζ)`, the logarithmic derivative
`ζ∂_ζ log j(ζ; q)`. -/
noncomputable def thetaL (q ζ : ℂ) : ℂ :=
  -(∑' k : ℕ, ζ * q ^ k / (1 - ζ * q ^ k)) + ∑' k : ℕ, q ^ (k + 1) / ζ / (1 - q ^ (k + 1) / ζ)

/-- The term `ζqᵏ/((1 − ζqᵏ)(1 − xζqᵏ))`. -/
noncomputable def ellTerm (q x ζ : ℂ) (k : ℤ) : ℂ :=
  ζ * q ^ k / ((1 - ζ * q ^ k) * (1 - x * ζ * q ^ k))

/-- `ℓ_x(ζ) = L(ζ) − L(xζ) = −(1 − x)·Σ_{k∈ℤ} ζqᵏ/((1 − ζqᵏ)(1 − xζqᵏ))`. -/
noncomputable def thetaEll (q x ζ : ℂ) : ℂ := -(1 - x) * ∑' k : ℤ, ellTerm q x ζ k

/-- `ℓ̂(ζ) = ℓ_x(ζ)·j(ζ; q)·j(xζ; q)`, holomorphic on `ℂ ∖ {0}`. -/
noncomputable def thetaEllHat (q x ζ : ℂ) : ℂ :=
  -(1 - x) * ∑' k : ℤ, ζ * q ^ k * (jDiv q k ζ * jDiv q k (x * ζ))

/-- The constant in the bound of `jDiv` on `a ≤ |u| ≤ b`. -/
noncomputable def jDivBound (q : ℂ) (a b : ℝ) : ℝ :=
  (1 + 1 / a) * Real.exp (b / (1 - ‖q‖)) ^ 2 * Real.exp (‖q‖ / a / (1 - ‖q‖)) ^ 2 *
    ‖qPochhammerInf q q‖

/-- A bound for the terms of `ℓ̂` on `a ≤ |ζ| ≤ b`. -/
theorem norm_ellHatTerm_le (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) {a b : ℝ}
    (ha : 0 < a) {ζ : ℂ} (h1 : a ≤ ‖ζ‖) (h2 : ‖ζ‖ ≤ b) (k : ℤ) :
    ‖ζ * q ^ k * (jDiv q k ζ * jDiv q k (x * ζ))‖ ≤
      b * jDivBound q a b * jDivBound q (‖x‖ * a) (‖x‖ * b) * ‖q‖ ^ k.natAbs := by
  have hr := norm_pos_iff.mpr hq0
  have hxn := norm_pos_iff.mpr hx
  have hA := norm_jDiv_le_pow hq ha h1 h2 k
  have hB := norm_jDiv_le_pow hq (u := x * ζ) (a := ‖x‖ * a) (b := ‖x‖ * b) (by positivity)
    (by rw [norm_mul]; gcongr) (by rw [norm_mul]; gcongr) k
  rw [← jDivBound] at hA hB
  have hC1 : 0 ≤ jDivBound q a b := by rw [jDivBound]; positivity
  have hC2 : 0 ≤ jDivBound q (‖x‖ * a) (‖x‖ * b) := by rw [jDivBound]; positivity
  have hb : 0 ≤ b := (norm_nonneg ζ).trans h2
  rw [norm_mul, norm_mul, norm_mul, norm_zpow, ← zpow_mul_pow_toNat hr k]
  calc ‖ζ‖ * ‖q‖ ^ k * (‖jDiv q k ζ‖ * ‖jDiv q k (x * ζ)‖)
      ≤ b * ‖q‖ ^ k * ((jDivBound q a b * ‖q‖ ^ (-k).toNat) *
          (jDivBound q (‖x‖ * a) (‖x‖ * b) * ‖q‖ ^ (-k).toNat)) := by
        gcongr
    _ = _ := by rw [pow_mul']; ring

/-- `ℓ̂` is holomorphic on `ℂ ∖ {0}`. -/
theorem differentiableOn_thetaEllHat (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    DifferentiableOn ℂ (thetaEllHat q x) {0}ᶜ := by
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
  have hsum : Summable fun k : ℤ ↦ 2 * ‖u0‖ * jDivBound q (‖u0‖ / 2) (2 * ‖u0‖) *
      jDivBound q (‖x‖ * (‖u0‖ / 2)) (‖x‖ * (2 * ‖u0‖)) * ‖q‖ ^ k.natAbs :=
    (summable_pow_natAbs (norm_nonneg q) hq).mul_left _
  have hjx : ∀ k : ℤ, DifferentiableOn ℂ (fun u : ℂ ↦ jDiv q k (x * u)) {0}ᶜ := fun k ↦
    (differentiableOn_jDiv hq k).comp (differentiable_id.const_mul x).differentiableOn
      fun _ hv ↦ mul_ne_zero hx hv
  have hd := Complex.differentiableOn_tsum_of_summable_norm (U := U)
    (F := fun (k : ℤ) (u : ℂ) ↦ u * q ^ k * (jDiv q k u * jDiv q k (x * u))) hsum
    (fun k ↦ ((differentiableOn_id.mul_const _).mul
      (((differentiableOn_jDiv hq k).mono hUsub).mul ((hjx k).mono hUsub)))) hUo
    (fun k u hu ↦ norm_ellHatTerm_le hq0 hq hx (by positivity) hu.1.le hu.2.le k)
  have hmem : u0 ∈ U := ⟨by linarith, by linarith⟩
  have := (hd.differentiableAt (hUo.mem_nhds hmem)).const_mul (-(1 - x))
  exact (this.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ rfl)).differentiableWithinAt

/-- `ℓ̂` is continuous on `ℂ ∖ {0}`. -/
theorem continuousOn_thetaEllHat (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    ContinuousOn (thetaEllHat q x) {0}ᶜ := (differentiableOn_thetaEllHat hq0 hq hx).continuousOn

/-- `x·ζ ∉ q^ℤ` in the form `1 − xζqᵏ ≠ 0`. -/
theorem one_sub_mul_mul_zpow_ne_zero {x ζ : ℂ} (hxζ : ∀ k : ℤ, x * ζ ≠ q ^ k) (k : ℤ) :
    1 - x * ζ * q ^ k ≠ 0 := by
  rw [mul_comm]; exact one_sub_mul_zpow_ne_zero hxζ k

/-- The terms of `ℓ̂` are those of `ℓ` times `j(ζ)j(xζ)`. -/
theorem ellHatTerm_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x ζ : ℂ} (hx : x ≠ 0) (hζ0 : ζ ≠ 0)
    (hζ : ∀ k : ℤ, ζ ≠ q ^ k) (hxζ : ∀ k : ℤ, x * ζ ≠ q ^ k) (k : ℤ) :
    ζ * q ^ k * (jDiv q k ζ * jDiv q k (x * ζ)) =
      ellTerm q x ζ k * (jTheta q ζ * jTheta q (x * ζ)) := by
  have h1 : (1 - ζ * q ^ k) * jDiv q k ζ = jTheta q ζ := by
    rw [mul_comm ζ]; exact one_sub_mul_jDiv hq0 hq k hζ0
  have h2 : (1 - x * ζ * q ^ k) * jDiv q k (x * ζ) = jTheta q (x * ζ) := by
    rw [mul_comm (x * ζ)]; exact one_sub_mul_jDiv hq0 hq k (mul_ne_zero hx hζ0)
  have h3 : 1 - ζ * q ^ k ≠ 0 := by
    rw [mul_comm ζ]; exact one_sub_mul_zpow_ne_zero hζ k
  have h4 := one_sub_mul_mul_zpow_ne_zero hxζ k
  rw [ellTerm, ← h1, ← h2, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h3 h4)]
  ring

/-- The series of `ℓ_x(ζ)` converges for `ζ, xζ ∉ q^ℤ`. -/
theorem summable_ellTerm (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x ζ : ℂ} (hx : x ≠ 0) (hζ0 : ζ ≠ 0)
    (hζ : ∀ k : ℤ, ζ ≠ q ^ k) (hxζ : ∀ k : ℤ, x * ζ ≠ q ^ k) : Summable (ellTerm q x ζ) := by
  have hj := jTheta_ne_zero hq0 hq hζ0 hζ
  have hjx := jTheta_ne_zero hq0 hq (mul_ne_zero hx hζ0) hxζ
  have hζn := norm_pos_iff.mpr hζ0
  have hs : Summable fun k : ℤ ↦ ζ * q ^ k * (jDiv q k ζ * jDiv q k (x * ζ)) :=
    Summable.of_norm_bounded
      ((summable_pow_natAbs (norm_nonneg q) hq).mul_left _)
      (norm_ellHatTerm_le hq0 hq hx hζn le_rfl le_rfl)
  refine (hs.div_const (jTheta q ζ * jTheta q (x * ζ))).congr fun k ↦ ?_
  rw [ellHatTerm_eq hq0 hq hx hζ0 hζ hxζ, mul_div_cancel_right₀ _ (mul_ne_zero hj hjx)]

/-- `ℓ̂ = ℓ_x·j(ζ)·j(xζ)` off the poles. -/
theorem thetaEllHat_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x ζ : ℂ} (hx : x ≠ 0) (hζ0 : ζ ≠ 0)
    (hζ : ∀ k : ℤ, ζ ≠ q ^ k) (hxζ : ∀ k : ℤ, x * ζ ≠ q ^ k) :
    thetaEllHat q x ζ = thetaEll q x ζ * (jTheta q ζ * jTheta q (x * ζ)) := by
  rw [thetaEllHat, thetaEll, mul_assoc, ← tsum_mul_right]
  congr 1
  exact tsum_congr fun k ↦ ellHatTerm_eq hq0 hq hx hζ0 hζ hxζ k

/-- `ℓ_x(qζ) = ℓ_x(ζ)`. -/
theorem thetaEll_mul_q (hq0 : q ≠ 0) (x ζ : ℂ) : thetaEll q x (q * ζ) = thetaEll q x ζ := by
  rw [thetaEll, thetaEll, ← (Equiv.addRight (1 : ℤ)).tsum_eq (ellTerm q x ζ)]
  congr 1
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.coe_addRight, ellTerm, zpow_add_one₀ hq0]
  rw [show q * ζ * q ^ k = ζ * (q ^ k * q) by ring,
    show x * (q * ζ) * q ^ k = x * ζ * (q ^ k * q) by ring]

/-- `ℓ_x(ζ) = L(ζ) − L(xζ)` for `ζ, xζ ∉ q^ℤ`. -/
theorem thetaEll_eq_sub (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x ζ : ℂ} (hx : x ≠ 0) (hζ0 : ζ ≠ 0)
    (hζ : ∀ k : ℤ, ζ ≠ q ^ k) (hxζ : ∀ k : ℤ, x * ζ ≠ q ^ k) :
    thetaEll q x ζ = thetaL q ζ - thetaL q (x * ζ) := by
  have hr := norm_pos_iff.mpr hq0
  -- the four Lambert series converge
  have hpos : ∀ {w : ℂ}, w ≠ 0 → (∀ k : ℤ, w ≠ q ^ k) →
      Summable fun k : ℕ ↦ w * q ^ k / (1 - w * q ^ k) := fun {w} hw0 hw ↦ by
    obtain ⟨c, hc, hcle⟩ := exists_le_norm_one_sub_zpow_mul hq0 hq hw0 hw
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖w‖ / c)) fun k ↦ ?_
    have h := hcle k
    rw [zpow_natCast, mul_comm] at h
    rw [norm_div, norm_mul, norm_pow, div_mul_eq_mul_div]
    gcongr
  have hneg : ∀ {w : ℂ}, w ≠ 0 → (∀ k : ℤ, w ≠ q ^ k) →
      Summable fun k : ℕ ↦ q ^ (k + 1) / w / (1 - q ^ (k + 1) / w) := fun {w} hw0 hw ↦ by
    have hw' : ∀ k : ℤ, w⁻¹ ≠ q ^ k := fun k hk ↦ hw (-k) (by rw [zpow_neg, ← hk, inv_inv])
    have h := ((hpos (inv_ne_zero hw0) hw').comp_injective (add_left_injective 1))
    refine h.congr fun k ↦ ?_
    simp only [Function.comp_apply]
    rw [show w⁻¹ * q ^ (k + 1) = q ^ (k + 1) / w by ring]
  have hs := summable_ellTerm hq0 hq hx hζ0 hζ hxζ
  have hxζ0 : x * ζ ≠ 0 := mul_ne_zero hx hζ0
  have h1 : Summable fun n : ℕ ↦ ellTerm q x ζ n := hs.comp_injective Nat.cast_injective
  have h2 : Summable fun n : ℕ ↦ ellTerm q x ζ (-((n : ℤ) + 1)) :=
    hs.comp_injective fun a b h ↦ by simpa using h
  have e1 : -(1 - x) * ∑' n : ℕ, ellTerm q x ζ n =
      -(∑' k : ℕ, ζ * q ^ k / (1 - ζ * q ^ k)) + ∑' k : ℕ, x * ζ * q ^ k / (1 - x * ζ * q ^ k) := by
    rw [← tsum_mul_left, neg_add_eq_sub, ← (hpos hxζ0 hxζ).tsum_sub (hpos hζ0 hζ)]
    refine tsum_congr fun n ↦ ?_
    have hd1 : 1 - ζ * q ^ n ≠ 0 := by
      have := one_sub_mul_zpow_ne_zero hζ n
      rwa [zpow_natCast, mul_comm] at this
    have hd2 : 1 - x * ζ * q ^ n ≠ 0 := by
      have := one_sub_mul_mul_zpow_ne_zero hxζ n
      rwa [zpow_natCast] at this
    rw [ellTerm, zpow_natCast]
    field_simp
    ring
  have e2 : -(1 - x) * ∑' n : ℕ, ellTerm q x ζ (-((n : ℤ) + 1)) =
      ∑' k : ℕ, q ^ (k + 1) / ζ / (1 - q ^ (k + 1) / ζ) -
        ∑' k : ℕ, q ^ (k + 1) / (x * ζ) / (1 - q ^ (k + 1) / (x * ζ)) := by
    rw [← tsum_mul_left, ← (hneg hζ0 hζ).tsum_sub (hneg hxζ0 hxζ)]
    refine tsum_congr fun n ↦ ?_
    have hqn : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq0
    have e : q ^ (-((n : ℤ) + 1)) = (q ^ (n + 1))⁻¹ := by
      rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have hA : ζ - q ^ (n + 1) ≠ 0 := by
      have := hζ ((n + 1 : ℕ) : ℤ)
      rw [zpow_natCast] at this
      exact sub_ne_zero.mpr this
    have hB : x * ζ - q ^ (n + 1) ≠ 0 := by
      have := hxζ ((n + 1 : ℕ) : ℤ)
      rw [zpow_natCast] at this
      exact sub_ne_zero.mpr this
    have key : ∀ A B Y : ℂ, Y ≠ 0 → A ≠ 0 → B ≠ 0 → A = ζ - Y → B = x * ζ - Y →
        -(1 - x) * (ζ * Y⁻¹ / ((1 - ζ * Y⁻¹) * (1 - x * ζ * Y⁻¹))) =
          Y / ζ / (1 - Y / ζ) - Y / (x * ζ) / (1 - Y / (x * ζ)) := by
      intro A B Y hY hA0 hB0 hAd hBd
      have k1 : 1 - ζ * Y⁻¹ = -A / Y := by rw [hAd]; field_simp; ring
      have k2 : 1 - x * ζ * Y⁻¹ = -B / Y := by rw [hBd]; field_simp; ring
      have k3 : 1 - Y / ζ = A / ζ := by rw [hAd]; field_simp
      have k4 : 1 - Y / (x * ζ) = B / (x * ζ) := by rw [hBd]; field_simp
      have hBA : B - A = x * ζ - ζ := by rw [hAd, hBd]; ring
      rw [k1, k2, k3, k4]
      field_simp
      linear_combination -hBA
    rw [ellTerm, e]
    exact key _ _ _ hqn hA hB rfl rfl
  rw [thetaEll, tsum_of_nat_of_neg_add_one h1 h2, mul_add, e1, e2, thetaL, thetaL]
  ring

/-- `ℓ̂(1) = −(q; q)∞³·j(x)`. -/
theorem thetaEllHat_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    thetaEllHat q x 1 = -(qPochhammerInf q q ^ 3 * jTheta q x) := by
  rw [thetaEllHat, tsum_eq_single 0 fun k hk ↦ by
    rw [jDiv_one_of_ne hq0 hq hk]; ring]
  have h := one_sub_mul_jDiv hq0 hq 0 hx
  rw [zpow_zero, one_mul] at h
  rw [jDiv_zero_one, zpow_zero, mul_one, ← h]
  ring_nf

/-- `ℓ̂(1/x) = −(q; q)∞³·j(x)/x`. -/
theorem thetaEllHat_inv (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    thetaEllHat q x x⁻¹ = -(qPochhammerInf q q ^ 3 * jTheta q x / x) := by
  have e : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  rw [thetaEllHat, tsum_eq_single 0 fun k hk ↦ by
    rw [e, jDiv_one_of_ne hq0 hq hk]; ring]
  have h := one_sub_mul_jDiv hq0 hq 0 (inv_ne_zero hx)
  rw [zpow_zero, one_mul, jTheta_inv hq hx] at h
  have h2 : (1 - x) * jDiv q 0 x⁻¹ = jTheta q x := by
    have : (1 - x) * jDiv q 0 x⁻¹ = -x * ((1 - x⁻¹) * jDiv q 0 x⁻¹) := by
      field_simp; ring
    rw [this, h]; field_simp
  rw [e, jDiv_zero_one, zpow_zero, mul_one]
  linear_combination (-(x⁻¹ * qPochhammerInf q q ^ 3)) * h2

/-- `ℓ̂(qζ) = ℓ̂(ζ)/(xζ²)`. -/
theorem thetaEllHat_mul_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) {ζ : ℂ}
    (hζ : ζ ≠ 0) : thetaEllHat q x (q * ζ) = thetaEllHat q x ζ / (x * ζ ^ 2) := by
  have hc := continuousOn_thetaEllHat hq0 hq hx
  refine eq_of_eq_off_countable ((countable_zpow q).union (countable_zpow_div q hx))
    (f := fun u ↦ thetaEllHat q x (q * u)) (g := fun u ↦ thetaEllHat q x u / (x * u ^ 2))
    ?_ ?_ ?_ hζ
  · exact hc.comp (continuous_const.mul continuous_id).continuousOn fun v hv ↦ mul_ne_zero hq0 hv
  · exact hc.div (continuous_const.mul (continuous_pow 2)).continuousOn
      fun v hv ↦ mul_ne_zero hx (pow_ne_zero 2 hv)
  · intro v hv hvS
    have hvS1 : ∀ k : ℤ, v ≠ q ^ k := fun k hk ↦ hvS (Or.inl ⟨k, hk⟩)
    have hvS2 : ∀ k : ℤ, x * v ≠ q ^ k := fun k hk ↦ hvS (Or.inr ⟨k, hk⟩)
    have hqv : ∀ k : ℤ, q * v ≠ q ^ k := fun k hk ↦ hvS1 (k - 1) (by
      rw [zpow_sub_one₀ hq0, ← hk]; field_simp)
    have hxqv : ∀ k : ℤ, x * (q * v) ≠ q ^ k := fun k hk ↦ hvS2 (k - 1) (by
      rw [zpow_sub_one₀ hq0, ← hk]; field_simp)
    change thetaEllHat q x (q * v) = thetaEllHat q x v / (x * v ^ 2)
    rw [thetaEllHat_eq hq0 hq hx (mul_ne_zero hq0 hv) hqv hxqv,
      thetaEllHat_eq hq0 hq hx hv hvS1 hvS2, thetaEll_mul_q hq0, jTheta_mul_q hq0 hq hv,
      mul_left_comm x q v, jTheta_mul_q hq0 hq (mul_ne_zero hx hv)]
    field_simp

/-! ### The difference `ℓ_x(ζ) − ℓ_x(z₀)` -/

/-- The function `W` of the proof of `thetaEll_sub`. -/
noncomputable def ellW (q x z₀ ζ : ℂ) : ℂ :=
  thetaEllHat q x ζ - thetaEll q x z₀ * (jTheta q ζ * jTheta q (x * ζ)) -
    z₀ * qPochhammerInf q q ^ 3 * jTheta q x / (jTheta q z₀ * jTheta q (x * z₀)) *
      (jTheta q (ζ / z₀) * jTheta q (x * z₀ * ζ))

section ell

variable {x z₀ : ℂ}

/-- `W` is holomorphic on `ℂ ∖ {0}`. -/
theorem differentiableOn_ellW (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (h0 : z₀ ≠ 0) :
    DifferentiableOn ℂ (ellW q x z₀) {0}ᶜ := by
  have hj := differentiableOn_jTheta hq
  have h1 : DifferentiableOn ℂ (fun ζ : ℂ ↦ jTheta q (ζ / z₀)) {0}ᶜ :=
    hj.comp (differentiable_id.div_const _).differentiableOn fun y hy ↦ div_ne_zero hy h0
  have h2 : DifferentiableOn ℂ (fun ζ : ℂ ↦ jTheta q (x * z₀ * ζ)) {0}ᶜ :=
    differentiableOn_jTheta_mul hq (mul_ne_zero hx h0)
  have h3 : DifferentiableOn ℂ (fun ζ : ℂ ↦ jTheta q (x * ζ)) {0}ᶜ :=
    differentiableOn_jTheta_mul hq hx
  exact ((differentiableOn_thetaEllHat hq0 hq hx).sub
    ((differentiableOn_const _).mul (hj.mul h3))).sub ((differentiableOn_const _).mul (h1.mul h2))

/-- `W(qζ) = W(ζ)/(xζ²)`. -/
theorem ellW_mul_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (h0 : z₀ ≠ 0) {ζ : ℂ}
    (hζ : ζ ≠ 0) : ellW q x z₀ (q * ζ) = ellW q x z₀ ζ / (x * ζ ^ 2) := by
  rw [ellW, ellW, thetaEllHat_mul_q hq0 hq hx hζ, jTheta_mul_q hq0 hq hζ,
    show x * (q * ζ) = q * (x * ζ) by ring, jTheta_mul_q hq0 hq (mul_ne_zero hx hζ),
    show q * ζ / z₀ = q * (ζ / z₀) by ring, jTheta_mul_q hq0 hq (div_ne_zero hζ h0),
    show x * z₀ * (q * ζ) = q * (x * z₀ * ζ) by ring,
    jTheta_mul_q hq0 hq (mul_ne_zero (mul_ne_zero hx h0) hζ)]
  field_simp

/-- `W(1) = 0`. -/
theorem ellW_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (h0 : z₀ ≠ 0)
    (hz0 : ∀ k : ℤ, z₀ ≠ q ^ k) (hxz0 : ∀ k : ℤ, x * z₀ ≠ q ^ k) : ellW q x z₀ 1 = 0 := by
  have hj := jTheta_ne_zero hq0 hq h0 hz0
  have hjx := jTheta_ne_zero hq0 hq (mul_ne_zero hx h0) hxz0
  rw [ellW, thetaEllHat_one hq0 hq hx, jTheta_one hq, one_div, jTheta_inv hq h0]
  simp only [mul_one]
  generalize jTheta q (x * z₀) = b at hjx ⊢
  field_simp
  ring

/-- `W(1/x) = 0`. -/
theorem ellW_inv (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (h0 : z₀ ≠ 0)
    (hz0 : ∀ k : ℤ, z₀ ≠ q ^ k) (hxz0 : ∀ k : ℤ, x * z₀ ≠ q ^ k) : ellW q x z₀ x⁻¹ = 0 := by
  have hj := jTheta_ne_zero hq0 hq h0 hz0
  have hjx := jTheta_ne_zero hq0 hq (mul_ne_zero hx h0) hxz0
  rw [ellW, thetaEllHat_inv hq0 hq hx, mul_inv_cancel₀ hx, jTheta_one hq,
    show x⁻¹ / z₀ = (x * z₀)⁻¹ by field_simp, jTheta_inv hq (mul_ne_zero hx h0),
    show x * z₀ * x⁻¹ = z₀ by field_simp]
  generalize jTheta q (x * z₀) = b at hjx ⊢
  field_simp
  ring

/-- `W(z₀) = 0`. -/
theorem ellW_self (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (h0 : z₀ ≠ 0)
    (hz0 : ∀ k : ℤ, z₀ ≠ q ^ k) (hxz0 : ∀ k : ℤ, x * z₀ ≠ q ^ k) : ellW q x z₀ z₀ = 0 := by
  rw [ellW, thetaEllHat_eq hq0 hq hx h0 hz0 hxz0, div_self h0, jTheta_one hq]
  ring

/-- `W = 0` on `ℂ ∖ {0}`. -/
theorem ellW_eq_zero (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (hxq : ∀ k : ℤ, x ≠ q ^ k)
    (h0 : z₀ ≠ 0) (hz0 : ∀ k : ℤ, z₀ ≠ q ^ k) (hxz0 : ∀ k : ℤ, x * z₀ ≠ q ^ k) {ζ : ℂ}
    (hζ : ζ ≠ 0) : ellW q x z₀ ζ = 0 := by
  set W := ellW q x z₀ with hW
  have hWd : DifferentiableOn ℂ W {0}ᶜ := differentiableOn_ellW hq0 hq hx h0
  have hmq : ContinuousOn (fun y : ℂ ↦ q * y) {0}ᶜ :=
    (continuous_const.mul continuous_id).continuousOn
  have hmaps : MapsTo (fun y : ℂ ↦ q * y) {0}ᶜ {0}ᶜ := fun v hv ↦ mul_ne_zero hq0 hv
  have hWq : ∀ v : ℂ, v ≠ 0 → W (q * v) = (x * v ^ 2)⁻¹ * W v := fun v hv ↦ by
    rw [hW, ellW_mul_q hq0 hq hx h0 hv]; ring
  have hcne : ∀ v : ℂ, v ≠ 0 → (x * v ^ 2)⁻¹ ≠ 0 := fun v hv ↦
    inv_ne_zero (mul_ne_zero hx (pow_ne_zero 2 hv))
  -- first division, by `j(ζ)`
  obtain ⟨g1, hg1d, hg1⟩ := exists_eq_jTheta_mul hq0 hq hWd one_ne_zero fun k ↦ by
    have := zero_of_zpow_mul hq0 (f := W) (c := fun v ↦ (x * v ^ 2)⁻¹) hcne hWq k one_ne_zero
      (ellW_one hq0 hq hx h0 hz0 hxz0)
    rwa [mul_one, ← div_one (q ^ k)] at this
  simp only [one_mul] at hg1
  -- second division, by `j(xζ)`
  obtain ⟨h, hhd, hh⟩ := exists_eq_jTheta_mul hq0 hq hg1d hx fun k ↦ by
    have hz := zero_of_zpow_mul hq0 (f := W) (c := fun v ↦ (x * v ^ 2)⁻¹) hcne hWq k
      (inv_ne_zero hx) (ellW_inv hq0 hq hx h0 hz0 hxz0)
    rw [← div_eq_mul_inv] at hz
    have hne : jTheta q (q ^ k / x) ≠ 0 :=
      jTheta_ne_zero hq0 hq (div_ne_zero (zpow_ne_zero _ hq0) hx) fun m hm ↦ hxq (k - m) (by
        rw [zpow_sub₀ hq0, ← hm]; field_simp)
    have e := hg1 (q ^ k / x) (div_ne_zero (zpow_ne_zero _ hq0) hx)
    rw [hz] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hne
  have hhc := hhd.continuousOn
  have hfac : ∀ v : ℂ, v ≠ 0 → W v = jTheta q v * (jTheta q (x * v) * h v) := fun v hv ↦ by
    rw [hg1 v hv, hh v hv]
  have hper : ∀ v : ℂ, v ≠ 0 → h (q * v) = h v := fun v hv ↦ by
    refine eq_of_eq_off_countable ((countable_zpow q).union (countable_zpow_div q hx))
      (f := fun v ↦ h (q * v)) (g := h) (hhc.comp hmq hmaps) hhc (fun v hv hvS ↦ ?_) hv
    have hj1 := jTheta_ne_zero hq0 hq hv fun k hk ↦ hvS (Or.inl ⟨k, hk⟩)
    have hj2 := jTheta_ne_zero hq0 hq (mul_ne_zero hx hv) fun k hk ↦ hvS (Or.inr ⟨k, hk⟩)
    have e := hfac (q * v) (mul_ne_zero hq0 hv)
    rw [hWq v hv, hfac v hv, jTheta_mul_q hq0 hq hv, show x * (q * v) = q * (x * v) by ring,
      jTheta_mul_q hq0 hq (mul_ne_zero hx hv)] at e
    change h (q * v) = h v
    have h3 : jTheta q v * jTheta q (x * v) * (h (q * v) - h v) =
        x * v ^ 2 * (-(jTheta q v / v) * (-(jTheta q (x * v) / (x * v)) * h (q * v)) -
          (x * v ^ 2)⁻¹ * (jTheta q v * (jTheta q (x * v) * h v))) := by
      generalize jTheta q (x * v) = j2
      generalize h (q * v) = a
      field_simp
    rw [← e, sub_self, mul_zero] at h3
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (mul_ne_zero hj1 hj2))
  have hconst : ∀ v : ℂ, v ≠ 0 → h v = h 1 := fun v hv ↦ eq_of_mul_periodic hq0 hq hhd hper hv
  have hz : h z₀ = 0 := by
    have e := hfac z₀ h0
    rw [hW, ellW_self hq0 hq hx h0 hz0 hxz0] at e
    have hj := jTheta_ne_zero hq0 hq h0 hz0
    have hjx := jTheta_ne_zero hq0 hq (mul_ne_zero hx h0) hxz0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left hj)).resolve_left hjx
  rw [hfac ζ hζ, hconst ζ hζ, ← hconst z₀ h0, hz, mul_zero, mul_zero]

end ell

/-- **The difference of two values of `ℓ_x = L(·) − L(x·)`**: for `x, ζ, z₀, xζ, xz₀ ∉ q^ℤ`,
`ℓ_x(ζ) − ℓ_x(z₀) = z₀·(q; q)∞³·j(x)·j(ζ/z₀)·j(xz₀ζ)/(j(z₀)·j(xz₀)·j(ζ)·j(xζ))`. -/
theorem thetaEll_sub (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x z₀ ζ : ℂ} (hx : x ≠ 0)
    (hxq : ∀ k : ℤ, x ≠ q ^ k) (h0 : z₀ ≠ 0) (hζ0 : ζ ≠ 0) (hz0 : ∀ k : ℤ, z₀ ≠ q ^ k)
    (hζ : ∀ k : ℤ, ζ ≠ q ^ k) (hxz0 : ∀ k : ℤ, x * z₀ ≠ q ^ k) (hxζ : ∀ k : ℤ, x * ζ ≠ q ^ k) :
    thetaEll q x ζ - thetaEll q x z₀ =
      z₀ * qPochhammerInf q q ^ 3 * jTheta q x * jTheta q (ζ / z₀) * jTheta q (x * z₀ * ζ) /
        (jTheta q z₀ * jTheta q (x * z₀) * jTheta q ζ * jTheta q (x * ζ)) := by
  have hj0 := jTheta_ne_zero hq0 hq h0 hz0
  have hjx0 := jTheta_ne_zero hq0 hq (mul_ne_zero hx h0) hxz0
  have hj := jTheta_ne_zero hq0 hq hζ0 hζ
  have hjx := jTheta_ne_zero hq0 hq (mul_ne_zero hx hζ0) hxζ
  have h := ellW_eq_zero hq0 hq hx hxq h0 hz0 hxz0 hζ0
  rw [ellW, thetaEllHat_eq hq0 hq hx hζ0 hζ hxζ] at h
  rw [eq_div_iff (by positivity)]
  generalize jTheta q (x * z₀ * ζ) = t1 at h ⊢
  generalize jTheta q (ζ / z₀) = t2 at h ⊢
  generalize jTheta q (x * z₀) = t3 at h hjx0 ⊢
  generalize jTheta q (x * ζ) = t4 at h hjx ⊢
  field_simp at h
  linear_combination h

/-- **The Appell–Lerch sum as a function of `z`**: for `x, z₀, z₁, xz₀, xz₁ ∉ q^ℤ`,
`m(x, q, z₁) − m(x, q, z₀) = [ℓ_x(z₁) − ℓ_x(z₀)]/j(x; q)`, `ℓ_x(ζ) = L(ζ) − L(xζ)`. -/
theorem appellLerch_sub_eq_thetaEll (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x z₀ z₁ : ℂ} (hx : x ≠ 0)
    (hxq : ∀ k : ℤ, x ≠ q ^ k) (h0 : z₀ ≠ 0) (h1 : z₁ ≠ 0) (hz0 : ∀ k : ℤ, z₀ ≠ q ^ k)
    (hz1 : ∀ k : ℤ, z₁ ≠ q ^ k) (hxz0 : ∀ k : ℤ, x * z₀ ≠ q ^ k)
    (hxz1 : ∀ k : ℤ, x * z₁ ≠ q ^ k) :
    appellLerch x q z₁ - appellLerch x q z₀ =
      (thetaEll q x z₁ - thetaEll q x z₀) / jTheta q x := by
  have hjx := jTheta_ne_zero hq0 hq hx hxq
  have hj0 := jTheta_ne_zero hq0 hq h0 hz0
  have hjx0 := jTheta_ne_zero hq0 hq (mul_ne_zero hx h0) hxz0
  have hj1 := jTheta_ne_zero hq0 hq h1 hz1
  have hjx1 := jTheta_ne_zero hq0 hq (mul_ne_zero hx h1) hxz1
  rw [appellLerch_sub hq0 hq hx h0 h1 hz0 hz1 hxz0 hxz1,
    thetaEll_sub hq0 hq hx hxq h0 h1 hz0 hz1 hxz0 hxz1]
  generalize jTheta q (x * z₀ * z₁) = t1
  generalize jTheta q (x * z₀) = t3 at hjx0 ⊢
  generalize jTheta q (x * z₁) = t4 at hjx1 ⊢
  field_simp

/-! ### The duplication formula of `P` -/

/-- `P(z; q) + P(−z; q) = 4·P(z²; q²)` for `z ∉ ±q^ℤ` (term by term:
`u/(1 − u)² − u/(1 + u)² = 4u²/(1 − u²)²`). -/
theorem weierP_add_neg (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ q ^ k) (hnz : ∀ k : ℤ, -z ≠ q ^ k) :
    weierP q z + weierP q (-z) = 4 * weierP (q ^ 2) (z ^ 2) := by
  have h1 := summable_wpTerm hq0 hq hz0 hz
  have h2 := summable_wpTerm hq0 hq (neg_ne_zero.mpr hz0) hnz
  rw [weierP, weierP, weierP, ← neg_add, ← h1.tsum_add h2, mul_neg, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have d1 : 1 - z * q ^ k ≠ 0 := by
    rw [mul_comm]; exact one_sub_mul_zpow_ne_zero hz k
  have d2 : 1 + z * q ^ k ≠ 0 := by
    have := one_sub_mul_zpow_ne_zero hnz k
    rwa [mul_neg, sub_neg_eq_add, mul_comm] at this
  have d3 : 1 - z ^ 2 * (q ^ k) ^ 2 ≠ 0 := by
    rw [show 1 - z ^ 2 * (q ^ k) ^ 2 = (1 - z * q ^ k) * (1 + z * q ^ k) by ring]
    exact mul_ne_zero d1 d2
  have e : (q ^ 2) ^ k = (q ^ k) ^ 2 := by
    rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_natCast (q ^ k) 2, ← zpow_mul, mul_comm]
  rw [wpTerm, wpTerm, wpTerm, e, neg_mul, sub_neg_eq_add]
  generalize q ^ k = X at d1 d2 d3 ⊢
  field_simp
  ring

end QSeries.AppellLerch
