module

public import QSeries.AppellLerch.Basic
import Mathlib.Tactic

/-!
# Special values and iterated shifts of the Appell–Lerch sum

In a complete normed field, `0 < ‖q‖ < 1`:

* `appellLerch_pow_mul`: the iterated shift
  `m(q^M x, q, z) = (−1)^M q^{M(M−1)/2} x^M·[m(x, q, z) − Σ_{n<M} (−1)ⁿ q^{−n(n+1)/2} x^{−n−1}]`;
* `jTheta_neg_one`: `j(−1; q) = 2(−q; q)∞²(q; q)∞`;
* `hasSum_alTri`: the series in the form `Σ_r (−1)ʳq^{r(r+1)/2}zʳ/(1 − xzqʳ)`;
* `appellLerch_one_neg_one`: the Lambert series of the mock theta function
  `m(1, q, −1) = [1 + 4Σ_{n≥1} q^{n(n+1)/2}/(1 + qⁿ)]/(2j(−1; q))`;
* `appellLerch_sq_neg_one`: `m(p, p², −1) = ½`;
* `hasSum_psi`: `ψ(q) = Σ_{n≥0} q^{n(n+1)/2} = ½·j(−1; q)`.

The statements with `z = −1` need `2 ≠ 0` in the field.
-/

@[expose] public section

namespace QSeries.AppellLerch

open Filter Topology Finset QSeries.Identities QSeries.Analytic

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q x z : 𝕜}

/-- The iterated shift in `x`:
`m(q^M x, q, z) = (−1)^M q^{M(M−1)/2} x^M·[m(x, q, z) − Σ_{n<M} (−1)ⁿ q^{−n(n+1)/2} x^{−n−1}]`. -/
theorem appellLerch_pow_mul (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0) (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ q ^ k) (hxz : ∀ k : ℤ, x * z ≠ q ^ k) (M : ℕ) :
    appellLerch (q ^ M * x) q z = (-1) ^ M * q ^ M.choose 2 * x ^ M *
      (appellLerch x q z -
        ∑ n ∈ range M, (-1) ^ n * (q ^ (n + 1).choose 2)⁻¹ * (x ^ (n + 1))⁻¹) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hqM : q ^ M ≠ 0 := pow_ne_zero _ hq0
    have hxz' : ∀ k : ℤ, q ^ M * x * z ≠ q ^ k := fun k hk ↦ hxz (k - M) (by
      rw [zpow_sub₀ hq0, ← hk, zpow_natCast]; field_simp)
    rw [pow_succ', mul_assoc, appellLerch_q_mul hq0 hq (mul_ne_zero hqM hx0) hz0 hz hxz', ih,
      sum_range_succ, choose_two_succ' M, pow_add, pow_succ (-1 : 𝕜), pow_succ x]
    set s : 𝕜 := (-1) ^ M with hs
    have hs2 : s * s = 1 := by rw [hs, ← pow_add, ← two_mul, pow_mul]; norm_num
    set a : 𝕜 := q ^ M.choose 2 * q ^ M with ha
    set b : 𝕜 := x ^ M * x with hb
    have ha0 : a ≠ 0 := by rw [ha]; positivity
    have hb0 : b ≠ 0 := by rw [hb]; positivity
    have e : a * b * (a⁻¹ * b⁻¹) = 1 := by field_simp
    linear_combination (-(a * b * (a⁻¹ * b⁻¹))) * hs2 - e

/-- `j(−1; q) = 2(−q; q)∞²(q; q)∞`. -/
theorem jTheta_neg_one (hq : ‖q‖ < 1) :
    jTheta q (-1) = 2 * qPochhammerInf (-q) q ^ 2 * qPochhammerInf q q := by
  rw [jTheta, qPochhammerInf_eq_one_sub_mul (-1) hq, show (-1 : 𝕜) * q = -q by ring,
    show q / -1 = -q by ring]
  ring

/-- The Appell–Lerch series in the form with `q^{r(r+1)/2}`:
`Σ_r (−1)ʳq^{r(r+1)/2}zʳ/(1 − xzqʳ) = −z⁻¹·Σ_r (−1)ʳq^{r(r−1)/2}zʳ/(1 − q^{r−1}xz)`. -/
theorem hasSum_alTri (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0) (hz0 : z ≠ 0)
    (hxz : ∀ k : ℤ, x * z ≠ q ^ k) :
    HasSum (fun r : ℤ ↦ (-1) ^ r * q ^ zTri r * z ^ r / (1 - x * z * q ^ r))
      (-z⁻¹ * alSum x q z) := by
  have h := ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (hasSum_alTerm hq0 hq hx0 hz0 hxz)).mul_left
    (-z⁻¹)
  refine h.congr_fun fun r ↦ ?_
  simp only [Function.comp_apply, Equiv.coe_addRight, alTerm_add_one hz0]
  field_simp

omit [CompleteSpace 𝕜] in
/-- `zTri n = (n+1 choose 2)` for `n : ℕ`. -/
theorem zTri_natCast (n : ℕ) : zTri (n : ℤ) = ((n + 1).choose 2 : ℕ) := by
  rw [zTri_eq_zChoose2, ← zChoose2_natCast]; norm_cast

/-- The bilateral Lambert series of `m(1, q, −1)`:
`Σ_{r∈ℤ} q^{r(r+1)/2}/(1 + qʳ) = j(−1; q)·m(1, q, −1)`. -/
theorem hasSum_lambert_neg_one (h2 : (2 : 𝕜) ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun r : ℤ ↦ q ^ zTri r / (1 + q ^ r)) (jTheta q (-1) * appellLerch 1 q (-1)) := by
  have hz : ∀ k : ℤ, (-1 : 𝕜) ≠ q ^ k := neg_one_ne_zpow h2 hq
  have h := hasSum_alTri (x := (1 : 𝕜)) (z := -1) hq0 hq one_ne_zero (by norm_num)
    (by simpa using hz)
  rw [alSum_eq hq0 hq (by norm_num) hz] at h
  convert h using 1
  · funext r
    have h1 : ((-1 : 𝕜) ^ r) * (-1) ^ r = 1 := by rw [← mul_zpow]; norm_num
    rw [show (1 : 𝕜) - 1 * -1 * q ^ r = 1 + q ^ r by ring,
      show (-1 : 𝕜) ^ r * q ^ zTri r * (-1) ^ r = q ^ zTri r * ((-1) ^ r * (-1) ^ r) by ring, h1,
      mul_one]
  · rw [show (-(-1 : 𝕜)⁻¹) = 1 by norm_num, one_mul]

/-- The Lambert series of `m(1, q, −1)` over `n ≥ 1`:
`Σ_{n≥1} q^{n(n+1)/2}/(1 + qⁿ) = ½·j(−1; q)·m(1, q, −1) − ¼`. -/
theorem hasSum_lambert_neg_one_nat (h2 : (2 : 𝕜) ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (n + 2).choose 2 / (1 + q ^ (n + 1)))
      (jTheta q (-1) * appellLerch 1 q (-1) / 2 - 1 / 4) := by
  have h := (hasSum_lambert_neg_one h2 hq0 hq).nat_add_neg
  have hsym : ∀ r : ℤ, q ^ zTri (-r) / (1 + q ^ (-r)) = q ^ zTri r / (1 + q ^ r) := fun r ↦ by
    have hr : q ^ r ≠ 0 := zpow_ne_zero _ hq0
    have e : zTri (-r) = zTri r - r := by
      have h1 := zTri_mul_two (-r); have h2 := zTri_mul_two r
      have : zTri (-r) * 2 = (zTri r - r) * 2 := by linear_combination h1 - h2
      omega
    rw [e, zpow_sub₀ hq0, zpow_neg,
      show (1 : 𝕜) + (q ^ r)⁻¹ = (1 + q ^ r) / q ^ r by
        rw [add_div, div_self hr, one_div, add_comm],
      div_div_div_cancel_right₀ hr]
  have h' : HasSum (fun n : ℕ ↦ 2 * (q ^ zTri (n : ℤ) / (1 + q ^ (n : ℤ))))
      (jTheta q (-1) * appellLerch 1 q (-1) + 1 / 2) := by
    convert h using 1
    · funext n; rw [hsym]; ring
    · simp only [zTri, zero_mul, Int.zero_ediv, zpow_zero, one_add_one_eq_two]
  have h3 := ((hasSum_nat_add_iff' 1).mpr h').div_const 2
  convert h3 using 1
  · funext n
    rw [zTri_natCast, zpow_natCast, zpow_natCast]
    field_simp
  · have h4 : (4 : 𝕜) ≠ 0 := by
      rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    simp only [range_one, sum_singleton, Nat.cast_zero, zTri, zero_mul, Int.zero_ediv, zpow_zero,
      one_add_one_eq_two]
    field_simp
    ring

/-- **The Lambert series of the mock theta function `m(1, q, −1)`**:
`m(1, q, −1) = [1 + 4Σ_{n≥1} q^{n(n+1)/2}/(1 + qⁿ)]/(2·j(−1; q))`, with
`j(−1; q) = 2(−q; q)∞²(q; q)∞` (`jTheta_neg_one`). -/
theorem appellLerch_one_neg_one (h2 : (2 : 𝕜) ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    appellLerch 1 q (-1) =
      (1 + 4 * ∑' n : ℕ, q ^ (n + 2).choose 2 / (1 + q ^ (n + 1))) / (2 * jTheta q (-1)) := by
  have hj : jTheta q (-1) ≠ 0 := jTheta_ne_zero hq0 hq (by norm_num) (neg_one_ne_zpow h2 hq)
  rw [(hasSum_lambert_neg_one_nat h2 hq0 hq).tsum_eq]
  have h4 : (4 : 𝕜) ≠ 0 := by
    rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  field_simp
  ring

omit [CompleteSpace 𝕜] in
/-- An odd power of `p` is not `−1`. -/
theorem zpow_odd_ne_neg_one {p : 𝕜} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (k : ℤ) :
    p ^ (2 * k - 1) ≠ -1 := fun h ↦ by
  have hpn := norm_pos_iff.mpr hp0
  have h1 : ‖p‖ ^ (2 * k - 1) = ‖p‖ ^ (0 : ℤ) := by
    rw [← norm_zpow, h, norm_neg, norm_one, zpow_zero]
  have := zpow_right_injective₀ hpn hp.ne h1
  omega

omit [CompleteSpace 𝕜] in
/-- `−p ∉ (p²)^ℤ`. -/
theorem mul_neg_one_ne_sq_zpow {p : 𝕜} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (k : ℤ) :
    p * (-1) ≠ (p ^ 2) ^ k := fun h ↦ by
  refine zpow_odd_ne_neg_one hp0 hp (1 - k) ?_
  rw [← zpow_natCast, ← zpow_mul] at h
  rw [show 2 * (1 - k) - 1 = 1 - ((2 : ℕ) : ℤ) * k by push_cast; ring, zpow_sub₀ hp0, zpow_one, ← h]
  field_simp

/-- `ψ(q) = Σ_{n≥0} q^{n(n+1)/2} = ½·j(−1; q)`. -/
theorem hasSum_psi (h2 : (2 : 𝕜) ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (n + 1).choose 2) (jTheta q (-1) / 2) := by
  have h := (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr
    (hasSum_jTheta hq0 hq (by norm_num : (-1 : 𝕜) ≠ 0))
  have h' : HasSum (fun r : ℤ ↦ q ^ zTri r) (jTheta q (-1)) := by
    refine h.congr_fun fun r ↦ ?_
    have h1 : ((-1 : 𝕜) ^ (r + 1)) * (-1) ^ (r + 1) = 1 := by rw [← mul_zpow]; norm_num
    simp only [Function.comp_apply, Equiv.coe_addRight]
    rw [zTri_eq_zChoose2, show (-1 : 𝕜) ^ (r + 1) * q ^ zChoose2 (r + 1) * (-1) ^ (r + 1) =
      q ^ zChoose2 (r + 1) * ((-1) ^ (r + 1) * (-1) ^ (r + 1)) by ring, h1, mul_one]
  have h3 := h'.nat_add_neg_add_one.div_const 2
  refine h3.congr_fun fun n ↦ ?_
  rw [show -((n : ℤ) + 1) = -(n : ℤ) - 1 by ring, zTri_neg_sub_one, zTri_natCast, zpow_natCast]
  field_simp
  ring

/-- `m(p, p², −1) = ½`. -/
theorem appellLerch_sq_neg_one (h2 : (2 : 𝕜) ≠ 0) {p : 𝕜} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    appellLerch p (p ^ 2) (-1) = 1 / 2 := by
  have hq0 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp0
  have hq : ‖p ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp two_ne_zero
  have hodd := zpow_odd_ne_neg_one hp0 hp
  have hsq : ∀ k : ℤ, (p ^ 2) ^ k = p ^ (2 * k) := fun k ↦ by
    rw [← zpow_natCast, ← zpow_mul]; norm_cast
  have hxz := mul_neg_one_ne_sq_zpow hp0 hp
  have hj : jTheta (p ^ 2) (-1) ≠ 0 :=
    jTheta_ne_zero hq0 hq (by norm_num) (neg_one_ne_zpow h2 hq)
  have hS := hasSum_alTerm hq0 hq hp0 (by norm_num : (-1 : 𝕜) ≠ 0) hxz
  have hS' := (Equiv.subLeft (1 : ℤ)).hasSum_iff.mpr hS
  have hsum := hS.add hS'
  have hθ := hasSum_jTheta hq0 hq (by norm_num : (-1 : 𝕜) ≠ 0)
  have hkey : jTheta (p ^ 2) (-1) = alSum p (p ^ 2) (-1) + alSum p (p ^ 2) (-1) := by
    refine hθ.unique (hsum.congr_fun fun r ↦ ?_)
    simp only [Function.comp_apply, Equiv.subLeft_apply, alTerm]
    have e : zChoose2 (1 - r) = zChoose2 r := by
      have h1 := zChoose2_mul_two (1 - r); have h2 := zChoose2_mul_two r
      have : zChoose2 (1 - r) * 2 = zChoose2 r * 2 := by linear_combination h1 - h2
      omega
    have h1 : ((-1 : 𝕜) ^ r) * (-1) ^ r = 1 := by rw [← mul_zpow]; norm_num
    have h1' : ((-1 : 𝕜) ^ (1 - r)) * (-1) ^ (1 - r) = 1 := by rw [← mul_zpow]; norm_num
    have hw : (p ^ 2) ^ (r - 1) * p = p ^ (2 * r - 1) := by
      rw [hsq, show 2 * r - 1 = 2 * (r - 1) + 1 by ring, zpow_add_one₀ hp0]
    have hw' : (p ^ 2) ^ (1 - r - 1) * p = (p ^ (2 * r - 1))⁻¹ := by
      rw [hsq, ← zpow_neg, show -(2 * r - 1) = 2 * (1 - r - 1) + 1 by ring, zpow_add_one₀ hp0]
    have hw0 : p ^ (2 * r - 1) ≠ 0 := zpow_ne_zero _ hp0
    have hd : 1 + p ^ (2 * r - 1) ≠ 0 := fun h ↦ hodd r (by linear_combination h)
    rw [e, show (-1 : 𝕜) ^ r * (p ^ 2) ^ zChoose2 r * (-1) ^ r =
        (p ^ 2) ^ zChoose2 r * ((-1) ^ r * (-1) ^ r) by ring,
      show (-1 : 𝕜) ^ (1 - r) * (p ^ 2) ^ zChoose2 r * (-1) ^ (1 - r) =
        (p ^ 2) ^ zChoose2 r * ((-1) ^ (1 - r) * (-1) ^ (1 - r)) by ring, h1, h1', mul_one,
      show (1 : 𝕜) - (p ^ 2) ^ (r - 1) * p * -1 = 1 + (p ^ 2) ^ (r - 1) * p by ring,
      show (1 : 𝕜) - (p ^ 2) ^ (1 - r - 1) * p * -1 = 1 + (p ^ 2) ^ (1 - r - 1) * p by ring,
      hw, hw', show (1 : 𝕜) + (p ^ (2 * r - 1))⁻¹ = (1 + p ^ (2 * r - 1)) / p ^ (2 * r - 1) by
        rw [add_div, div_self hw0, one_div, add_comm],
      div_div_eq_mul_div, ← add_div, ← mul_one_add, mul_div_assoc, div_self hd, mul_one]
  rw [appellLerch, hkey]
  rw [hkey] at hj
  have : alSum p (p ^ 2) (-1) ≠ 0 := fun h ↦ hj (by rw [h, add_zero])
  rw [← two_mul, div_mul_cancel_right₀ this, one_div]

end QSeries.AppellLerch
