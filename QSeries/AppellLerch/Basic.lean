module

public import QSeries.AppellLerch.Theta
import Mathlib.Tactic

/-!
# The Appell–Lerch sum `m(x, q, z)`

For `0 < ‖q‖ < 1` in a complete normed field, `x, z ≠ 0`, the Appell–Lerch sum in the
normalisation of Hickerson and Mortenson (*Hecke-type double sums, Appell–Lerch sums, and mock
theta functions, I*, Proc. LMS 109 (2014), Def. 1.1; Zwegers' `μ` up to a factor) is

`m(x, q, z) = j(z; q)⁻¹ · Σ_{r∈ℤ} (−1)ʳ q^{r(r−1)/2} zʳ / (1 − q^{r−1}xz)`,

a meromorphic function of `x` and `z` with poles at `z ∈ q^ℤ` and `xz ∈ q^ℤ`. Here it is a total
function `appellLerch x q z` (`alSum x q z / jTheta q z`); the statements that need convergence
or `j(z) ≠ 0` carry the hypotheses `z ∉ q^ℤ`, `xz ∉ q^ℤ` explicitly.

* `summable_alTerm`, `hasSum_alTerm`: absolute convergence for `xz ∉ q^ℤ`;
* `appellLerch_eq_tri`: the form `−z·j(z)⁻¹·Σ (−1)ʳq^{r(r+1)/2}zʳ/(1 − xzqʳ)`;
* `appellLerch_mul_q`: `m(x, q, qz) = m(x, q, z)` (H–M (3.2a));
* `appellLerch_inv`: `m(x, q, z) = x⁻¹·m(x⁻¹, q, z⁻¹)` (H–M (3.2c));
* `appellLerch_q_mul`: `m(qx, q, z) = 1 − x·m(x, q, z)` (H–M (3.2e));
* `appellLerch_zpow_mul_right`: `m(x, q, q^k z) = m(x, q, z)` for `k ∈ ℤ`.

The change of `z` (H–M Theorem 3.3) is in `QSeries.AppellLerch.ZChange`.
-/

@[expose] public section

namespace QSeries.AppellLerch

open Filter Topology Finset QSeries.Identities QSeries.Analytic

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q x z : 𝕜}

/-- The term `(−1)ʳq^{r(r−1)/2}zʳ/(1 − q^{r−1}xz)` of the Appell–Lerch sum. -/
noncomputable def alTerm (x q z : 𝕜) (r : ℤ) : 𝕜 :=
  (-1) ^ r * q ^ zChoose2 r * z ^ r / (1 - q ^ (r - 1) * x * z)

/-- `Σ_{r∈ℤ} (−1)ʳq^{r(r−1)/2}zʳ/(1 − q^{r−1}xz) = j(z; q)·m(x, q, z)`. -/
noncomputable def alSum (x q z : 𝕜) : 𝕜 := ∑' r : ℤ, alTerm x q z r

/-- The Appell–Lerch sum `m(x, q, z)` of Hickerson and Mortenson. -/
noncomputable def appellLerch (x q z : 𝕜) : 𝕜 := alSum x q z / jTheta q z

omit [CompleteSpace 𝕜] in
/-- For `w ∉ q^ℤ` the numbers `1 − q^r w` stay away from `0`. -/
theorem exists_le_norm_one_sub_zpow_mul (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {w : 𝕜} (hw0 : w ≠ 0)
    (hw : ∀ k : ℤ, w ≠ q ^ k) : ∃ c : ℝ, 0 < c ∧ ∀ r : ℤ, c ≤ ‖1 - q ^ r * w‖ := by
  have hr := norm_pos_iff.mpr hq0
  have hwn := norm_pos_iff.mpr hw0
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hq
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (show 0 < min (2⁻¹ / ‖w‖) (‖w‖ / 2) by
    positivity))).exists
  have hN1 : ‖q‖ ^ N * ‖w‖ < 2⁻¹ := by
    have := hN.trans_le (min_le_left _ _)
    rwa [lt_div_iff₀ hwn] at this
  have hN2 : ‖q‖ ^ N * 2 < ‖w‖ := by
    have := hN.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by norm_num)] at this
  have hne : ∀ r : ℤ, 1 - q ^ r * w ≠ 0 := fun r h ↦ by
    refine hw (-r) ?_
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_right (by linear_combination -h)
  -- the finitely many `r` in between
  set F : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  have hF : F.Nonempty := ⟨0, by simp [F]⟩
  obtain ⟨r0, -, hr0⟩ := F.exists_min_image (fun r ↦ ‖1 - q ^ r * w‖) hF
  refine ⟨min 2⁻¹ ‖1 - q ^ r0 * w‖, lt_min (by norm_num) (norm_pos_iff.mpr (hne r0)), fun r ↦ ?_⟩
  rcases lt_or_ge (N : ℤ) r with h | h
  · -- `‖q^r w‖ < 1/2`
    refine (min_le_left _ _).trans ?_
    have h1 : ‖q ^ r * w‖ ≤ 2⁻¹ := by
      rw [norm_mul, norm_zpow]
      have : ‖q‖ ^ r ≤ ‖q‖ ^ (N : ℤ) := zpow_le_zpow_right_of_le_one₀ hr hq.le h.le
      rw [zpow_natCast] at this
      nlinarith
    calc (2⁻¹ : ℝ) ≤ ‖(1 : 𝕜)‖ - ‖q ^ r * w‖ := by rw [norm_one]; linarith
      _ ≤ _ := norm_sub_norm_le _ _
  rcases lt_or_ge r (-(N : ℤ)) with h' | h'
  · -- `‖q^r w‖ > 2`
    refine (min_le_left _ _).trans ?_
    have h1 : 2 ≤ ‖q ^ r * w‖ := by
      rw [norm_mul, norm_zpow]
      have h2 : ‖q‖ ^ (-(N : ℤ)) ≤ ‖q‖ ^ r := zpow_le_zpow_right_of_le_one₀ hr hq.le h'.le
      rw [zpow_neg, zpow_natCast] at h2
      have h3 : 2 ≤ (‖q‖ ^ N)⁻¹ * ‖w‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hr N)]; linarith
      calc (2 : ℝ) ≤ (‖q‖ ^ N)⁻¹ * ‖w‖ := h3
        _ ≤ _ := by gcongr
    calc (2⁻¹ : ℝ) ≤ ‖q ^ r * w‖ - ‖(1 : 𝕜)‖ := by rw [norm_one]; linarith
      _ ≤ ‖q ^ r * w - 1‖ := norm_sub_norm_le _ _
      _ = _ := norm_sub_rev _ _
  · exact (min_le_right _ _).trans (hr0 r (by simp [F]; omega))

omit [CompleteSpace 𝕜] in
/-- `Σ_{n∈ℤ} ‖q‖^{n(n−1)/2}‖z‖ⁿ < ∞`. -/
theorem summable_norm_theta (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    Summable fun n : ℤ ↦ ‖q‖ ^ zChoose2 n * ‖z‖ ^ n := by
  have hr := norm_pos_iff.mpr hq0
  have hzn := norm_pos_iff.mpr hz
  have h := (hasSum_jacobi_triple (𝕜 := ℝ) (q := ‖q‖) hr.ne' (by simpa using hq)
    (t := -‖z‖) (neg_ne_zero.mpr hzn.ne')).summable
  refine h.congr fun n ↦ ?_
  rw [neg_eq_neg_one_mul ‖z‖, mul_zpow]
  have h1 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_zpow]; norm_num
  linear_combination (‖q‖ ^ zChoose2 n * ‖z‖ ^ n) * h1

omit [CompleteSpace 𝕜] in
/-- A bound for the terms of the Appell–Lerch series by a theta series. -/
theorem norm_alTerm_le {c : ℝ} (hc : 0 < c) (h : ∀ r : ℤ, c ≤ ‖1 - q ^ r * (x * z)‖) (r : ℤ) :
    ‖alTerm x q z r‖ ≤ ‖q‖ ^ zChoose2 r * ‖z‖ ^ r / c := by
  rw [alTerm, norm_div, norm_mul, norm_mul, norm_zpow, norm_zpow, norm_zpow, norm_neg, norm_one,
    one_zpow, one_mul, mul_assoc]
  exact div_le_div_of_nonneg_left (by positivity) hc (h (r - 1))

omit [CompleteSpace 𝕜] in
/-- The Appell–Lerch series converges absolutely for `xz ∉ q^ℤ`. -/
theorem summable_norm_alTerm (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0) (hz0 : z ≠ 0)
    (hxz : ∀ k : ℤ, x * z ≠ q ^ k) : Summable fun r : ℤ ↦ ‖alTerm x q z r‖ := by
  obtain ⟨c, hc, h⟩ := exists_le_norm_one_sub_zpow_mul hq0 hq (mul_ne_zero hx0 hz0) hxz
  exact ((summable_norm_theta hq0 hq hz0).div_const c).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (norm_alTerm_le hc h)

/-- The Appell–Lerch series converges for `xz ∉ q^ℤ`. -/
theorem summable_alTerm (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0) (hz0 : z ≠ 0)
    (hxz : ∀ k : ℤ, x * z ≠ q ^ k) : Summable (alTerm x q z) :=
  (summable_norm_alTerm hq0 hq hx0 hz0 hxz).of_norm

/-- The Appell–Lerch series sums to `alSum x q z`. -/
theorem hasSum_alTerm (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0) (hz0 : z ≠ 0)
    (hxz : ∀ k : ℤ, x * z ≠ q ^ k) : HasSum (alTerm x q z) (alSum x q z) :=
  (summable_alTerm hq0 hq hx0 hz0 hxz).hasSum

/-- `Σ_r (−1)ʳq^{r(r−1)/2}zʳ/(1 − q^{r−1}xz) = j(z; q)·m(x, q, z)` for `z ∉ q^ℤ`. -/
theorem alSum_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz0 : z ≠ 0) (hz : ∀ k : ℤ, z ≠ q ^ k) :
    alSum x q z = jTheta q z * appellLerch x q z := by
  rw [appellLerch, mul_div_cancel₀ _ (jTheta_ne_zero hq0 hq hz0 hz)]

omit [CompleteSpace 𝕜] in
/-- `r(r+1)/2 = (r+1)r/2`: `zTri r = zChoose2 (r + 1)`. -/
theorem zTri_eq_zChoose2 (r : ℤ) : zTri r = zChoose2 (r + 1) := by
  have h1 := zTri_mul_two r
  have h2 := zChoose2_mul_two (r + 1)
  have : zTri r * 2 = zChoose2 (r + 1) * 2 := by linear_combination h1 - h2
  omega

omit [CompleteSpace 𝕜] in
/-- The term in the form with `q^{r(r+1)/2}`: the term `r + 1` is
`−z·(−1)ʳq^{r(r+1)/2}zʳ/(1 − xzqʳ)`. -/
theorem alTerm_add_one (hz0 : z ≠ 0) (r : ℤ) :
    alTerm x q z (r + 1) = -z * ((-1) ^ r * q ^ zTri r * z ^ r / (1 - x * z * q ^ r)) := by
  rw [alTerm, zTri_eq_zChoose2, add_sub_cancel_right, zpow_add_one₀ hz0,
    zpow_add_one₀ (by norm_num : (-1 : 𝕜) ≠ 0), show q ^ r * x * z = x * z * q ^ r by ring]
  ring

omit [CompleteSpace 𝕜] in
/-- The Appell–Lerch sum in the form
`m(x, q, z) = −z·j(z; q)⁻¹·Σ_{r∈ℤ} (−1)ʳq^{r(r+1)/2}zʳ/(1 − xzqʳ)`. -/
theorem appellLerch_eq_tri (hz0 : z ≠ 0) :
    appellLerch x q z =
      -z * (jTheta q z)⁻¹ * ∑' r : ℤ, (-1) ^ r * q ^ zTri r * z ^ r / (1 - x * z * q ^ r) := by
  rw [appellLerch, alSum, ← (Equiv.addRight (1 : ℤ)).tsum_eq]
  simp only [Equiv.coe_addRight, alTerm_add_one hz0, tsum_mul_left]
  ring

omit [CompleteSpace 𝕜] in
/-- The terms of the series at `qz`: a shift of `r`. -/
theorem alTerm_mul_q (hq0 : q ≠ 0) (hz0 : z ≠ 0) (r : ℤ) :
    alTerm x q (q * z) r = -z⁻¹ * alTerm x q z (r + 1) := by
  rw [alTerm, alTerm, zChoose2_add_one, add_sub_cancel_right, mul_zpow, zpow_add_one₀ hz0,
    zpow_add_one₀ (by norm_num : (-1 : 𝕜) ≠ 0), zpow_add₀ hq0,
    show q ^ (r - 1) * x * (q * z) = q ^ r * x * z by
      rw [zpow_sub_one₀ hq0]; field_simp]
  field_simp

/-- `m(x, q, qz) = m(x, q, z)`. -/
theorem appellLerch_mul_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz0 : z ≠ 0) :
    appellLerch x q (q * z) = appellLerch x q z := by
  have h : alSum x q (q * z) = -z⁻¹ * alSum x q z := by
    rw [alSum, alSum, ← (Equiv.addRight (1 : ℤ)).tsum_eq (alTerm x q z), ← tsum_mul_left]
    exact tsum_congr fun r ↦ alTerm_mul_q hq0 hz0 r
  rw [appellLerch, appellLerch, h, jTheta_mul_q hq0 hq hz0]
  field_simp

/-- `m(x, q, q^k z) = m(x, q, z)` for `k ∈ ℤ`. -/
theorem appellLerch_zpow_mul_right (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz0 : z ≠ 0) (k : ℤ) :
    appellLerch x q (q ^ k * z) = appellLerch x q z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one₀ hq0, mul_comm (q ^ (k : ℤ)), mul_assoc,
      appellLerch_mul_q hq0 hq (mul_ne_zero (zpow_ne_zero _ hq0) hz0), ih]
  | pred k ih =>
    rw [← appellLerch_mul_q hq0 hq (mul_ne_zero (zpow_ne_zero _ hq0) hz0), ← mul_assoc,
      ← zpow_one_add₀ hq0, show 1 + (-(k : ℤ) - 1) = -(k : ℤ) by ring, ih]

omit [CompleteSpace 𝕜] in
/-- The terms of the series at `(x⁻¹, z⁻¹)`: the reflection `r ↦ 1 − r`. -/
theorem alTerm_inv (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hz0 : z ≠ 0) (r : ℤ) :
    alTerm x⁻¹ q z⁻¹ (2 - r) = -(x / z) * alTerm x q z r := by
  have e : zChoose2 (2 - r) = zChoose2 r - (r - 1) := by
    have h1 := zChoose2_mul_two (2 - r)
    have h2 := zChoose2_mul_two r
    have : zChoose2 (2 - r) * 2 = (zChoose2 r - (r - 1)) * 2 := by linear_combination h1 - h2
    omega
  have hq1 : q ^ (r - 1) ≠ 0 := zpow_ne_zero _ hq0
  have e1 : q ^ (2 - r - 1) = (q ^ (r - 1))⁻¹ := by
    rw [← zpow_neg]; congr 1; ring
  have e2 : (-1 : 𝕜) ^ (2 - r) = (-1) ^ r := by
    rw [zpow_sub₀ (by norm_num : (-1 : 𝕜) ≠ 0)]
    have h1 : ((-1 : 𝕜) ^ r) * (-1) ^ r = 1 := by rw [← mul_zpow]; norm_num
    have h0 : ((-1 : 𝕜)) ^ r ≠ 0 := zpow_ne_zero _ (by norm_num)
    field_simp
    linear_combination -h1
  have e3 : z⁻¹ ^ (2 - r) = z ^ r / z ^ 2 := by
    rw [inv_zpow', neg_sub, zpow_sub₀ hz0]; norm_cast
  have hx1 : q ^ (r - 1) * x * z ≠ 0 := mul_ne_zero (mul_ne_zero hq1 hx0) hz0
  have hD : 1 - (q ^ (r - 1))⁻¹ * x⁻¹ * z⁻¹ =
      -(1 - q ^ (r - 1) * x * z) / (q ^ (r - 1) * x * z) := by
    field_simp
    ring
  rw [alTerm, alTerm, e, e1, e2, e3, hD, zpow_sub₀ hq0]
  by_cases hd : 1 - q ^ (r - 1) * x * z = 0
  · rw [hd, neg_zero, zero_div, div_zero, div_zero, mul_zero]
  · field_simp

/-- `m(x⁻¹, q, z⁻¹) = x·m(x, q, z)`, that is `m(x, q, z) = x⁻¹·m(x⁻¹, q, z⁻¹)`. -/
theorem appellLerch_inv (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0) (hz0 : z ≠ 0) :
    appellLerch x⁻¹ q z⁻¹ = x * appellLerch x q z := by
  have h : alSum x⁻¹ q z⁻¹ = -(x / z) * alSum x q z := by
    rw [alSum, alSum, ← (Equiv.subLeft (2 : ℤ)).tsum_eq (alTerm x⁻¹ q z⁻¹), ← tsum_mul_left]
    exact tsum_congr fun r ↦ alTerm_inv hq0 hx0 hz0 r
  rw [appellLerch, appellLerch, h, jTheta_inv hq hz0]
  field_simp

omit [CompleteSpace 𝕜] in
/-- The terms of the series at `qx`. -/
theorem alTerm_q_mul (hq0 : q ≠ 0) (hz0 : z ≠ 0) (r : ℤ)
    (hd : 1 - q ^ r * (x * z) ≠ 0) :
    alTerm (q * x) q z r =
      (-1) ^ r * q ^ zChoose2 r * z ^ r - x * alTerm x q z (r + 1) := by
  rw [alTerm, alTerm, zChoose2_add_one, add_sub_cancel_right, zpow_add_one₀ hz0,
    zpow_add_one₀ (by norm_num : (-1 : 𝕜) ≠ 0), zpow_add₀ hq0,
    show q ^ (r - 1) * (q * x) * z = q ^ r * x * z by
      rw [zpow_sub_one₀ hq0]; field_simp]
  have hd' : 1 - q ^ r * x * z ≠ 0 := by rwa [mul_assoc]
  field_simp
  ring

/-- `Σ_r` form of `m(qx, q, z) = 1 − x·m(x, q, z)`: `S(qx) = j(z) − x·S(x)`. -/
theorem alSum_q_mul (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0) (hz0 : z ≠ 0)
    (hxz : ∀ k : ℤ, x * z ≠ q ^ k) : alSum (q * x) q z = jTheta q z - x * alSum x q z := by
  have hne : ∀ r : ℤ, 1 - q ^ r * (x * z) ≠ 0 := fun r h ↦ by
    refine hxz (-r) ?_
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_right (by linear_combination -h)
  have h1 := hasSum_jTheta hq0 hq hz0
  have h2 := (hasSum_alTerm hq0 hq hx0 hz0 hxz).mul_left x
  rw [← (Equiv.addRight (1 : ℤ)).hasSum_iff] at h2
  have h3 := h1.sub h2
  refine HasSum.tsum_eq (h3.congr_fun fun r ↦ ?_)
  simp only [Function.comp_apply, Equiv.coe_addRight]
  exact alTerm_q_mul hq0 hz0 r (hne r)

/-- `m(qx, q, z) = 1 − x·m(x, q, z)` for `z ∉ q^ℤ`, `xz ∉ q^ℤ`. -/
theorem appellLerch_q_mul (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0) (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ q ^ k) (hxz : ∀ k : ℤ, x * z ≠ q ^ k) :
    appellLerch (q * x) q z = 1 - x * appellLerch x q z := by
  have hj := jTheta_ne_zero hq0 hq hz0 hz
  rw [appellLerch, appellLerch, alSum_q_mul hq0 hq hx0 hz0 hxz]
  field_simp

omit [CompleteSpace 𝕜] in
/-- `−1 ∉ q^ℤ` (in characteristic `≠ 2`). -/
theorem neg_one_ne_zpow (h2 : (2 : 𝕜) ≠ 0) (hq : ‖q‖ < 1) (k : ℤ) : (-1 : 𝕜) ≠ q ^ k :=
  fun h ↦ by
  have hk : k = 0 := by
    by_contra hk
    have h1 : ‖q‖ ^ k = 1 := by rw [← norm_zpow, ← h, norm_neg, norm_one]
    exact hk ((zpow_eq_one_iff_right₀ (norm_nonneg q) hq.ne).mp h1)
  rw [hk, zpow_zero] at h
  exact h2 (by linear_combination -h)

end QSeries.AppellLerch
