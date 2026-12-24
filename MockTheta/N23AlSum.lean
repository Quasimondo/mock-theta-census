module

public import MockTheta.N23Defs
import Mathlib.Tactic

/-!
# Three facts on the Appell–Lerch series `alSum` (for v85, v86, v90)

For a base `0 < |q| < 1` over `ℂ`, with `alSum x q z = Σ_r (−1)ʳq^{r(r−1)/2}zʳ/(1 − q^{r−1}xz)
= j(z; q)·m(x, q, z)`:

* `n23_alSum_one`: the classical partial fraction `Σ_r (−1)ʳq^{r(r−1)/2}/(1 − q^{r−1}u) =
  −(q; q)∞³/j(u; q)` for `u ∉ q^ℤ` ((pf) of v90 §3);
* `n23_differentiableOn_alSum_curve`: with `xz = u ∉ q^ℤ` fixed, `d ↦ alSum (u/d) q d` is
  holomorphic on `ℂ ∖ {0}` (a Laurent series in `d`);
* `n23_alSum_zpow_mul`: `alSum x q (q^k z) = (−1)^k q^{−k(k−1)/2} z^{−k}·alSum x q z`, the factor of
  `jTheta_zpow_mul` (the hypothesis `|q| < 1` is not used; it is kept for a uniform interface).
-/

@[expose] public section

namespace MockTheta.N23

open Finset Filter Topology QSeries.AppellLerch QSeries.Identities QSeries.Analytic

variable {q : ℂ}

/-- The partial fraction of `1/j`: `Σ_r (−1)ʳq^{r(r−1)/2}/(1 − q^{r−1}u) = −(q; q)∞³/j(u; q)`
for `u ∉ q^ℤ`. -/
theorem n23_alSum_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : ℂ} (hu0 : u ≠ 0)
    (hu : ∀ k : ℤ, u ≠ q ^ k) : alSum u q 1 = -(qPochhammerInf q q ^ 3) / jTheta q u := by
  have hper : ∀ x : ℂ, x ≠ 0 → alHat q 1 (q * x) = alHat q 1 x := fun x hx ↦ by
    rw [alHat_mul_q hq0 hq one_ne_zero hx, jTheta_one hq]
    simp
  have h1 := eq_of_mul_periodic hq0 hq (differentiableOn_alHat hq0 hq one_ne_zero) hper hu0
  have h2 := alHat_eq hq0 hq hu0 one_ne_zero (by simpa using hu)
  rw [mul_one] at h2
  rw [h2, alHat_one hq0 hq] at h1
  rw [eq_div_iff (jTheta_ne_zero hq0 hq hu0 hu), h1]
  ring

/-- `alSum x q (qz) = −alSum x q z/z`. -/
theorem n23_alSum_mul_q (hq0 : q ≠ 0) {x z : ℂ} (hz0 : z ≠ 0) :
    alSum x q (q * z) = -(alSum x q z / z) := by
  have h : alSum x q (q * z) = -z⁻¹ * alSum x q z := by
    rw [alSum, alSum, ← (Equiv.addRight (1 : ℤ)).tsum_eq (alTerm x q z), ← tsum_mul_left]
    exact tsum_congr fun r ↦ alTerm_mul_q hq0 hz0 r
  rw [h]
  ring

set_option linter.unusedVariables false in
/-- `alSum x q (q^k z) = (−1)^k q^{−k(k−1)/2} z^{−k}·alSum x q z` for `k ∈ ℤ`. -/
theorem n23_alSum_zpow_mul (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x z : ℂ} (hz0 : z ≠ 0) (k : ℤ) :
    alSum x q (q ^ k * z) = (-1) ^ k * q ^ (-zChoose2 k) * z ^ (-k) * alSum x q z := by
  induction k using Int.induction_on with
  | zero => simp [zChoose2]
  | succ k ih =>
    have hk : q ^ (k : ℤ) * z ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hz0
    have e : zChoose2 ((k : ℤ) + 1) = zChoose2 k + k := zChoose2_add_one _
    rw [show q ^ ((k : ℤ) + 1) * z = q * (q ^ (k : ℤ) * z) by rw [zpow_add_one₀ hq0]; ring,
      n23_alSum_mul_q hq0 hk, ih, e, neg_add, zpow_add₀ hq0, neg_add, zpow_add₀ hz0,
      zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    simp only [zpow_neg, zpow_one]
    field_simp
  | pred k ih =>
    have hk : q ^ (-(k : ℤ) - 1) * z ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hz0
    have e : zChoose2 (-(k : ℤ) - 1) = zChoose2 (-(k : ℤ)) + k + 1 := by
      have := zChoose2_add_one (-(k : ℤ) - 1)
      rw [sub_add_cancel] at this; omega
    have h := n23_alSum_mul_q (x := x) hq0 hk
    rw [show q * (q ^ (-(k : ℤ) - 1) * z) = q ^ (-(k : ℤ)) * z by
      rw [← mul_assoc, ← zpow_one_add₀ hq0]; congr 2; ring, ih] at h
    have h2 : alSum x q (q ^ (-(k : ℤ) - 1) * z) =
        -(q ^ (-(k : ℤ) - 1) * z) * ((-1) ^ (-(k : ℤ)) * q ^ (-zChoose2 (-(k : ℤ))) *
          z ^ (- -(k : ℤ)) * alSum x q z) := by
      rw [h]; field_simp
    rw [h2, e, show -(k : ℤ) - 1 = -(k : ℤ) + -1 by ring, zpow_add₀ hq0,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show -(-(k : ℤ) + -1) = - -(k : ℤ) + 1 by ring,
      zpow_add₀ hz0, show -(zChoose2 (-(k : ℤ)) + k + 1) = -zChoose2 (-(k : ℤ)) + (-(k : ℤ) + -1)
        by ring, zpow_add₀ hq0, zpow_add₀ hq0]
    simp only [zpow_neg, zpow_one]
    field_simp

/-- `|d|ʳ ≤ aʳ + bʳ` for `a ≤ |d| ≤ b`, `r ∈ ℤ`. -/
theorem n23_zpow_le_add {a b t : ℝ} (ha : 0 < a) (h1 : a ≤ t) (h2 : t ≤ b) (r : ℤ) :
    t ^ r ≤ a ^ r + b ^ r := by
  have ht : 0 < t := ha.trans_le h1
  have hb : 0 < b := ht.trans_le h2
  rcases le_or_gt 0 r with hr | hr
  · have := zpow_le_zpow_left₀ hr ht.le h2
    have : 0 ≤ a ^ r := by positivity
    linarith
  · have h3 : t⁻¹ ^ (-r) ≤ a⁻¹ ^ (-r) :=
      zpow_le_zpow_left₀ (by omega) (by positivity) (inv_anti₀ ha h1)
    rw [inv_zpow', inv_zpow', neg_neg] at h3
    have : 0 ≤ b ^ r := by positivity
    linarith

/-- With `xz = u ∉ q^ℤ` fixed, the Appell–Lerch series is the Laurent series
`Σ_r (−1)ʳq^{r(r−1)/2}dʳ/(1 − q^{r−1}u)` in `z = d`, holomorphic on `ℂ ∖ {0}`. -/
theorem n23_differentiableOn_alSum_curve (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : ℂ}
    (hu0 : u ≠ 0) (hu : ∀ k : ℤ, u ≠ q ^ k) :
    DifferentiableOn ℂ (fun d : ℂ ↦ alSum (u / d) q d) {0}ᶜ := by
  obtain ⟨c, hc, hcb⟩ := exists_le_norm_one_sub_zpow_mul hq0 hq hu0 hu
  set g : ℂ → ℂ := fun d ↦ ∑' r : ℤ, (-1) ^ r * q ^ zChoose2 r * d ^ r / (1 - q ^ (r - 1) * u)
    with hg
  have heq : ∀ d : ℂ, d ≠ 0 → alSum (u / d) q d = g d := fun d hd ↦ by
    simp only [hg, alSum, alTerm]
    refine tsum_congr fun r ↦ ?_
    rw [mul_assoc (q ^ (r - 1)), div_mul_cancel₀ u hd]
  intro d0 hd0
  have hd0' : 0 < ‖d0‖ := norm_pos_iff.mpr hd0
  set a : ℝ := ‖d0‖ / 2 with had
  set b : ℝ := 2 * ‖d0‖ with hbd
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  set U : Set ℂ := {d | a < ‖d‖ ∧ ‖d‖ < b} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hmem : d0 ∈ U := ⟨by rw [had]; linarith, by rw [hbd]; linarith⟩
  have hU0 : ∀ d ∈ U, d ≠ 0 := fun d hd h0 ↦ by
    have := hd.1
    rw [h0, norm_zero] at this
    linarith
  have hsa := summable_norm_theta hq0 hq (z := (a : ℂ)) (by exact_mod_cast ha.ne')
  have hsb := summable_norm_theta hq0 hq (z := (b : ℂ)) (by exact_mod_cast hb.ne')
  rw [Complex.norm_of_nonneg ha.le] at hsa
  rw [Complex.norm_of_nonneg hb.le] at hsb
  have hd : DifferentiableOn ℂ g U := by
    refine Complex.differentiableOn_tsum_of_summable_norm ((hsa.add hsb).div_const c)
      (fun r d hd ↦ ?_) hUo fun r d hd ↦ ?_
    · exact (((differentiableAt_zpow.mpr (Or.inl (hU0 d hd))).const_mul _).div_const
        _).differentiableWithinAt
    · have e : ‖(-1) ^ r * q ^ zChoose2 r * d ^ r / (1 - q ^ (r - 1) * u)‖ =
          ‖q‖ ^ zChoose2 r * ‖d‖ ^ r / ‖1 - q ^ (r - 1) * u‖ := by
        rw [norm_div, norm_mul, norm_mul, norm_zpow, norm_zpow, norm_zpow, norm_neg, norm_one,
          one_zpow, one_mul]
      have h1 := n23_zpow_le_add ha hd.1.le hd.2.le r
      have h2 := hcb (r - 1)
      have h3 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      rw [e, ← mul_add]
      gcongr
  exact ((hd.differentiableAt (hUo.mem_nhds hmem)).congr_of_eventuallyEq
    (eventuallyEq_of_mem (hUo.mem_nhds hmem) fun d hd ↦ heq d (hU0 d hd))).differentiableWithinAt

end MockTheta.N23
