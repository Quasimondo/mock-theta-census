module

public import QSeries.Analytic.JacobiTripleProduct
public import QSeries.Analytic.PeriodicAnnulus
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic

/-!
# Theorem 72 (c), (d) of v76 over `ℂ`: the Appell–Lerch sum `B`

For `0 < |q| < 1`: `B(z) = Σ_{r∈ℤ} zʳq^{r(r+1)/2}/(1 − zqʳ)`, here on the annulus
`|q| < |z| < |q|⁻¹` (`annulusQ q`), where its only pole is `z = 1` (the term `r = 0`):
`B(z) = 1/(1 − z) + B₀(z)` with
`B₀(z) = Σ_{m≥0} q^{(m+1)(m+2)/2}·[z^{m+1}/(1 − zq^{m+1}) − z^{−m−2}/(1 − q^{m+1}/z)]` (the terms
`r = m + 1` and `r = −m − 1`), holomorphic on the annulus.
-/

@[expose] public section

namespace MockTheta.V76C

open QSeries.Analytic QSeries.Identities Finset Filter Topology Set

variable {q : ℂ}

/-- The terms `r = m + 1` and `r = −m − 1` of `B`. -/
noncomputable def cBt (q z : ℂ) (m : ℕ) : ℂ :=
  q ^ (m + 2).choose 2 * (z ^ (m + 1) / (1 - z * q ^ (m + 1)) -
    (z ^ (m + 2))⁻¹ / (1 - q ^ (m + 1) / z))

/-- `B₀(z) = B(z) − 1/(1 − z)`. -/
noncomputable def cB0 (q z : ℂ) : ℂ := ∑' m, cBt q z m

/-- The open sub-annulus `a < |z| < b`. -/
def subAnn (a b : ℝ) : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b}

lemma isOpen_subAnn (a b : ℝ) : IsOpen (subAnn a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

section bounds

variable {a b : ℝ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha : ‖q‖ < a) (hb : b * ‖q‖ < 1)
include hq0 hq ha hb

lemma norm_cBt_parts {z : ℂ} (hz : z ∈ subAnn a b) (m : ℕ) :
    ‖z ^ (m + 1) / (1 - z * q ^ (m + 1))‖ ≤ max b a⁻¹ ^ (m + 2) /
      min (1 - b * ‖q‖) (1 - ‖q‖ / a) ∧
    ‖(z ^ (m + 2))⁻¹ / (1 - q ^ (m + 1) / z)‖ ≤ max b a⁻¹ ^ (m + 2) /
      min (1 - b * ‖q‖) (1 - ‖q‖ / a) := by
  have hr := norm_pos_iff.mpr hq0
  have ha0 : 0 < a := hr.trans ha
  have hz0 : 0 < ‖z‖ := ha0.trans hz.1
  have hb0 : 0 < b := hz0.trans hz.2
  set M := max b a⁻¹
  have hM1 : 1 ≤ M := by
    rcases le_or_gt 1 b with h | h
    · exact h.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      exact (one_le_inv₀ ha0).mpr (hz.1.trans hz.2 |>.trans h).le
  have hc1 : 0 < 1 - b * ‖q‖ := by linarith
  have hc2 : 0 < 1 - ‖q‖ / a := by rw [sub_pos, div_lt_one ha0]; exact ha
  set c := min (1 - b * ‖q‖) (1 - ‖q‖ / a)
  have hc : 0 < c := lt_min hc1 hc2
  have hpow : ‖q‖ ^ (m + 1) ≤ ‖q‖ := by
    simpa using pow_le_pow_of_le_one hr.le hq.le (show 1 ≤ m + 1 by omega)
  constructor
  · have hd : c ≤ ‖1 - z * q ^ (m + 1)‖ := by
      refine (min_le_left _ _).trans ?_
      calc 1 - b * ‖q‖ ≤ 1 - ‖z * q ^ (m + 1)‖ := by
            rw [norm_mul, norm_pow]
            nlinarith [hz.2, norm_nonneg z, pow_nonneg hr.le (m + 1)]
        _ ≤ ‖1 - z * q ^ (m + 1)‖ := by
            have := norm_sub_norm_le (1 : ℂ) (z * q ^ (m + 1)); rwa [norm_one] at this
    rw [norm_div, norm_pow]
    refine div_le_div₀ (by positivity) ?_ hc hd
    calc ‖z‖ ^ (m + 1) ≤ M ^ (m + 1) :=
          pow_le_pow_left₀ hz0.le (hz.2.le.trans (le_max_left _ _)) _
      _ ≤ M ^ (m + 2) := pow_le_pow_right₀ hM1 (by omega)
  · have hd : c ≤ ‖1 - q ^ (m + 1) / z‖ := by
      refine (min_le_right _ _).trans ?_
      calc 1 - ‖q‖ / a ≤ 1 - ‖q ^ (m + 1) / z‖ := by
            rw [norm_div, norm_pow]
            have : ‖q‖ ^ (m + 1) / ‖z‖ ≤ ‖q‖ / a :=
              div_le_div₀ hr.le hpow ha0 hz.1.le
            linarith
        _ ≤ ‖1 - q ^ (m + 1) / z‖ := by
            have := norm_sub_norm_le (1 : ℂ) (q ^ (m + 1) / z); rwa [norm_one] at this
    rw [norm_div, norm_inv, norm_pow, ← inv_pow]
    refine div_le_div₀ (by positivity) ?_ hc hd
    exact pow_le_pow_left₀ (by positivity)
      (((inv_le_inv₀ hz0 ha0).mpr hz.1.le).trans (le_max_right _ _)) _

lemma norm_cBt_le {z : ℂ} (hz : z ∈ subAnn a b) (m : ℕ) :
    ‖cBt q z m‖ ≤ ‖q‖ ^ (m + 2).choose 2 * (2 * max b a⁻¹ ^ (m + 2) /
      min (1 - b * ‖q‖) (1 - ‖q‖ / a)) := by
  obtain ⟨h1, h2⟩ := norm_cBt_parts hq0 hq ha hb hz m
  rw [cBt, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

omit ha hb in
lemma summable_cBt_bound (M c : ℝ) :
    Summable fun m : ℕ ↦ ‖q‖ ^ (m + 2).choose 2 * (2 * M ^ (m + 2) / c) := by
  have hr := norm_pos_iff.mpr hq0
  have h := (summable_nat_add_iff 2).mpr (summable_pow_choose_two_mul_pow hr hq M)
  refine (h.mul_left (2 / c)).congr fun m ↦ ?_
  ring

lemma den_ne {z : ℂ} (hz : z ∈ subAnn a b) (m : ℕ) :
    z ≠ 0 ∧ 1 - z * q ^ (m + 1) ≠ 0 ∧ 1 - q ^ (m + 1) / z ≠ 0 := by
  have hr := norm_pos_iff.mpr hq0
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((hr.trans ha).trans hz.1)
  refine ⟨hz0, fun h ↦ ?_, fun h ↦ ?_⟩
  · have : ‖z * q ^ (m + 1)‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖z‖ * ‖q‖ ^ (m + 1) ≤ b * ‖q‖ := mul_le_mul hz.2.le
            (by simpa using pow_le_pow_of_le_one hr.le hq.le (show 1 ≤ m + 1 by omega))
            (by positivity) ((norm_nonneg z).trans hz.2.le)
        _ < 1 := hb
    rw [← sub_eq_zero.mp h, norm_one] at this
    exact lt_irrefl _ this
  · have : ‖q ^ (m + 1) / z‖ < 1 := by
      rw [norm_div, norm_pow, div_lt_one (norm_pos_iff.mpr hz0)]
      calc ‖q‖ ^ (m + 1) ≤ ‖q‖ := by
            simpa using pow_le_pow_of_le_one hr.le hq.le (show 1 ≤ m + 1 by omega)
        _ < ‖z‖ := ha.trans hz.1
    rw [← sub_eq_zero.mp h, norm_one] at this
    exact lt_irrefl _ this

lemma differentiableOn_cB0_sub :
    DifferentiableOn ℂ (cB0 q) (subAnn a b) := by
  have hr := norm_pos_iff.mpr hq0
  refine Complex.differentiableOn_tsum_of_summable_norm
    (summable_cBt_bound hq0 hq (max b a⁻¹) (min (1 - b * ‖q‖) (1 - ‖q‖ / a)))
    (fun m ↦ ?_) (isOpen_subAnn a b) fun m z hz ↦ norm_cBt_le hq0 hq ha hb hz m
  intro z hz
  obtain ⟨hz0, h1, h2⟩ := den_ne hq0 hq ha hb hz m
  refine (DifferentiableAt.differentiableWithinAt ?_)
  change DifferentiableAt ℂ (fun w ↦ q ^ (m + 2).choose 2 * (w ^ (m + 1) / (1 - w * q ^ (m + 1)) -
    (w ^ (m + 2))⁻¹ / (1 - q ^ (m + 1) / w))) z
  refine DifferentiableAt.const_mul (DifferentiableAt.sub ?_ ?_) _
  · exact (differentiableAt_pow _).div ((differentiableAt_const _).sub
      (differentiableAt_id.mul_const _)) h1
  · exact ((differentiableAt_pow (𝕜 := ℂ) (m + 2) (x := z)).inv (pow_ne_zero _ hz0)).div
      ((differentiableAt_const _).sub
      ((differentiableAt_const _).div differentiableAt_id hz0)) h2

end bounds

/-- `B₀` is holomorphic on the annulus `|q| < |z| < |q|⁻¹`. -/
theorem differentiableOn_cB0 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (cB0 q) (annulusQ q) := by
  intro x hx
  have hr := norm_pos_iff.mpr hq0
  set a := (‖q‖ + ‖x‖) / 2
  set b := (‖x‖ + ‖q‖⁻¹) / 2
  have ha : ‖q‖ < a := by have := hx.1; simp only [a]; linarith
  have hb : b * ‖q‖ < 1 := by
    have h := hx.2
    have : b < ‖q‖⁻¹ := by simp only [b]; linarith
    calc b * ‖q‖ < ‖q‖⁻¹ * ‖q‖ := by gcongr
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have hxU : x ∈ subAnn a b :=
    ⟨by simp only [a]; linarith [hx.1], by simp only [b]; linarith [hx.2]⟩
  exact ((differentiableOn_cB0_sub hq0 hq ha hb).differentiableAt
    ((isOpen_subAnn a b).mem_nhds hxU)).differentiableWithinAt

lemma exists_subAnn (hq0 : q ≠ 0) {x : ℂ} (hx : x ∈ annulusQ q) :
    ∃ a b : ℝ, ‖q‖ < a ∧ b * ‖q‖ < 1 ∧ x ∈ subAnn a b := by
  have hr := norm_pos_iff.mpr hq0
  refine ⟨(‖q‖ + ‖x‖) / 2, (‖x‖ + ‖q‖⁻¹) / 2, by linarith [hx.1], ?_,
    ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have : (‖x‖ + ‖q‖⁻¹) / 2 < ‖q‖⁻¹ := by linarith [hx.2]
  calc (‖x‖ + ‖q‖⁻¹) / 2 * ‖q‖ < ‖q‖⁻¹ * ‖q‖ := by gcongr
    _ = 1 := inv_mul_cancel₀ hr.ne'

lemma zTri_nat (n : ℕ) : zTri n = ((n + 1).choose 2 : ℕ) := by
  have := zChoose2_natCast (n + 1)
  push_cast at this
  rw [← this]
  unfold zTri zChoose2
  ring_nf

/-- The Appell–Lerch term `zʳq^{r(r+1)/2}/(1 − zqʳ)`. -/
noncomputable def cALt (q z : ℂ) (r : ℤ) : ℂ := z ^ r * q ^ zTri r / (1 - z * q ^ r)

lemma cALt_pos (z : ℂ) (m : ℕ) : cALt q z ((m + 1 : ℕ) : ℤ) =
    q ^ (m + 2).choose 2 * (z ^ (m + 1) / (1 - z * q ^ (m + 1))) := by
  rw [cALt, zTri_nat, zpow_natCast, zpow_natCast, zpow_natCast]
  ring

lemma cALt_neg (hq0 : q ≠ 0) {z : ℂ} {m : ℕ} (hz0 : z ≠ 0) (hd : 1 - q ^ (m + 1) / z ≠ 0) :
    cALt q z (-((m : ℤ) + 1)) =
      -(q ^ (m + 2).choose 2 * ((z ^ (m + 2))⁻¹ / (1 - q ^ (m + 1) / z))) := by
  have e : zTri (-((m : ℤ) + 1)) = ((m + 1).choose 2 : ℕ) := by
    rw [show -((m : ℤ) + 1) = -(m : ℤ) - 1 by ring, zTri_neg_sub_one, zTri_nat]
  rw [cALt, e, zpow_natCast, show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, choose_two_succ' (m + 1)]
  have hq1 : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0
  have hd' : z - q ^ (m + 1) ≠ 0 := by
    intro h; apply hd; rw [sub_eq_zero.mp h, div_self hq1, sub_self]
  have hd'' : q ^ (m + 1) - z ≠ 0 := fun h ↦ hd' (by linear_combination -h)
  rw [show (1 : ℂ) - z * (q ^ (m + 1))⁻¹ = (q ^ (m + 1) - z) / q ^ (m + 1) by field_simp,
    show (1 : ℂ) - q ^ (m + 1) / z = (z - q ^ (m + 1)) / z by field_simp]
  field_simp
  ring

/-- `B(z) = Σ_{r∈ℤ} zʳq^{r(r+1)/2}/(1 − zqʳ) = 1/(1 − z) + B₀(z)` on the annulus (at `z = 1` both
sides take the junk value `0` for `1/0`). -/
theorem hasSum_cALt (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz : z ∈ annulusQ q) :
    HasSum (cALt q z) (1 / (1 - z) + cB0 q z) := by
  obtain ⟨a, b, ha, hb, hzU⟩ := exists_subAnn hq0 hz
  set f1 : ℕ → ℂ := fun m ↦ q ^ (m + 2).choose 2 * (z ^ (m + 1) / (1 - z * q ^ (m + 1)))
  set f2 : ℕ → ℂ := fun m ↦ q ^ (m + 2).choose 2 * ((z ^ (m + 2))⁻¹ / (1 - q ^ (m + 1) / z))
  have hB := summable_cBt_bound hq0 hq (max b a⁻¹) (min (1 - b * ‖q‖) (1 - ‖q‖ / a))
  have s1 : Summable f1 := hB.of_norm_bounded fun m ↦ by
    have h := (norm_cBt_parts hq0 hq ha hb hzU m).1
    have h0 : 0 ≤ ‖z ^ (m + 1) / (1 - z * q ^ (m + 1))‖ := norm_nonneg _
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
    rw [mul_div_assoc]
    linarith [h0.trans h]
  have s2 : Summable f2 := hB.of_norm_bounded fun m ↦ by
    have h := (norm_cBt_parts hq0 hq ha hb hzU m).2
    have h0 : 0 ≤ ‖(z ^ (m + 2))⁻¹ / (1 - q ^ (m + 1) / z)‖ := norm_nonneg _
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
    rw [mul_div_assoc]
    linarith [h0.trans h]
  have hB0 : cB0 q z = ∑' m, f1 m - ∑' m, f2 m := by
    rw [← s1.tsum_sub s2, cB0]
    exact tsum_congr fun m ↦ by simp only [cBt, f1, f2, _root_.mul_sub]
  have hpos : HasSum (fun n : ℕ ↦ cALt q z n) (1 / (1 - z) + ∑' m, f1 m) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, sum_singleton, Nat.cast_zero]
    have h0 : cALt q z 0 = 1 / (1 - z) := by simp [cALt, zTri]
    rw [h0, add_sub_cancel_left]
    exact s1.hasSum.congr_fun fun m ↦ cALt_pos z m
  have hneg : HasSum (fun n : ℕ ↦ cALt q z (-((n : ℤ) + 1))) (-∑' m, f2 m) :=
    s2.hasSum.neg.congr_fun fun m ↦ by
      obtain ⟨hz0, -, hd⟩ := den_ne hq0 hq ha hb hzU m
      exact cALt_neg hq0 hz0 hd
  rw [hB0, show 1 / (1 - z) + (∑' m, f1 m - ∑' m, f2 m) =
    (1 / (1 - z) + ∑' m, f1 m) + -∑' m, f2 m by ring]
  exact HasSum.of_nat_of_neg_add_one hpos hneg

/-- `B(z) = 1/(1 − z) + B₀(z)` on the annulus. -/
noncomputable def cB (q z : ℂ) : ℂ := 1 / (1 - z) + cB0 q z

lemma zTri_succ (r : ℤ) : zTri (r + 1) = zTri r + r + 1 := by
  have h1 := zTri_mul_two (r + 1); have h2 := zTri_mul_two r; nlinarith

lemma cALt_shift (hq0 : q ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (r : ℤ) :
    cALt q (q * z) r = cALt q z (r + 1) / (q * z) := by
  simp only [cALt]
  rw [zTri_succ, mul_zpow, zpow_add₀ hz0, zpow_add₀ hq0, zpow_add₀ hq0, zpow_add₀ hq0, zpow_one,
    zpow_one, show 1 - q * z * q ^ r = 1 - z * (q ^ r * q) by ring]
  rcases eq_or_ne (1 - z * (q ^ r * q)) 0 with h | h
  · rw [h]; simp
  · have := zpow_ne_zero r hq0
    have := zpow_ne_zero (zTri r) hq0
    field_simp

/-- `B(qz) = B(z)/(qz)`. -/
theorem cB_mul_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz : z ∈ annulusQ q)
    (hqz : q * z ∈ annulusQ q) : cB q (q * z) = cB q z / (q * z) := by
  have hz0 : z ≠ 0 := by rintro rfl; have := hz.1; simp at this; linarith [norm_nonneg q]
  have h1 := hasSum_cALt hq0 hq hqz
  have h2 := ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (hasSum_cALt hq0 hq hz)).div_const (q * z)
  exact h1.unique (h2.congr_fun fun r ↦ cALt_shift hq0 hz0 r)

lemma cALt_inv (hq0 : q ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (r : ℤ) :
    cALt q (q / z) r = -(z ^ 2 / q) * cALt q z (-1 - r) := by
  simp only [cALt]
  rw [show -1 - r = -r - 1 by ring, zTri_neg_sub_one]
  have hqr := zpow_ne_zero r hq0
  have hzr := zpow_ne_zero r hz0
  have ht := zpow_ne_zero (zTri r) hq0
  rw [div_zpow, zpow_sub₀ hz0, zpow_sub₀ hq0, zpow_neg, zpow_neg, zpow_one, zpow_one]
  have e1 : 1 - q / z * q ^ r = (z - q * q ^ r) / z := by field_simp
  have e2 : 1 - z * ((q ^ r)⁻¹ / q) = -(z - q * q ^ r) / (q * q ^ r) := by field_simp; ring
  rw [e1, e2]
  rcases eq_or_ne (z - q * q ^ r) 0 with h | h
  · rw [h]; simp
  · field_simp

/-- `B(q/z) = −(z²/q)·B(z)`. -/
theorem cB_q_div (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz : z ∈ annulusQ q)
    (hqz : q / z ∈ annulusQ q) : cB q (q / z) = -(z ^ 2 / q) * cB q z := by
  have hz0 : z ≠ 0 := by rintro rfl; have := hz.1; simp at this; linarith [norm_nonneg q]
  have h1 := hasSum_cALt hq0 hq hqz
  have h2 := ((Equiv.subLeft (-1 : ℤ)).hasSum_iff.mpr (hasSum_cALt hq0 hq hz)).mul_left
    (-(z ^ 2 / q))
  exact h1.unique (h2.congr_fun fun r ↦ cALt_inv hq0 hz0 r)

/-! ### Lemma P45 (a) -/

lemma qinf_ne (hq : ‖q‖ < 1) {a : ℂ} (ha : ‖a‖ < 1) : qPochhammerInf a q ≠ 0 :=
  qPochhammerInf_ne_zero a hq fun i h ↦ by
    have : ‖a * q ^ i‖ < 1 := by
      rw [norm_mul, norm_pow]
      nlinarith [pow_le_one₀ (n := i) (norm_nonneg q) hq.le, norm_nonneg a,
        pow_nonneg (norm_nonneg q) i]
    rw [h, norm_one] at this; exact lt_irrefl _ this

/-- `(q;q)∞ = (q;q²)∞(q²;q²)∞`. -/
lemma qinf_split (hq : ‖q‖ < 1) :
    qPochhammerInf q q = qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  refine (hasProd_qPochhammerInf q hq).unique (HasProd.even_mul_odd ?_ ?_)
  · convert hasProd_qPochhammerInf q hq2 using 2 with k; ring
  · convert hasProd_qPochhammerInf (q ^ 2) hq2 using 2 with k; ring

/-- `j(z;q) = (z;q)∞(q/z;q)∞(q;q)∞`. -/
noncomputable def cj (q z : ℂ) : ℂ :=
  qPochhammerInf z q * qPochhammerInf (q / z) q * qPochhammerInf q q

/-- `j(z;q)/(1 − z) = (zq;q)∞(q/z;q)∞(q;q)∞`. -/
noncomputable def cJh (q z : ℂ) : ℂ :=
  qPochhammerInf (z * q) q * qPochhammerInf (q / z) q * qPochhammerInf q q

/-- `F(z) = B(z)·j(z;q)`, continued across `z = 1`. -/
noncomputable def cF (q z : ℂ) : ℂ := cJh q z * (1 + (1 - z) * cB0 q z)

/-- `g(z) = j(qz²;q²)`. -/
noncomputable def cg (q z : ℂ) : ℂ :=
  qPochhammerInf (q * z ^ 2) (q ^ 2) * qPochhammerInf (q / z ^ 2) (q ^ 2) *
    qPochhammerInf (q ^ 2) (q ^ 2)

/-- `g(z)/((1 − qz²)(1 − q/z²))`. -/
noncomputable def cg1 (q z : ℂ) : ℂ :=
  qPochhammerInf (q ^ 3 * z ^ 2) (q ^ 2) * qPochhammerInf (q ^ 3 / z ^ 2) (q ^ 2) *
    qPochhammerInf (q ^ 2) (q ^ 2)

lemma cj_eq (hq : ‖q‖ < 1) (z : ℂ) : cj q z = (1 - z) * cJh q z := by
  rw [cj, cJh, qPochhammerInf_eq_one_sub_mul z hq]; ring

lemma cF_eq (hq : ‖q‖ < 1) {z : ℂ} (hz1 : z ≠ 1) : cF q z = cB q z * cj q z := by
  have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  rw [cF, cB, cj_eq hq]; field_simp

lemma cj_mul_q (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0) (hq0 : q ≠ 0) :
    cj q (q * z) = -(cj q z / z) := by
  rw [cj_eq hq, cj_eq hq, cJh, cJh, show q / (q * z) = z⁻¹ by field_simp,
    qPochhammerInf_eq_one_sub_mul z⁻¹ hq, qPochhammerInf_eq_one_sub_mul (z * q) hq,
    show z⁻¹ * q = q / z by ring, show q * z * q = z * q * q by ring]
  field_simp
  ring

lemma cg_mul_q (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0) (hq0 : q ≠ 0) :
    cg q (q * z) = -(cg q z / (q * z ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  rw [cg, cg, show q / (q * z) ^ 2 = (q * z ^ 2)⁻¹ by field_simp,
    qPochhammerInf_eq_one_sub_mul (q * z ^ 2)⁻¹ hq2, qPochhammerInf_eq_one_sub_mul (q * z ^ 2) hq2,
    show (q * z ^ 2)⁻¹ * q ^ 2 = q / z ^ 2 by field_simp,
    show q * (q * z) ^ 2 = q * z ^ 2 * q ^ 2 by ring]
  field_simp
  ring

lemma cg_eq (hq : ‖q‖ < 1) (z : ℂ) :
    cg q z = (1 - q * z ^ 2) * (1 - q / z ^ 2) * cg1 q z := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  rw [cg, cg1, qPochhammerInf_eq_one_sub_mul (q * z ^ 2) hq2,
    qPochhammerInf_eq_one_sub_mul (q / z ^ 2) hq2,
    show q * z ^ 2 * q ^ 2 = q ^ 3 * z ^ 2 by ring, show q / z ^ 2 * q ^ 2 = q ^ 3 / z ^ 2 by ring]
  ring

lemma differentiableOn_qinf_comp (hq : ‖q‖ < 1) {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) : DifferentiableOn ℂ (fun z ↦ qPochhammerInf (f z) q) U :=
  (differentiable_qPochhammerInf hq).comp_differentiableOn hf

lemma zero_notMem_annulus : (0 : ℂ) ∉ annulusQ q := fun h ↦ by
  have := h.1; rw [norm_zero] at this; exact (norm_nonneg q).not_gt this

lemma ne_zero_of_mem {z : ℂ} (hz : z ∈ annulusQ q) : z ≠ 0 := by
  rintro rfl; exact zero_notMem_annulus hz

lemma differentiableOn_cF (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (cF q) (annulusQ q) := by
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ q / z) (annulusQ q) :=
    (differentiableOn_const q).div differentiableOn_id fun z hz ↦ ne_zero_of_mem hz
  refine (((differentiableOn_qinf_comp hq (differentiableOn_id.mul_const q)).mul
    (differentiableOn_qinf_comp hq hd)).mul (differentiableOn_const _)).mul
    ((differentiableOn_const 1).add (((differentiableOn_const 1).sub differentiableOn_id).mul
      (differentiableOn_cB0 hq0 hq)))

lemma differentiableOn_cg1 (hq : ‖q‖ < 1) : DifferentiableOn ℂ (cg1 q) (annulusQ q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ q ^ 3 / z ^ 2) (annulusQ q) :=
    (differentiableOn_const _).div (differentiableOn_id.pow 2) fun z hz ↦
      pow_ne_zero 2 (ne_zero_of_mem hz)
  exact ((differentiableOn_qinf_comp hq2 ((differentiableOn_const _).mul
    (differentiableOn_id.pow 2))).mul (differentiableOn_qinf_comp hq2 hd)).mul
    (differentiableOn_const _)

lemma cg1_ne (hq : ‖q‖ < 1) {z : ℂ} (hz : z ∈ annulusQ q) : cg1 q z ≠ 0 := by
  have hr := norm_nonneg q
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hr hq two_ne_zero
  have hz0 := ne_zero_of_mem hz
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h1 : ‖z‖ * ‖q‖ < 1 := by
    have := hz.2
    rcases eq_or_lt_of_le hr with h | h
    · rw [← h]; simp
    · calc ‖z‖ * ‖q‖ < ‖q‖⁻¹ * ‖q‖ := by gcongr
        _ = 1 := inv_mul_cancel₀ h.ne'
  refine mul_ne_zero (mul_ne_zero (qinf_ne hq2 ?_) (qinf_ne hq2 ?_)) (qinf_ne hq2 hq2)
  · rw [norm_mul, norm_pow, norm_pow]
    have : (‖z‖ * ‖q‖) ^ 2 < 1 := pow_lt_one₀ (by positivity) h1 two_ne_zero
    nlinarith [pow_le_one₀ (n := 1) hr hq.le, mul_nonneg hr (sq_nonneg (‖z‖ * ‖q‖))]
  · rw [norm_div, norm_pow, norm_pow, div_lt_one (by positivity)]
    have h2 := hz.1
    have : ‖q‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hr h2.le 2
    nlinarith [pow_le_one₀ (n := 1) hr hq.le, mul_nonneg hr (sq_nonneg ‖q‖)]

/-- Splitting off a zero: `f(z) = (z − a)·h(z)` with `h` holomorphic. -/
lemma factor_zero {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {a : ℂ} (ha : a ∈ U) (hfa : f a = 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ ∀ z, f z = (z - a) * h z := by
  refine ⟨dslope f a, (Complex.differentiableOn_dslope (hU.mem_nhds ha)).mpr hf, fun z ↦ ?_⟩
  have := sub_smul_dslope f a z
  rw [hfa, sub_zero, smul_eq_mul] at this
  exact this.symm

lemma factor_four {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {a b c d : ℂ} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hfa : f a = 0) (hfb : f b = 0) (hfc : f c = 0) (hfd : f d = 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧
      ∀ z, f z = (z - a) * (z - b) * (z - c) * (z - d) * h z := by
  obtain ⟨h1, hd1, e1⟩ := factor_zero hU hf ha hfa
  have s := fun {x y : ℂ} (h : x ≠ y) ↦ sub_ne_zero.mpr h
  obtain ⟨h2, hd2, e2⟩ := factor_zero hU hd1 hb (by
    have := e1 b; rw [hfb] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (s hab.symm))
  obtain ⟨h3, hd3, e3⟩ := factor_zero hU hd2 hc (by
    have := e1 c; rw [hfc, e2] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd h (s hac.symm)
    · exact (mul_eq_zero.mp h).resolve_left (s hbc.symm))
  obtain ⟨h4, hd4, e4⟩ := factor_zero hU hd3 hd (by
    have := e1 d; rw [hfd, e2, e3] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd h (s had.symm)
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (s hbd.symm)
    · exact (mul_eq_zero.mp h).resolve_left (s hcd.symm))
  exact ⟨h4, hd4, fun z ↦ by rw [e1, e2, e3, e4]; ring⟩

lemma eq_zero_of_punctured {h : ℂ → ℂ} {x : ℂ} (hc : ContinuousAt h x)
    (he : ∀ᶠ y in 𝓝[≠] x, h y = 0) : h x = 0 :=
  tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (he.mono fun _ h ↦ h.symm))

section sqrt

variable {t : ℂ}

lemma mem_ann_t {x : ℂ} (h0 : 0 < ‖t‖) (h1 : ‖t‖ ^ 2 < ‖x‖) (h2 : ‖x‖ * ‖t‖ ^ 2 < 1) :
    x ∈ annulusQ (t ^ 2) := by
  refine ⟨by rwa [norm_pow], ?_⟩
  rw [norm_pow, ← one_div, lt_div_iff₀ (by positivity)]; exact h2

variable (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
include ht0 ht

omit ht in
lemma norm_t_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0

lemma mem_t : t ∈ annulusQ (t ^ 2) := by
  have := norm_t_pos ht0
  exact mem_ann_t this (by nlinarith) (by nlinarith)

lemma mem_neg_t : -t ∈ annulusQ (t ^ 2) := by
  have := mem_t ht0 ht
  exact ⟨by rw [norm_neg]; exact this.1, by rw [norm_neg]; exact this.2⟩

lemma mem_inv_t : t⁻¹ ∈ annulusQ (t ^ 2) := by
  have h0 := norm_t_pos ht0
  have h1 : 1 < ‖t‖⁻¹ := one_lt_inv₀ h0 |>.mpr ht
  refine mem_ann_t h0 ?_ ?_ <;> rw [norm_inv]
  · nlinarith
  · rw [sq, ← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul]; exact ht

lemma mem_neg_inv_t : -t⁻¹ ∈ annulusQ (t ^ 2) := by
  have := mem_inv_t ht0 ht
  exact ⟨by rw [norm_neg]; exact this.1, by rw [norm_neg]; exact this.2⟩

lemma cB_t_eq_zero : cB (t ^ 2) t = 0 := by
  have hq0 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  have hq : ‖t ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht two_ne_zero
  have e : t ^ 2 / t = t := by field_simp
  have h := cB_q_div hq0 hq (mem_t ht0 ht) (by rw [e]; exact mem_t ht0 ht)
  rw [e, div_self hq0] at h
  linear_combination h / 2

lemma cB_neg_t_eq_zero : cB (t ^ 2) (-t) = 0 := by
  have hq0 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  have hq : ‖t ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht two_ne_zero
  have e : t ^ 2 / -t = -t := by field_simp
  have h := cB_q_div hq0 hq (mem_neg_t ht0 ht) (by rw [e]; exact mem_neg_t ht0 ht)
  rw [e, neg_sq, div_self hq0] at h
  linear_combination h / 2

lemma cB_inv_t_eq_zero : cB (t ^ 2) t⁻¹ = 0 := by
  have hq0 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  have hq : ‖t ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht two_ne_zero
  have e : t ^ 2 * t⁻¹ = t := by field_simp
  have h := cB_mul_q hq0 hq (mem_inv_t ht0 ht) (by rw [e]; exact mem_t ht0 ht)
  rw [e, cB_t_eq_zero ht0 ht] at h
  exact (div_eq_zero_iff.mp h.symm).resolve_right ht0

lemma cB_neg_inv_t_eq_zero : cB (t ^ 2) (-t⁻¹) = 0 := by
  have hq0 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  have hq : ‖t ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht two_ne_zero
  have e : t ^ 2 * -t⁻¹ = -t := by field_simp
  have h := cB_mul_q hq0 hq (mem_neg_inv_t ht0 ht) (by rw [e]; exact mem_neg_t ht0 ht)
  rw [e, cB_neg_t_eq_zero ht0 ht] at h
  exact (div_eq_zero_iff.mp h.symm).resolve_right (neg_ne_zero.mpr ht0)

omit ht0 in
lemma cF_zero {c : ℂ} (hc1 : c ≠ 1) (hB : cB (t ^ 2) c = 0) :
    cF (t ^ 2) c = 0 := by
  have hq : ‖t ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht two_ne_zero
  rw [cF_eq hq hc1, hB, zero_mul]

omit ht0 ht in
lemma ne_one_of_norm_ne {c : ℂ} (h : ‖c‖ ≠ 1) : c ≠ 1 := by rintro rfl; simp at h

omit ht0 ht in
lemma one_sub_mul_sq_ne {x u : ℂ} (hx : x ≠ u) (hx' : x ≠ -u) (hu : u ≠ 0) :
    1 - u⁻¹ ^ 2 * x ^ 2 ≠ 0 := by
  intro h
  have : (x - u) * (x + u) = 0 := by field_simp at h; linear_combination -h
  rcases mul_eq_zero.mp this with h | h
  · exact hx (sub_eq_zero.mp h)
  · exact hx' (eq_neg_of_add_eq_zero_left h)

/-- `B·j(z;q)` is a constant multiple of `j(qz²;q²)` on the annulus (`q = t²`). -/
theorem cF_mul_cg_one {z : ℂ} (hz : z ∈ annulusQ (t ^ 2)) :
    cF (t ^ 2) z * cg (t ^ 2) 1 = cF (t ^ 2) 1 * cg (t ^ 2) z := by
  set q := t ^ 2 with hqd
  have hq0 : q ≠ 0 := pow_ne_zero 2 ht0
  have hq : ‖q‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht two_ne_zero
  have h0 := norm_t_pos ht0
  have hti : 1 < ‖t⁻¹‖ := by rw [norm_inv]; exact one_lt_inv₀ h0 |>.mpr ht
  have hU := isOpen_annulusQ q
  have hmt := mem_t ht0 ht
  have hmnt := mem_neg_t ht0 ht
  have hmit := mem_inv_t ht0 ht
  have hmnit := mem_neg_inv_t ht0 ht
  have hnt : ‖-t‖ = ‖t‖ := norm_neg t
  have hnit : ‖-t⁻¹‖ = ‖t⁻¹‖ := norm_neg _
  have hne : ∀ {a b : ℂ}, ‖a‖ < 1 → 1 < ‖b‖ → a ≠ b := fun ha hb h ↦ by
    rw [h] at ha; linarith
  obtain ⟨h, hd, he⟩ := factor_four hU (differentiableOn_cF hq0 hq) hmt hmnt hmit hmnit
    (fun e ↦ ht0 (by linear_combination e / 2)) (hne ht hti) (hne ht (hnit ▸ hti))
    (hne (hnt ▸ ht) hti) (hne (hnt ▸ ht) (hnit ▸ hti))
    (fun e ↦ inv_ne_zero ht0 (by linear_combination e / 2))
    (cF_zero ht (ne_one_of_norm_ne ht.ne) (cB_t_eq_zero ht0 ht))
    (cF_zero ht (ne_one_of_norm_ne (hnt ▸ ht.ne)) (cB_neg_t_eq_zero ht0 ht))
    (cF_zero ht (ne_one_of_norm_ne hti.ne') (cB_inv_t_eq_zero ht0 ht))
    (cF_zero ht (ne_one_of_norm_ne (hnit ▸ hti.ne')) (cB_neg_inv_t_eq_zero ht0 ht))
  set E : ℂ → ℂ := fun z ↦ -(z ^ 2) * h z / (t ^ 2 * cg1 q z)
  have hE : DifferentiableOn ℂ E (annulusQ q) :=
    ((differentiableOn_id.pow 2).neg.mul hd).div ((differentiableOn_const _).mul
      (differentiableOn_cg1 hq)) fun z hz ↦ mul_ne_zero hq0 (cg1_ne hq hz)
  have hFE : ∀ z ∈ annulusQ q, cF q z = E z * cg q z := fun z hz ↦ by
    have hz0 := ne_zero_of_mem hz
    have h1 := cg1_ne hq hz
    simp only [E]
    rw [he z, cg_eq hq z, hqd]
    have h1' : cg1 (t ^ 2) z ≠ 0 := h1
    field_simp
    ring
  -- periodicity away from `±1/t`
  have hgen : ∀ y : ℂ, 1 < ‖y‖ → ‖y‖ < ‖q‖⁻¹ → y ≠ t⁻¹ → y ≠ -t⁻¹ → E (y * q) = E y := by
    intro y hy1 hy2 hya hyb
    have hy0 : y ≠ 0 := by rintro rfl; rw [norm_zero] at hy1; linarith
    have hyA : y ∈ annulusQ q := ⟨(hq.trans hy1), hy2⟩
    have hyq : ‖y * q‖ < 1 := by
      rw [norm_mul]
      calc ‖y‖ * ‖q‖ < ‖q‖⁻¹ * ‖q‖ := by gcongr
        _ = 1 := inv_mul_cancel₀ (norm_pos_iff.mpr hq0).ne'
    have hyqA : y * q ∈ annulusQ q := ⟨by
      rw [norm_mul]; nlinarith [norm_pos_iff.mpr hq0], hyq.trans (one_lt_inv₀
        (norm_pos_iff.mpr hq0) |>.mpr hq)⟩
    have hg : cg q y ≠ 0 := by
      rw [cg_eq hq y]
      refine mul_ne_zero (mul_ne_zero ?_ ?_) (cg1_ne hq hyA)
      · have := one_sub_mul_sq_ne hya hyb (inv_ne_zero ht0)
        rwa [inv_inv, ← hqd] at this
      · intro e
        have : ‖q / y ^ 2‖ < 1 := by
          rw [norm_div, div_lt_one (norm_pos_iff.mpr (pow_ne_zero 2 hy0)), norm_pow y]
          linarith [one_lt_pow₀ hy1 two_ne_zero]
        rw [← sub_eq_zero.mp e, norm_one] at this; exact lt_irrefl _ this
    have hgq : cg q (q * y) ≠ 0 := by
      rw [cg_mul_q hq hy0 hq0]
      exact neg_ne_zero.mpr (div_ne_zero hg (mul_ne_zero hq0 (pow_ne_zero 2 hy0)))
    have hF := hFE (q * y) (by rw [mul_comm]; exact hyqA)
    rw [cF_eq hq (ne_one_of_norm_ne (by rw [mul_comm]; exact hyq.ne)),
      cB_mul_q hq0 hq hyA (by rw [mul_comm]; exact hyqA), cj_mul_q hq hy0 hq0,
      show cB q y / (q * y) * -(cj q y / y) = -(cB q y * cj q y / (q * y ^ 2)) by ring,
      ← cF_eq hq (ne_one_of_norm_ne hy1.ne'), hFE y hyA, cg_mul_q hq hy0 hq0] at hF
    rw [mul_comm y q]
    have hX : -(cg q y / (q * y ^ 2)) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero hg (mul_ne_zero hq0 (pow_ne_zero 2 hy0)))
    have : E (q * y) * -(cg q y / (q * y ^ 2)) = E y * -(cg q y / (q * y ^ 2)) := by
      rw [← hF]; ring
    exact mul_right_cancel₀ hX this
  have hper : ∀ x : ℂ, 1 < ‖x‖ → ‖x‖ < ‖q‖⁻¹ → E (x * q) = E x := by
    intro x hx1 hx2
    by_cases hxs : x = t⁻¹ ∨ x = -t⁻¹
    · have hx0 : x ≠ 0 := by rintro rfl; rw [norm_zero] at hx1; linarith
      have hxA : x ∈ annulusQ q := ⟨hq.trans hx1, hx2⟩
      have hxqA : x * q ∈ annulusQ q := by
        rcases hxs with rfl | rfl
        · rw [hqd, show t⁻¹ * t ^ 2 = t by field_simp]; exact hmt
        · rw [hqd, show -t⁻¹ * t ^ 2 = -t by field_simp]; exact hmnt
      have hc : ContinuousAt (fun y ↦ E (y * q) - E y) x :=
        (ContinuousAt.comp (g := E) (f := fun y : ℂ ↦ y * q) (x := x)
          (hE.differentiableAt (hU.mem_nhds hxqA)).continuousAt
          (by fun_prop : Continuous fun y : ℂ ↦ y * q).continuousAt).sub
          (hE.differentiableAt (hU.mem_nhds hxA)).continuousAt
      have hz := eq_zero_of_punctured hc ?_
      · exact sub_eq_zero.mp hz
      have hop : IsOpen {y : ℂ | 1 < ‖y‖ ∧ ‖y‖ < ‖q‖⁻¹ ∧ y ≠ -x} :=
        (isOpen_lt continuous_const continuous_norm).inter
          ((isOpen_lt continuous_norm continuous_const).inter isOpen_ne)
      have hxm : x ∈ {y : ℂ | 1 < ‖y‖ ∧ ‖y‖ < ‖q‖⁻¹ ∧ y ≠ -x} :=
        ⟨hx1, hx2, fun e ↦ hx0 (by linear_combination e / 2)⟩
      filter_upwards [nhdsWithin_le_nhds (hop.mem_nhds hxm), self_mem_nhdsWithin]
        with y hy hyx
      refine sub_eq_zero.mpr (hgen y hy.1 hy.2.1 ?_ ?_)
      · rcases hxs with rfl | rfl
        · exact hyx
        · rw [neg_neg] at hy; exact hy.2.2
      · rcases hxs with rfl | rfl
        · exact hy.2.2
        · exact hyx
    · push Not at hxs
      exact hgen x hx1 hx2 hxs.1 hxs.2
  obtain ⟨c, hc⟩ := eqOn_const_of_mul_periodic_annulus hq0 hq hE hper
  have h1A : (1 : ℂ) ∈ annulusQ q :=
    ⟨by simpa using hq, by rw [norm_one]; exact one_lt_inv₀ (norm_pos_iff.mpr hq0) |>.mpr hq⟩
  rw [hFE z hz, hFE 1 h1A, hc hz, hc h1A]
  simp only [Function.const_apply]
  ring

end sqrt

lemma cj_ne (hq : ‖q‖ < 1) {z : ℂ} (hz : z ∈ annulusQ q) (hz1 : z ≠ 1) : cj q z ≠ 0 := by
  have hz0 := ne_zero_of_mem hz
  have hr := norm_nonneg q
  refine mul_ne_zero (mul_ne_zero (qPochhammerInf_ne_zero z hq fun i h ↦ ?_)
    (qPochhammerInf_ne_zero _ hq fun i h ↦ ?_)) (qinf_ne hq hq)
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact hz1 (by simpa using h)
    · have h2 := hz.2
      have : ‖z‖ * ‖q‖ ^ i = 1 := by rw [← norm_pow, ← norm_mul, h, norm_one]
      have hq0 : 0 < ‖q‖ := lt_of_le_of_ne hr fun e ↦ by
        rw [← e, zero_pow hi.ne', mul_zero] at this; exact zero_ne_one this
      have : ‖q‖ ^ i ≤ ‖q‖ := pow_le_of_le_one hr hq.le hi.ne'
      have : ‖z‖ * ‖q‖ < 1 := by
        calc ‖z‖ * ‖q‖ < ‖q‖⁻¹ * ‖q‖ := by gcongr
          _ = 1 := inv_mul_cancel₀ hq0.ne'
      nlinarith [norm_nonneg z]
  · have h1 := hz.1
    have : ‖q‖ * ‖q‖ ^ i = ‖z‖ := by
      have e : q * q ^ i = z := by field_simp at h; linear_combination h
      rw [← e, norm_mul, norm_pow]
    nlinarith [pow_le_one₀ (n := i) hr hq.le, norm_nonneg q]

/-- **Lemma P45 (a)** (v76): `B(z) = (q;q)∞(q²;q²)∞·j(qz²;q²)/j(z;q)`.

Scope: `q ∈ ℂ`, `0 < |q| < 1`; `z` in the annulus `|q| < |z| < |q|⁻¹`, `z ≠ 1` (the only pole
of `B` there); `B(z) = Σ_{r∈ℤ} zʳq^{r(r+1)/2}/(1 − zqʳ)` as `HasSum` over `ℤ`
(`hasSum_cALt`), `j(z;q) = (z;q)∞(q/z;q)∞(q;q)∞` (`cj`), `j(qz²;q²)` written `cg q z`; the
paper states it as an identity of meromorphic functions on `ℂ ∖ {0}`, here on the annulus.
[formalises: v76 Lemma P45 (a, on the annulus |q| < |z| < |q|⁻¹)] -/
theorem lemmaP45_a (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz : z ∈ annulusQ q) (hz1 : z ≠ 1) :
    HasSum (cALt q z) (qPochhammerInf q q * qPochhammerInf (q ^ 2) (q ^ 2) * cg q z / cj q z) ∧
      cj q z ≠ 0 := by
  have hj := cj_ne hq hz hz1
  refine ⟨?_, hj⟩
  have hs := hasSum_cALt hq0 hq hz
  convert hs using 1
  obtain ⟨t, rfl⟩ : ∃ t : ℂ, t ^ 2 = q := ⟨_, Complex.cpow_nat_inv_pow q two_ne_zero⟩
  have ht0 : t ≠ 0 := by rintro rfl; exact hq0 (by ring)
  have ht : ‖t‖ < 1 := by
    rw [norm_pow] at hq; exact (pow_lt_one_iff_of_nonneg (norm_nonneg t) two_ne_zero).mp hq
  set q := t ^ 2 with hqd
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have h := cF_mul_cg_one ht0 ht hz
  have hF1 : cF q 1 = qPochhammerInf q q ^ 3 := by
    simp only [cF, cJh, sub_self, zero_mul, add_zero, mul_one, one_mul, div_one]; ring
  have hg1 : cg q 1 = qPochhammerInf q (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2) := by
    simp only [cg, one_pow, mul_one, div_one]; ring
  have ho : qPochhammerInf q (q ^ 2) ≠ 0 := qinf_ne hq2 hq
  have he : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 := qinf_ne hq2 hq2
  rw [cF_eq hq hz1, hF1, hg1, qinf_split hq] at h
  change _ = cB q z
  rw [div_eq_iff hj, qinf_split hq]
  have hne : qPochhammerInf q (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 := by positivity
  apply mul_right_cancel₀ hne
  linear_combination -h

/-! ### Lemma P45 (a) on `ℂ ∖ {0}` -/

lemma hasSum_cALt_mul_q_iff (hq0 : q ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (T : ℂ) :
    HasSum (cALt q (q * z)) T ↔ HasSum (cALt q z) (T * (q * z)) := by
  have hqz : q * z ≠ 0 := mul_ne_zero hq0 hz0
  have e : cALt q (q * z) = fun r ↦ cALt q z (r + 1) / (q * z) :=
    funext fun r ↦ cALt_shift hq0 hz0 r
  rw [e]
  constructor
  · intro h
    have h2 := (h.mul_right (q * z))
    simp only [div_mul_cancel₀ _ hqz] at h2
    exact (Equiv.addRight (1 : ℤ)).hasSum_iff.mp h2
  · intro h
    have h2 := ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr h).div_const (q * z)
    rw [mul_div_cancel_right₀ _ hqz] at h2
    exact h2

/-- `(q;q)∞(q²;q²)∞·j(qz²;q²)/j(z;q)`. -/
noncomputable def cBprod (q z : ℂ) : ℂ :=
  qPochhammerInf q q * qPochhammerInf (q ^ 2) (q ^ 2) * cg q z / cj q z

lemma cBprod_mul_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0) :
    cBprod q (q * z) = cBprod q z / (q * z) := by
  rw [cBprod, cBprod, cg_mul_q hq hz0 hq0, cj_mul_q hq hz0 hq0]
  rcases eq_or_ne (cj q z) 0 with h | h
  · rw [h]; simp
  · field_simp

lemma cj_mul_q_ne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0) :
    cj q (q * z) ≠ 0 ↔ cj q z ≠ 0 := by
  rw [cj_mul_q hq hz0 hq0, neg_ne_zero, div_ne_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hz0⟩⟩

/-- **Lemma P45 (a)** (v76) on `ℂ ∖ {0}`: `B(z) = (q;q)∞(q²;q²)∞·j(qz²;q²)/j(z;q)`.

Scope: `q ∈ ℂ`, `0 < |q| < 1`; "as meromorphic functions on `ℂ ∖ {0}`" is: for every `z ≠ 0`
off the poles `q^ℤ` the series `B(z) = Σ_{r∈ℤ} zʳq^{r(r+1)/2}/(1 − zqʳ)` converges (`HasSum`
over `ℤ`) to the right side, and `j(z;q) ≠ 0` there; `j(z;q) = (z;q)∞(q/z;q)∞(q;q)∞` (`cj`),
`j(qz²;q²)` is `cg q z`.
[formalises: v76 Lemma P45 (a)] -/
theorem lemmaP45_a_whole (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ q ^ k) :
    HasSum (cALt q z) (cBprod q z) ∧ cj q z ≠ 0 := by
  have hr := norm_pos_iff.mpr hq0
  have hb : 1 < ‖q‖⁻¹ := one_lt_inv₀ hr |>.mpr hq
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.mpr hz0) hb
  set w := q ^ (n + 1) * z with hw
  have hw' : z = q ^ (-(n + 1)) * w := by
    rw [hw, ← mul_assoc, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, one_mul]
  have hwn : ‖w‖ = ‖q‖ ^ (n + 1) * ‖z‖ := by rw [hw, norm_mul, norm_zpow]
  have hpos : 0 < ‖q‖ ^ (n + 1) := zpow_pos hr _
  have hw1 : ‖q‖ < ‖w‖ := by
    rw [hwn]
    have : ‖q‖⁻¹ ^ n * ‖q‖ ^ (n + 1) = ‖q‖ := by
      rw [inv_zpow', ← zpow_add₀ hr.ne', show -n + (n + 1) = 1 by ring, zpow_one]
    calc ‖q‖ = ‖q‖⁻¹ ^ n * ‖q‖ ^ (n + 1) := this.symm
      _ < ‖z‖ * ‖q‖ ^ (n + 1) := by gcongr
      _ = _ := by ring
  have hw2 : ‖w‖ ≤ 1 := by
    rw [hwn]
    calc ‖q‖ ^ (n + 1) * ‖z‖ ≤ ‖q‖ ^ (n + 1) * ‖q‖⁻¹ ^ (n + 1) := by gcongr
      _ = 1 := by rw [inv_zpow', ← zpow_add₀ hr.ne', add_neg_cancel, zpow_zero]
  have hwA : w ∈ annulusQ q := ⟨hw1, hw2.trans_lt hb⟩
  have hw0 : w ≠ 0 := ne_zero_of_mem hwA
  have hw1' : w ≠ 1 := fun h ↦ hz (-(n + 1)) (by rw [hw', h, mul_one])
  -- the statement at `w`, then shift
  have base := lemmaP45_a hq0 hq hwA hw1'
  have P : ∀ k : ℤ, HasSum (cALt q (q ^ k * w)) (cBprod q (q ^ k * w)) ∧
      cj q (q ^ k * w) ≠ 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa [cBprod] using base
    | succ k ih =>
      have hk0 : q ^ (k : ℤ) * w ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hw0
      have e : q ^ ((k : ℤ) + 1) * w = q * (q ^ (k : ℤ) * w) := by
        rw [zpow_add_one₀ hq0]; ring
      rw [e, cBprod_mul_q hq0 hq hk0, hasSum_cALt_mul_q_iff hq0 hk0,
        div_mul_cancel₀ _ (mul_ne_zero hq0 hk0), cj_mul_q_ne hq0 hq hk0]
      exact ih
    | pred k ih =>
      have hk0 : q ^ (-(k : ℤ) - 1) * w ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hw0
      have e : q ^ (-(k : ℤ)) * w = q * (q ^ (-(k : ℤ) - 1) * w) := by
        rw [zpow_sub_one₀ hq0]; field_simp
      rw [e, cBprod_mul_q hq0 hq hk0, hasSum_cALt_mul_q_iff hq0 hk0,
        div_mul_cancel₀ _ (mul_ne_zero hq0 hk0), cj_mul_q_ne hq0 hq hk0] at ih
      exact ih
  rw [hw']
  exact P _

end MockTheta.V76C
