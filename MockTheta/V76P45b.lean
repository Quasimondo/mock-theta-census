module

public import MockTheta.V76T72c
import Mathlib.Tactic

/-!
# Lemma P45 (b) of v76: the Appell–Lerch sum `K` as a theta quotient

For `q = t²`, `0 < |t| < 1`: `K(z) = Σ_{r∈ℤ} zʳt^{r²}(1 + zqʳ)/(1 − zqʳ)`. On the annulus
`|q| < |z| < |q|⁻¹` its only pole is `z = 1` (the term `r = 0`):
`K(z) = (1 + z)/(1 − z) + K₀(z)`, with `K₀(z) = Σ_{n≥1} t^{n²}·[zⁿ(1 + zqⁿ)/(1 − zqⁿ) −
z⁻ⁿ(1 + qⁿ/z)/(1 − qⁿ/z)]` (the terms `r = ±n`) holomorphic there.

The proof follows v76: `K(qz) = K(z)/(tz)` and `K(1/z) = −K(z)`, so `K` vanishes at `−1`, `t`,
`1/t`; `K·j(z;q)` divided by `j(−z;q)j(tz;q)` is holomorphic and `q`-periodic on the annulus,
hence constant (`eqOn_const_of_mul_periodic_annulus`); the constant is read off at `z = 1`.
-/

@[expose] public section

namespace MockTheta.V76C

open QSeries.Analytic QSeries.Identities Finset Filter Topology Set

variable {t : ℂ}

/-- The term `zʳt^{r²}(1 + zqʳ)/(1 − zqʳ)` of `K` (`q = t²`). -/
noncomputable def cKr (t z : ℂ) (r : ℤ) : ℂ :=
  z ^ r * t ^ (r ^ 2) * (1 + z * (t ^ 2) ^ r) / (1 - z * (t ^ 2) ^ r)

/-- The terms `r = m + 1` and `r = −m − 1` of `K`. -/
noncomputable def cKt (t z : ℂ) (m : ℕ) : ℂ :=
  t ^ ((m + 1) ^ 2) * (z ^ (m + 1) * (1 + z * (t ^ 2) ^ (m + 1)) / (1 - z * (t ^ 2) ^ (m + 1)) -
    (z ^ (m + 1))⁻¹ * (1 + (t ^ 2) ^ (m + 1) / z) / (1 - (t ^ 2) ^ (m + 1) / z))

/-- `K₀(z) = K(z) − (1 + z)/(1 − z)`. -/
noncomputable def cK0 (t z : ℂ) : ℂ := ∑' m, cKt t z m

/-- `K(z) = (1 + z)/(1 − z) + K₀(z)` on the annulus. -/
noncomputable def cK (t z : ℂ) : ℂ := (1 + z) / (1 - z) + cK0 t z

lemma choose_two_le_sq (n : ℕ) : n.choose 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

section bounds

variable {a b : ℝ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (ha : ‖t ^ 2‖ < a) (hb : b * ‖t ^ 2‖ < 1)
include ht0 ht ha hb

lemma norm_cK_parts {z : ℂ} (hz : z ∈ subAnn a b) (m : ℕ) :
    ‖t ^ ((m + 1) ^ 2) * (z ^ (m + 1) * (1 + z * (t ^ 2) ^ (m + 1)) /
      (1 - z * (t ^ 2) ^ (m + 1)))‖ ≤ ‖t‖ ^ (m + 1).choose 2 * max b a⁻¹ ^ (m + 1) *
        (2 * max b a⁻¹ ^ 2 / min (1 - b * ‖t ^ 2‖) (1 - ‖t ^ 2‖ / a)) ∧
    ‖t ^ ((m + 1) ^ 2) * ((z ^ (m + 1))⁻¹ * (1 + (t ^ 2) ^ (m + 1) / z) /
      (1 - (t ^ 2) ^ (m + 1) / z))‖ ≤ ‖t‖ ^ (m + 1).choose 2 * max b a⁻¹ ^ (m + 1) *
        (2 * max b a⁻¹ ^ 2 / min (1 - b * ‖t ^ 2‖) (1 - ‖t ^ 2‖ / a)) := by
  set q := t ^ 2 with hqd
  have hq0 : q ≠ 0 := pow_ne_zero 2 ht0
  have hq : ‖q‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht two_ne_zero
  obtain ⟨h1, h2⟩ := norm_cBt_parts hq0 hq ha hb hz m
  have hr := norm_pos_iff.mpr hq0
  have ha0 : 0 < a := hr.trans ha
  have hz0 : 0 < ‖z‖ := ha0.trans hz.1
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
  have ht1 : ‖t ^ ((m + 1) ^ 2)‖ ≤ ‖t‖ ^ (m + 1).choose 2 := by
    rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg t) ht.le (choose_two_le_sq _)
  have hw : ‖1 + z * q ^ (m + 1)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_pow]
    nlinarith [hz.2, norm_nonneg z, pow_nonneg hr.le (m + 1)]
  have hu : ‖1 + q ^ (m + 1) / z‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_div, norm_pow]
    have : ‖q‖ ^ (m + 1) / ‖z‖ ≤ ‖q‖ / a := div_le_div₀ hr.le hpow ha0 hz.1.le
    have : ‖q‖ / a < 1 := by rw [div_lt_one ha0]; exact ha
    linarith
  have hMp : M ^ (m + 2) = M ^ (m + 1) * M := pow_succ _ _
  have hMb : ‖z‖ ≤ M := hz.2.le.trans (le_max_left _ _)
  constructor
  · rw [norm_mul, mul_assoc]
    refine mul_le_mul ht1 ?_ (norm_nonneg _) (by positivity)
    rw [show z ^ (m + 1) * (1 + z * q ^ (m + 1)) / (1 - z * q ^ (m + 1)) =
      (1 + z * q ^ (m + 1)) * (z ^ (m + 1) / (1 - z * q ^ (m + 1))) by ring, norm_mul]
    calc ‖1 + z * q ^ (m + 1)‖ * ‖z ^ (m + 1) / (1 - z * q ^ (m + 1))‖ ≤ 2 * (M ^ (m + 2) / c) :=
          mul_le_mul hw h1 (norm_nonneg _) (by norm_num)
      _ ≤ M ^ (m + 1) * (2 * M ^ 2 / c) := by
          rw [hMp]
          have : M ≤ M ^ 2 := by nlinarith
          have := pow_nonneg (zero_le_one.trans hM1) (m + 1)
          rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hc]
          nlinarith
  · rw [norm_mul, mul_assoc]
    refine mul_le_mul ht1 ?_ (norm_nonneg _) (by positivity)
    have e : (z ^ (m + 1))⁻¹ * (1 + q ^ (m + 1) / z) / (1 - q ^ (m + 1) / z) =
        (1 + q ^ (m + 1) / z) * z * ((z ^ (m + 2))⁻¹ / (1 - q ^ (m + 1) / z)) := by
      have hz' : z * (z ^ (m + 2))⁻¹ = (z ^ (m + 1))⁻¹ := by
        have := norm_pos_iff.mp hz0
        rw [pow_succ]; field_simp
      rw [div_eq_mul_inv, div_eq_mul_inv]
      linear_combination -((1 + q ^ (m + 1) / z) * (1 - q ^ (m + 1) / z)⁻¹) * hz'
    rw [e, norm_mul, norm_mul]
    calc ‖1 + q ^ (m + 1) / z‖ * ‖z‖ * ‖(z ^ (m + 2))⁻¹ / (1 - q ^ (m + 1) / z)‖
        ≤ 2 * M * (M ^ (m + 2) / c) := by
          gcongr
      _ = M ^ (m + 1) * (2 * M ^ 2 / c) := by ring

omit ha hb in
lemma summable_cK_bound :
    Summable fun m : ℕ ↦ ‖t‖ ^ (m + 1).choose 2 * max b a⁻¹ ^ (m + 1) *
      (2 * max b a⁻¹ ^ 2 / min (1 - b * ‖t ^ 2‖) (1 - ‖t ^ 2‖ / a)) :=
  ((summable_nat_add_iff 1).mpr (summable_pow_choose_two_mul_pow (norm_pos_iff.mpr ht0) ht
    (max b a⁻¹))).mul_right _

lemma norm_cKt_le {z : ℂ} (hz : z ∈ subAnn a b) (m : ℕ) :
    ‖cKt t z m‖ ≤ 2 * (‖t‖ ^ (m + 1).choose 2 * max b a⁻¹ ^ (m + 1) *
      (2 * max b a⁻¹ ^ 2 / min (1 - b * ‖t ^ 2‖) (1 - ‖t ^ 2‖ / a))) := by
  obtain ⟨h1, h2⟩ := norm_cK_parts ht0 ht ha hb hz m
  rw [cKt, _root_.mul_sub]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

lemma differentiableOn_cK0_sub : DifferentiableOn ℂ (cK0 t) (subAnn a b) := by
  have hq0 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  have hq : ‖t ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht two_ne_zero
  refine Complex.differentiableOn_tsum_of_summable_norm
    ((summable_cK_bound (a := a) (b := b) ht0 ht).mul_left 2)
    (fun m ↦ ?_) (isOpen_subAnn a b) fun m z hz ↦ norm_cKt_le ht0 ht ha hb hz m
  intro z hz
  obtain ⟨hz0, h1, h2⟩ := den_ne hq0 hq ha hb hz m
  refine (DifferentiableAt.differentiableWithinAt ?_)
  change DifferentiableAt ℂ (fun w ↦ t ^ ((m + 1) ^ 2) *
    (w ^ (m + 1) * (1 + w * (t ^ 2) ^ (m + 1)) /
    (1 - w * (t ^ 2) ^ (m + 1)) - (w ^ (m + 1))⁻¹ * (1 + (t ^ 2) ^ (m + 1) / w) /
      (1 - (t ^ 2) ^ (m + 1) / w))) z
  refine DifferentiableAt.const_mul (DifferentiableAt.sub ?_ ?_) _
  · exact ((differentiableAt_pow _).mul ((differentiableAt_const _).add
      (differentiableAt_id.mul_const _))).div ((differentiableAt_const _).sub
      (differentiableAt_id.mul_const _)) h1
  · exact (((differentiableAt_pow (𝕜 := ℂ) (m + 1) (x := z)).inv (pow_ne_zero _ hz0)).mul
      ((differentiableAt_const _).add ((differentiableAt_const _).div differentiableAt_id hz0))).div
      ((differentiableAt_const _).sub
      ((differentiableAt_const _).div differentiableAt_id hz0)) h2

end bounds

lemma norm_sq_lt (ht : ‖t‖ < 1) : ‖t ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht two_ne_zero

/-- `K₀` is holomorphic on the annulus `|q| < |z| < |q|⁻¹`. -/
theorem differentiableOn_cK0 (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    DifferentiableOn ℂ (cK0 t) (annulusQ (t ^ 2)) := by
  intro x hx
  obtain ⟨a, b, ha, hb, hxU⟩ := exists_subAnn (pow_ne_zero 2 ht0) hx
  exact ((differentiableOn_cK0_sub ht0 ht ha hb).differentiableAt
    ((isOpen_subAnn a b).mem_nhds hxU)).differentiableWithinAt

lemma cKr_pos (z : ℂ) (m : ℕ) : cKr t z ((m + 1 : ℕ) : ℤ) =
    t ^ ((m + 1) ^ 2) * (z ^ (m + 1) * (1 + z * (t ^ 2) ^ (m + 1)) /
      (1 - z * (t ^ 2) ^ (m + 1))) := by
  rw [cKr, show (((m + 1 : ℕ) : ℤ)) ^ 2 = (((m + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, zpow_natCast, zpow_natCast]
  ring

lemma cKr_neg (ht0 : t ≠ 0) {z : ℂ} {m : ℕ} (hz0 : z ≠ 0) (hd : 1 - (t ^ 2) ^ (m + 1) / z ≠ 0) :
    cKr t z (-((m : ℤ) + 1)) = -(t ^ ((m + 1) ^ 2) * ((z ^ (m + 1))⁻¹ *
      (1 + (t ^ 2) ^ (m + 1) / z) / (1 - (t ^ 2) ^ (m + 1) / z))) := by
  set Q := (t ^ 2) ^ (m + 1) with hQ
  have hQ0 : Q ≠ 0 := pow_ne_zero _ (pow_ne_zero 2 ht0)
  rw [cKr, show (-((m : ℤ) + 1)) ^ 2 = (((m + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
    show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_neg, zpow_natCast,
    zpow_natCast, zpow_natCast, ← hQ]
  have hd' : z - Q ≠ 0 := by
    intro h; apply hd; rw [sub_eq_zero.mp h, div_self hQ0, sub_self]
  have hd'' : Q - z ≠ 0 := fun h ↦ hd' (by linear_combination -h)
  rw [show (1 : ℂ) - z * Q⁻¹ = (Q - z) / Q by field_simp,
    show (1 : ℂ) + z * Q⁻¹ = (Q + z) / Q by field_simp,
    show (1 : ℂ) - Q / z = (z - Q) / z by field_simp, show (1 : ℂ) + Q / z = (z + Q) / z by
      field_simp]
  field_simp
  ring

/-- `K(z) = Σ_{r∈ℤ} zʳt^{r²}(1 + zqʳ)/(1 − zqʳ) = (1 + z)/(1 − z) + K₀(z)` on the annulus. -/
theorem hasSum_cKr (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {z : ℂ} (hz : z ∈ annulusQ (t ^ 2)) :
    HasSum (cKr t z) (cK t z) := by
  have hq0 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  have hq := norm_sq_lt ht
  obtain ⟨a, b, ha, hb, hzU⟩ := exists_subAnn hq0 hz
  set f1 : ℕ → ℂ := fun m ↦ t ^ ((m + 1) ^ 2) * (z ^ (m + 1) * (1 + z * (t ^ 2) ^ (m + 1)) /
    (1 - z * (t ^ 2) ^ (m + 1)))
  set f2 : ℕ → ℂ := fun m ↦ t ^ ((m + 1) ^ 2) * ((z ^ (m + 1))⁻¹ * (1 + (t ^ 2) ^ (m + 1) / z) /
    (1 - (t ^ 2) ^ (m + 1) / z))
  have hB := summable_cK_bound (a := a) (b := b) ht0 ht
  have s1 : Summable f1 := hB.of_norm_bounded fun m ↦ (norm_cK_parts ht0 ht ha hb hzU m).1
  have s2 : Summable f2 := hB.of_norm_bounded fun m ↦ (norm_cK_parts ht0 ht ha hb hzU m).2
  have hK0 : cK0 t z = ∑' m, f1 m - ∑' m, f2 m := by
    rw [← s1.tsum_sub s2, cK0]
    exact tsum_congr fun m ↦ by simp only [cKt, f1, f2, _root_.mul_sub]
  have hpos : HasSum (fun n : ℕ ↦ cKr t z n) ((1 + z) / (1 - z) + ∑' m, f1 m) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, sum_singleton, Nat.cast_zero]
    have h0 : cKr t z 0 = (1 + z) / (1 - z) := by simp [cKr]
    rw [h0, add_sub_cancel_left]
    exact s1.hasSum.congr_fun fun m ↦ cKr_pos z m
  have hneg : HasSum (fun n : ℕ ↦ cKr t z (-((n : ℤ) + 1))) (-∑' m, f2 m) :=
    s2.hasSum.neg.congr_fun fun m ↦ by
      obtain ⟨hz0, -, hd⟩ := den_ne hq0 hq ha hb hzU m
      exact cKr_neg ht0 hz0 hd
  rw [cK, hK0, show (1 + z) / (1 - z) + (∑' m, f1 m - ∑' m, f2 m) =
    ((1 + z) / (1 - z) + ∑' m, f1 m) + -∑' m, f2 m by ring]
  exact HasSum.of_nat_of_neg_add_one hpos hneg

/-! ### The functional equations and the zeros of `K` -/

lemma sq_zpow' (t : ℂ) (r : ℤ) : (t ^ 2) ^ r = t ^ (2 * r) := by
  rw [← zpow_natCast, ← zpow_mul]; norm_num

lemma cKr_shift (ht0 : t ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (r : ℤ) :
    cKr t (t ^ 2 * z) r = cKr t z (r + 1) / (t * z) := by
  simp only [cKr]
  have e1 : (t ^ 2 * z) ^ r = z ^ r * t ^ (2 * r) := by rw [mul_zpow, sq_zpow']; ring
  have e2 : t ^ ((r + 1) ^ 2) = t ^ (r ^ 2) * t ^ (2 * r) * t := by
    rw [← zpow_add₀ ht0, ← zpow_add_one₀ ht0]; ring_nf
  have e3 : z ^ (r + 1) = z ^ r * z := zpow_add_one₀ hz0 r
  have e4 : (t ^ 2) ^ (r + 1) = t ^ 2 * (t ^ 2) ^ r := by
    rw [zpow_add_one₀ (pow_ne_zero 2 ht0)]; ring
  rw [e1, e2, e3, e4, show 1 - t ^ 2 * z * (t ^ 2) ^ r = 1 - z * (t ^ 2 * (t ^ 2) ^ r) by ring,
    show 1 + t ^ 2 * z * (t ^ 2) ^ r = 1 + z * (t ^ 2 * (t ^ 2) ^ r) by ring]
  rcases eq_or_ne (1 - z * (t ^ 2 * (t ^ 2) ^ r)) 0 with h | h
  · rw [h]; simp
  · have := zpow_ne_zero (2 * r) ht0
    have := zpow_ne_zero (r ^ 2) ht0
    have := zpow_ne_zero r hz0
    field_simp

/-- `K(qz) = K(z)/(tz)`. -/
theorem cK_mul_q (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {z : ℂ} (hz : z ∈ annulusQ (t ^ 2))
    (hqz : t ^ 2 * z ∈ annulusQ (t ^ 2)) : cK t (t ^ 2 * z) = cK t z / (t * z) := by
  have hz0 := ne_zero_of_mem hz
  have h1 := hasSum_cKr ht0 ht hqz
  have h2 := ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (hasSum_cKr ht0 ht hz)).div_const (t * z)
  exact h1.unique (h2.congr_fun fun r ↦ cKr_shift ht0 hz0 r)

lemma cKr_inv (ht0 : t ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (r : ℤ) :
    cKr t z⁻¹ r = -cKr t z (-r) := by
  simp only [cKr]
  rw [inv_zpow', neg_sq, zpow_neg (t ^ 2)]
  set Q := (t ^ 2) ^ r with hQ
  have hQ0 : Q ≠ 0 := zpow_ne_zero _ (pow_ne_zero 2 ht0)
  rw [show (1 : ℂ) - z⁻¹ * Q = (z - Q) / z by field_simp,
    show (1 : ℂ) + z⁻¹ * Q = (z + Q) / z by field_simp,
    show (1 : ℂ) - z * Q⁻¹ = -(z - Q) / Q by field_simp; ring,
    show (1 : ℂ) + z * Q⁻¹ = (z + Q) / Q by field_simp; ring]
  rcases eq_or_ne (z - Q) 0 with h | h
  · rw [h]; simp
  · field_simp

lemma inv_mem_annulus {q z : ℂ} (hz : z ∈ annulusQ q) : z⁻¹ ∈ annulusQ q := by
  have hz0 := ne_zero_of_mem hz
  have hp := norm_pos_iff.mpr hz0
  have hq : 0 < ‖q‖ := by
    by_contra h
    have h0 : ‖q‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg q)
    have := hz.2; rw [h0, inv_zero] at this; linarith
  refine ⟨?_, ?_⟩ <;> rw [norm_inv]
  · exact (lt_inv_comm₀ hp hq).mp hz.2
  · exact inv_lt_inv₀ hp hq |>.mpr hz.1

/-- `K(1/z) = −K(z)`. -/
theorem cK_inv (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {z : ℂ} (hz : z ∈ annulusQ (t ^ 2)) :
    cK t z⁻¹ = -cK t z := by
  have hz0 := ne_zero_of_mem hz
  have h1 := hasSum_cKr ht0 ht (inv_mem_annulus hz)
  have h2 := ((Equiv.neg ℤ).hasSum_iff.mpr (hasSum_cKr ht0 ht hz)).neg
  exact h1.unique (h2.congr_fun fun r ↦ cKr_inv ht0 hz0 r)

lemma mem_neg_one (ht0 : t ≠ 0) (ht : ‖t‖ < 1) : (-1 : ℂ) ∈ annulusQ (t ^ 2) := by
  have hq := norm_sq_lt ht
  have hq0 : 0 < ‖t ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 ht0)
  refine ⟨by simpa using hq, ?_⟩
  rw [norm_neg, norm_one]; exact one_lt_inv₀ hq0 |>.mpr hq

lemma cK_neg_one (ht0 : t ≠ 0) (ht : ‖t‖ < 1) : cK t (-1) = 0 := by
  have h := cK_inv ht0 ht (mem_neg_one ht0 ht)
  rw [inv_neg, inv_one] at h
  linear_combination h / 2

lemma cK_t (ht0 : t ≠ 0) (ht : ‖t‖ < 1) : cK t t = 0 := by
  have h1 := cK_mul_q ht0 ht (mem_inv_t ht0 ht)
    (by rw [show t ^ 2 * t⁻¹ = t by field_simp]; exact mem_t ht0 ht)
  rw [show t ^ 2 * t⁻¹ = t by field_simp, mul_inv_cancel₀ ht0, div_one] at h1
  have h2 := cK_inv ht0 ht (mem_t ht0 ht)
  linear_combination (h1 + h2) / 2

lemma cK_inv_t (ht0 : t ≠ 0) (ht : ‖t‖ < 1) : cK t t⁻¹ = 0 := by
  rw [cK_inv ht0 ht (mem_t ht0 ht), cK_t ht0 ht, neg_zero]

/-! ### The theta quotient -/

/-- `F(z) = K(z)·j(z;q)`, continued across `z = 1`. -/
noncomputable def cFK (t z : ℂ) : ℂ := cJh (t ^ 2) z * ((1 + z) + (1 - z) * cK0 t z)

/-- `g(z) = j(−z;q)·j(tz;q)`. -/
noncomputable def cgK (t z : ℂ) : ℂ := cj (t ^ 2) (-z) * cj (t ^ 2) (t * z)

/-- `g(z)/((1 + z)(1 − tz)(1 − q/(tz)))`. -/
noncomputable def cgK1 (t z : ℂ) : ℂ :=
  qPochhammerInf (-z * t ^ 2) (t ^ 2) * qPochhammerInf (t ^ 2 / -z) (t ^ 2) *
    qPochhammerInf (t ^ 2) (t ^ 2) * (qPochhammerInf (t * z * t ^ 2) (t ^ 2) *
      qPochhammerInf (t ^ 2 / (t * z) * t ^ 2) (t ^ 2) * qPochhammerInf (t ^ 2) (t ^ 2))

lemma cFK_eq (ht : ‖t‖ < 1) {z : ℂ} (hz1 : z ≠ 1) : cFK t z = cK t z * cj (t ^ 2) z := by
  have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  rw [cFK, cK, cj_eq (norm_sq_lt ht)]; field_simp

lemma cgK_eq (ht : ‖t‖ < 1) (z : ℂ) :
    cgK t z = (1 + z) * (1 - t * z) * (1 - t ^ 2 / (t * z)) * cgK1 t z := by
  have hq := norm_sq_lt ht
  rw [cgK, cgK1, cj, cj, qPochhammerInf_eq_one_sub_mul (-z) hq,
    qPochhammerInf_eq_one_sub_mul (t * z) hq, qPochhammerInf_eq_one_sub_mul (t ^ 2 / (t * z)) hq]
  ring

lemma cgK_mul_q (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {z : ℂ} (hz0 : z ≠ 0) :
    cgK t (t ^ 2 * z) = -(cgK t z / (t * z ^ 2)) := by
  have hq := norm_sq_lt ht
  have hq0 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  rw [cgK, cgK, show -(t ^ 2 * z) = t ^ 2 * -z by ring,
    show t * (t ^ 2 * z) = t ^ 2 * (t * z) by ring,
    cj_mul_q hq (neg_ne_zero.mpr hz0) hq0, cj_mul_q hq (mul_ne_zero ht0 hz0) hq0]
  field_simp

lemma differentiableOn_cFK (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    DifferentiableOn ℂ (cFK t) (annulusQ (t ^ 2)) := by
  have hq := norm_sq_lt ht
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ t ^ 2 / z) (annulusQ (t ^ 2)) :=
    (differentiableOn_const _).div differentiableOn_id fun z hz ↦ ne_zero_of_mem hz
  exact (((differentiableOn_qinf_comp hq (differentiableOn_id.mul_const _)).mul
    (differentiableOn_qinf_comp hq hd)).mul (differentiableOn_const _)).mul
    (((differentiableOn_const 1).add differentiableOn_id).add
      (((differentiableOn_const 1).sub differentiableOn_id).mul (differentiableOn_cK0 ht0 ht)))

lemma differentiableOn_cgK1 (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    DifferentiableOn ℂ (cgK1 t) (annulusQ (t ^ 2)) := by
  have hq := norm_sq_lt ht
  have hd1 : DifferentiableOn ℂ (fun z : ℂ ↦ t ^ 2 / -z) (annulusQ (t ^ 2)) :=
    (differentiableOn_const _).div differentiableOn_id.neg fun z hz ↦
      neg_ne_zero.mpr (ne_zero_of_mem hz)
  have hd2 : DifferentiableOn ℂ (fun z : ℂ ↦ t ^ 2 / (t * z) * t ^ 2) (annulusQ (t ^ 2)) :=
    ((differentiableOn_const _).div ((differentiableOn_const t).mul differentiableOn_id)
      fun z hz ↦ mul_ne_zero ht0 (ne_zero_of_mem hz)).mul_const _
  exact (((differentiableOn_qinf_comp hq (differentiableOn_id.neg.mul_const _)).mul
    (differentiableOn_qinf_comp hq hd1)).mul (differentiableOn_const _)).mul
    (((differentiableOn_qinf_comp hq (((differentiableOn_const t).mul
      differentiableOn_id).mul_const _)).mul (differentiableOn_qinf_comp hq hd2)).mul
      (differentiableOn_const _))

lemma cgK1_ne (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {z : ℂ} (hz : z ∈ annulusQ (t ^ 2)) :
    cgK1 t z ≠ 0 := by
  have hq := norm_sq_lt ht
  have hz0 := ne_zero_of_mem hz
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have htp : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have hqp : 0 < ‖t ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 ht0)
  have h1 : ‖z‖ * ‖t ^ 2‖ < 1 := by
    calc ‖z‖ * ‖t ^ 2‖ < ‖t ^ 2‖⁻¹ * ‖t ^ 2‖ := by gcongr; exact hz.2
      _ = 1 := inv_mul_cancel₀ hqp.ne'
  have h2 : ‖t ^ 2‖ / ‖z‖ < 1 := by rw [div_lt_one hzp]; exact hz.1
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (qinf_ne hq ?_) (qinf_ne hq ?_)) (qinf_ne hq hq))
    (mul_ne_zero (mul_ne_zero (qinf_ne hq ?_) (qinf_ne hq ?_)) (qinf_ne hq hq))
  · rw [norm_mul, norm_neg]; exact h1
  · rw [norm_div, norm_neg]; exact h2
  · rw [norm_mul, norm_mul, mul_assoc]
    nlinarith [mul_pos hzp hqp]
  · have e : ‖t ^ 2 / (t * z) * t ^ 2‖ = ‖t‖ * (‖t ^ 2‖ / ‖z‖) := by
      rw [norm_mul, norm_div, norm_mul, norm_pow]; field_simp
    rw [e]
    nlinarith [div_pos hqp hzp]

lemma factor_three {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {a b c : ℂ} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hfa : f a = 0) (hfb : f b = 0) (hfc : f c = 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ ∀ z, f z = (z - a) * (z - b) * (z - c) * h z := by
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
  exact ⟨h3, hd3, fun z ↦ by rw [e1, e2, e3]; ring⟩

lemma cFK_zero (ht : ‖t‖ < 1) {c : ℂ} (hc1 : c ≠ 1) (hK : cK t c = 0) : cFK t c = 0 := by
  rw [cFK_eq ht hc1, hK, zero_mul]

/-- `K·j(z;q)` is a constant multiple of `j(−z;q)j(tz;q)` on the annulus (`q = t²`). -/
theorem cFK_mul_cgK_one (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {z : ℂ} (hz : z ∈ annulusQ (t ^ 2)) :
    cFK t z * cgK t 1 = cFK t 1 * cgK t z := by
  set q := t ^ 2 with hqd
  have hq0 : q ≠ 0 := pow_ne_zero 2 ht0
  have hq : ‖q‖ < 1 := norm_sq_lt ht
  have h0 := norm_t_pos ht0
  have hti : 1 < ‖t⁻¹‖ := by rw [norm_inv]; exact one_lt_inv₀ h0 |>.mpr ht
  have hU := isOpen_annulusQ q
  have hmt := mem_t ht0 ht
  have hmit := mem_inv_t ht0 ht
  have hm1 := mem_neg_one ht0 ht
  have hn1 : ‖(-1 : ℂ)‖ = 1 := by simp
  have hne : ∀ {a b : ℂ}, ‖a‖ < ‖b‖ → a ≠ b := fun h e ↦ by rw [e] at h; exact lt_irrefl _ h
  obtain ⟨h, hd, he⟩ := factor_three hU (differentiableOn_cFK ht0 ht) hm1 hmt hmit
    (hne (by rw [hn1]; exact ht)).symm (hne (by rw [hn1]; exact hti)) (hne (ht.trans hti))
    (cFK_zero ht (by norm_num) (cK_neg_one ht0 ht))
    (cFK_zero ht (ne_one_of_norm_ne ht.ne) (cK_t ht0 ht))
    (cFK_zero ht (ne_one_of_norm_ne hti.ne') (cK_inv_t ht0 ht))
  set E : ℂ → ℂ := fun z ↦ -z * h z / (t * cgK1 t z)
  have hE : DifferentiableOn ℂ E (annulusQ q) :=
    (differentiableOn_id.neg.mul hd).div ((differentiableOn_const _).mul
      (differentiableOn_cgK1 ht0 ht)) fun z hz ↦ mul_ne_zero ht0 (cgK1_ne ht0 ht hz)
  have hFE : ∀ z ∈ annulusQ q, cFK t z = E z * cgK t z := fun z hz ↦ by
    have hz0 := ne_zero_of_mem hz
    have h1 := cgK1_ne ht0 ht hz
    simp only [E]
    rw [he z, cgK_eq ht z]
    field_simp
    ring
  -- periodicity away from `1/t`
  have hgen : ∀ y : ℂ, 1 < ‖y‖ → ‖y‖ < ‖q‖⁻¹ → y ≠ t⁻¹ → E (y * q) = E y := by
    intro y hy1 hy2 hya
    have hy0 : y ≠ 0 := by rintro rfl; rw [norm_zero] at hy1; linarith
    have hyA : y ∈ annulusQ q := ⟨(hq.trans hy1), hy2⟩
    have hyq : ‖y * q‖ < 1 := by
      rw [norm_mul]
      calc ‖y‖ * ‖q‖ < ‖q‖⁻¹ * ‖q‖ := by gcongr
        _ = 1 := inv_mul_cancel₀ (norm_pos_iff.mpr hq0).ne'
    have hyqA : y * q ∈ annulusQ q := ⟨by
      rw [norm_mul]; nlinarith [norm_pos_iff.mpr hq0], hyq.trans (one_lt_inv₀
        (norm_pos_iff.mpr hq0) |>.mpr hq)⟩
    have hg : cgK t y ≠ 0 := by
      rw [cgK_eq ht y]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (cgK1_ne ht0 ht hyA)
      · intro e
        have : ‖y‖ = 1 := by rw [show y = -1 by linear_combination e, norm_neg, norm_one]
        linarith
      · intro e
        exact hya (by field_simp; linear_combination -e)
      · intro e
        have : ‖t ^ 2 / (t * y)‖ < 1 := by
          rw [show t ^ 2 / (t * y) = t / y by field_simp, norm_div,
            div_lt_one (norm_pos_iff.mpr hy0)]
          linarith
        rw [← sub_eq_zero.mp e, norm_one] at this; exact lt_irrefl _ this
    have hF := hFE (q * y) (by rw [mul_comm]; exact hyqA)
    rw [cFK_eq ht (ne_one_of_norm_ne (by rw [mul_comm]; exact hyq.ne)),
      cK_mul_q ht0 ht hyA (by rw [mul_comm]; exact hyqA), cj_mul_q hq hy0 hq0,
      show cK t y / (t * y) * -(cj q y / y) = -(cK t y * cj q y / (t * y ^ 2)) by ring,
      ← cFK_eq ht (ne_one_of_norm_ne hy1.ne'), hFE y hyA, cgK_mul_q ht0 ht hy0] at hF
    rw [mul_comm y q]
    have hX : -(cgK t y / (t * y ^ 2)) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero hg (mul_ne_zero ht0 (pow_ne_zero 2 hy0)))
    have : E (q * y) * -(cgK t y / (t * y ^ 2)) = E y * -(cgK t y / (t * y ^ 2)) := by
      rw [← hF]; ring
    exact mul_right_cancel₀ hX this
  have hper : ∀ x : ℂ, 1 < ‖x‖ → ‖x‖ < ‖q‖⁻¹ → E (x * q) = E x := by
    intro x hx1 hx2
    by_cases hxs : x = t⁻¹
    · have hxA : x ∈ annulusQ q := ⟨hq.trans hx1, hx2⟩
      have hxqA : x * q ∈ annulusQ q := by
        rw [hxs, hqd, show t⁻¹ * t ^ 2 = t by field_simp]; exact hmt
      have hc : ContinuousAt (fun y ↦ E (y * q) - E y) x :=
        (ContinuousAt.comp (g := E) (f := fun y : ℂ ↦ y * q) (x := x)
          (hE.differentiableAt (hU.mem_nhds hxqA)).continuousAt
          (by fun_prop : Continuous fun y : ℂ ↦ y * q).continuousAt).sub
          (hE.differentiableAt (hU.mem_nhds hxA)).continuousAt
      have hz := eq_zero_of_punctured hc ?_
      · exact sub_eq_zero.mp hz
      have hop : IsOpen {y : ℂ | 1 < ‖y‖ ∧ ‖y‖ < ‖q‖⁻¹} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm
          continuous_const)
      filter_upwards [nhdsWithin_le_nhds (hop.mem_nhds ⟨hx1, hx2⟩), self_mem_nhdsWithin]
        with y hy hyx
      exact sub_eq_zero.mpr (hgen y hy.1 hy.2 (hxs ▸ hyx))
    · exact hgen x hx1 hx2 hxs
  obtain ⟨c, hc⟩ := eqOn_const_of_mul_periodic_annulus hq0 hq hE hper
  have h1A : (1 : ℂ) ∈ annulusQ q :=
    ⟨by simpa using hq, by rw [norm_one]; exact one_lt_inv₀ (norm_pos_iff.mpr hq0) |>.mpr hq⟩
  rw [hFE z hz, hFE 1 h1A, hc hz, hc h1A]
  simp only [Function.const_apply]
  ring

/-- `c_K = (q;q)∞/((−q;q)∞²(t;t²)∞²)`. -/
noncomputable def cKc (t : ℂ) : ℂ :=
  qPochhammerInf (t ^ 2) (t ^ 2) /
    (qPochhammerInf (-t ^ 2) (t ^ 2) ^ 2 * qPochhammerInf t (t ^ 2) ^ 2)

/-- **Lemma P45 (b)** (v76) on the annulus: `K(z) = c_K·j(−z;q)j(tz;q)/j(z;q)`. -/
theorem lemmaP45_b_ann (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {z : ℂ} (hz : z ∈ annulusQ (t ^ 2))
    (hz1 : z ≠ 1) :
    HasSum (cKr t z) (cKc t * cgK t z / cj (t ^ 2) z) ∧ cj (t ^ 2) z ≠ 0 := by
  have hq := norm_sq_lt ht
  have hj := cj_ne hq hz hz1
  refine ⟨?_, hj⟩
  convert hasSum_cKr ht0 ht hz using 1
  have h := cFK_mul_cgK_one ht0 ht hz
  set q := t ^ 2 with hqd
  set P := qPochhammerInf q q
  have hF1 : cFK t 1 = 2 * P ^ 3 := by
    simp only [cFK, cJh, sub_self, zero_mul, add_zero, one_mul, div_one]; ring
  have hg1 : cgK t 1 = 2 * qPochhammerInf (-q) q ^ 2 * qPochhammerInf t q ^ 2 * P ^ 2 := by
    rw [cgK, cj, cj, qPochhammerInf_eq_one_sub_mul (-1) hq, mul_one,
      show q / t = t by rw [hqd]; field_simp, show q / -1 = -q by ring,
      show (-1 : ℂ) * q = -q by ring]
    ring
  have hm : qPochhammerInf (-q) q ≠ 0 := qinf_ne hq (by rw [norm_neg]; exact hq)
  have ho : qPochhammerInf t q ≠ 0 := qinf_ne hq ht
  have hP : P ≠ 0 := qinf_ne hq hq
  rw [cFK_eq ht hz1, hF1, hg1] at h
  rw [← hqd] at h
  rw [div_eq_iff hj, cKc, ← hqd]
  have h2P : (2 : ℂ) * P ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hP)
  have hd : qPochhammerInf (-q) q ^ 2 * qPochhammerInf t q ^ 2 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, div_eq_iff hd]
  apply mul_left_cancel₀ h2P
  linear_combination -h

/-! ### Lemma P45 (b) on `ℂ ∖ {0}` -/

lemma hasSum_cKr_mul_q_iff (ht0 : t ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (T : ℂ) :
    HasSum (cKr t (t ^ 2 * z)) T ↔ HasSum (cKr t z) (T * (t * z)) := by
  have htz : t * z ≠ 0 := mul_ne_zero ht0 hz0
  have e : cKr t (t ^ 2 * z) = fun r ↦ cKr t z (r + 1) / (t * z) :=
    funext fun r ↦ cKr_shift ht0 hz0 r
  rw [e]
  constructor
  · intro h
    have h2 := (h.mul_right (t * z))
    simp only [div_mul_cancel₀ _ htz] at h2
    exact (Equiv.addRight (1 : ℤ)).hasSum_iff.mp h2
  · intro h
    have h2 := ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr h).div_const (t * z)
    rw [mul_div_cancel_right₀ _ htz] at h2
    exact h2

/-- `c_K·j(−z;q)j(tz;q)/j(z;q)`. -/
noncomputable def cKprod (t z : ℂ) : ℂ := cKc t * cgK t z / cj (t ^ 2) z

lemma cKprod_mul_q (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {z : ℂ} (hz0 : z ≠ 0) :
    cKprod t (t ^ 2 * z) = cKprod t z / (t * z) := by
  rw [cKprod, cKprod, cgK_mul_q ht0 ht hz0, cj_mul_q (norm_sq_lt ht) hz0 (pow_ne_zero 2 ht0)]
  rcases eq_or_ne (cj (t ^ 2) z) 0 with h | h
  · rw [h]; simp
  · field_simp

/-- **Lemma P45 (b)** (v76): `K(z) = c_K·j(−z;q)·j(tz;q)/j(z;q)` with
`c_K = (q;q)∞/((−q;q)∞²(t;t²)∞²)`, as meromorphic functions on `ℂ ∖ {0}`.

Scope: `t ∈ ℂ`, `0 < |t| < 1`, `q = t²`; "as meromorphic functions on `ℂ ∖ {0}`" is: for every
`z ≠ 0` off the poles `q^ℤ` the series `K(z) = Σ_{r∈ℤ} zʳt^{r²}(1 + zqʳ)/(1 − zqʳ)` (`cKr`)
converges (`HasSum` over `ℤ`) to the right side (`cKprod`), and `j(z;q) ≠ 0` there;
`j(z;q) = (z;q)∞(q/z;q)∞(q;q)∞` (`cj`), `j(−z;q)j(tz;q)` is `cgK t z`, `c_K` is `cKc t`.
[formalises: v76 Lemma P45 (b)] -/
theorem lemmaP45_b (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ (t ^ 2) ^ k) :
    HasSum (cKr t z) (cKprod t z) ∧ cj (t ^ 2) z ≠ 0 := by
  set q := t ^ 2 with hqd
  have hq0 : q ≠ 0 := pow_ne_zero 2 ht0
  have hq : ‖q‖ < 1 := norm_sq_lt ht
  have hr := norm_pos_iff.mpr hq0
  have hb : 1 < ‖q‖⁻¹ := one_lt_inv₀ hr |>.mpr hq
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.mpr hz0) hb
  set w := q ^ (n + 1) * z with hw
  have hw' : z = q ^ (-(n + 1)) * w := by
    rw [hw, ← mul_assoc, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, one_mul]
  have hwn : ‖w‖ = ‖q‖ ^ (n + 1) * ‖z‖ := by rw [hw, norm_mul, norm_zpow]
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
  have base := lemmaP45_b_ann ht0 ht hwA hw1'
  have P : ∀ k : ℤ, HasSum (cKr t (q ^ k * w)) (cKprod t (q ^ k * w)) ∧
      cj q (q ^ k * w) ≠ 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa [cKprod] using base
    | succ k ih =>
      have hk0 : q ^ (k : ℤ) * w ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hw0
      have e : q ^ ((k : ℤ) + 1) * w = q * (q ^ (k : ℤ) * w) := by
        rw [zpow_add_one₀ hq0]; ring
      rw [e, cKprod_mul_q ht0 ht hk0, hasSum_cKr_mul_q_iff ht0 hk0,
        div_mul_cancel₀ _ (mul_ne_zero ht0 hk0), cj_mul_q_ne hq0 hq hk0]
      exact ih
    | pred k ih =>
      have hk0 : q ^ (-(k : ℤ) - 1) * w ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hw0
      have e : q ^ (-(k : ℤ)) * w = q * (q ^ (-(k : ℤ) - 1) * w) := by
        rw [zpow_sub_one₀ hq0]; field_simp
      rw [e, cKprod_mul_q ht0 ht hk0, hasSum_cKr_mul_q_iff ht0 hk0,
        div_mul_cancel₀ _ (mul_ne_zero ht0 hk0), cj_mul_q_ne hq0 hq hk0] at ih
      exact ih
  rw [hw']
  exact P _

/-- **Lemma P45** (v76), both parts: for `q = t²`, `0 < |t| < 1`, as meromorphic functions on
`ℂ ∖ {0}`, (a) `B(z) = (q;q)∞(q²;q²)∞·j(qz²;q²)/j(z;q)` and
(b) `K(z) = c_K·j(−z;q)j(tz;q)/j(z;q)`.

Scope: as in `lemmaP45_a_whole` (with `q = t²`) and `lemmaP45_b`: for every `z ≠ 0` off the
poles `q^ℤ` the Appell–Lerch series converge (`HasSum` over `ℤ`) to the theta quotients, and
`j(z;q) ≠ 0` there.
[formalises: v76 Lemma P45] -/
theorem lemmaP45 (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ (t ^ 2) ^ k) :
    (HasSum (cALt (t ^ 2) z) (cBprod (t ^ 2) z) ∧ cj (t ^ 2) z ≠ 0) ∧
      (HasSum (cKr t z) (cKprod t z) ∧ cj (t ^ 2) z ≠ 0) :=
  ⟨lemmaP45_a_whole (pow_ne_zero 2 ht0) (norm_sq_lt ht) hz0 hz, lemmaP45_b ht0 ht hz0 hz⟩

end MockTheta.V76C
