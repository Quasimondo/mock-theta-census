module

public import QSeries.Analytic.QPochhammerHolo
import Mathlib.Tactic

/-!
# Euler's two expansions of `(a; q)_∞` in a complete normed field

For `‖q‖ < 1` in a complete normed field:

* `hasSum_inv_qPochhammerInf`: `Σ_{n ≥ 0} yⁿ/(q; q)_n = 1/(y; q)_∞` for `‖y‖ < 1`;
* `hasSum_qPochhammerInf_euler`: `Σ_{k ≥ 0} (−1)ᵏq^{k(k−1)/2}aᵏ/(q; q)_k = (a; q)_∞` for every `a`
  (`q ≠ 0`).

Both follow from the functional equation `f(a) = (1 − a)f(aq)` (resp. `(1 − y)f(y) = f(yq)`),
iterated `n` times, and continuity at `0`. The denominators are bounded below:
`‖(q; q)_n‖ ≥ (‖q‖; ‖q‖)_∞ > 0` (`qPochhammerInf_norm_le_norm_qPochhammer`).
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Finset Metric

/-! ### The real symbol `(b; r)_∞` for `0 ≤ b, r < 1` -/

lemma mul_pow_le_one' {b r : ℝ} (hb1 : b ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (i : ℕ) : b * r ^ i ≤ 1 :=
  calc b * r ^ i ≤ 1 * 1 := mul_le_mul hb1 (pow_le_one₀ hr0 hr1) (by positivity) zero_le_one
    _ = 1 := one_mul 1

lemma norm_mul_lt_one {𝕜 : Type*} [NormedField 𝕜] {y q : 𝕜} (hy : ‖y‖ < 1) (hq : ‖q‖ ≤ 1) :
    ‖y * q‖ < 1 := by
  rw [norm_mul]; nlinarith [norm_nonneg y, norm_nonneg q]

lemma qPochhammer_real_mem {b r : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (n : ℕ) : 0 ≤ qPochhammer b r n ∧ qPochhammer b r n ≤ 1 := by
  rw [qPochhammer]
  have h : ∀ i ∈ range n, 0 ≤ 1 - b * r ^ i ∧ 1 - b * r ^ i ≤ 1 := fun i _ ↦ by
    have : b * r ^ i ≤ 1 := mul_pow_le_one' hb1 hr0 hr1 i
    constructor <;> nlinarith [mul_nonneg hb0 (pow_nonneg hr0 i)]
  exact ⟨prod_nonneg fun i hi ↦ (h i hi).1, prod_le_one₀ (fun i hi ↦ (h i hi).1)
    fun i hi ↦ (h i hi).2⟩

lemma qPochhammerInf_real_mem {b r : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ qPochhammerInf b r ∧ qPochhammerInf b r ≤ 1 := by
  have ht := tendsto_qPochhammer_qPochhammerInf b (q := r) (by rwa [Real.norm_of_nonneg hr0])
  exact ⟨ge_of_tendsto' ht fun n ↦ (qPochhammer_real_mem hb0 hb1 hr0 hr1.le n).1,
    le_of_tendsto' ht fun n ↦ (qPochhammer_real_mem hb0 hb1 hr0 hr1.le n).2⟩

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}

omit [CompleteSpace 𝕜] in
/-- `(‖q‖; ‖q‖)_∞ > 0`. -/
theorem qPochhammerInf_norm_pos (hq : ‖q‖ < 1) : 0 < qPochhammerInf ‖q‖ ‖q‖ := by
  have hn : ‖(‖q‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  refine lt_of_le_of_ne (qPochhammerInf_real_mem (norm_nonneg q) hq.le (norm_nonneg q) hq).1
    (Ne.symm (qPochhammerInf_ne_zero _ hn fun i h ↦ ?_))
  have : ‖q‖ * ‖q‖ ^ i < 1 := by
    have := pow_le_one₀ (n := i) (norm_nonneg q) hq.le
    nlinarith [norm_nonneg q, pow_nonneg (norm_nonneg q) i]
  linarith

omit [CompleteSpace 𝕜] in
/-- `‖(q; q)_n‖ ≥ (‖q‖; ‖q‖)_∞`. -/
theorem qPochhammerInf_norm_le_norm_qPochhammer (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInf ‖q‖ ‖q‖ ≤ ‖qPochhammer q q n‖ := by
  have hn : ‖(‖q‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  have h0 : 0 ≤ ‖q‖ := norm_nonneg q
  rw [qPochhammerInf_eq_qPochhammer_mul _ hn n]
  have hx := qPochhammerInf_real_mem (b := ‖q‖ * ‖q‖ ^ n) (by positivity)
    (mul_pow_le_one' hq.le h0 hq.le n) h0 hq
  have hp := qPochhammer_real_mem h0 hq.le h0 hq.le n
  calc qPochhammer ‖q‖ ‖q‖ n * qPochhammerInf (‖q‖ * ‖q‖ ^ n) ‖q‖ ≤ qPochhammer ‖q‖ ‖q‖ n * 1 :=
        by gcongr; exacts [hp.1, hx.2]
    _ = ∏ i ∈ range n, (1 - ‖q‖ * ‖q‖ ^ i) := by rw [mul_one, qPochhammer]
    _ ≤ ∏ i ∈ range n, ‖1 - q * q ^ i‖ := by
        refine prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
        · have : ‖q‖ * ‖q‖ ^ i ≤ 1 := mul_pow_le_one' hq.le h0 hq.le i
          linarith
        · have := norm_sub_norm_le (1 : 𝕜) (q * q ^ i)
          rw [norm_one, norm_mul, norm_pow] at this
          exact this
    _ = ‖qPochhammer q q n‖ := by rw [qPochhammer, norm_prod]

/-! ### `Σ yⁿ/(q; q)_n = 1/(y; q)_∞` -/

omit [CompleteSpace 𝕜] in
lemma qPochhammer_self_ne_zero (hq : ‖q‖ < 1) (n : ℕ) : qPochhammer q q n ≠ 0 := by
  intro h
  have := qPochhammerInf_norm_le_norm_qPochhammer hq n
  rw [h, norm_zero] at this
  exact (qPochhammerInf_norm_pos hq).not_ge this

omit [CompleteSpace 𝕜] in
lemma norm_pow_div_qPochhammer_le (hq : ‖q‖ < 1) {r : ℝ} {y : 𝕜} (hy : ‖y‖ ≤ r) (n : ℕ) :
    ‖y ^ n / qPochhammer q q n‖ ≤ r ^ n / qPochhammerInf ‖q‖ ‖q‖ := by
  rw [norm_div, norm_pow]
  have h1 := qPochhammerInf_norm_pos hq
  have h2 := qPochhammerInf_norm_le_norm_qPochhammer hq n
  have h3 : 0 ≤ r := (norm_nonneg y).trans hy
  gcongr

lemma continuousOn_tsum_pow_div (hq : ‖q‖ < 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    ContinuousOn (fun y : 𝕜 ↦ ∑' n, y ^ n / qPochhammer q q n) (closedBall 0 r) :=
  continuousOn_tsum (fun n ↦ (continuous_pow n).continuousOn.div_const _)
    ((summable_geometric_of_lt_one hr0 hr).div_const _) fun n y hy ↦
      norm_pow_div_qPochhammer_le hq (by simpa using hy) n

lemma summable_pow_div (hq : ‖q‖ < 1) {y : 𝕜} (hy : ‖y‖ < 1) :
    Summable fun n ↦ y ^ n / qPochhammer q q n :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg y) hy).div_const _)
    fun n ↦ norm_pow_div_qPochhammer_le hq le_rfl n

/-- `Σ_{n ≥ 0} yⁿ/(q; q)_n = 1/(y; q)_∞` for `‖y‖ < 1`. -/
theorem hasSum_inv_qPochhammerInf (hq : ‖q‖ < 1) {y : 𝕜} (hy : ‖y‖ < 1) :
    HasSum (fun n ↦ y ^ n / qPochhammer q q n) (qPochhammerInf y q)⁻¹ := by
  set T : 𝕜 → 𝕜 := fun y ↦ ∑' n, y ^ n / qPochhammer q q n with hT
  -- `(1 − y)T(y) = T(yq)`
  have hfe : ∀ y : 𝕜, ‖y‖ < 1 → (1 - y) * T y = T (y * q) := fun y hy ↦ by
    have hyq : ‖y * q‖ < 1 := norm_mul_lt_one hy hq.le
    have h1 := (summable_pow_div hq hy).hasSum
    have h2 := h1
    rw [← hasSum_nat_add_iff' 1] at h2
    simp only [range_one, sum_singleton, pow_zero, qPochhammer, prod_range_zero, div_one] at h2
    have h3 := (h2.sub (h1.mul_left y)).congr_fun fun n ↦ (show y ^ (n + 1) /
        qPochhammer q q (n + 1) - y * (y ^ n / qPochhammer q q n) =
        (y * q) ^ (n + 1) / qPochhammer q q (n + 1) by
      have h0 := qPochhammer_self_ne_zero hq n
      have h1 := qPochhammer_self_ne_zero hq (n + 1)
      rw [qPochhammer, prod_range_succ, ← qPochhammer] at h1 ⊢
      have h2 : 1 - q * q ^ n ≠ 0 := right_ne_zero_of_mul h1
      field_simp
      ring).symm
    have h4 := (summable_pow_div hq hyq).hasSum
    rw [← hasSum_nat_add_iff' 1] at h4
    simp only [range_one, sum_singleton, pow_zero, qPochhammer, prod_range_zero, div_one] at h4
    have := h3.unique h4
    simp only [qPochhammer] at this
    change (1 - y) * ∑' n, y ^ n / qPochhammer q q n = ∑' n, (y * q) ^ n / qPochhammer q q n
    simp only [qPochhammer]
    linear_combination this
  -- iterate: `(y; q)_n T(y) = T(yqⁿ)`
  have hit : ∀ n : ℕ, qPochhammer y q n * T y = T (y * q ^ n) := fun n ↦ by
    induction n with
    | zero => simp [qPochhammer]
    | succ n ih =>
      have hyn : ‖y * q ^ n‖ < 1 :=
        norm_mul_lt_one hy (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le)
      rw [qPochhammer, prod_range_succ, ← qPochhammer, mul_comm (qPochhammer y q n),
        mul_assoc, ih, hfe _ hyn, pow_succ, mul_assoc]
  -- the limit
  have hc : ContinuousAt T 0 := by
    have := continuousOn_tsum_pow_div (𝕜 := 𝕜) hq (r := 1 / 2) (by norm_num) (by norm_num)
    exact this.continuousAt (closedBall_mem_nhds _ (by norm_num))
  have hT0 : T 0 = 1 := by
    rw [hT]
    simp only
    rw [tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
    simp [qPochhammer]
  have hlim1 : Tendsto (fun n : ℕ ↦ T (y * q ^ n)) atTop (𝓝 1) := by
    rw [← hT0]
    refine hc.tendsto.comp ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul y
  have hlim2 : Tendsto (fun n : ℕ ↦ T (y * q ^ n)) atTop (𝓝 (qPochhammerInf y q * T y)) := by
    simp_rw [← hit]
    exact (tendsto_qPochhammer_qPochhammerInf y hq).mul_const _
  have e := tendsto_nhds_unique hlim2 hlim1
  rw [← eq_inv_of_mul_eq_one_right e]
  exact (summable_pow_div hq hy).hasSum

/-! ### `Σ (−1)ᵏq^{k(k−1)/2}aᵏ/(q; q)_k = (a; q)_∞` -/

omit [NormedField 𝕜] [CompleteSpace 𝕜] in
lemma choose_two_succ' (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

omit [NormedField 𝕜] [CompleteSpace 𝕜] in
/-- `Σ_k ρ^{k(k−1)/2}Rᵏ < ∞` for `0 < ρ < 1`. -/
lemma summable_pow_choose_two_mul_pow {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (R : ℝ) :
    Summable fun k : ℕ ↦ ρ ^ k.choose 2 * R ^ k := by
  rcases eq_or_ne R 0 with rfl | hR
  · exact (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp only [mem_singleton] at hk; simp [zero_pow hk])
  refine summable_of_ratio_test_tendsto_lt_one zero_lt_one
    (Eventually.of_forall fun k ↦ by positivity) ?_
  have e : ∀ k : ℕ, ‖ρ ^ (k + 1).choose 2 * R ^ (k + 1)‖ / ‖ρ ^ k.choose 2 * R ^ k‖ =
      ρ ^ k * ‖R‖ := fun k ↦ by
    rw [choose_two_succ', norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, pow_add,
      pow_succ, Real.norm_of_nonneg hρ0.le]
    have : ρ ^ k.choose 2 ≠ 0 := by positivity
    have : ‖R‖ ^ k ≠ 0 := by positivity
    field_simp
  simp_rw [e]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ).mul_const ‖R‖

/-- The Euler coefficients `(−1)ᵏq^{k(k−1)/2}/(q; q)_k`. -/
noncomputable def eulerCoeff (q : 𝕜) (k : ℕ) : 𝕜 :=
  (-1) ^ k * q ^ k.choose 2 / qPochhammer q q k

omit [CompleteSpace 𝕜] in
lemma norm_eulerCoeff_mul_le (hq : ‖q‖ < 1) {R : ℝ} {a : 𝕜} (ha : ‖a‖ ≤ R) (k : ℕ) :
    ‖eulerCoeff q k * a ^ k‖ ≤ ‖q‖ ^ k.choose 2 * R ^ k / qPochhammerInf ‖q‖ ‖q‖ := by
  rw [eulerCoeff, norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_pow, div_mul_eq_mul_div]
  have h1 := qPochhammerInf_norm_pos hq
  have h2 := qPochhammerInf_norm_le_norm_qPochhammer hq k
  have h3 : 0 ≤ R := (norm_nonneg a).trans ha
  gcongr

lemma summable_eulerCoeff_mul (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a : 𝕜) :
    Summable fun k ↦ eulerCoeff q k * a ^ k :=
  Summable.of_norm_bounded ((summable_pow_choose_two_mul_pow (norm_pos_iff.mpr hq0) hq
    ‖a‖).div_const _) fun k ↦ norm_eulerCoeff_mul_le hq le_rfl k

/-- **Euler**: `Σ_{k ≥ 0} (−1)ᵏq^{k(k−1)/2}aᵏ/(q; q)_k = (a; q)_∞` for `0 < ‖q‖ < 1`. -/
theorem hasSum_qPochhammerInf_euler (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a : 𝕜) :
    HasSum (fun k ↦ eulerCoeff q k * a ^ k) (qPochhammerInf a q) := by
  set S : 𝕜 → 𝕜 := fun a ↦ ∑' k, eulerCoeff q k * a ^ k with hS
  have hs : ∀ a, HasSum (fun k ↦ eulerCoeff q k * a ^ k) (S a) := fun a ↦
    (summable_eulerCoeff_mul hq0 hq a).hasSum
  -- `S(a) = (1 − a)S(aq)`
  have hfe : ∀ a, S a = (1 - a) * S (a * q) := fun a ↦ by
    have h1 := (hs a).sub (hs (a * q))
    rw [← hasSum_nat_add_iff' 1] at h1
    simp only [range_one, sum_singleton, pow_zero, mul_one, sub_self, sub_zero] at h1
    have h2 := ((hs (a * q)).mul_left (-a)).congr_fun fun k ↦ (show eulerCoeff q (k + 1) *
        a ^ (k + 1) - eulerCoeff q (k + 1) * (a * q) ^ (k + 1) =
        -a * (eulerCoeff q k * (a * q) ^ k) by
      have h0 := qPochhammer_self_ne_zero hq k
      have h1 := qPochhammer_self_ne_zero hq (k + 1)
      rw [eulerCoeff, eulerCoeff, choose_two_succ']
      rw [qPochhammer, prod_range_succ, ← qPochhammer] at h1 ⊢
      have h2 : 1 - q * q ^ k ≠ 0 := right_ne_zero_of_mul h1
      field_simp
      ring)
    linear_combination h1.unique h2
  have hit : ∀ n : ℕ, S a = qPochhammer a q n * S (a * q ^ n) := fun n ↦ by
    induction n with
    | zero => simp [qPochhammer]
    | succ n ih =>
      have e : qPochhammer a q (n + 1) = qPochhammer a q n * (1 - a * q ^ n) := by
        simp only [qPochhammer, prod_range_succ]
      rw [ih, hfe (a * q ^ n), e, pow_succ, ← mul_assoc a]
      ring
  have hc : ContinuousAt S 0 := by
    have : ContinuousOn S (closedBall 0 1) :=
      continuousOn_tsum (fun k ↦ (continuous_const.mul (continuous_pow k)).continuousOn)
        ((summable_pow_choose_two_mul_pow (norm_pos_iff.mpr hq0) hq 1).div_const _)
        fun k a ha ↦ norm_eulerCoeff_mul_le hq (by simpa using ha) k
    exact this.continuousAt (closedBall_mem_nhds _ one_pos)
  have hS0 : S 0 = 1 := by
    rw [hS]
    simp only
    rw [tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
    simp [eulerCoeff, qPochhammer]
  have hlim : Tendsto (fun n : ℕ ↦ qPochhammer a q n * S (a * q ^ n)) atTop
      (𝓝 (qPochhammerInf a q * 1)) := by
    refine (tendsto_qPochhammer_qPochhammerInf a hq).mul ?_
    rw [← hS0]
    refine hc.tendsto.comp ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul a
  simp_rw [← hit] at hlim
  rw [mul_one] at hlim
  rw [← tendsto_nhds_unique tendsto_const_nhds hlim]
  exact hs a

/-- **Euler** for `‖q‖ < 1`, `q = 0` included: at `q = 0` both sides are `1 − a`. -/
theorem hasSum_qPochhammerInf_euler' (hq : ‖q‖ < 1) (a : 𝕜) :
    HasSum (fun k ↦ eulerCoeff q k * a ^ k) (qPochhammerInf a q) := by
  rcases ne_or_eq q 0 with hq0 | rfl
  · exact hasSum_qPochhammerInf_euler hq0 hq a
  have h1 : qPochhammerInf a (0 : 𝕜) = 1 - a := by
    rw [qPochhammerInf_eq_qPochhammer_mul a hq 1]
    simp [qPochhammer, qPochhammerInf]
  rw [h1]
  convert hasSum_sum_of_ne_finset_zero (s := range 2) (f := fun k ↦ eulerCoeff (0 : 𝕜) k * a ^ k)
    fun k hk ↦ ?_ using 1
  · simp [eulerCoeff, qPochhammer, sum_range_succ]
    ring
  · rw [mem_range, not_lt] at hk
    have : k.choose 2 ≠ 0 := (Nat.choose_pos hk).ne'
    simp [eulerCoeff, zero_pow this]
  · infer_instance

end QSeries.Analytic
