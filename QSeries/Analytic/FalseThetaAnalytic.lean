module

public import QSeries.Analytic.FalseThetaDual
import Mathlib.Tactic

/-!
# Rogers' false theta identity over `ℂ`

For `‖q‖ < 1`:

    Σ_{m≥0} (−1)^m q^{m(m+1)/2}/(−q; q)_m = Σ_{n≥0} q^{n(3n+1)/2}(1 − q^{2n+1})

(`falseTheta_complex`), the analytic counterpart of `QSeries.Identities.falseTheta`, with the
same proof: `F(w) = Σ (−w)^m q^{m(m+1)/2}/(−q; q)_m` and
`R(w) = Σ w^n q^{n(3n+1)/2}(−wq; q)_n/(−q; q)_n·(1 − wq^{2n+1})` both satisfy
`E(w) = 2 − (1 + wq)E(wq)` (for `R` the terms telescope), and the difference is `O(|w|)` near
`0`, so it vanishes (`falseTheta_eq_zero_of_step`).
-/

@[expose] public section

open Filter Topology Finset

noncomputable section

namespace QSeries.Analytic

/-- A function with `D(w) = −(1 + wq)D(wq)` and `|D(w)| ≤ K_R|w|` on every disc vanishes. -/
theorem falseTheta_eq_zero_of_step {q : ℂ} (hq : ‖q‖ < 1) {D : ℂ → ℂ}
    (hstep : ∀ w, D w = -(1 + w * q) * D (w * q))
    (hlip : ∀ R : ℝ, 0 < R → ∃ K : ℝ, ∀ w : ℂ, ‖w‖ ≤ R → ‖D w‖ ≤ K * ‖w‖) (z : ℂ) :
    D z = 0 := by
  have hiter : ∀ n : ℕ, D z = (-1) ^ n * qPochhammer (-(z * q)) q n * D (z * q ^ n) := by
    intro n
    induction n with
    | zero => simp [qPochhammer]
    | succ n ih =>
      rw [ih, hstep (z * q ^ n), show z * q ^ n * q = z * q ^ (n + 1) by ring]
      unfold qPochhammer
      rw [prod_range_succ]
      ring
  obtain ⟨K, hK⟩ := hlip (‖z‖ + 1) (by positivity)
  set E := Real.exp (‖z * q‖ / (1 - ‖q‖))
  have hb : ∀ n : ℕ, ‖D z‖ ≤ E * (K * ‖z‖) * ‖q‖ ^ n := by
    intro n
    rw [hiter n, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hw : ‖z * q ^ n‖ ≤ ‖z‖ + 1 := by
      rw [norm_mul, norm_pow]
      have : ‖q‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
      nlinarith [norm_nonneg z]
    have h1 := hK _ hw
    have hK0 : 0 ≤ K * ‖z * q ^ n‖ := (norm_nonneg _).trans h1
    calc ‖qPochhammer (-(z * q)) q n‖ * ‖D (z * q ^ n)‖ ≤ E * (K * ‖z * q ^ n‖) := by
          gcongr
          simpa [E] using norm_qPochhammer_le (-(z * q)) hq n
      _ = E * (K * ‖z‖) * ‖q‖ ^ n := by rw [norm_mul, norm_pow]; ring
  have ht : Tendsto (fun n : ℕ ↦ E * (K * ‖z‖) * ‖q‖ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul
      (E * (K * ‖z‖))
  exact norm_le_zero_iff.1 (ge_of_tendsto' ht hb)

/-- The exponent `n(3n+1)/2 = n(n+1)/2 + n²`. -/
def ftExp (n : ℕ) : ℕ := n * (n + 1) / 2 + n ^ 2

lemma ftExp_succ (n : ℕ) : ftExp (n + 1) = ftExp n + (3 * n + 2) := by
  unfold ftExp
  rw [falseTheta_tri_succ]
  ring

/-- `w^n q^{n(3n+1)/2}(−wq; q)_n/(−q; q)_n`. -/
def falseThetaU (q w : ℂ) (n : ℕ) : ℂ :=
  w ^ n * q ^ ftExp n * qPochhammer (-(w * q)) q n / qPochhammer (-q) q n

/-- `U_n·(1 − wq^{2n+1})`. -/
def falseThetaRt (q w : ℂ) (n : ℕ) : ℂ := falseThetaU q w n * (1 - w * q ^ (2 * n + 1))

/-- `R(w) = Σ_n U_n(1 − wq^{2n+1})`. -/
def falseThetaR (q w : ℂ) : ℂ := ∑' n, falseThetaRt q w n

/-- The real majorant `ρ^n r^{e(n)}/(1 − r)^n`. -/
def ftBnd (r ρ : ℝ) (n : ℕ) : ℝ := ρ ^ n * r ^ ftExp n / (1 - r) ^ n

lemma summable_ftBnd {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Summable (ftBnd r ρ) := by
  have h1 : 0 < 1 - r := by linarith
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  have ht : Tendsto (fun n : ℕ ↦ ρ / (1 - r) * r ^ (3 * n + 2)) atTop (𝓝 0) := by
    have e : (fun n : ℕ ↦ ρ / (1 - r) * r ^ (3 * n + 2)) =
        fun n : ℕ ↦ ρ / (1 - r) * r ^ 2 * (r ^ 3) ^ n := by
      funext n; rw [← pow_mul]; ring
    rw [e]
    have h3 : r ^ 3 < 1 := pow_lt_one₀ hr0 hr (by norm_num)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h3).const_mul
      (ρ / (1 - r) * r ^ 2)
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  have e : ftBnd r ρ (n + 1) = ftBnd r ρ n * (ρ / (1 - r) * r ^ (3 * n + 2)) := by
    simp only [ftBnd, ftExp_succ, pow_succ, pow_add]
    field_simp
  rw [e, norm_mul, mul_comm]
  gcongr
  rw [Real.norm_of_nonneg (by positivity)]
  exact hn

lemma ftBnd_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) :
    0 ≤ ftBnd r ρ n := by
  have h1 : 0 < 1 - r := by linarith
  unfold ftBnd; positivity

lemma norm_negPoch_ge {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    (1 - ‖q‖) ^ n ≤ ‖qPochhammer (-q) q n‖ := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [negPoch_succ, norm_mul, pow_succ]
    have h1 : 0 ≤ 1 - ‖q‖ := by linarith
    exact mul_le_mul ih (one_sub_norm_le_norm_one_add_pow hq n) h1 (norm_nonneg _)

lemma norm_falseThetaU_le {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) (n : ℕ) :
    ‖falseThetaU q w n‖ ≤ Real.exp (‖w * q‖ / (1 - ‖q‖)) * ftBnd ‖q‖ ‖w‖ n := by
  have h1 : 0 < 1 - ‖q‖ := by linarith
  have hP := norm_negPoch_ge hq n
  have hP0 : 0 < (1 - ‖q‖) ^ n := pow_pos h1 n
  rw [falseThetaU, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, ftBnd]
  rw [div_le_iff₀ (hP0.trans_le hP)]
  have hE := norm_qPochhammer_le (-(w * q)) hq n
  rw [norm_neg] at hE
  calc ‖w‖ ^ n * ‖q‖ ^ ftExp n * ‖qPochhammer (-(w * q)) q n‖
      ≤ ‖w‖ ^ n * ‖q‖ ^ ftExp n * Real.exp (‖w * q‖ / (1 - ‖q‖)) := by gcongr
    _ = Real.exp (‖w * q‖ / (1 - ‖q‖)) * (‖w‖ ^ n * ‖q‖ ^ ftExp n / (1 - ‖q‖) ^ n) *
        (1 - ‖q‖) ^ n := by field_simp
    _ ≤ _ := by gcongr

lemma norm_falseThetaRt_le {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) (n : ℕ) :
    ‖falseThetaRt q w n‖ ≤
      (1 + ‖w‖) * (Real.exp (‖w * q‖ / (1 - ‖q‖)) * ftBnd ‖q‖ ‖w‖ n) := by
  rw [falseThetaRt, norm_mul, mul_comm]
  gcongr
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_pow]
    have : ‖q‖ ^ (2 * n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
    nlinarith [norm_nonneg w]
  · exact norm_falseThetaU_le hq w n

lemma summable_falseThetaRt {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) : Summable (falseThetaRt q w) :=
  Summable.of_norm_bounded
    (((summable_ftBnd (norm_nonneg q) hq (norm_nonneg w)).mul_left _).mul_left _)
    (norm_falseThetaRt_le hq w)

lemma falseThetaU_succ {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) (n : ℕ) :
    falseThetaU q w (n + 1) * (1 + q ^ (n + 1)) =
      falseThetaU q w n * (w * q ^ (3 * n + 2) * (1 + w * q * q ^ n)) := by
  have h1 := negPoch_ne_zero hq n
  have h2 := one_add_pow_ne_zero hq n
  have hP : qPochhammer (-(w * q)) q (n + 1) =
      qPochhammer (-(w * q)) q n * (1 + w * q * q ^ n) := by
    unfold qPochhammer; rw [prod_range_succ]; ring
  rw [falseThetaU, falseThetaU, negPoch_succ, hP, ftExp_succ]
  field_simp
  ring

lemma falseThetaR_tel {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) (n : ℕ) :
    falseThetaRt q w n + (1 + w * q) * falseThetaRt q (w * q) n =
      falseThetaU q w n * (1 + q ^ n) - falseThetaU q w (n + 1) * (1 + q ^ (n + 1)) := by
  rw [falseThetaU_succ hq]
  have hP : (1 + w * q) * qPochhammer (-(w * q * q)) q n =
      qPochhammer (-(w * q)) q n * (1 + w * q * q ^ n) := by
    unfold qPochhammer
    have e1 := prod_range_succ (fun i ↦ 1 - -(w * q) * q ^ i) n
    have e2 := prod_range_succ' (fun i ↦ 1 - -(w * q) * q ^ i) n
    have e3 : ∏ i ∈ range n, (1 - -(w * q * q) * q ^ i) =
        ∏ i ∈ range n, (1 - -(w * q) * q ^ (i + 1)) := prod_congr rfl fun i _ ↦ by ring
    rw [e3]
    linear_combination e1 - e2
  have h1 := negPoch_ne_zero hq n
  simp only [falseThetaRt, falseThetaU]
  rw [show (1 + w * q) * ((w * q) ^ n * q ^ ftExp n * qPochhammer (-(w * q * q)) q n /
      qPochhammer (-q) q n * (1 - w * q * q ^ (2 * n + 1))) =
      (w * q) ^ n * q ^ ftExp n * ((1 + w * q) * qPochhammer (-(w * q * q)) q n) /
        qPochhammer (-q) q n * (1 - w * q * q ^ (2 * n + 1)) by ring, hP]
  field_simp
  ring

/-- `R(w) + (1 + wq)R(wq) = 2`. -/
lemma falseThetaR_fe {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) :
    falseThetaR q w + (1 + w * q) * falseThetaR q (w * q) = 2 := by
  have hs1 := (summable_falseThetaRt hq w).hasSum
  have hs2 := (summable_falseThetaRt hq (w * q)).hasSum
  set c : ℕ → ℂ := fun n ↦ falseThetaU q w n * (1 + q ^ n)
  have hc : Summable c := by
    refine Summable.of_norm_bounded
      (((summable_ftBnd (norm_nonneg q) hq (norm_nonneg w)).mul_left
        (Real.exp (‖w * q‖ / (1 - ‖q‖)))).mul_left 2) fun n ↦ ?_
    simp only [c]
    rw [norm_mul, mul_comm]
    gcongr
    · refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_pow]
      have : ‖q‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
      linarith
    · exact norm_falseThetaU_le hq w n
  have H := hc.hasSum.sub ((hasSum_nat_add_iff' 1).2 hc.hasSum)
  simp only [range_one, sum_singleton, sub_sub_cancel] at H
  have H2 : HasSum (fun n ↦ c n - c (n + 1))
      (falseThetaR q w + (1 + w * q) * falseThetaR q (w * q)) :=
    (hs1.add (hs2.mul_left (1 + w * q))).congr_fun fun n ↦ (falseThetaR_tel hq w n).symm
  rw [H2.unique H]
  simp [c, falseThetaU, qPochhammer, ftExp]
  norm_num

/-- `|R(w) − 1| ≤ K|w|` for `|w| ≤ R`. -/
lemma falseThetaR_lip {q : ℂ} (hq : ‖q‖ < 1) (R : ℝ) (hR : 0 < R) :
    ∃ K : ℝ, ∀ w : ℂ, ‖w‖ ≤ R → ‖falseThetaR q w - 1‖ ≤ K * ‖w‖ := by
  set r := ‖q‖
  have h1 : 0 < 1 - r := by simp only [r]; linarith
  set E := Real.exp (R / (1 - r))
  have hsB := summable_ftBnd (norm_nonneg q) hq hR.le
  set S := ∑' n, ftBnd r R (n + 1)
  have hS : Summable fun n ↦ ftBnd r R (n + 1) := (summable_nat_add_iff 1).2 hsB
  refine ⟨r + (1 + R) * E * S / R, fun w hw ↦ ?_⟩
  have hs := summable_falseThetaRt hq w
  have hE : Real.exp (‖w * q‖ / (1 - r)) ≤ E := by
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ h1.le)
    rw [norm_mul]
    calc ‖w‖ * ‖q‖ ≤ R * 1 := by gcongr
      _ = R := mul_one R
  have hb : ∀ n, ‖falseThetaRt q w (n + 1)‖ ≤ ‖w‖ * ((1 + R) * E / R * ftBnd r R (n + 1)) := by
    intro n
    refine (norm_falseThetaRt_le hq w (n + 1)).trans ?_
    have hp : ftBnd r ‖w‖ (n + 1) ≤ ‖w‖ / R * ftBnd r R (n + 1) := by
      simp only [ftBnd]
      have hpw : ‖w‖ ^ (n + 1) ≤ ‖w‖ / R * R ^ (n + 1) := by
        have e : ‖w‖ / R * R ^ (n + 1) = R ^ n * ‖w‖ := by field_simp; ring
        rw [e, pow_succ]
        gcongr
      calc ‖w‖ ^ (n + 1) * r ^ ftExp (n + 1) / (1 - r) ^ (n + 1)
          ≤ ‖w‖ / R * R ^ (n + 1) * r ^ ftExp (n + 1) / (1 - r) ^ (n + 1) := by gcongr
        _ = _ := by ring
    have hB0 := ftBnd_nonneg (norm_nonneg q) hq (norm_nonneg w) (n + 1)
    calc (1 + ‖w‖) * (Real.exp (‖w * q‖ / (1 - ‖q‖)) * ftBnd ‖q‖ ‖w‖ (n + 1))
        ≤ (1 + R) * (E * (‖w‖ / R * ftBnd r R (n + 1))) := by gcongr
      _ = _ := by ring
  have h0 : falseThetaRt q w 0 = 1 - w * q := by
    simp [falseThetaRt, falseThetaU, qPochhammer, ftExp]
  have htail := tsum_of_norm_bounded ((hS.mul_left ((1 + R) * E / R)).mul_left ‖w‖).hasSum hb
  rw [tsum_mul_left, tsum_mul_left] at htail
  rw [falseThetaR, hs.tsum_eq_zero_add, h0]
  calc ‖1 - w * q + ∑' n, falseThetaRt q w (n + 1) - 1‖
      = ‖-(w * q) + ∑' n, falseThetaRt q w (n + 1)‖ := by ring_nf
    _ ≤ ‖w * q‖ + ‖∑' n, falseThetaRt q w (n + 1)‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_neg]
    _ ≤ ‖w‖ * r + ‖w‖ * ((1 + R) * E / R * S) := by rw [norm_mul]; gcongr
    _ = _ := by ring

/-- **Rogers' false theta identity over `ℂ`**: for `‖q‖ < 1`,
`Σ_{m≥0} (−1)^m q^{m(m+1)/2}/(−q; q)_m = Σ_{n≥0} q^{n(3n+1)/2}(1 − q^{2n+1})`, and the right
series converges. -/
theorem falseTheta_complex {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1))) ∧
    ∑' m : ℕ, (-1) ^ m * q ^ (m * (m + 1) / 2) / qPochhammer (-q) q m =
      ∑' n : ℕ, q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1)) := by
  have hR1 : ∀ n, falseThetaRt q 1 n = q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1)) := by
    intro n
    have h1 := negPoch_ne_zero hq n
    rw [falseThetaRt, falseThetaU, ftExp, show n * (3 * n + 1) = n * (n + 1) + n ^ 2 * 2 by ring,
      Nat.add_mul_div_right _ _ two_pos]
    simp only [one_pow, one_mul]
    field_simp
  have hD : ∀ z, falseThetaF q z - falseThetaR q z = 0 := by
    refine falseTheta_eq_zero_of_step hq (fun w ↦ ?_) (fun R hR ↦ ?_)
    · have h1 := falseThetaF_eq hq w
      have h2 := falseThetaR_fe hq w
      linear_combination h1 - h2
    · obtain ⟨K₁, hK₁⟩ := falseThetaR_lip hq R hR
      set E := Real.exp (R / (1 - ‖q‖))
      refine ⟨(∑' j : ℕ, E * ‖q‖ * ‖q‖ ^ j) + K₁, fun w hw ↦ ?_⟩
      have hgeo := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (E * ‖q‖)
      have hG : ‖falseThetaG q w‖ ≤ ∑' j : ℕ, E * ‖q‖ * ‖q‖ ^ j := by
        refine tsum_of_norm_bounded hgeo.hasSum fun j ↦ ?_
        refine (norm_falseThetaDualTerm_le hq w j).trans ?_
        rw [pow_succ, mul_comm (‖q‖ ^ j) ‖q‖, ← mul_assoc]
        gcongr
        have hr : 0 < 1 - ‖q‖ := by linarith
        refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hr.le)
        rw [norm_mul]
        calc ‖w‖ * ‖q‖ ≤ R * 1 := by gcongr
          _ = R := mul_one R
      rw [falseTheta_eq_dual hq w]
      calc ‖1 - w * falseThetaG q w - falseThetaR q w‖
          = ‖-(w * falseThetaG q w) - (falseThetaR q w - 1)‖ := by ring_nf
        _ ≤ ‖w * falseThetaG q w‖ + ‖falseThetaR q w - 1‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_neg]
        _ ≤ ‖w‖ * (∑' j : ℕ, E * ‖q‖ * ‖q‖ ^ j) + K₁ * ‖w‖ := by
            rw [norm_mul]; gcongr; exact hK₁ w hw
        _ = _ := by ring
  have h := hD 1
  rw [sub_eq_zero] at h
  refine ⟨(summable_falseThetaRt hq 1).congr hR1, ?_⟩
  have e1 : ∀ m, (-1 : ℂ) ^ m * q ^ (m * (m + 1) / 2) / qPochhammer (-q) q m =
      falseThetaTerm q 1 m := fun m ↦ by simp [falseThetaTerm]
  simp_rw [e1]
  rw [← tsum_congr hR1]
  exact h

end QSeries.Analytic
