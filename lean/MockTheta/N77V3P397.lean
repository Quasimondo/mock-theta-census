module

public import MockTheta.N77Q16Gev
public import MockTheta.N77M9T307P
public import MockTheta.N77M9T307F
public import MockTheta.N21Thm17
public import QSeries.Analytic.GevreyMul
import Mathlib.Tactic

/-!
# v283 Lemma P397: Gevrey-1 expansions of `M₁` and `M₀` on the `210°` sector

Notation of v276 and v283: `x = b² ∈ ℂ \ (−∞, 0]`, `t = −2πix` (`N62.n62_s_t x`), `q = e^{−t}`,
`P = N33.n33_P x = b^{−1}C₀e^{t/8}`, `J = N33.n33_FJ`, the cut-plane kernel integral (v30
Proposition E). The sector `S_D` of the text, `0 < |t| ≤ t₁`, `−162° ≤ arg t ≤ 48°`, is
`−72° ≤ arg x ≤ 138°` (`arg t = arg x − 90°`).

* `n77_v3_M1 x = 2iq^{11/60}PJ(1/b)`, `n77_v3_M0 x = 2iq^{29/60}PJ(b + 1/b)` on the cut plane;
* `n77_v3_blk_id`: `iPe^{−πia}J(a/b) = e^{t/8}∫_Γ H_a` on every admissible line (complex `a`);
* `n77_v3_G1_gev`: Theorem 307 (3) at `a = 1` (Patch D) for `iPe^{−πi}J(1/b)` on `S_D`;
* `n77_v3_G0_pt`, `n77_v3_rem`, `n77_v3_G0_gev`: the `e^w`-weighted analogue for
  `q·iPe^{−πi(1+x)}J((1 + x)/b)` (`H₁·e^{its}`, shift identity with `a = 1 + x`, `z = q`);
* `n77_v3_p397` (tagged): **Lemma P397**.
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Modular
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N43 MockTheta.N62
  MockTheta.N69

/-! ### The block identity -/

/-- `iPe^{−πia}J(a/b) = e^{t/8}∫_{Γ_δ} H_a` on every admissible line, `|x| ≤ ¼`, `a ∈ ℂ`. -/
lemma n77_v3_blk_id {x : ℂ} (hx : x ∈ slitPlane) (hx4 : ‖x‖ ≤ 1 / 4) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg x / 2|) (a : ℂ) :
    I * cexp (-(π * I * a)) * n33_P x * n33_FJ x (a / z9_b x) =
      cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_q16_Hc x a (r * n62_s_eg x δ) * n62_s_eg x δ := by
  have hN : n69_a_cond x δ 0 := by
    unfold n69_a_cond
    have h1 := neg_abs_le (arg x / 2)
    have h2 := le_abs_self (arg x / 2)
    have hc1 : 0 ≤ Real.cos (arg x / 2 + δ) :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
    have hc2 : 0 < Real.cos (arg x / 2 - δ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have := norm_nonneg (n62_s_t x)
    push_cast
    nlinarith [Real.pi_pos, mul_nonneg this hc1]
  have h := n77_q16_shift hx hx4 hδ hδ' hN a
  simpa only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add, n43_D,
    Finset.prod_empty, mul_one] using h

/-! ### `M₁`: Theorem 307 (3) at `a = 1` -/

/-- `iPe^{−πi}J(1/b)` on the cut plane. -/
def n77_v3_G1 (x : ℂ) : ℂ :=
  I * cexp (-(π * I * ((1 : ℝ) : ℂ))) * n33_P x * n33_FJ x (((1 : ℝ) : ℂ) / z9_b x)

lemma n77_v3_norm_x {x : ℂ} {T : ℝ} (ht : ‖n62_s_t x‖ ≤ T) (hT : T ≤ π / 2) : ‖x‖ ≤ 1 / 4 := by
  rw [n62_s_norm_t] at ht; nlinarith [Real.pi_pos]

/-- The good blocks of Patch D. -/
lemma n77_v3_okD : ∀ b ∈ n77_m9_blocksD, n77_m9_blkOK b := by decide

/-- A block of Patch D containing `x` and its contour data. -/
lemma n77_v3_blockD {x : ℂ} (hx : x ≠ 0) (h1 : n77_m9_deg (-72) ≤ arg x)
    (h2 : arg x ≤ n77_m9_deg 138) : ∃ g lo hi : ℤ, (g, lo, hi) ∈ n77_m9_blocksD ∧
      n77_m9_deg lo ≤ arg x - n77_m9_deg g ∧ arg x - n77_m9_deg g ≤ n77_m9_deg hi ∧
      x ∈ slitPlane ∧ 0 < n77_m9_deg g - arg x / 2 ∧
      n77_m9_deg g - arg x / 2 < π / 2 - |arg x / 2| ∧
      1 / 10 ≤ Real.cos (arg x / 2 - (n77_m9_deg g - arg x / 2)) := by
  obtain ⟨⟨g, lo, hi⟩, hb, hb1, hb2⟩ :=
    n77_m9_chain_closed n77_m9_blocksD (-72) 138 (by decide) (arg x) h1 h2
  exact ⟨g, lo, hi, hb, hb1, hb2, n77_m9_blk_contour (n77_v3_okD _ hb) hx hb1 hb2⟩

/-- **Theorem 307 (3) at `a = 1`** for `iPe^{−πi}J(1/b)` on `S_D`. -/
theorem n77_v3_G1_gev : ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ x : ℂ, x ≠ 0 →
    n77_m9_deg (-72) ≤ arg x → arg x ≤ n77_m9_deg 138 → ‖n62_s_t x‖ ≤ t₀ → ∀ K : ℕ,
      ‖n77_v3_G1 x - ∑ k ∈ Finset.range K, n77_m9_c k 1 * n62_s_t x ^ k‖ ≤
        A * K ! * (B * ‖n62_s_t x‖) ^ K := by
  obtain ⟨A, B, t₀, hA, hB, ht₀, h⟩ := n77_m9_thm307_threeD
  have hpi := Real.pi_pos
  refine ⟨A, B, min t₀ (π / 2), hA, hB, lt_min ht₀ (by positivity),
    fun x hx h1 h2 ht K ↦ ?_⟩
  obtain ⟨g, lo, hi, hb, hb1, hb2, hsl, hδ, hδ', -⟩ := n77_v3_blockD hx h1 h2
  have hx4 := n77_v3_norm_x ht (min_le_right _ _)
  have hid := n77_v3_blk_id hsl hx4 hδ hδ' ((1 : ℝ) : ℂ)
  have hT := h 1 ⟨by norm_num, le_rfl⟩ g lo hi hb x hx (ht.trans (min_le_left _ _)) hb1 hb2 K
  have h1' : cexp (2 * π * I * ((1 : ℝ) : ℂ)) = 1 := by
    rw [ofReal_one, mul_one]; exact Complex.exp_two_pi_mul_I
  rw [h1'] at hT
  simp only [n77_q16_Hc_real] at hid
  rw [n77_v3_G1, hid]
  exact hT

/-! ### `M₀`: the `e^w`-weighted shift identity at `a = 1 + x` -/

/-- The coefficients `−Σₙ [tᵏ]τ⁰ₙ(t)` (`τ⁰ₙ = qⁿ²/(2(−q; q)ₙ)`). -/
def n77_v3_a0 (k : ℕ) : ℂ := -∑' n : ℕ, n62_s_tk0 n k

lemma n77_v3_negpow (n : ℕ) : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by
  rw [← mul_pow]; norm_num

/-- **The Gevrey bound at a point** for `q·iPe^{−πi(1+x)}J((1 + x)/b)` from the remainder bound
on one admissible straight line. -/
theorem n77_v3_G0_pt {κ E : ℝ} (hκ : 0 < κ) (hE : 0 ≤ E) {x : ℂ} (hx : x ∈ slitPlane)
    (hx4 : ‖x‖ ≤ 1 / 4) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg x / 2|)
    (hα : 9 / 100 ≤ π * Real.cos (arg x / 2 - δ))
    (ht : ‖n62_s_t x‖ ≤ n77_m9_c1 (1 / 20) κ / 4)
    (hR : ‖∫ r : ℝ, n77_m9_H x 1 (r * n62_s_eg x δ) * cexp (I * n62_s_t x * (r * n62_s_eg x δ)) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) (n77_q13_N κ x) *
          n62_s_eg x δ‖ ≤
      E * Real.exp (-((Real.log 2 - n77_m9_L (1 / 20) * n77_m9_c1 (1 / 20) κ) *
        n77_q13_N κ x))) (K : ℕ) :
    ‖n77_q16_Gc 1 x - ∑ k ∈ Finset.range K, n77_v3_a0 k * n62_s_t x ^ k‖ ≤
      ((2 * E) * Real.exp 1 + 16 * (Real.exp (3 / 10) / 2)) * K ! *
        (10 / n77_m9_c1 (1 / 20) κ * ‖n62_s_t x‖) ^ K := by
  have hpi := Real.pi_pos
  obtain ⟨hc0, hc25, -, hν0, hν1⟩ := n77_m9_c1_props (d := 1 / 20) (by norm_num) (by norm_num) hκ
  set c₁ := n77_m9_c1 (1 / 20) κ
  have hxne : x ≠ 0 := slitPlane_ne_zero hx
  set N := n77_q13_N κ x with hNdef
  set T := ‖n62_s_t x‖ with hT
  have htn : T = 2 * π * ‖x‖ := n62_s_norm_t x
  have htp : 0 < T := by rw [htn]; have := norm_pos_iff.2 hxne; positivity
  have hN' : (N : ℝ) * T ≤ c₁ := by
    have := Nat.floor_le (a := c₁ / T) (by positivity)
    rwa [le_div_iff₀ htp] at this
  have hcond : n69_a_cond x δ N := by
    unfold n69_a_cond
    have hcg : Real.cos (arg x / 2 + δ) ≤ 1 := Real.cos_le_one _
    have hcg0 : 0 ≤ Real.cos (arg x / 2 + δ) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [neg_abs_le (arg x / 2)], by linarith [le_abs_self (arg x / 2)]⟩
    rcases le_or_gt ((N : ℝ) - 1 / 2) 0 with h0 | h0
    · have : ((N : ℝ) - 1 / 2) * T * Real.cos (arg x / 2 + δ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h0 htp.le) hcg0
      nlinarith
    · have h1 : ((N : ℝ) - 1 / 2) * T * Real.cos (arg x / 2 + δ) ≤ ((N : ℝ) - 1 / 2) * T :=
        mul_le_of_le_one_right (mul_nonneg h0.le htp.le) hcg
      nlinarith
  set a : ℂ := ((1 : ℝ) : ℂ) + x with ha
  have hS := n77_q16_shift hx hx4 hδ hδ' hcond a
  have hz : cexp (2 * π * I * a) = qOf x := by
    rw [ha, show 2 * π * I * (((1 : ℝ) : ℂ) + x) = 2 * π * I + 2 * π * I * x by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, qOf, one_mul]
  have hq0 : qOf x ≠ 0 := Complex.exp_ne_zero _
  set wt : ℕ → ℂ := fun n ↦ -(-1) ^ n with hwt
  -- the sum
  have hsum : qOf x * ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) *
      n43_tau n (n62_s_t x) =
        ∑ n ∈ Finset.range N, (-1) ^ n * (wt n * n43_tau0 n (n62_s_t x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hz, n77_q16_tau, inv_pow]
    have h1 := n77_v3_negpow n
    have h2 : qOf x * (qOf x ^ (n + 1))⁻¹ * qOf x ^ n = 1 := by
      rw [pow_succ]; field_simp
    simp only [hwt]
    linear_combination (-(n43_tau0 n (n62_s_t x))) * h2 + n43_tau0 n (n62_s_t x) * h1
  -- the remainder
  set R0 := ∫ r : ℝ, n77_m9_H x 1 (r * n62_s_eg x δ) * cexp (I * n62_s_t x * (r * n62_s_eg x δ)) *
    n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ with hR0
  have hint : ∫ r : ℝ, n77_q16_Hc x a (r * n62_s_eg x δ) *
      n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ =
      cexp (-(π * I * x)) * R0 := by
    rw [hR0, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only [ha]
    rw [n77_q16_Hc_shift]; ring
  have hF : n77_q16_Gc 1 x - ∑ n ∈ Finset.range N, (-1) ^ n * (wt n * n43_tau0 n (n62_s_t x)) =
      qOf x * (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
        (cexp (-(π * I * x)) * R0) := by
    rw [n77_q16_Gc, ← ha, hS, ← hint, mul_add, hsum]; ring
  -- the factor
  have hxT : ‖2 * π * I * x‖ = T := by
    rw [htn, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hpi.le, norm_I, mul_one]
  have hq1 : ‖qOf x‖ ≤ Real.exp T := by
    rw [qOf, ← hxT]; exact n77_q16_norm_exp _
  have hzi : ‖(cexp (2 * π * I * a))⁻¹‖ ≤ Real.exp T := by
    rw [hz, qOf, ← Complex.exp_neg]
    refine (n77_q16_norm_exp _).trans (le_of_eq ?_)
    rw [norm_neg, hxT]
  have h8 : ‖cexp (n62_s_t x / 8)‖ ≤ Real.exp (T / 8) := by
    refine (n77_q16_norm_exp _).trans (le_of_eq ?_)
    rw [norm_div, Complex.norm_ofNat]
  have h2 : ‖cexp (-(π * I * x))‖ ≤ Real.exp (T / 2) := by
    refine (n77_q16_norm_exp _).trans (le_of_eq ?_)
    rw [norm_neg, show π * I * x = (2 * π * I * x) / 2 by ring, norm_div, hxT, Complex.norm_ofNat]
  have hfac : ‖qOf x * (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
      cexp (-(π * I * x))‖ ≤ 2 := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow]
    have hp : ‖(cexp (2 * π * I * a))⁻¹‖ ^ N ≤ Real.exp T ^ N :=
      pow_le_pow_left₀ (norm_nonneg _) hzi N
    rw [← Real.exp_nat_mul] at hp
    calc _ ≤ Real.exp T * Real.exp (N * T) * Real.exp (T / 8) * Real.exp (T / 2) := by gcongr
      _ = Real.exp (T + N * T + T / 8 + T / 2) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (1 / 2) := by
          refine Real.exp_le_exp.2 ?_
          have : T ≤ 1 / 100 := by linarith
          nlinarith
      _ ≤ 2 := by
          have := Real.exp_one_lt_d9
          have h2' : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2)]
  have hF2 : ‖n77_q16_Gc 1 x - ∑ n ∈ Finset.range ⌊c₁ / T⌋₊,
      (-1) ^ n * (wt n * n43_tau0 n (n62_s_t x))‖ ≤
      (2 * E) * Real.exp (-((Real.log 2 - n77_m9_L (1 / 20) * c₁) * ⌊c₁ / T⌋₊)) := by
    change ‖n77_q16_Gc 1 x - ∑ n ∈ Finset.range N, (-1) ^ n * (wt n * n43_tau0 n (n62_s_t x))‖ ≤ _
    rw [hF, show qOf x * (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
      (cexp (-(π * I * x)) * R0) = (qOf x * (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
        cexp (-(π * I * x))) * R0 by ring, norm_mul]
    calc _ ≤ 2 * (E * Real.exp (-((Real.log 2 - n77_m9_L (1 / 20) * c₁) * N))) :=
          mul_le_mul hfac hR (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hw1 : ∀ n, ‖wt n‖ = 1 := fun n ↦ by simp [hwt]
  have hsum' : ∀ (n : ℕ) (t : ℂ), (n : ℝ) * ‖t‖ < 3 / 10 →
      HasSum (fun k ↦ (wt n * n62_s_tk0 n k) * t ^ k) (wt n * n43_tau0 n t) := fun n t ht ↦ by
    simpa [mul_assoc] using (n62_s_tau0_hasSum n t ht).mul_left (wt n)
  have hcf : ∀ n k, ‖wt n * n62_s_tk0 n k‖ ≤
      Real.exp (3 / 10) / 2 * n43_lam ^ n * (n / (3 / 10)) ^ k := fun n k ↦ by
    rw [norm_mul, hw1, one_mul]; exact n62_s_tk0_le n k
  have h := n77_m9_core_fact (τ := fun n t ↦ wt n * n43_tau0 n t) n62_s_M_nonneg
    n62_s_lam_nonneg n62_s_lam_le hsum' hcf hc0 hc25 hν0 hν1 (2 * E)
    (by positivity) (n62_s_t x) _ (n62_s_t_ne hxne) ht hF2 K
  have hc : ∀ k, (∑' n, (-1) ^ n * (wt n * n62_s_tk0 n k)) = n77_v3_a0 k := fun k ↦ by
    rw [n77_v3_a0, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    simp only [hwt]
    linear_combination (-(n62_s_tk0 n k)) * n77_v3_negpow n
  simp_rw [hc] at h
  exact h

/-- **The `e^w`-weighted analogue of Theorem 307 (3)** on `S_D`: the remainder on the Patch D
blocks (`|H₁·e^{its}| ≤ C_U e^{−0.06|s|}` for `|t| ≤ 0.06`) and the shift identity at
`a = 1 + x`. -/
theorem n77_v3_G0_gev : ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ x : ℂ, x ≠ 0 →
    n77_m9_deg (-72) ≤ arg x → arg x ≤ n77_m9_deg 138 → ‖n62_s_t x‖ ≤ t₀ → ∀ K : ℕ,
      ‖n77_q16_Gc 1 x - ∑ k ∈ Finset.range K, n77_v3_a0 k * n62_s_t x ^ k‖ ≤
        A * K ! * (B * ‖n62_s_t x‖) ^ K := by
  have hpi := Real.pi_pos
  obtain ⟨C, x0, hC, hx0, hU⟩ := n77_m9_lemP377_threeD
  have hκ : (0 : ℝ) < 3 / 50 := by norm_num
  obtain ⟨hc0, hc25, hLc, -, -⟩ := n77_m9_c1_props (d := 1 / 20) (by norm_num) (by norm_num) hκ
  set c₁ := n77_m9_c1 (1 / 20) (3 / 50)
  set E := 4 * C / (3 / 50)
  have hE : 0 ≤ E := by positivity
  refine ⟨(2 * E) * Real.exp 1 + 16 * (Real.exp (3 / 10) / 2), 10 / c₁,
    min (c₁ / 4) (2 * π * x0), by positivity, by positivity, lt_min (by positivity) (by positivity),
    fun x hx h1 h2 ht K ↦ ?_⟩
  have ht1 : ‖n62_s_t x‖ ≤ c₁ / 4 := ht.trans (min_le_left _ _)
  have ht2 : ‖n62_s_t x‖ ≤ 1 / 100 := by linarith
  obtain ⟨g, lo, hi, hb, hb1, hb2, hsl, hδ, hδ', hα⟩ := n77_v3_blockD hx h1 h2
  have hx4 := n77_v3_norm_x ht2 (by linarith [Real.pi_gt_three])
  have hxs : ‖x‖ ≤ x0 := by
    have := ht.trans (min_le_right _ _)
    rw [n62_s_norm_t] at this
    nlinarith
  set δ := n77_m9_deg g - arg x / 2
  have hH : ∀ r : ℝ, ‖n77_m9_H x 1 (r * n62_s_eg x δ) *
      cexp (I * n62_s_t x * (r * n62_s_eg x δ))‖ ≤ C * Real.exp (-(3 / 50 * |r|)) := fun r ↦ by
    have hb' := hU 1 (by norm_num) le_rfl g lo hi hb x hx hxs hb1 hb2 r
    have he : ‖cexp (I * n62_s_t x * (r * n62_s_eg x δ))‖ ≤ Real.exp (3 / 50 * |r|) := by
      refine (n77_q16_norm_exp _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, n77_m9_norm_eg, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      have := abs_nonneg r
      nlinarith
    rw [norm_mul]
    calc _ ≤ C * Real.exp (-(120 / 1000 * |r|)) * Real.exp (3 / 50 * |r|) :=
          mul_le_mul hb' he (norm_nonneg _) (by positivity)
      _ = C * Real.exp (-(3 / 50 * |r|)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hN : (n77_q13_N (3 / 50) x : ℝ) * ‖n62_s_t x‖ ≤ c₁ := by
    have htp : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx)
    have := Nat.floor_le (a := c₁ / ‖n62_s_t x‖) (by positivity)
    rwa [le_div_iff₀ htp] at this
  have hα' : 1 / 20 ≤ π * |Real.cos (arg x / 2 - δ)| - c₁ := by
    rw [abs_of_pos (by linarith)]
    nlinarith [Real.pi_gt_three]
  have hrem := n77_m9_rem hx (H := fun s ↦ n77_m9_H x 1 s * cexp (I * n62_s_t x * s)) hκ hH
    (d := 1 / 20) (by norm_num) (by norm_num) hc0.le hLc hN hα'
  exact n77_v3_G0_pt hκ hE hsl hx4 hδ hδ' (by nlinarith [Real.pi_gt_three]) ht1 hrem K

/-! ### `M₁`, `M₀` on the cut plane and Lemma P397 -/

/-- `M₁ = 2iq^{11/60}PJ(1/b)` with the cut-plane `J` (v30 Proposition E). -/
def n77_v3_M1 (x : ℂ) : ℂ := 2 * I * qOf (11 * x / 60) * n33_P x * n33_FJ x (1 / z9_b x)

/-- `M₀ = 2iq^{29/60}PJ(b + 1/b)` with the cut-plane `J` (v30 Proposition E). -/
def n77_v3_M0 (x : ℂ) : ℂ :=
  2 * I * qOf (29 * x / 60) * n33_P x * n33_FJ x (z9_b x + 1 / z9_b x)

lemma n77_v3_M1_diff : DifferentiableOn ℂ n77_v3_M1 slitPlane := by
  intro x hx
  have hb := n33_differentiableAt_b hx
  have hb0 : z9_b x ≠ 0 := MockTheta.Z7.z7_sqrt_ne (slitPlane_ne_zero hx)
  have hu : DifferentiableAt ℂ (fun s ↦ 1 / z9_b s) x := (differentiableAt_const _).div hb hb0
  have hJ := (n77_q16_FIJ_diff hx hu).2
  have hq : DifferentiableAt ℂ (fun s : ℂ ↦ qOf (11 * s / 60)) x := by unfold qOf; fun_prop
  exact (show DifferentiableAt ℂ n77_v3_M1 x from
    ((hq.const_mul (2 * I)).mul (n33_differentiableAt_P hx)).mul hJ).differentiableWithinAt

lemma n77_v3_M0_diff : DifferentiableOn ℂ n77_v3_M0 slitPlane := by
  intro x hx
  have hb := n33_differentiableAt_b hx
  have hb0 : z9_b x ≠ 0 := MockTheta.Z7.z7_sqrt_ne (slitPlane_ne_zero hx)
  have hu : DifferentiableAt ℂ (fun s ↦ z9_b s + 1 / z9_b s) x :=
    hb.add ((differentiableAt_const _).div hb hb0)
  have hJ := (n77_q16_FIJ_diff hx hu).2
  have hq : DifferentiableAt ℂ (fun s : ℂ ↦ qOf (29 * s / 60)) x := by unfold qOf; fun_prop
  exact (show DifferentiableAt ℂ n77_v3_M0 x from
    ((hq.const_mul (2 * I)).mul (n33_differentiableAt_P hx)).mul hJ).differentiableWithinAt

/-- Above the axis `M₁`, `M₀` are the kernel integrals of v24 Theorem 16 (`N21.n21_M`). -/
lemma n77_v3_M_upper {x : ℂ} (hx : 0 < x.im) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b x)) : n77_v3_M1 x = n21_M x δ 0 ∧ n77_v3_M0 x = n21_M x δ 1 := by
  have hP : n33_P x = n21_P x := (n21_m_P hx).symm
  constructor <;> simp only [n77_v3_M1, n77_v3_M0, n21_M, Matrix.cons_val_zero,
    Matrix.cons_val_one, hP, (n33_upper_eq hx hδ hδ' _).2]

lemma n77_v3_M1_eq (x : ℂ) :
    n77_v3_M1 x = -2 * (cexp ((-11 / 60 : ℂ) * n62_s_t x) * n77_v3_G1 x) := by
  have e1 : cexp (-(π * I * ((1 : ℝ) : ℂ))) = -1 := by
    rw [ofReal_one, mul_one, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have e2 : cexp ((-11 / 60 : ℂ) * n62_s_t x) = qOf (11 * x / 60) := by
    unfold qOf n62_s_t; congr 1; ring
  rw [n77_v3_M1, n77_v3_G1, e1, e2, ofReal_one]; ring

lemma n77_v3_M0_eq {x : ℂ} (hx : x ≠ 0) :
    n77_v3_M0 x = -2 * (cexp ((1 / 60 : ℂ) * n62_s_t x) * n77_q16_Gc 1 x) := by
  have e1 : cexp (-(π * I * (((1 : ℝ) : ℂ) + x))) = -cexp (-(π * I * x)) := by
    rw [show -(π * I * (((1 : ℝ) : ℂ) + x)) = -(π * I) + -(π * I * x) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg (π * I), Complex.exp_pi_mul_I]; ring
  have e2 : cexp ((1 / 60 : ℂ) * n62_s_t x) * qOf x * cexp (-(π * I * x)) = qOf (29 * x / 60) := by
    unfold qOf n62_s_t; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have e3 : (((1 : ℝ) : ℂ) + x) / z9_b x = z9_b x + 1 / z9_b x := by
    rw [n77_q16_ab hx 1]; push_cast; ring
  rw [n77_v3_M0, n77_q16_Gc, e1, e3, ← e2]; ring

/-- The coefficients `μ₁,ₖ` of `M₁`: `−2e^{−11t/60}·Σ c_k(1)tᵏ`. -/
def n77_v3_mu1 (k : ℕ) : ℂ := -2 * gevreyExpMul (-11 / 60) (fun k ↦ n77_m9_c k 1) k

/-- The coefficients `μ₀,ₖ` of `M₀`: `2e^{t/60}·Σₙ τ⁰ₙ(t) = e^{t/60}Σₙ qⁿ²/(−q; q)ₙ` termwise. -/
def n77_v3_mu0 (k : ℕ) : ℂ := -2 * gevreyExpMul (1 / 60) n77_v3_a0 k

/-- From a Gevrey-1 bound for `G` on `S_D` to one for `−2e^{βt}G`, `|β| ≤ 1`. -/
lemma n77_v3_gev_mul {G : ℂ → ℂ} {a : ℕ → ℂ} {β : ℂ} (hβ : ‖β‖ ≤ 1)
    (h : ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ x : ℂ, x ≠ 0 →
      n77_m9_deg (-72) ≤ arg x → arg x ≤ n77_m9_deg 138 → ‖n62_s_t x‖ ≤ t₀ → ∀ K : ℕ,
        ‖G x - ∑ k ∈ Finset.range K, a k * n62_s_t x ^ k‖ ≤ A * K ! * (B * ‖n62_s_t x‖) ^ K) :
    ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ x : ℂ, x ≠ 0 →
      n77_m9_deg (-72) ≤ arg x → arg x ≤ n77_m9_deg 138 → ‖n62_s_t x‖ ≤ t₀ → ∀ K : ℕ,
        ‖-2 * (cexp (β * n62_s_t x) * G x) -
          ∑ k ∈ Finset.range K, -2 * gevreyExpMul β a k * n62_s_t x ^ k‖ ≤
            A * K ! * (B * ‖n62_s_t x‖) ^ K := by
  have hpi := Real.pi_pos
  obtain ⟨A, B, t₀, hA, hB, ht₀, h⟩ := h
  set t₁ := min t₀ 1
  have ht₁ : 0 < t₁ := lt_min ht₀ one_pos
  have hdeg1 : n77_m9_deg (-72) ≤ 0 := by unfold n77_m9_deg; push_cast; linarith
  have hdeg2 : 0 ≤ n77_m9_deg 138 := by unfold n77_m9_deg; positivity
  have hcoef : ∀ k, ‖a k‖ ≤ 2 * A * k ! * B ^ k := gevrey_coeff_le hA.le hB ht₀
    fun r hr hrt ↦ by
      have hx : ((r / (2 * π) : ℝ) : ℂ) ≠ 0 := by
        rw [ofReal_ne_zero]; positivity
      have hn : ‖n62_s_t ((r / (2 * π) : ℝ) : ℂ)‖ = r := by
        rw [n62_s_norm_t, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        field_simp
      have harg : arg ((r / (2 * π) : ℝ) : ℂ) = 0 := Complex.arg_ofReal_of_nonneg (by positivity)
      exact ⟨_, _, hn, h _ hx (by rw [harg]; exact hdeg1) (by rw [harg]; exact hdeg2)
        (by rw [hn]; exact hrt)⟩
  refine ⟨2 * (Real.exp 1 * (A + 2 * A)), 2 * max B ‖β‖, t₁, by positivity,
    by positivity, ht₁, fun x hx h1 h2 ht K ↦ ?_⟩
  have hb := gevrey_exp_mul (β := β) hA.le (by positivity : (0 : ℝ) ≤ 2 * A) hB.le
    (h x hx h1 h2 (ht.trans (min_le_left _ _))) hcoef K
  have hT1 : ‖n62_s_t x‖ ≤ 1 := ht.trans (min_le_right _ _)
  have he : Real.exp (‖β‖ * ‖n62_s_t x‖) ≤ Real.exp 1 :=
    Real.exp_le_exp.2 (by nlinarith [norm_nonneg β, norm_nonneg (n62_s_t x)])
  have e : -2 * (cexp (β * n62_s_t x) * G x) -
      ∑ k ∈ Finset.range K, -2 * gevreyExpMul β a k * n62_s_t x ^ k =
      -2 * (cexp (β * n62_s_t x) * G x -
        ∑ k ∈ Finset.range K, gevreyExpMul β a k * n62_s_t x ^ k) := by
    rw [mul_sub, Finset.mul_sum]; simp only [mul_assoc]
  rw [e, norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num]
  calc 2 * ‖cexp (β * n62_s_t x) * G x -
        ∑ k ∈ Finset.range K, gevreyExpMul β a k * n62_s_t x ^ k‖
      ≤ 2 * (Real.exp (‖β‖ * ‖n62_s_t x‖) * (A + 2 * A) * K ! *
          (2 * max B ‖β‖ * ‖n62_s_t x‖) ^ K) := by gcongr
    _ ≤ 2 * (Real.exp 1 * (A + 2 * A) * K ! * (2 * max B ‖β‖ * ‖n62_s_t x‖) ^ K) := by
        gcongr
    _ = _ := by ring

/-- **v283 Lemma P397**: `M₁(t) = 2iq^{11/60}PJ(1/b)` and `M₀(t) = 2iq^{29/60}PJ(b + 1/b)` are
holomorphic on `S_D`, agree with the v24 kernel integrals above the axis, and for some `A, B, t₁`
and all `t ∈ S_D` (`0 < |t| ≤ t₁`, `−162° ≤ arg t ≤ 48°`, i.e. `−72° ≤ arg x ≤ 138°`) and `K ≥ 0`,
`|M_j(t) − Σ_{k<K} μ_{j,k}tᵏ| ≤ A·K!·(B|t|)ᴷ`.

Scope: `M_j` are defined with the cut-plane `J` (`N33.n33_FJ`, v30 Proposition E), so they are
holomorphic on the whole `x`-cut plane and the continuation is this function; `S_D` is written in
`x = it/(2π)`. The coefficients are `μ₁,ₖ = −2Σ_j (−11/60)ʲ/j!·c_{k−j}(1)` as in the text and
`μ₀,ₖ` those of `2e^{t/60}Σₙ τ⁰ₙ(t)`, `τ⁰ₙ = qⁿ²/(2(−q; q)ₙ)` (the text's normalisation of the
residues differs by the factor `e^{t/2}`); the `M₀` estimate uses the remainder on the two
Patch D lines with `|t| ≤ 0.06` (decay `0.06` instead of the text's `0.09`).
[formalises: v283 Lemma P397] -/
theorem n77_v3_p397 :
    (DifferentiableOn ℂ n77_v3_M1 slitPlane ∧ DifferentiableOn ℂ n77_v3_M0 slitPlane) ∧
    (∀ x : ℂ, 0 < x.im → ∀ δ : ℝ, 0 < δ → δ < π / 2 - arg (z9_b x) →
      n77_v3_M1 x = n21_M x δ 0 ∧ n77_v3_M0 x = n21_M x δ 1) ∧
    ∃ A B t₁ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₁ ∧ ∀ x : ℂ, x ≠ 0 → n77_m9_deg (-72) ≤ arg x →
      arg x ≤ n77_m9_deg 138 → ‖n62_s_t x‖ ≤ t₁ → ∀ K : ℕ,
        ‖n77_v3_M1 x - ∑ k ∈ Finset.range K, n77_v3_mu1 k * n62_s_t x ^ k‖ ≤
          A * K ! * (B * ‖n62_s_t x‖) ^ K ∧
        ‖n77_v3_M0 x - ∑ k ∈ Finset.range K, n77_v3_mu0 k * n62_s_t x ^ k‖ ≤
          A * K ! * (B * ‖n62_s_t x‖) ^ K := by
  refine ⟨⟨n77_v3_M1_diff, n77_v3_M0_diff⟩, fun x hx δ hδ hδ' ↦ n77_v3_M_upper hx hδ hδ', ?_⟩
  obtain ⟨A1, B1, t1, hA1, hB1, ht1, h1⟩ :=
    n77_v3_gev_mul (β := -11 / 60) (by norm_num) n77_v3_G1_gev
  obtain ⟨A0, B0, t0, hA0, hB0, ht0, h0⟩ :=
    n77_v3_gev_mul (β := 1 / 60) (by norm_num) n77_v3_G0_gev
  refine ⟨max A1 A0, max B1 B0, min t1 t0, lt_max_of_lt_left hA1, lt_max_of_lt_left hB1,
    lt_min ht1 ht0, fun x hx ha1 ha2 ht K ↦ ⟨?_, ?_⟩⟩
  · rw [n77_v3_M1_eq]
    refine (h1 x hx ha1 ha2 (ht.trans (min_le_left _ _)) K).trans ?_
    gcongr <;> simp
  · rw [n77_v3_M0_eq hx]
    refine (h0 x hx ha1 ha2 (ht.trans (min_le_right _ _)) K).trans ?_
    gcongr <;> simp

end MockTheta.N77
