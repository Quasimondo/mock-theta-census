module

public import MockTheta.N77IM42E
public import MockTheta.N74AObs
public import MockTheta.N55DP162
public import QSeries.Analytic.EulerExpansion
import Mathlib.Tactic

/-!
# v164 Observation M42: d259 at `q = −e^{−t}`

With `q = −e^{−t}`, `σ = G(q) = Σ q^{m(m+1)/2}/(−q)_m`, `Q_n = Σ_{k<n} (−1)^k (q; q)_k` and
`X = d259 = 𝔉_B(1, 0)`:

* Theorem 154 of v163 for complex `q` (`n77_ii_T154`): `X = (q; q²)_∞σ − 2·Rem` with
  `Rem = Σ_{n≥1} (−1)^n q^{n²}Q_n/(q²; q²)_n`, from `G(q^{n+1})(q; q)_n = (−1)^n(σ − 2Q_n)`
  (the functional equation of `G`) and Euler's `Σ (−1)^n q^{n²}/(q²; q²)_n = (q; q²)_∞`;
* (a) `σ → −2` (`τ^{(1)}(q) = σ + 2`, Lemma P162 (c) of v168), and
  `t·log|(q; q²)_∞σ| → π²/24`, where `(q; q²)_∞ = Π_k (1 + e^{−(2k+1)t})` is compared with
  `∫₀^∞ log(1 + e^{−s}) ds = −Li₂(−1) = π²/12`;
* (b) `2·Rem/((q; q²)_∞σ) → 1`, since `X` is smaller by the factor `e^{−π²/(40t)}`;
* (c), (d) `|X|` and `|f₀|` lie between constant multiples of `t^{−1/2}e^{π²/(60t)}` (from
  `X/f₀ → 3 + √5`, `f₀/E → Λ₀ ≠ 0` and `N77IM42E`), and `X` is real and negative for small `t`.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N77

open MockTheta.N55 MockTheta.N57 MockTheta.N74 MockTheta.RK MockTheta.V189

/-- `q = −e^{−t}`, written as in `n74_a_FB`. -/
abbrev n77_ii_q (t : ℝ) : ℂ := (-1) * cexp (-(t : ℂ))

/-- `σ = G(q)`. -/
def n77_ii_sigma (t : ℝ) : ℂ := n55d_G (n77_ii_q t) (n77_ii_q t)

/-- `(q; q²)_∞`. -/
def n77_ii_P (t : ℝ) : ℂ := qPochhammerInf (n77_ii_q t) (n77_ii_q t ^ 2)

/-- `Q_n = Σ_{k<n} (−1)^k (q; q)_k`. -/
def n77_ii_Q (q : ℂ) (n : ℕ) : ℂ := ∑ k ∈ range n, (-1) ^ k * qPochhammer q q k

/-- `Rem = Σ_{n≥1} (−1)^n q^{n²}Q_n/(q²; q²)_n` (the term `n = 0` is `0`). -/
def n77_ii_Rem (t : ℝ) : ℂ := ∑' n : ℕ, (-1) ^ n * n77_ii_q t ^ (n ^ 2) * n77_ii_Q (n77_ii_q t) n /
  qPochhammer (n77_ii_q t ^ 2) (n77_ii_q t ^ 2) n

lemma n77_ii_q_eq (t : ℝ) : n77_ii_q t = ((-Real.exp (-t) : ℝ) : ℂ) := n74_a_q_neg_one t

lemma n77_ii_norm_q (t : ℝ) : ‖n77_ii_q t‖ = Real.exp (-t) := by
  rw [n77_ii_q_eq, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]

lemma n77_ii_norm_q_lt {t : ℝ} (ht : 0 < t) : ‖n77_ii_q t‖ < 1 := by
  rw [n77_ii_norm_q]; exact n57b_exp_neg_lt_one ht

/-! ### Theorem 154 for `d = 1`, `e = 0` at complex `q` -/

lemma n77_ii_G_pow {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    n55d_G q (q ^ (n + 1)) * qPochhammer q q n = (-1) ^ n * (n55d_G q q - 2 * n77_ii_Q q n) := by
  induction n with
  | zero => simp [n77_ii_Q, qPochhammer]
  | succ n ih =>
    have hf := n55d_G_feq hq (q ^ (n + 1))
    rw [show q ^ (n + 1) * q = q ^ (n + 1 + 1) by ring] at hf
    have hs : qPochhammer q q (n + 1) = qPochhammer q q n * (1 - q ^ (n + 1)) := by
      rw [qPochhammer, prod_range_succ, ← qPochhammer]; ring
    have hQ : n77_ii_Q q (n + 1) = n77_ii_Q q n + (-1) ^ n * qPochhammer q q n := by
      rw [n77_ii_Q, sum_range_succ, ← n77_ii_Q]
    have hsq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hs, hQ]
    linear_combination qPochhammer q q n * hf - ih - 2 * qPochhammer q q n * hsq

lemma n77_ii_poch_sq (q : ℂ) (n : ℕ) :
    qPochhammer (-q) q n * qPochhammer q q n = qPochhammer (q ^ 2) (q ^ 2) n := by
  unfold qPochhammer
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  ring

lemma n77_ii_eulerCoeff (q : ℂ) (k : ℕ) :
    eulerCoeff (q ^ 2) k * q ^ k = (-1) ^ k * q ^ (k ^ 2) / qPochhammer (q ^ 2) (q ^ 2) k := by
  have h : 2 * k.choose 2 + k = k ^ 2 := by
    rw [Nat.choose_two_right]
    have := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self k)
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel] at this ⊢; nlinarith
  rw [eulerCoeff, ← pow_mul, ← h, pow_add]
  ring

lemma n77_ii_hasSum_euler {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (-1) ^ k * q ^ (k ^ 2) / qPochhammer (q ^ 2) (q ^ 2) k)
      (qPochhammerInf q (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have := hasSum_qPochhammerInf_euler (pow_ne_zero 2 hq0) hq2 q
  simp_rw [n77_ii_eulerCoeff] at this
  exact this

lemma n77_ii_summable_Rem {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦
      (-1) ^ n * q ^ (n ^ 2) * n77_ii_Q q n / qPochhammer (q ^ 2) (q ^ 2) n) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  set K := Real.exp (‖q‖ / (1 - ‖q‖))
  set c := qPochhammerInf ‖q ^ 2‖ ‖q ^ 2‖
  have hc : 0 < c := qPochhammerInf_norm_pos hq2
  have hQ : ∀ n, ‖n77_ii_Q q n‖ ≤ n * K := by
    intro n
    rw [n77_ii_Q]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ range n, ‖(-1 : ℂ) ^ k * qPochhammer q q k‖ ≤ ∑ k ∈ range n, K :=
          sum_le_sum fun k _ ↦ by
            rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            exact norm_qPochhammer_le q hq k
      _ = n * K := by rw [sum_const, card_range, nsmul_eq_mul]
  have hb : ∀ n : ℕ, ‖(-1) ^ n * q ^ (n ^ 2) * n77_ii_Q q n / qPochhammer (q ^ 2) (q ^ 2) n‖ ≤
      K / c * ((n : ℝ) ^ 1 * ‖q‖ ^ n) := by
    intro n
    have hp := qPochhammerInf_norm_le_norm_qPochhammer hq2 n
    have hpos : 0 < ‖qPochhammer (q ^ 2) (q ^ 2) n‖ := lt_of_lt_of_le hc hp
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      div_le_iff₀ hpos]
    have h1 : ‖q‖ ^ (n ^ 2) ≤ ‖q‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    have hK : 0 ≤ K := (Real.exp_pos _).le
    calc ‖q‖ ^ (n ^ 2) * ‖n77_ii_Q q n‖ ≤ ‖q‖ ^ n * (n * K) :=
          mul_le_mul h1 (hQ n) (norm_nonneg _) (by positivity)
      _ = K / c * ((n : ℝ) ^ 1 * ‖q‖ ^ n) * c := by field_simp
      _ ≤ K / c * ((n : ℝ) ^ 1 * ‖q‖ ^ n) * ‖qPochhammer (q ^ 2) (q ^ 2) n‖ := by gcongr
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ 1 * ‖q‖ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg (norm_nonneg q)])
  exact Summable.of_norm_bounded (hs.mul_left _) hb

lemma n77_ii_term {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    q ^ (n ^ 2) / qPochhammer (-q) q n * n55d_G q (q ^ (n + 1)) =
      (-1) ^ n * q ^ (n ^ 2) / qPochhammer (q ^ 2) (q ^ 2) n * n55d_G q q -
        2 * ((-1) ^ n * q ^ (n ^ 2) * n77_ii_Q q n / qPochhammer (q ^ 2) (q ^ 2) n) := by
  have hG := n77_ii_G_pow hq n
  have h1 := qPochhammer_self_ne_zero hq n
  have h2 := n55d_negPoch_ne hq n
  have hG' : n55d_G q (q ^ (n + 1)) = (-1) ^ n * (n55d_G q q - 2 * n77_ii_Q q n) /
      qPochhammer q q n := eq_div_of_mul_eq h1 hG
  rw [hG', ← n77_ii_poch_sq]
  field_simp

/-- **Theorem 154** of v163 at complex `q = −e^{−t}`, `d = 1`, `e = 0`:
`d259 = (q; q²)_∞σ − 2·Rem`. -/
theorem n77_ii_T154 {t : ℝ} (ht : 0 < t) :
    n74_a_FB (-1) t 1 0 = n77_ii_P t * n77_ii_sigma t - 2 * n77_ii_Rem t := by
  set q := n77_ii_q t
  have hq := n77_ii_norm_q_lt ht
  have hq0 : q ≠ 0 := by simp [q]
  have hE := n77_ii_hasSum_euler hq0 hq
  have hR := n77_ii_summable_Rem hq
  have hterm : ∀ n : ℕ, n74_a_T (-1) t 0 n * n55d_G q (q ^ (1 + n)) =
      (-1) ^ n * q ^ (n ^ 2) / qPochhammer (q ^ 2) (q ^ 2) n * n77_ii_sigma t -
        2 * ((-1) ^ n * q ^ (n ^ 2) * n77_ii_Q q n / qPochhammer (q ^ 2) (q ^ 2) n) := by
    intro n
    rw [n74_a_T, show (n : ℤ) ^ 2 + 0 * n = ((n ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      add_comm 1 n]
    exact n77_ii_term hq n
  rw [n74_a_FB]
  simp only [show (-1 : ℂ) * cexp (-(t : ℂ)) = q from rfl] at *
  rw [tsum_congr hterm, (hE.summable.mul_right _).tsum_sub (hR.mul_left 2), tsum_mul_right,
    tsum_mul_left, hE.tsum_eq]
  rfl

/-! ### (a): `σ → −2` -/

lemma n77_ii_PJ_one {q : ℂ} (hq0 : q ≠ 0) : rk_PJ q 1 q = -2 := by
  simp [rk_PJ, qPochhammer, hq0]

lemma n77_ii_inv_exp_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * Real.exp (-c / t)) (𝓝[>] 0) (𝓝 0) := by
  have hb : ∀ t : ℝ, 0 < t → t⁻¹ * Real.exp (-c / t) ≤ 2 / c ^ 2 * t := by
    intro t ht
    have := n74_a_exp_neg_div_le_pow hc ht 2
    norm_num at this
    calc t⁻¹ * Real.exp (-c / t) ≤ t⁻¹ * (2 / c ^ 2 * t ^ 2) := by gcongr
      _ = 2 / c ^ 2 * t := by field_simp
  have hlim : Tendsto (fun t : ℝ ↦ 2 / c ^ 2 * t) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ ↦ 2 / c ^ 2 * t) (𝓝 0) (𝓝 (2 / c ^ 2 * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this; exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (inv_nonneg.2 (le_of_lt ht)) (Real.exp_pos _).le
  · filter_upwards [self_mem_nhdsWithin] with t ht using hb t ht

theorem n77_ii_sigma_tendsto : Tendsto n77_ii_sigma (𝓝[>] 0) (𝓝 (-2)) := by
  obtain ⟨C₁, C₂, c, t₀, hc, ht₀, h⟩ := n55d_P162_c n74_a_neg_one_prim one_pos 1
    (δ := 1 / 2) (by norm_num) (by norm_num)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun t : ℝ ↦ C₁ * (1 - Real.exp (-t)) + C₂ * (t⁻¹ * Real.exp (-c / t)))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ C₁ * (1 - Real.exp (-t))) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ C₁ * (1 - Real.exp (-t))) := by fun_prop
      have := hcont.tendsto 0
      simp only [neg_zero, Real.exp_zero, sub_self, mul_zero] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    simpa using h1.add ((n77_ii_inv_exp_tendsto hc).const_mul C₂)
  refine squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg _) ?_ hg
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min t₀ (1 / 2) by positivity)] with t ht
  have ht0 : 0 < t := ht.1
  have htt : t ≤ t₀ := ht.2.le.trans (min_le_left _ _)
  have ht2 : t ≤ 1 / 2 := ht.2.le.trans (min_le_right _ _)
  set q := n77_ii_q t
  have hq0 : q ≠ 0 := by simp [q]
  have hz : ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ q ^ (2 * 1) = y := by
    refine ⟨Real.exp (-t) ^ 2, by positivity, ?_, ?_⟩
    · have := (n57b_exp_neg_lt_one ht0).le
      nlinarith [Real.exp_pos (-t)]
    · rw [show q = ((-Real.exp (-t) : ℝ) : ℂ) from n77_ii_q_eq t]; push_cast; ring
  have hδ : 1 / 2 ≤ ‖q‖ := by
    rw [n77_ii_norm_q]; linarith [Real.add_one_le_exp (-t)]
  have hb := h t ht0 htt q hz hδ
  have htau : n55d_tau q 1 q = n77_ii_sigma t - -2 := by
    rw [n55d_tau, n77_ii_PJ_one hq0]; rfl
  have hp : ‖qPochhammer (-q) q 1‖ = 1 - Real.exp (-t) := by
    rw [show q = ((-Real.exp (-t) : ℝ) : ℂ) from n77_ii_q_eq t]
    simp only [qPochhammer, range_one, prod_singleton, pow_zero, mul_one]
    rw [show (1 : ℂ) - -((-Real.exp (-t) : ℝ) : ℂ) = ((1 - Real.exp (-t) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (n77_ii_one_sub_exp_pos ht0)]
  rw [htau, hp] at hb
  convert hb using 2; ring

/-! ### (a): the product `(q; q²)_∞` -/

/-- The real partial products `Π_{k<K} (1 + e^{−(2k+1)t})`. -/
def n77_ii_pK (t : ℝ) (K : ℕ) : ℝ := qPochhammer (-Real.exp (-t)) (Real.exp (-t) ^ 2) K

/-- `(q; q²)_∞` as a real number. -/
def n77_ii_PR (t : ℝ) : ℝ := qPochhammerInf (-Real.exp (-t)) (Real.exp (-t) ^ 2)

lemma n77_ii_pK_factor (t : ℝ) (i : ℕ) :
    1 - -Real.exp (-t) * (Real.exp (-t) ^ 2) ^ i = 1 + Real.exp (-((2 * i + 1 : ℕ) * t)) := by
  rw [← pow_mul, ← Real.exp_nat_mul, neg_mul, sub_neg_eq_add, ← Real.exp_add]; push_cast; ring_nf

lemma n77_ii_log_pK {t : ℝ} (K : ℕ) :
    Real.log (n77_ii_pK t K) = ∑ i ∈ range K, n57b_g ((2 * i + 1 : ℕ) * t) := by
  rw [n77_ii_pK, qPochhammer, Real.log_prod]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [n77_ii_pK_factor, n57b_g]
  · intro i _
    rw [n77_ii_pK_factor]; positivity

lemma n77_ii_pK_pos (t : ℝ) (K : ℕ) : 0 < n77_ii_pK t K := by
  rw [n77_ii_pK, qPochhammer]
  exact prod_pos fun i _ ↦ by rw [n77_ii_pK_factor]; positivity

lemma n77_ii_Fg_tendsto : Tendsto n57b_Fg atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ ↦ -Real.exp (-s)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  have h2 : ContinuousAt Li2R 0 :=
    continuousOn_Li2R.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have := h2.tendsto.comp h1
  rw [Li2R_zero] at this
  exact this

lemma n77_ii_Fg_nonpos {s : ℝ} (hs : 0 ≤ s) : n57b_Fg s ≤ 0 := by
  refine ge_of_tendsto n77_ii_Fg_tendsto ?_
  filter_upwards [eventually_ge_atTop s] with S hS using n57b_Fg_mono hs hS

lemma n77_ii_Fg_zero : n57b_Fg 0 = -(Real.pi ^ 2 / 12) := by
  have h := Li2R_dup (x := 1) (by norm_num)
  rw [Li2R_one, one_pow, Li2R_one] at h
  simp only [n57b_Fg, neg_zero, Real.exp_zero]
  linarith

lemma n77_ii_log_pK_upper {t : ℝ} (ht : 0 < t) (K : ℕ) :
    Real.log (n77_ii_pK t K) ≤ Real.log 2 + Real.pi ^ 2 / 12 / (2 * t) := by
  rw [n77_ii_log_pK]
  have h2t : (0 : ℝ) < 2 * t := by linarith
  have hpi : 0 ≤ Real.pi ^ 2 / 12 / (2 * t) := by positivity
  rcases K with _ | K
  · simp only [range_zero, sum_empty]; linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  rw [sum_range_succ']
  have hg0 : n57b_g ((2 * 0 + 1 : ℕ) * t) ≤ Real.log 2 := by
    have := n57b_g_anti (s := 0) (s' := ((2 * 0 + 1 : ℕ) : ℝ) * t) (by positivity)
    have e : n57b_g 0 = Real.log 2 := by simp only [n57b_g, neg_zero, Real.exp_zero]; norm_num
    rwa [e] at this
  have key : ∑ i ∈ range K, n57b_g ((2 * (i + 1) + 1 : ℕ) * t) * (2 * t) ≤
      n57b_Fg ((2 * K + 1 : ℕ) * t) - n57b_Fg ((2 * 0 + 1 : ℕ) * t) := by
    refine n57b_telescope (F := fun i ↦ n57b_Fg ((2 * i + 1 : ℕ) * t)) (fun i ↦ ?_) K
    have := n57b_step_g_lo ht (2 * i + 1)
    rw [show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring] at this
    exact this
  rw [← sum_mul] at key
  have h1 := n77_ii_Fg_nonpos (s := ((2 * K + 1 : ℕ) : ℝ) * t) (by positivity)
  have h3 := n57b_Fg_mono (le_refl 0) (show (0 : ℝ) ≤ ((2 * 0 + 1 : ℕ) : ℝ) * t by positivity)
  rw [n77_ii_Fg_zero] at h3
  simp only [mul_zero, zero_add, Nat.cast_one, one_mul] at key h3 hg0 ⊢
  have : ∑ i ∈ range K, n57b_g ((2 * (i + 1) + 1 : ℕ) * t) ≤ Real.pi ^ 2 / 12 / (2 * t) := by
    rw [le_div_iff₀ h2t]; linarith
  linarith

lemma n77_ii_log_pK_lower {t : ℝ} (ht : 0 < t) (K : ℕ) :
    (n57b_Fg ((2 * K + 1 : ℕ) * t) - n57b_Fg t) / (2 * t) ≤ Real.log (n77_ii_pK t K) := by
  rw [n77_ii_log_pK]
  have key : n57b_Fg ((2 * K + 1 : ℕ) * t) - n57b_Fg ((2 * 0 + 1 : ℕ) * t) ≤
      ∑ i ∈ range K, n57b_g ((2 * i + 1 : ℕ) * t) * (2 * t) := by
    refine n57b_telescope_ge (F := fun i ↦ n57b_Fg ((2 * i + 1 : ℕ) * t)) (fun i ↦ ?_) K
    have := n57b_step_g_hi ht (2 * i + 1)
    rw [show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring] at this
    exact this
  rw [← sum_mul] at key
  simp only [mul_zero, zero_add, Nat.cast_one, one_mul] at key
  rw [div_le_iff₀ (by linarith)]; linarith

lemma n77_ii_pK_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (n77_ii_pK t) atTop (𝓝 (n77_ii_PR t)) := by
  have h : ‖Real.exp (-t) ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    have := n57b_exp_neg_lt_one ht
    nlinarith [Real.exp_pos (-t)]
  exact tendsto_qPochhammer_qPochhammerInf _ h

lemma n77_ii_P_eq {t : ℝ} (ht : 0 < t) : n77_ii_P t = (n77_ii_PR t : ℂ) := by
  have h : ‖n77_ii_q t ^ 2‖ < 1 := by
    rw [norm_pow]; have := n77_ii_norm_q_lt ht; nlinarith [norm_nonneg (n77_ii_q t)]
  have h1 := tendsto_qPochhammer_qPochhammerInf (n77_ii_q t) h
  have h2 := (Complex.continuous_ofReal.tendsto _).comp (n77_ii_pK_tendsto ht)
  refine tendsto_nhds_unique h1 (h2.congr fun K ↦ ?_)
  simp only [Function.comp, n77_ii_pK, qPochhammer, n77_ii_q_eq]
  push_cast
  refine prod_congr rfl fun x _ ↦ ?_
  ring

lemma n77_ii_PR_bounds {t : ℝ} (ht : 0 < t) :
    0 < n77_ii_PR t ∧ -n57b_Fg t / (2 * t) ≤ Real.log (n77_ii_PR t) ∧
      Real.log (n77_ii_PR t) ≤ Real.log 2 + Real.pi ^ 2 / 12 / (2 * t) := by
  have hT := n77_ii_pK_tendsto ht
  have hmono : Monotone (n77_ii_pK t) := by
    refine monotone_nat_of_le_succ fun K ↦ ?_
    have e : n77_ii_pK t (K + 1) = n77_ii_pK t K * (1 + Real.exp (-((2 * K + 1 : ℕ) * t))) := by
      rw [n77_ii_pK, n77_ii_pK, qPochhammer, qPochhammer, prod_range_succ, n77_ii_pK_factor]
    have h0 := n77_ii_pK_pos t K
    rw [e]
    nlinarith [Real.exp_pos (-((2 * K + 1 : ℕ) * t))]
  have hge : ∀ K, n77_ii_pK t K ≤ n77_ii_PR t := fun K ↦ hmono.ge_of_tendsto hT K
  have hpos : 0 < n77_ii_PR t := lt_of_lt_of_le (n77_ii_pK_pos t 0) (hge 0)
  refine ⟨hpos, ?_, ?_⟩
  · have hl : Tendsto (fun K : ℕ ↦ (n57b_Fg ((2 * K + 1 : ℕ) * t) - n57b_Fg t) / (2 * t)) atTop
        (𝓝 ((0 - n57b_Fg t) / (2 * t))) := by
      refine ((n77_ii_Fg_tendsto.comp ?_).sub_const _).div_const _
      refine tendsto_atTop_mono (fun K ↦ ?_) (tendsto_natCast_atTop_atTop.atTop_mul_const ht)
      push_cast; nlinarith
    rw [zero_sub] at hl
    refine le_of_tendsto' hl fun K ↦ (n77_ii_log_pK_lower ht K).trans ?_
    exact Real.log_le_log (n77_ii_pK_pos t K) (hge K)
  · have hb : ∀ K, n77_ii_pK t K ≤ 2 * Real.exp (Real.pi ^ 2 / 12 / (2 * t)) := fun K ↦ by
      have := n77_ii_log_pK_upper ht K
      calc n77_ii_pK t K = Real.exp (Real.log (n77_ii_pK t K)) :=
            (Real.exp_log (n77_ii_pK_pos t K)).symm
        _ ≤ Real.exp (Real.log 2 + Real.pi ^ 2 / 12 / (2 * t)) := Real.exp_le_exp.2 this
        _ = 2 * Real.exp (Real.pi ^ 2 / 12 / (2 * t)) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
    have := le_of_tendsto' hT hb
    have h2 := Real.log_le_log hpos this
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
    exact h2

theorem n77_ii_tlog_P : Tendsto (fun t ↦ t * Real.log (n77_ii_PR t)) (𝓝[>] 0)
    (𝓝 (Real.pi ^ 2 / 24)) := by
  have hlo : Tendsto (fun t ↦ -n57b_Fg t / 2) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 24)) := by
    have hc : ContinuousWithinAt n57b_Fg (Set.Ici 0) 0 :=
      n57b_continuousOn_Fg 0 (Set.mem_Ici.2 le_rfl)
    have := ((hc.tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)).neg).div_const 2
    rw [n77_ii_Fg_zero] at this
    convert this using 2; ring
  have hhi : Tendsto (fun t ↦ t * Real.log 2 + Real.pi ^ 2 / 24) (𝓝[>] 0)
      (𝓝 (Real.pi ^ 2 / 24)) := by
    have hcont : Continuous (fun t : ℝ ↦ t * Real.log 2 + Real.pi ^ 2 / 24) := by fun_prop
    have := hcont.tendsto 0
    rw [zero_mul, zero_add] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have := (n77_ii_PR_bounds ht).2.1
    rw [div_le_iff₀ (by linarith [ht.out] : (0 : ℝ) < 2 * t)] at this
    nlinarith [ht.out]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have := (n77_ii_PR_bounds ht).2.2
    have ht0 : (0 : ℝ) < t := ht
    have := mul_le_mul_of_nonneg_left this ht0.le
    have e : t * (Real.log 2 + Real.pi ^ 2 / 12 / (2 * t)) = t * Real.log 2 + Real.pi ^ 2 / 24 := by
      field_simp; ring
    linarith

end MockTheta.N77
