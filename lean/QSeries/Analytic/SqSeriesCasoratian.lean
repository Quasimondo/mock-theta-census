module

public import QSeries.Analytic.EulerExpansion
import Mathlib.Tactic

/-!
# A Casoratian of the series `G(y) = Σ yᵐ Q^{m²}/(Q⁴; Q⁴)_m`

For `0 < ‖Q‖ < 1` in a complete normed field, `G(y) = Σ_{m ≥ 0} yᵐ Q^{m²}/(Q⁴; Q⁴)_m` (`sqSeries`)
is entire in `y` and satisfies `G(y) − G(Q⁴y) = yQ·G(Q²y)` (`sqSeries_shift`). Hence the
Casoratian-type combination `G(y)G(−Q²y) + G(−y)G(Q²y)` is invariant under `y ↦ Q²y`, and by
continuity at `y = 0` it equals `2` (`sqSeries_casoratian`). In particular `G(y)` and `G(−y)` never
vanish together, nor `G(y)`, `G(−y)` and `G(Q²y)`, `G(−Q²y)` pairwise.

Also: `‖(q; q)_n‖ ≥ 1 − 2‖q‖` for `‖q‖ ≤ ½` (`one_sub_two_mul_le_norm_qPochhammer`); over `ℂ`,
`conj G(Q; y) = G(Q; conj y)` for real `Q` (`conj_sqSeries`); and the series
`Σ sᵐ p^{m(m+1)/2}/(p²; p²)_m` (`‖s‖ ≤ 1`) does not vanish for `‖p‖ ≤ ¼` (`halfTri_ne_zero`).

With `Q = q^{1/4}` this is the series `H(y; q) = Σ yᵐ q^{m²/4}/(q; q)_m` of the census (v6 §1),
whose values at `y = i`, `y = iq^{1/2}` give `X(q) + iq^{1/4}N₁(q)` and `N₀(q) + iq^{−1/4}Y(q)`;
the Casoratian then reads `X(q)N₀(q) + N₁(q)Y(q) = 1`.
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Finset Metric

/-- `‖(q; q)_n‖ ≥ 1 − 2‖q‖` for `‖q‖ ≤ ½`. -/
theorem one_sub_two_mul_le_norm_qPochhammer {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ ≤ 1 / 2) (n : ℕ) : 1 - 2 * ‖q‖ ≤ ‖qPochhammer q q n‖ := by
  set r := ‖q‖ with hr
  have h0 : 0 ≤ r := norm_nonneg q
  have h1 : r ≤ 1 := by linarith
  have key : ∀ n : ℕ, 1 - 2 * r + 2 * r ^ (n + 1) ≤ qPochhammer r r n := by
    intro n
    induction n with
    | zero => simp [qPochhammer]
    | succ n ih =>
      have hm := qPochhammer_real_mem h0 h1 h0 h1 n
      rw [qPochhammer, prod_range_succ, ← qPochhammer]
      have hp : 0 ≤ r ^ (n + 1) := pow_nonneg h0 _
      have e : r * r ^ n = r ^ (n + 1) := by ring
      rw [e]
      have e2 : r ^ (n + 1 + 1) = r * r ^ (n + 1) := by ring
      rw [e2]
      nlinarith [mul_le_mul_of_nonneg_right hm.2 hp]
  have hP : qPochhammer r r n ≤ ‖qPochhammer q q n‖ := by
    rw [qPochhammer, qPochhammer, norm_prod]
    refine prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
    · have : r * r ^ i ≤ 1 := mul_pow_le_one' h1 h0 h1 i
      linarith
    · have := norm_sub_norm_le (1 : 𝕜) (q * q ^ i)
      rw [norm_one, norm_mul, norm_pow] at this
      exact this
  have := key n
  have : 0 ≤ r ^ (n + 1) := pow_nonneg h0 _
  linarith

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- `G(Q; y) = Σ_{m ≥ 0} yᵐ Q^{m²}/(Q⁴; Q⁴)_m`. -/
noncomputable def sqSeries (Q y : 𝕜) : 𝕜 :=
  ∑' m : ℕ, y ^ m * Q ^ (m ^ 2) / qPochhammer (Q ^ 4) (Q ^ 4) m

lemma sq_eq_two_choose_add (m : ℕ) : m ^ 2 = 2 * m.choose 2 + m := by
  induction m with
  | zero => simp
  | succ k ih => rw [choose_two_succ']; nlinarith [ih]

omit [CompleteSpace 𝕜] in
lemma norm_Q4_lt {Q : 𝕜} (hQ : ‖Q‖ < 1) : ‖Q ^ 4‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ (by norm_num)

omit [CompleteSpace 𝕜] in
/-- The term bound `‖yᵐQ^{m²}/(Q⁴; Q⁴)_m‖ ≤ (‖Q‖²)^{C(m,2)}(r‖Q‖)ᵐ/(‖Q⁴‖; ‖Q⁴‖)_∞`. -/
lemma norm_sqSeries_term_le {Q y : 𝕜} (hQ : ‖Q‖ < 1) {r : ℝ} (hy : ‖y‖ ≤ r) (m : ℕ) :
    ‖y ^ m * Q ^ (m ^ 2) / qPochhammer (Q ^ 4) (Q ^ 4) m‖ ≤
      (‖Q‖ ^ 2) ^ m.choose 2 * (r * ‖Q‖) ^ m / qPochhammerInf ‖Q ^ 4‖ ‖Q ^ 4‖ := by
  have h4 := norm_Q4_lt hQ
  have h1 := qPochhammerInf_norm_pos h4
  have h2 := qPochhammerInf_norm_le_norm_qPochhammer h4 m
  rw [norm_div, norm_mul, norm_pow, norm_pow]
  have e : ‖Q‖ ^ (m ^ 2) = (‖Q‖ ^ 2) ^ m.choose 2 * ‖Q‖ ^ m := by
    rw [← pow_mul, ← pow_add, ← sq_eq_two_choose_add]
  rw [e]
  have h3 : ‖y‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg y) hy m
  have hr : 0 ≤ r := (norm_nonneg y).trans hy
  calc ‖y‖ ^ m * ((‖Q‖ ^ 2) ^ m.choose 2 * ‖Q‖ ^ m) / ‖qPochhammer (Q ^ 4) (Q ^ 4) m‖
      ≤ r ^ m * ((‖Q‖ ^ 2) ^ m.choose 2 * ‖Q‖ ^ m) / qPochhammerInf ‖Q ^ 4‖ ‖Q ^ 4‖ := by
        gcongr
    _ = _ := by rw [mul_pow]; ring

omit [CompleteSpace 𝕜] in
lemma summable_sqSeries_bound {Q : 𝕜} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (r : ℝ) :
    Summable fun m : ℕ ↦
      (‖Q‖ ^ 2) ^ m.choose 2 * (r * ‖Q‖) ^ m / qPochhammerInf ‖Q ^ 4‖ ‖Q ^ 4‖ :=
  (summable_pow_choose_two_mul_pow (by positivity) (by
    rw [sq]; exact (mul_le_of_le_one_right (norm_nonneg Q) hQ.le).trans_lt hQ) _).div_const _

lemma summable_sqSeries {Q : 𝕜} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (y : 𝕜) :
    Summable fun m : ℕ ↦ y ^ m * Q ^ (m ^ 2) / qPochhammer (Q ^ 4) (Q ^ 4) m :=
  Summable.of_norm_bounded (summable_sqSeries_bound hQ0 hQ ‖y‖)
    fun m ↦ norm_sqSeries_term_le hQ le_rfl m

omit [CompleteSpace 𝕜] in
/-- `G(Q; 0) = 1`. -/
lemma sqSeries_zero (Q : 𝕜) : sqSeries Q 0 = 1 := by
  rw [sqSeries, tsum_eq_single 0 fun m hm ↦ by simp [zero_pow hm]]
  simp [qPochhammer]

/-- **The shift relation** `G(y) = G(Q⁴y) + yQ·G(Q²y)`. -/
theorem sqSeries_shift {Q : 𝕜} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (y : 𝕜) :
    sqSeries Q y = sqSeries Q (Q ^ 4 * y) + y * Q * sqSeries Q (Q ^ 2 * y) := by
  have h4 := norm_Q4_lt hQ
  set P : ℕ → 𝕜 := fun m ↦ qPochhammer (Q ^ 4) (Q ^ 4) m with hP
  have hPne : ∀ m, P m ≠ 0 := fun m ↦ qPochhammer_self_ne_zero h4 m
  have hs1 := summable_sqSeries hQ0 hQ y
  have hs2 := summable_sqSeries hQ0 hQ (Q ^ 4 * y)
  have hs3 := summable_sqSeries hQ0 hQ (Q ^ 2 * y)
  have hd := hs1.sub hs2
  have e : sqSeries Q y - sqSeries Q (Q ^ 4 * y) = y * Q * sqSeries Q (Q ^ 2 * y) := by
    rw [sqSeries, sqSeries, sqSeries, ← hs1.tsum_sub hs2, hd.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [pow_zero, one_mul, sub_self, zero_add]
    refine tsum_congr fun k ↦ ?_
    have hsucc : P (k + 1) = P k * (1 - Q ^ 4 * (Q ^ 4) ^ k) := by
      simp only [hP, qPochhammer, prod_range_succ]
    have hne : 1 - Q ^ 4 * (Q ^ 4) ^ k ≠ 0 := by
      intro h
      have h' : Q ^ 4 * (Q ^ 4) ^ k = 1 := by linear_combination -h
      have : ‖Q ^ 4 * (Q ^ 4) ^ k‖ < 1 := by
        rw [norm_mul, norm_pow (Q ^ 4)]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) h4.le)).trans_lt h4
      rw [h', norm_one] at this; exact lt_irrefl _ this
    change y ^ (k + 1) * Q ^ ((k + 1) ^ 2) / P (k + 1) -
        (Q ^ 4 * y) ^ (k + 1) * Q ^ ((k + 1) ^ 2) / P (k + 1) =
      y * Q * ((Q ^ 2 * y) ^ k * Q ^ (k ^ 2) / P k)
    rw [hsucc]
    have e1 : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    rw [e1]
    field_simp [hPne k, hne]
    ring
  linear_combination e

/-- **The Casoratian** `G(y)G(−Q²y) + G(−y)G(Q²y) = 2` for `0 < ‖Q‖ < 1`. -/
theorem sqSeries_casoratian {Q : 𝕜} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (y : 𝕜) :
    sqSeries Q y * sqSeries Q (-(Q ^ 2 * y)) + sqSeries Q (-y) * sqSeries Q (Q ^ 2 * y) = 2 := by
  set V : 𝕜 → 𝕜 := fun y ↦
    sqSeries Q y * sqSeries Q (-(Q ^ 2 * y)) + sqSeries Q (-y) * sqSeries Q (Q ^ 2 * y) with hV
  have hstep : ∀ y, V (Q ^ 2 * y) = V y := fun y ↦ by
    have s1 := sqSeries_shift hQ0 hQ y
    have s2 := sqSeries_shift hQ0 hQ (-y)
    have a1 : Q ^ 2 * (Q ^ 2 * y) = Q ^ 4 * y := by ring
    have a2 : Q ^ 4 * -y = -(Q ^ 4 * y) := by ring
    have a3 : Q ^ 2 * -y = -(Q ^ 2 * y) := by ring
    simp only [hV, a1]
    rw [a3, a2] at s2
    linear_combination (-sqSeries Q (-(Q ^ 2 * y))) * s1 + (-sqSeries Q (Q ^ 2 * y)) * s2
  have hiter : ∀ n : ℕ, V ((Q ^ 2) ^ n * y) = V y := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_comm _ (Q ^ 2), mul_assoc, hstep, ih]
  -- continuity of `G` at `0`
  have hG : ContinuousOn (sqSeries Q) (closedBall 0 1) :=
    continuousOn_tsum (fun m ↦ ((continuous_pow m).mul continuous_const).continuousOn.div_const _)
      (summable_sqSeries_bound hQ0 hQ 1) fun m y hy ↦
        norm_sqSeries_term_le hQ (by simpa using hy) m
  have hG0 : ContinuousAt (sqSeries Q) 0 := hG.continuousAt (closedBall_mem_nhds 0 one_pos)
  have hc : ∀ c : 𝕜, ContinuousAt (fun y ↦ sqSeries Q (c * y)) 0 := fun c ↦
    ContinuousAt.comp_of_eq hG0 (continuous_const.mul continuous_id).continuousAt (by simp)
  have hVc : ContinuousAt V 0 := by
    have hV' : V = fun y ↦ sqSeries Q (1 * y) * sqSeries Q (-Q ^ 2 * y) +
        sqSeries Q (-1 * y) * sqSeries Q (Q ^ 2 * y) := by
      simp only [hV, one_mul, neg_mul]
    rw [hV']
    exact ((hc 1).mul (hc _)).add ((hc _).mul (hc _))
  have ht : Tendsto (fun n : ℕ ↦ (Q ^ 2) ^ n * y) atTop (𝓝 0) := by
    have hq2 : ‖Q ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ (by norm_num)
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq2).mul_const y
  have hlim := hVc.tendsto.comp ht
  simp only [Function.comp_def, hiter] at hlim
  have hV0 : V 0 = 2 := by simp only [hV, mul_zero, neg_zero, sqSeries_zero]; norm_num
  rw [← hV0]
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- For real `Q` (`conj Q = Q`): `conj G(Q; y) = G(Q; conj y)`. -/
theorem conj_sqSeries {Q : ℂ} (hQ : (starRingEnd ℂ) Q = Q) (y : ℂ) :
    (starRingEnd ℂ) (sqSeries Q y) = sqSeries Q ((starRingEnd ℂ) y) := by
  rw [sqSeries, Complex.conj_tsum, sqSeries]
  refine tsum_congr fun m ↦ ?_
  simp only [map_div₀, map_mul, map_pow, qPochhammer, map_prod, map_sub, map_one, hQ]

/-- `Σ_{m ≥ 0} sᵐ p^{m(m+1)/2}/(p²; p²)_m ≠ 0` for `‖s‖ ≤ 1`, `‖p‖ ≤ ¼` (it is within `8/21` of
`1`). -/
theorem halfTri_ne_zero {p s : 𝕜} (hp : ‖p‖ ≤ 1 / 4) (hs : ‖s‖ ≤ 1) :
    ∑' m : ℕ, s ^ m * p ^ (m * (m + 1) / 2) / qPochhammer (p ^ 2) (p ^ 2) m ≠ 0 := by
  have hp0 : 0 ≤ ‖p‖ := norm_nonneg p
  have hp2 : ‖p ^ 2‖ ≤ 1 / 16 := by rw [norm_pow]; nlinarith
  have hP : ∀ m, 7 / 8 ≤ ‖qPochhammer (p ^ 2) (p ^ 2) m‖ := fun m ↦ by
    have := one_sub_two_mul_le_norm_qPochhammer (q := p ^ 2) (by linarith) m; linarith
  set f : ℕ → 𝕜 := fun m ↦ s ^ m * p ^ (m * (m + 1) / 2) / qPochhammer (p ^ 2) (p ^ 2) m
    with hf
  have hb : ∀ m, ‖f m‖ ≤ 8 / 7 * (1 / 4) ^ m := fun m ↦ by
    have hm : m ≤ m * (m + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le two_pos]
      have : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
      nlinarith
    simp only [hf]
    rw [norm_div, norm_mul, norm_pow, norm_pow]
    have h1 : ‖s‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg s) hs
    have h2 : ‖p‖ ^ (m * (m + 1) / 2) ≤ ‖p‖ ^ m :=
      pow_le_pow_of_le_one hp0 (by linarith) hm
    have h3 : ‖p‖ ^ m ≤ (1 / 4) ^ m := pow_le_pow_left₀ hp0 hp m
    have h4 := hP m
    rw [div_le_iff₀ (by linarith)]
    have h5 : 0 ≤ ‖p‖ ^ (m * (m + 1) / 2) := by positivity
    have h6 : (0 : ℝ) ≤ (1 / 4) ^ m := by positivity
    calc ‖s‖ ^ m * ‖p‖ ^ (m * (m + 1) / 2) ≤ 1 * (1 / 4) ^ m := by
          gcongr; exact h2.trans h3
      _ ≤ 8 / 7 * (1 / 4) ^ m * ‖qPochhammer (p ^ 2) (p ^ 2) m‖ := by nlinarith
  have hgs : Summable fun m : ℕ ↦ 8 / 7 * (1 / 4 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsf : Summable f := Summable.of_norm_bounded hgs hb
  intro h0
  change ∑' m, f m = 0 at h0
  rw [hsf.tsum_eq_zero_add] at h0
  have hf0 : f 0 = 1 := by simp [hf, qPochhammer]
  rw [hf0] at h0
  have hsf1 : Summable fun k ↦ ‖f (k + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hb (k + 1))
      ((summable_nat_add_iff 1).2 hgs)
  have hn : ‖∑' k, f (k + 1)‖ ≤ 8 / 21 := by
    refine (norm_tsum_le_tsum_norm hsf1).trans ?_
    calc ∑' k, ‖f (k + 1)‖ ≤ ∑' k : ℕ, 8 / 7 * (1 / 4 : ℝ) ^ (k + 1) :=
          Summable.tsum_le_tsum (fun k ↦ hb (k + 1)) hsf1 ((summable_nat_add_iff 1).2 hgs)
      _ = 8 / 21 := by
        simp_rw [pow_succ, ← mul_assoc]
        rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
  have : ∑' k, f (k + 1) = -1 := by linear_combination h0
  rw [this, norm_neg, norm_one] at hn
  norm_num at hn

end QSeries.Analytic
