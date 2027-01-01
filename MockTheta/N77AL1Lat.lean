module

public import QSeries.Analytic.QPochhammerParam
public import QSeries.Analytic.RecurrenceMaxPrinciple
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-!
# (L1) of v192: two solutions of `y(n + 1) + y(n − 1) = (2 + qⁿ)y(n)` on a lattice

For real `0 < p < 1`, `q = p²` and `n ∈ ℤ` let

* `ℓ(n, k) = (q^{k+1}; q)_∞/(−q^{n−k}; q)_∞` and `L(n) = Σ_{k≥0} ℓ(n, k)` (`n77_a_L`);
* `τ(n, m) = ∏_{j<m} (1 − i·p^{n+1+2j−m})⁻¹` and `X(n) = Re Σ_{m≥0} τ(n, m)` (`n77_a_X`).

Telescoping sums give `L(n + 1) + L(n − 1) = (2 + qⁿ)L(n)` (`n77_a_L_rec`) and
`X(n + 1) + X(n − 1) = (2 + qⁿ)X(n) − qⁿ` (`n77_a_X_rec`), so `E = X − 1 − L` solves the homogeneous
recurrence. Elementary bounds give `E(n) = O(1)` for `n ≥ 0` (`L(n)`, `X(n)` are `n + 1 + O(1)`)
and `E(−k) → 0`; the maximum principle `QSeries.Analytic.eq_zero_of_two_add_mul` then gives
`E = 0` (`n77_a_E_eq_zero`). At `n = 0` this is Ramanujan's identity (L1) of v192 for real `q`
(`MockTheta/N77AL1Real.lean`). The sequences are the values `u_a(q)` and
`u_a(b) + u_a(−b) + …` at `a = −q^{n+1}` of a one-parameter generalisation of (L1) found for this
formalisation; the text quotes (L1) from Andrews.
-/

@[expose] public section

open Complex Filter Topology Finset QSeries.Analytic

noncomputable section

namespace MockTheta.N77

/-! ### The sequence `L` -/

/-- `A(k) = (q^{k+1}; q)_∞`. -/
def n77_a_A (q : ℝ) (k : ℕ) : ℝ := qPochhammerInf (q ^ (k + 1)) q

/-- `B(j) = (−q^j; q)_∞`, `j ∈ ℤ`. -/
def n77_a_B (q : ℝ) (j : ℤ) : ℝ := qPochhammerInf (-(q ^ j)) q

/-- `ℓ(n, k) = (q^{k+1}; q)_∞/(−q^{n−k}; q)_∞`. -/
def n77_a_l (q : ℝ) (n : ℤ) (k : ℕ) : ℝ := n77_a_A q k / n77_a_B q (n - k)

/-- `L(n) = Σ_{k≥0} (q^{k+1}; q)_∞/(−q^{n−k}; q)_∞`. -/
def n77_a_L (q : ℝ) (n : ℤ) : ℝ := ∑' k, n77_a_l q n k

lemma n77_a_exp_sub_one_le {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) :
    Real.exp x - 1 ≤ x * Real.exp M := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp x ≤ Real.exp M := Real.exp_le_exp.2 hxM
  have h4 := Real.exp_pos x
  nlinarith

section L

variable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)

include hq0 hq1

lemma n77_a_norm_q : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]

lemma n77_a_B_succ (j : ℤ) : n77_a_B q j = (1 + q ^ j) * n77_a_B q (j + 1) := by
  rw [n77_a_B, qPochhammerInf_eq_one_sub_mul _ (n77_a_norm_q hq0 hq1), n77_a_B,
    zpow_add_one₀ hq0.ne']
  ring_nf

lemma n77_a_A_succ (k : ℕ) : n77_a_A q k = (1 - q ^ (k + 1)) * n77_a_A q (k + 1) := by
  rw [n77_a_A, qPochhammerInf_eq_one_sub_mul _ (n77_a_norm_q hq0 hq1), n77_a_A]
  ring_nf

lemma n77_a_one_le_B (j : ℤ) : 1 ≤ n77_a_B q j := by
  refine ge_of_tendsto (tendsto_qPochhammer_qPochhammerInf _ (n77_a_norm_q hq0 hq1))
    (Eventually.of_forall fun N ↦ ?_)
  rw [qPochhammer]
  refine one_le_prod₀ fun i _ ↦ ?_
  have : 0 ≤ q ^ j * q ^ i := by positivity
  linarith

lemma n77_a_B_pos (j : ℤ) : 0 < n77_a_B q j := lt_of_lt_of_le one_pos (n77_a_one_le_B hq0 hq1 j)

lemma n77_a_zpow_le_B (j : ℤ) : q ^ j ≤ n77_a_B q j := by
  rw [n77_a_B_succ hq0 hq1]
  have := n77_a_one_le_B hq0 hq1 (j + 1)
  have : 0 < q ^ j := zpow_pos hq0 j
  nlinarith

lemma n77_a_A_nonneg (k : ℕ) : 0 ≤ n77_a_A q k := by
  refine ge_of_tendsto (tendsto_qPochhammer_qPochhammerInf _ (n77_a_norm_q hq0 hq1))
    (Eventually.of_forall fun N ↦ prod_nonneg fun i _ ↦ ?_)
  have : q ^ (k + 1) * q ^ i ≤ 1 := (mul_le_mul (pow_le_one₀ hq0.le hq1.le)
    (pow_le_one₀ hq0.le hq1.le) (by positivity) zero_le_one).trans_eq (one_mul 1)
  linarith

/-- `K = e^{1/(1−q)}/(1 − q)`. -/
def n77_a_K (q : ℝ) : ℝ := Real.exp (1 / (1 - q)) / (1 - q)

omit hq0 hq1 in
lemma n77_a_qPoch_sub_one {a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : |a| ≤ 1) :
    |qPochhammerInf a q - 1| ≤ n77_a_K q * |a| := by
  have h := norm_qPochhammerInf_sub_one_le a (n77_a_norm_q hq0 hq1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg hq0.le] at h
  have h1q : 0 < 1 - q := by linarith
  have hx : |a| / (1 - q) ≤ 1 / (1 - q) := div_le_div_of_nonneg_right ha h1q.le
  refine h.trans ((n77_a_exp_sub_one_le (by positivity) hx).trans_eq ?_)
  rw [n77_a_K]; ring

lemma n77_a_A_sub_one (k : ℕ) : |n77_a_A q k - 1| ≤ n77_a_K q * q ^ (k + 1) := by
  have h := n77_a_qPoch_sub_one hq0 hq1 (a := q ^ (k + 1))
    (by rw [abs_of_pos (pow_pos hq0 _)]; exact pow_le_one₀ hq0.le hq1.le)
  rwa [abs_of_pos (pow_pos hq0 (k + 1))] at h

lemma n77_a_B_sub_one (d : ℕ) : |n77_a_B q d - 1| ≤ n77_a_K q * q ^ d := by
  have h := n77_a_qPoch_sub_one hq0 hq1 (a := -(q ^ (d : ℤ)))
    (by rw [abs_neg, zpow_natCast, abs_of_pos (pow_pos hq0 _)]; exact pow_le_one₀ hq0.le hq1.le)
  rwa [abs_neg, zpow_natCast, abs_of_pos (pow_pos hq0 d)] at h

lemma n77_a_l_nonneg (n : ℤ) (k : ℕ) : 0 ≤ n77_a_l q n k :=
  div_nonneg (n77_a_A_nonneg hq0 hq1 k) (n77_a_B_pos hq0 hq1 _).le

lemma n77_a_A_le_one (k : ℕ) : n77_a_A q k ≤ 1 := by
  refine le_of_tendsto (tendsto_qPochhammer_qPochhammerInf _ (n77_a_norm_q hq0 hq1))
    (Eventually.of_forall fun N ↦ prod_le_one₀ (fun i _ ↦ ?_) fun i _ ↦ ?_)
  · have : q ^ (k + 1) * q ^ i ≤ 1 := (mul_le_mul (pow_le_one₀ hq0.le hq1.le)
      (pow_le_one₀ hq0.le hq1.le) (by positivity) zero_le_one).trans_eq (one_mul 1)
    linarith
  · have : 0 ≤ q ^ (k + 1) * q ^ i := by positivity
    linarith

/-- `ℓ(n, k) ≤ q^{k−n}`. -/
lemma n77_a_l_le (n : ℤ) (k : ℕ) : n77_a_l q n k ≤ q ^ ((k : ℤ) - n) := by
  rw [n77_a_l]
  have hB := n77_a_zpow_le_B hq0 hq1 (n - k)
  have hp : 0 < q ^ (n - (k : ℤ)) := zpow_pos hq0 _
  rw [div_le_iff₀ (n77_a_B_pos hq0 hq1 _)]
  calc n77_a_A q k ≤ 1 := n77_a_A_le_one hq0 hq1 k
    _ = q ^ ((k : ℤ) - n) * q ^ (n - (k : ℤ)) := by
        rw [← zpow_add₀ hq0.ne']; simp
    _ ≤ _ := by gcongr

lemma n77_a_l_le' (n : ℤ) (k : ℕ) : n77_a_l q n k ≤ q ^ (-n) * q ^ k := by
  refine (n77_a_l_le hq0 hq1 n k).trans_eq ?_
  rw [← zpow_natCast, ← zpow_add₀ hq0.ne']; ring_nf

lemma n77_a_l_summable (n : ℤ) : Summable (n77_a_l q n) :=
  Summable.of_nonneg_of_le (n77_a_l_nonneg hq0 hq1 n) (n77_a_l_le' hq0 hq1 n)
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left _)

lemma n77_a_l_tendsto (n : ℤ) : Tendsto (n77_a_l q n) atTop (𝓝 0) :=
  squeeze_zero (n77_a_l_nonneg hq0 hq1 n) (n77_a_l_le' hq0 hq1 n)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul (q ^ (-n)))

lemma n77_a_l_succ_n (n : ℤ) (k : ℕ) :
    n77_a_l q (n + 1) k = (1 + q ^ (n - k)) * n77_a_l q n k := by
  rw [n77_a_l, n77_a_l, n77_a_B_succ hq0 hq1 (n - k), show n - (k : ℤ) + 1 = n + 1 - k by ring]
  have := n77_a_B_pos hq0 hq1 (n + 1 - k)
  have : 0 < 1 + q ^ (n - (k : ℤ)) := by positivity
  field_simp

lemma n77_a_l_pred_n (n : ℤ) (k : ℕ) :
    n77_a_l q (n - 1) k = (1 - q ^ (k + 1)) * n77_a_l q n (k + 1) := by
  rw [n77_a_l, n77_a_l, n77_a_A_succ hq0 hq1 k]
  push_cast
  rw [show n - 1 - (k : ℤ) = n - (k + 1) by ring]
  ring

lemma n77_a_l_succ_k (n : ℤ) (k : ℕ) :
    n77_a_l q n k - n77_a_l q n (k + 1) =
      (q ^ (n - ((k + 1 : ℕ) : ℤ)) - q ^ (k + 1) - q ^ n) * n77_a_l q n (k + 1) := by
  have e1 : n77_a_l q n k = (1 - q ^ (k + 1)) * (1 + q ^ (n - ((k + 1 : ℕ) : ℤ))) *
      n77_a_l q n (k + 1) := by
    rw [n77_a_l, n77_a_l, n77_a_A_succ hq0 hq1 k, n77_a_B_succ hq0 hq1 (n - ((k + 1 : ℕ) : ℤ)),
      show n - ((k + 1 : ℕ) : ℤ) + 1 = n - k by push_cast; ring]
    have := n77_a_B_pos hq0 hq1 (n - k)
    field_simp
  have e2 : q ^ (k + 1) * q ^ (n - ((k + 1 : ℕ) : ℤ)) = q ^ n := by
    rw [← zpow_natCast, ← zpow_add₀ hq0.ne']; congr 1; push_cast; ring
  rw [e1]
  linear_combination (-(n77_a_l q n (k + 1))) * e2

/-- The summand `s(k)` of `L(n + 1) + L(n − 1) − (2 + qⁿ)L(n)`. -/
lemma n77_a_l_s (n : ℤ) (k : ℕ) :
    n77_a_l q (n + 1) k + n77_a_l q (n - 1) k - (2 + q ^ n) * n77_a_l q n k =
      (q ^ (n - k) - 1 - q ^ n) * n77_a_l q n k + (1 - q ^ (k + 1)) * n77_a_l q n (k + 1) := by
  rw [n77_a_l_succ_n hq0 hq1, n77_a_l_pred_n hq0 hq1]; ring

lemma n77_a_l_partial (n : ℤ) (N : ℕ) :
    ∑ k ∈ range (N + 1), (n77_a_l q (n + 1) k + n77_a_l q (n - 1) k - (2 + q ^ n) * n77_a_l q n k) =
      (1 - q ^ (N + 1)) * n77_a_l q n (N + 1) - n77_a_l q n N := by
  induction N with
  | zero =>
    rw [sum_range_one, n77_a_l_s hq0 hq1]
    simp; ring
  | succ N ih =>
    rw [sum_range_succ, ih, n77_a_l_s hq0 hq1]
    have := n77_a_l_succ_k hq0 hq1 n N
    linear_combination -this

/-- `L(n + 1) + L(n − 1) = (2 + qⁿ)L(n)`. -/
theorem n77_a_L_rec (n : ℤ) :
    n77_a_L q (n + 1) + n77_a_L q (n - 1) = (2 + q ^ n) * n77_a_L q n := by
  have hs := (((n77_a_l_summable hq0 hq1 (n + 1)).add (n77_a_l_summable hq0 hq1 (n - 1))).sub
    ((n77_a_l_summable hq0 hq1 n).mul_left (2 + q ^ n)))
  have ht := (hs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have h0 : Tendsto (fun N : ℕ ↦ (1 - q ^ (N + 1)) * n77_a_l q n (N + 1) - n77_a_l q n N) atTop
      (𝓝 ((1 - 0) * 0 - 0)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp (tendsto_add_atTop_nat 1)).const_sub
      1 |>.mul ((n77_a_l_tendsto hq0 hq1 n).comp (tendsto_add_atTop_nat 1))).sub
      (n77_a_l_tendsto hq0 hq1 n)
  have e := tendsto_nhds_unique ht (h0.congr fun N ↦ (n77_a_l_partial hq0 hq1 n N).symm)
  simp only [sub_zero, mul_zero] at e
  rw [n77_a_L, n77_a_L, n77_a_L, ← (n77_a_l_summable hq0 hq1 (n + 1)).tsum_add
    (n77_a_l_summable hq0 hq1 (n - 1)), ← tsum_mul_left]
  rw [← sub_eq_zero, ← e,
    ((n77_a_l_summable hq0 hq1 (n + 1)).add (n77_a_l_summable hq0 hq1 (n - 1))).tsum_sub
      ((n77_a_l_summable hq0 hq1 n).mul_left _)]

/-- `L(−k) ≤ q^k/(1 − q)`. -/
lemma n77_a_L_neg_le (k : ℕ) : n77_a_L q (-k) ≤ q ^ k / (1 - q) := by
  have hg := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left (q ^ k)
  refine (hasSum_le (fun j ↦ ?_) (n77_a_l_summable hq0 hq1 _).hasSum hg).trans_eq (by ring)
  refine (n77_a_l_le' hq0 hq1 _ j).trans_eq ?_
  simp

lemma n77_a_L_nonneg (n : ℤ) : 0 ≤ n77_a_L q n := tsum_nonneg (n77_a_l_nonneg hq0 hq1 n)

lemma n77_a_l_sub_one {N k : ℕ} (hk : k ≤ N) :
    |n77_a_l q N k - 1| ≤ n77_a_K q * (q ^ (k + 1) + q ^ (N - k)) := by
  have hB := n77_a_B_sub_one hq0 hq1 (N - k)
  have hA := n77_a_A_sub_one hq0 hq1 k
  have e : ((N : ℤ) - k) = ((N - k : ℕ) : ℤ) := by omega
  rw [n77_a_l, e]
  have hB1 := n77_a_one_le_B hq0 hq1 ((N - k : ℕ) : ℤ)
  set B := n77_a_B q ((N - k : ℕ) : ℤ)
  set A := n77_a_A q k
  have hB0 : 0 < B := by linarith
  rw [show A / B - 1 = (A - B) / B by field_simp, abs_div, abs_of_pos hB0,
    div_le_iff₀ hB0]
  have h1 : |A - B| ≤ |A - 1| + |B - 1| := by
    rw [show A - B = (A - 1) - (B - 1) by ring]; exact abs_sub _ _
  have hK : 0 ≤ n77_a_K q * (q ^ (k + 1) + q ^ (N - k)) := by
    have : 0 < 1 - q := by linarith
    rw [n77_a_K]; positivity
  nlinarith

omit hq0 hq1 in
lemma n77_a_geom_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ i ∈ range N, r ^ i ≤ 1 / (1 - r) := by
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hr0 hr1
  rwa [← range_eq_Ico, pow_zero] at this

/-- `|L(N) − (N + 1)| ≤ C` for `N ≥ 0`. -/
theorem n77_a_L_near : ∃ C : ℝ, ∀ N : ℕ, |n77_a_L q N - (N + 1)| ≤ C := by
  have h1q : 0 < 1 - q := by linarith
  refine ⟨n77_a_K q * (1 / (1 - q) + 1 / (1 - q)) + q / (1 - q), fun N ↦ ?_⟩
  have hs := n77_a_l_summable hq0 hq1 N
  rw [n77_a_L, ← hs.sum_add_tsum_nat_add (N + 1)]
  have hhead : |∑ k ∈ range (N + 1), n77_a_l q N k - (N + 1)| ≤
      n77_a_K q * (1 / (1 - q) + 1 / (1 - q)) := by
    have e : ∑ k ∈ range (N + 1), n77_a_l q N k - (N + 1) =
        ∑ k ∈ range (N + 1), (n77_a_l q N k - 1) := by
      rw [sum_sub_distrib]; simp
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun k hk ↦ n77_a_l_sub_one hq0 hq1
      (Nat.lt_succ_iff.1 (mem_range.1 hk))).trans ?_
    rw [← mul_sum, sum_add_distrib]
    have hK : 0 ≤ n77_a_K q := by rw [n77_a_K]; positivity
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hK
    · refine (sum_le_sum fun k _ ↦ pow_le_pow_of_le_one hq0.le hq1.le
        (Nat.le_succ k)).trans ?_
      · exact n77_a_geom_le q hq0.le hq1 _
    · rw [show ∑ k ∈ range (N + 1), q ^ (N - k) = ∑ k ∈ range (N + 1), q ^ (N + 1 - 1 - k) by
        simp, sum_range_reflect (fun k ↦ q ^ k) (N + 1)]
      exact n77_a_geom_le q hq0.le hq1 _
  have htail : |∑' j, n77_a_l q N (j + (N + 1))| ≤ q / (1 - q) := by
    have hg := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left q
    have hst : Summable fun j ↦ n77_a_l q N (j + (N + 1)) :=
      (summable_nat_add_iff (N + 1)).2 hs
    rw [abs_of_nonneg (tsum_nonneg fun j ↦ n77_a_l_nonneg hq0 hq1 _ _)]
    refine (hasSum_le (fun j ↦ ?_) hst.hasSum hg).trans_eq (by ring)
    refine (n77_a_l_le hq0 hq1 _ _).trans_eq ?_
    rw [show ((j + (N + 1) : ℕ) : ℤ) - N = ((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_succ]
    ring
  rw [show ∑ k ∈ range (N + 1), n77_a_l q N k + ∑' j, n77_a_l q N (j + (N + 1)) - (N + 1) =
    (∑ k ∈ range (N + 1), n77_a_l q N k - (N + 1)) + ∑' j, n77_a_l q N (j + (N + 1)) by ring]
  exact (abs_add_le _ _).trans (add_le_add hhead htail)

end L

/-! ### The sequence `X` -/

/-- `G(e) = 1 − i·pᵉ`. -/
def n77_a_G (p : ℝ) (e : ℤ) : ℂ := 1 - I * ((p ^ e : ℝ) : ℂ)

/-- `τ(n, m) = ∏_{j<m} (1 − i·p^{n+1+2j−m})⁻¹`. -/
def n77_a_tau (p : ℝ) (n : ℤ) (m : ℕ) : ℂ := ∏ j ∈ range m, (n77_a_G p (n + 1 + 2 * j - m))⁻¹

/-- `X(n) = Re Σ_{m≥0} τ(n, m)`. -/
def n77_a_X (p : ℝ) (n : ℤ) : ℝ := (∑' m, n77_a_tau p n m).re

lemma n77_a_G_re (p : ℝ) (e : ℤ) : (n77_a_G p e).re = 1 := by
  simp only [n77_a_G, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

lemma n77_a_G_im (p : ℝ) (e : ℤ) : (n77_a_G p e).im = -p ^ e := by
  simp only [n77_a_G, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

lemma n77_a_one_le_norm_G (p : ℝ) (e : ℤ) : 1 ≤ ‖n77_a_G p e‖ := by
  have := Complex.abs_re_le_norm (n77_a_G p e)
  rwa [n77_a_G_re, abs_one] at this

lemma n77_a_G_ne_zero (p : ℝ) (e : ℤ) : n77_a_G p e ≠ 0 := fun h ↦ by
  have := n77_a_one_le_norm_G p e; rw [h, norm_zero] at this; linarith

lemma n77_a_zpow_le_norm_G {p : ℝ} (hp : 0 < p) (e : ℤ) : p ^ e ≤ ‖n77_a_G p e‖ := by
  have := Complex.abs_im_le_norm (n77_a_G p e)
  rwa [n77_a_G_im, abs_neg, abs_of_pos (zpow_pos hp e)] at this

lemma n77_a_norm_tau_le_one (p : ℝ) (n : ℤ) (m : ℕ) : ‖n77_a_tau p n m‖ ≤ 1 := by
  rw [n77_a_tau, norm_prod]
  refine prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
  rw [norm_inv]; exact inv_le_one_of_one_le₀ (n77_a_one_le_norm_G p _)

lemma n77_a_tau_zero (p : ℝ) (n : ℤ) : n77_a_tau p n 0 = 1 := by simp [n77_a_tau]

lemma n77_a_tau_one (p : ℝ) (n : ℤ) : n77_a_tau p n 1 = (n77_a_G p n)⁻¹ := by
  simp [n77_a_tau]

/-- `τ(n + 1, m) = G(n − m)·τ(n, m + 1)`. -/
lemma n77_a_tau_succ_n (p : ℝ) (n : ℤ) (m : ℕ) :
    n77_a_tau p (n + 1) m = n77_a_G p (n - m) * n77_a_tau p n (m + 1) := by
  rw [n77_a_tau, n77_a_tau, prod_range_succ']
  have e : ∏ j ∈ range m, (n77_a_G p (n + 1 + 2 * ((j + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)))⁻¹ =
      ∏ j ∈ range m, (n77_a_G p (n + 1 + 1 + 2 * j - m))⁻¹ :=
    prod_congr rfl fun j _ ↦ by congr 2; push_cast; ring
  rw [e, show n + 1 + 2 * ((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = n - m by push_cast; ring]
  have := n77_a_G_ne_zero p (n - m)
  field_simp

/-- `τ(n − 1, m) = G(n + m)·τ(n, m + 1)`. -/
lemma n77_a_tau_pred_n (p : ℝ) (n : ℤ) (m : ℕ) :
    n77_a_tau p (n - 1) m = n77_a_G p (n + m) * n77_a_tau p n (m + 1) := by
  rw [n77_a_tau, n77_a_tau, prod_range_succ]
  have e : ∏ j ∈ range m, (n77_a_G p (n + 1 + 2 * (j : ℤ) - ((m + 1 : ℕ) : ℤ)))⁻¹ =
      ∏ j ∈ range m, (n77_a_G p (n - 1 + 1 + 2 * j - m))⁻¹ :=
    prod_congr rfl fun j _ ↦ by congr 2; push_cast; ring
  rw [e, show n + 1 + 2 * (m : ℤ) - ((m + 1 : ℕ) : ℤ) = n + m by push_cast; ring]
  have := n77_a_G_ne_zero p (n + m)
  field_simp

/-- `τ(n, m) = G(n − 1 − m)G(n + 1 + m)·τ(n, m + 2)`. -/
lemma n77_a_tau_two (p : ℝ) (n : ℤ) (m : ℕ) :
    n77_a_tau p n m = n77_a_G p (n - 1 - m) * n77_a_G p (n + 1 + m) * n77_a_tau p n (m + 2) := by
  rw [n77_a_tau, n77_a_tau, prod_range_succ, prod_range_succ']
  have e : ∏ j ∈ range m, (n77_a_G p (n + 1 + 2 * ((j + 1 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ)))⁻¹ =
      ∏ j ∈ range m, (n77_a_G p (n + 1 + 2 * j - m))⁻¹ :=
    prod_congr rfl fun j _ ↦ by congr 2; push_cast; ring
  rw [e, show n + 1 + 2 * ((0 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) = n - 1 - m by push_cast; ring,
    show n + 1 + 2 * ((m + 1 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) = n + 1 + m by push_cast; ring]
  have := n77_a_G_ne_zero p (n - 1 - m)
  have := n77_a_G_ne_zero p (n + 1 + m)
  field_simp

/-- `‖τ(n, m + 1)‖ ≤ p^{m−n}`. -/
lemma n77_a_norm_tau_succ_le {p : ℝ} (hp : 0 < p) (n : ℤ) (m : ℕ) :
    ‖n77_a_tau p n (m + 1)‖ ≤ p ^ ((m : ℤ) - n) := by
  have e := n77_a_tau_succ_n p n m
  have hG := n77_a_G_ne_zero p (n - m)
  have e' : n77_a_tau p n (m + 1) = (n77_a_G p (n - m))⁻¹ * n77_a_tau p (n + 1) m := by
    rw [e]; field_simp
  rw [e', norm_mul, norm_inv]
  have h1 := n77_a_norm_tau_le_one p (n + 1) m
  have h2 := n77_a_zpow_le_norm_G hp (n - m)
  have h3 : (‖n77_a_G p (n - m)‖)⁻¹ ≤ p ^ ((m : ℤ) - n) := by
    rw [show (m : ℤ) - n = -(n - m) by ring, zpow_neg]
    exact inv_anti₀ (zpow_pos hp _) h2
  calc ‖n77_a_G p (n - m)‖⁻¹ * ‖n77_a_tau p (n + 1) m‖ ≤ p ^ ((m : ℤ) - n) * 1 := by
        gcongr
    _ = _ := mul_one _

section X

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)

include hp0 hp1

omit hp1 in
lemma n77_a_norm_tau_succ_le' (n : ℤ) (m : ℕ) : ‖n77_a_tau p n (m + 1)‖ ≤ p ^ (-n) * p ^ m := by
  refine (n77_a_norm_tau_succ_le hp0 n m).trans_eq ?_
  rw [← zpow_natCast, ← zpow_add₀ hp0.ne']; ring_nf

lemma n77_a_tau_summable (n : ℤ) : Summable (n77_a_tau p n) := by
  refine (summable_nat_add_iff 1).1 (Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hp0.le hp1).mul_left (p ^ (-n))) fun m ↦ ?_)
  exact n77_a_norm_tau_succ_le' hp0 n m

lemma n77_a_tau_tendsto (n : ℤ) : Tendsto (fun m ↦ n77_a_tau p n (m + 1)) atTop (𝓝 0) :=
  squeeze_zero_norm (n77_a_norm_tau_succ_le' hp0 n)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1).const_mul (p ^ (-n)))

omit hp0 hp1 in
lemma n77_a_G_add (p : ℝ) (hp0 : 0 < p) {a b n : ℤ} (hab : a + b = 2 * n) :
    n77_a_G p a + n77_a_G p b = n77_a_G p a * n77_a_G p b + 1 + (((p ^ 2) ^ n : ℝ) : ℂ) := by
  have e : p ^ a * p ^ b = (p ^ 2) ^ n := by
    rw [← zpow_add₀ hp0.ne', hab, zpow_mul]; norm_cast
  simp only [n77_a_G]
  have e' : ((p ^ a : ℝ) : ℂ) * ((p ^ b : ℝ) : ℂ) = (((p ^ 2) ^ n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, e]
  linear_combination e' - (((p ^ a : ℝ) : ℂ) * ((p ^ b : ℝ) : ℂ)) * Complex.I_sq

omit hp1 in
/-- The summand of `A(n + 1) + A(n − 1) − (2 + qⁿ)A(n)` at `m + 1`. -/
lemma n77_a_tau_s (n : ℤ) (m : ℕ) :
    n77_a_tau p (n + 1) (m + 1) + n77_a_tau p (n - 1) (m + 1) -
        (2 + (((p ^ 2) ^ n : ℝ) : ℂ)) * n77_a_tau p n (m + 1) =
      n77_a_tau p n m + (1 + (((p ^ 2) ^ n : ℝ) : ℂ)) * n77_a_tau p n (m + 2) -
        (2 + (((p ^ 2) ^ n : ℝ) : ℂ)) * n77_a_tau p n (m + 1) := by
  rw [n77_a_tau_succ_n, n77_a_tau_pred_n, n77_a_tau_two p n m]
  have h := n77_a_G_add p hp0 (a := n - ((m + 1 : ℕ) : ℤ)) (b := n + ((m + 1 : ℕ) : ℤ)) (n := n)
    (by ring)
  rw [show n - 1 - (m : ℤ) = n - ((m + 1 : ℕ) : ℤ) by push_cast; ring,
    show n + 1 + (m : ℤ) = n + ((m + 1 : ℕ) : ℤ) by push_cast; ring]
  linear_combination n77_a_tau p n (m + 1 + 1) * h

omit hp1 in
lemma n77_a_tau_partial (n : ℤ) (N : ℕ) :
    ∑ m ∈ range (N + 1), (n77_a_tau p (n + 1) m + n77_a_tau p (n - 1) m -
        (2 + (((p ^ 2) ^ n : ℝ) : ℂ)) * n77_a_tau p n m) =
      -(((p ^ 2) ^ n : ℝ) : ℂ) - I * ((p ^ n : ℝ) : ℂ) - n77_a_tau p n N +
        (1 + (((p ^ 2) ^ n : ℝ) : ℂ)) * n77_a_tau p n (N + 1) := by
  induction N with
  | zero =>
    rw [sum_range_one, n77_a_tau_zero, n77_a_tau_zero, n77_a_tau_zero, n77_a_tau_one]
    have hG := n77_a_G_ne_zero p n
    have e : (1 + (((p ^ 2) ^ n : ℝ) : ℂ)) = (1 + I * ((p ^ n : ℝ) : ℂ)) * n77_a_G p n := by
      have : ((p ^ 2) ^ n : ℝ) = p ^ n * p ^ n := by
        rw [← zpow_add₀ hp0.ne', ← two_mul, zpow_mul]; norm_cast
      rw [n77_a_G, this]; push_cast
      linear_combination (((p : ℂ) ^ n) * ((p : ℂ) ^ n)) * Complex.I_sq
    rw [e]
    field_simp
    ring
  | succ N ih =>
    rw [sum_range_succ, ih, n77_a_tau_s hp0]
    ring

/-- `A(n + 1) + A(n − 1) − (2 + qⁿ)A(n) = −qⁿ − i·pⁿ` for `A(n) = Σ_m τ(n, m)`. -/
theorem n77_a_tau_rec (n : ℤ) :
    ∑' m, n77_a_tau p (n + 1) m + ∑' m, n77_a_tau p (n - 1) m -
        (2 + (((p ^ 2) ^ n : ℝ) : ℂ)) * ∑' m, n77_a_tau p n m =
      -(((p ^ 2) ^ n : ℝ) : ℂ) - I * ((p ^ n : ℝ) : ℂ) := by
  have s1 := n77_a_tau_summable hp0 hp1 (n + 1)
  have s2 := n77_a_tau_summable hp0 hp1 (n - 1)
  have s3 := (n77_a_tau_summable hp0 hp1 n).mul_left (2 + (((p ^ 2) ^ n : ℝ) : ℂ))
  have ht := (((s1.add s2).sub s3).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 2)
  have h0 : Tendsto (fun N : ℕ ↦ -(((p ^ 2) ^ n : ℝ) : ℂ) - I * ((p ^ n : ℝ) : ℂ) -
      n77_a_tau p n (N + 1) + (1 + (((p ^ 2) ^ n : ℝ) : ℂ)) * n77_a_tau p n (N + 1 + 1)) atTop
      (𝓝 (-(((p ^ 2) ^ n : ℝ) : ℂ) - I * ((p ^ n : ℝ) : ℂ) - 0 +
        (1 + (((p ^ 2) ^ n : ℝ) : ℂ)) * 0)) :=
    (tendsto_const_nhds.sub (n77_a_tau_tendsto hp0 hp1 n)).add
      (((n77_a_tau_tendsto hp0 hp1 n).comp (tendsto_add_atTop_nat 1)).const_mul _)
  have e := tendsto_nhds_unique ht
    (h0.congr fun N ↦ (n77_a_tau_partial hp0 n (N + 1)).symm)
  simp only [sub_zero, mul_zero, add_zero] at e
  rw [← s1.tsum_add s2, ← tsum_mul_left, ← (s1.add s2).tsum_sub s3]
  exact e

/-- `X(n + 1) + X(n − 1) = (2 + qⁿ)X(n) − qⁿ`. -/
theorem n77_a_X_rec (n : ℤ) :
    n77_a_X p (n + 1) + n77_a_X p (n - 1) = (2 + (p ^ 2) ^ n) * n77_a_X p n - (p ^ 2) ^ n := by
  have h := congrArg Complex.re (n77_a_tau_rec hp0 hp1 n)
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.add_im, zero_mul, sub_zero, add_zero, mul_zero] at h
  rw [n77_a_X, n77_a_X, n77_a_X]
  linarith

/-- `|X(−k) − 1| ≤ p^k/(1 − p)`. -/
lemma n77_a_X_neg_near (k : ℕ) : |n77_a_X p (-k) - 1| ≤ p ^ k / (1 - p) := by
  have hs := n77_a_tau_summable hp0 hp1 (-k)
  rw [n77_a_X, hs.tsum_eq_zero_add, n77_a_tau_zero, Complex.add_re, Complex.one_re,
    add_sub_cancel_left]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hg := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left (p ^ k)
  refine (tsum_of_norm_bounded hg fun m ↦ ?_).trans_eq (by ring)
  refine (n77_a_norm_tau_succ_le' hp0 _ m).trans_eq ?_
  simp

lemma n77_a_tau_sub_one {N m : ℕ} (hm : m ≤ N) :
    ‖n77_a_tau p N m - 1‖ ≤ Real.exp (1 / (1 - p)) / (1 - p) * p ^ (N + 1 - m) := by
  have h1p : 0 < 1 - p := by linarith
  set P := ∏ j ∈ range m, n77_a_G p ((N : ℤ) + 1 + 2 * j - m) with hP
  have hP0 : P ≠ 0 := prod_ne_zero_iff.2 fun j _ ↦ n77_a_G_ne_zero p _
  have ht : n77_a_tau p N m = P⁻¹ := by rw [n77_a_tau, hP, prod_inv_distrib]
  have hPn : ‖P⁻¹‖ ≤ 1 := ht ▸ n77_a_norm_tau_le_one p N m
  have e : n77_a_tau p N m - 1 = P⁻¹ * (1 - P) := by rw [ht]; field_simp
  have hexp : ∀ j ∈ range m, ((N : ℤ) + 1 + 2 * j - m) = ((N + 1 - m + 2 * j : ℕ) : ℤ) :=
    fun j _ ↦ by omega
  have hsum : ∑ j ∈ range m, ‖-(I * ((p ^ ((N : ℤ) + 1 + 2 * j - m) : ℝ) : ℂ))‖ ≤
      p ^ (N + 1 - m) / (1 - p) := by
    have e2 : ∀ j ∈ range m, ‖-(I * ((p ^ ((N : ℤ) + 1 + 2 * j - m) : ℝ) : ℂ))‖ ≤
        p ^ (N + 1 - m) * p ^ j := fun j hj ↦ by
      rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, hexp j hj,
        zpow_natCast, Real.norm_of_nonneg (by positivity), ← pow_add]
      exact pow_le_pow_of_le_one hp0.le hp1.le (by omega)
    refine (sum_le_sum e2).trans ?_
    rw [← mul_sum, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (n77_a_geom_le p hp0.le hp1 m) (by positivity)
  have hPm : ‖P - 1‖ ≤ Real.exp (p ^ (N + 1 - m) / (1 - p)) - 1 := by
    have := (range m).norm_prod_one_add_sub_one_le
      fun j ↦ -(I * ((p ^ ((N : ℤ) + 1 + 2 * j - m) : ℝ) : ℂ))
    simp only [← sub_eq_add_neg] at this
    exact this.trans (by gcongr)
  have hx : p ^ (N + 1 - m) / (1 - p) ≤ 1 / (1 - p) :=
    div_le_div_of_nonneg_right (pow_le_one₀ hp0.le hp1.le) h1p.le
  have hE := n77_a_exp_sub_one_le (by positivity) hx
  rw [e, norm_mul, norm_sub_rev]
  calc ‖P⁻¹‖ * ‖P - 1‖ ≤ 1 * (p ^ (N + 1 - m) / (1 - p) * Real.exp (1 / (1 - p))) := by
        gcongr; exact hPm.trans hE
    _ = _ := by ring

/-- `|X(N) − (N + 1)| ≤ C` for `N ≥ 0`. -/
theorem n77_a_X_near : ∃ C : ℝ, ∀ N : ℕ, |n77_a_X p N - (N + 1)| ≤ C := by
  have h1p : 0 < 1 - p := by linarith
  set K := Real.exp (1 / (1 - p)) / (1 - p)
  have hK : 0 ≤ K := by positivity
  refine ⟨K * (1 / (1 - p)) + 1 / (1 - p), fun N ↦ ?_⟩
  have hs := n77_a_tau_summable hp0 hp1 N
  have hhead : ‖∑ m ∈ range (N + 1), n77_a_tau p N m - (N + 1 : ℂ)‖ ≤ K * (1 / (1 - p)) := by
    have e : ∑ m ∈ range (N + 1), n77_a_tau p N m - (N + 1 : ℂ) =
        ∑ m ∈ range (N + 1), (n77_a_tau p N m - 1) := by
      rw [sum_sub_distrib]; simp
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun m hm ↦ n77_a_tau_sub_one hp0 hp1
      (Nat.lt_succ_iff.1 (mem_range.1 hm))).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [show ∑ m ∈ range (N + 1), p ^ (N + 1 - m) = ∑ m ∈ range (N + 1), p * p ^ (N + 1 - 1 - m)
      from sum_congr rfl fun m hm ↦ by
        rw [← pow_succ']; congr 1; have := mem_range.1 hm; omega,
      ← mul_sum, sum_range_reflect (fun k ↦ p ^ k) (N + 1)]
    calc p * ∑ k ∈ range (N + 1), p ^ k ≤ 1 * (1 / (1 - p)) :=
          mul_le_mul hp1.le (n77_a_geom_le p hp0.le hp1 _) (sum_nonneg fun _ _ ↦ by positivity)
            zero_le_one
      _ = _ := one_mul _
  have htail : ‖∑' j, n77_a_tau p N (j + (N + 1))‖ ≤ 1 / (1 - p) := by
    have hg := hasSum_geometric_of_lt_one hp0.le hp1
    refine (tsum_of_norm_bounded hg fun j ↦ ?_).trans_eq (by rw [one_div])
    rw [show j + (N + 1) = (j + N) + 1 by ring]
    refine (n77_a_norm_tau_succ_le hp0 N (j + N)).trans_eq ?_
    rw [show ((j + N : ℕ) : ℤ) - N = (j : ℤ) by push_cast; ring, zpow_natCast]
  rw [n77_a_X, ← hs.sum_add_tsum_nat_add (N + 1)]
  have e : (∑ m ∈ range (N + 1), n77_a_tau p N m + ∑' j, n77_a_tau p N (j + (N + 1))).re -
      (N + 1) = ((∑ m ∈ range (N + 1), n77_a_tau p N m - (N + 1 : ℂ)) +
        ∑' j, n77_a_tau p N (j + (N + 1))).re := by
    simp; ring
  rw [e]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add hhead htail))

end X

/-! ### `E = X − 1 − L` vanishes -/

/-- `E(n) = X(n) − 1 − L(n)`, `q = p²`. -/
def n77_a_E (p : ℝ) (n : ℤ) : ℝ := n77_a_X p n - 1 - n77_a_L (p ^ 2) n

/-- `X(n) = 1 + L(n)` for all `n ∈ ℤ`: `E` solves `E(n + 1) + E(n − 1) = (2 + qⁿ)E(n)`, is
bounded on `ℕ` and tends to `0` at `−∞`. -/
theorem n77_a_E_eq_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℤ) : n77_a_E p n = 0 := by
  have hq0 : 0 < p ^ 2 := by positivity
  have hq1 : p ^ 2 < 1 := by nlinarith
  obtain ⟨CL, hCL⟩ := n77_a_L_near hq0 hq1
  obtain ⟨CX, hCX⟩ := n77_a_X_near hp0 hp1
  refine eq_zero_of_two_add_mul (c := fun n ↦ (p ^ 2) ^ n) (fun n ↦ (zpow_pos hq0 n).le)
    (fun n ↦ ?_) (B := CX + CL + 1) (fun N ↦ ?_) ?_ n
  · simp only [n77_a_E]
    have h1 := n77_a_X_rec hp0 hp1 n
    have h2 := n77_a_L_rec hq0 hq1 n
    linarith
  · have h1 := hCX N
    have h2 := hCL N
    rw [n77_a_E, show n77_a_X p N - 1 - n77_a_L (p ^ 2) N =
      (n77_a_X p N - (N + 1)) - (n77_a_L (p ^ 2) N - (N + 1)) - 1 by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_one]
    linarith [(abs_sub (n77_a_X p N - (N + 1)) (n77_a_L (p ^ 2) N - (N + 1)))]
  · have hX : Tendsto (fun k : ℕ ↦ n77_a_X p (-k) - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ (n77_a_X_neg_near hp0 hp1 k)) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1).div_const (1 - p)
    have hL : Tendsto (fun k : ℕ ↦ n77_a_L (p ^ 2) (-k)) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ n77_a_L_nonneg hq0 hq1 _) (fun k ↦ n77_a_L_neg_le hq0 hq1 k) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).div_const (1 - p ^ 2)
    simpa [n77_a_E] using hX.sub hL

end MockTheta.N77
