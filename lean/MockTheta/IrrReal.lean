module

public import MockTheta.IrrDegree
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# v239 §2–3 at `δ = 1`, `a = 0`, real side: the identity `B ξ − A = W_k R_M(z_k)` and the sizes

For real `x` with `|x| ≤ 1/2` (later `x = 1/b`, `|b| ≥ 2`, either sign):
`G(z) = Σ (x; x)_n zⁿ`, `ξ = G(x)`; `(x; x)_N → 1 − x ξ` (Euler's product); the identity (2.1)
of v239, `B_{M,k} ξ − A_{M,k} = W_k R_M(z_k)` with `R_M(z) = Σ_{t ≥ 0} r_{2M+1+t} z^{2M+1+t}`;
the ratio of consecutive terms of `R_M(z)` is at most `1/4` in absolute value for
`|z| ≤ 1/18`, so `(2/3)|T_0| ≤ |R_M(z)| ≤ (4/3)|T_0|`; `(|x|; |x|)_n ≤ (x; x)_n ≤
1/(|x|; |x|)_n` gives `1/4 ≤ (x; x)_n ≤ 4`, so `|B_{M,k}| ≤ 1024(M+1)`.
-/

@[expose] public section

open Finset Filter Topology

namespace MockTheta.V239

section pos

/-! ### `0 ≤ y ≤ 1/2` -/

variable {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
include hx0 hx

lemma poch_nonneg' (s n : ℕ) : 0 ≤ poch x s n :=
  prod_nonneg fun i _ ↦ sub_nonneg.2 (pow_le_one₀ hx0 (by linarith))

lemma poch_le_one' (s n : ℕ) : poch x s n ≤ 1 :=
  prod_le_one₀ (fun i _ ↦ sub_nonneg.2 (pow_le_one₀ hx0 (by linarith)))
    fun i _ ↦ by linarith [pow_nonneg hx0 (s + i)]

omit hx0 hx in
lemma one_sub_sum_le_prod (a : ℕ → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) :
    ∀ n, 1 - ∑ i ∈ range n, a i ≤ ∏ i ∈ range n, (1 - a i)
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_sum_le_prod a h0 h1 n
    have hP1 : ∏ i ∈ range n, (1 - a i) ≤ 1 :=
      prod_le_one₀ (fun i _ ↦ sub_nonneg.2 (h1 i)) fun i _ ↦ by linarith [h0 i]
    rw [prod_range_succ, sum_range_succ]
    nlinarith [h0 n, h1 n]

lemma qc_ge (n : ℕ) : 1 / 4 ≤ qc x n := by
  rcases n with _ | n
  · norm_num [qc, poch]
  have hx1 : x < 1 := by linarith
  have e : qc x (n + 1) = (1 - x) * poch x 2 n := by
    rw [qc, add_comm n 1, poch_add]; simp [poch]
  have h1 := one_sub_sum_le_prod (fun i ↦ x ^ (2 + i)) (fun i ↦ pow_nonneg hx0 _)
    (fun i ↦ pow_le_one₀ hx0 hx1.le) n
  have hS : (∑ i ∈ range n, x ^ (2 + i)) * (1 - x) ≤ x ^ 2 := by
    have : (∑ i ∈ range n, x ^ (2 + i)) * (1 - x) = x ^ 2 * (1 - x ^ n) := by
      simp_rw [pow_add]
      rw [← mul_sum, mul_assoc, ← neg_sub x 1, mul_neg, geom_sum_mul]; ring
    rw [this]; nlinarith [pow_nonneg hx0 n, sq_nonneg x]
  rw [e]
  simp only [poch] at h1 ⊢
  nlinarith

/-- `1/4 ≤ (y; y)_n` gives `1/4 ≤ (y^s; y)_n` for `s ≥ 1`. -/
lemma poch_ge {s : ℕ} (hs : 1 ≤ s) (n : ℕ) : 1 / 4 ≤ poch x s n := by
  have e := poch_add x 1 (s - 1) n
  rw [show 1 + (s - 1) = s by omega] at e
  have h1 := qc_ge hx0 hx (s - 1 + n)
  have h2 := poch_le_one' hx0 hx 1 (s - 1)
  have h3 := poch_nonneg' hx0 hx s n
  rw [qc, e] at h1
  nlinarith

end pos

section bounds

/-! ### `|x| ≤ 1/2` -/

variable {x : ℝ} (hx : |x| ≤ 1 / 2)
include hx

/-- `(|x|^s; |x|)_n ≤ (x^s; x)_n ≤ 1/(|x|^s; |x|)_n`. -/
lemma poch_abs_bounds (s : ℕ) : ∀ n, poch |x| s n ≤ poch x s n ∧
    poch x s n * poch |x| s n ≤ 1
  | 0 => by simp [poch]
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := poch_abs_bounds s n
    have hy0 := abs_nonneg x
    have hp0 := poch_nonneg' hy0 (by linarith) s n
    set a := |x| ^ (s + n)
    have ha0 : 0 ≤ a := pow_nonneg hy0 _
    have ha1 : a ≤ 1 := pow_le_one₀ hy0 (by linarith)
    have hxa : |x ^ (s + n)| = a := abs_pow x _
    have hf1 : 1 - a ≤ 1 - x ^ (s + n) := by linarith [le_abs_self (x ^ (s + n))]
    have hf2 : 1 - x ^ (s + n) ≤ 1 + a := by linarith [neg_abs_le (x ^ (s + n))]
    simp only [poch, prod_range_succ] at ih1 ih2 hp0 ⊢
    refine ⟨by nlinarith, ?_⟩
    have hP0 : 0 ≤ ∏ i ∈ range n, (1 - x ^ (s + i)) := le_trans hp0 ih1
    have : (1 - x ^ (s + n)) * (1 - a) ≤ 1 := by nlinarith
    calc (∏ i ∈ range n, (1 - x ^ (s + i))) * (1 - x ^ (s + n)) *
          ((∏ i ∈ range n, (1 - |x| ^ (s + i))) * (1 - a))
        = ((∏ i ∈ range n, (1 - x ^ (s + i))) * ∏ i ∈ range n, (1 - |x| ^ (s + i))) *
          ((1 - x ^ (s + n)) * (1 - a)) := by ring
      _ ≤ 1 * 1 := by
          apply mul_le_mul ih2 this (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      _ = 1 := by norm_num

lemma poch_abs_ge {s : ℕ} (hs : 1 ≤ s) (n : ℕ) : 1 / 4 ≤ poch x s n :=
  (poch_ge (abs_nonneg x) hx hs n).trans (poch_abs_bounds hx s n).1

lemma poch_abs_le {s : ℕ} (hs : 1 ≤ s) (n : ℕ) : poch x s n ≤ 4 := by
  have h1 := poch_ge (abs_nonneg x) hx hs n
  have h2 := (poch_abs_bounds hx s n).2
  have h3 := poch_abs_ge hx hs n
  nlinarith

lemma qc_ge' (n : ℕ) : 1 / 4 ≤ qc x n := poch_abs_ge hx le_rfl n

lemma qc_le (n : ℕ) : qc x n ≤ 4 := poch_abs_le hx le_rfl n

lemma qc_pos' (n : ℕ) : 0 < qc x n := by linarith [qc_ge' hx n]

lemma qbin_bounds {M j : ℕ} (hj : j ≤ M) : 0 ≤ qbin x M j ∧ qbin x M j ≤ 64 := by
  have h := qbin_mul_qc x M j hj
  have h1 := qc_ge' hx j; have h2 := qc_ge' hx (M - j)
  have h3 := qc_le hx M; have h4 := qc_pos' hx M
  have hp : 1 / 16 ≤ qc x j * qc x (M - j) := by nlinarith
  constructor
  · by_contra hn; push Not at hn; nlinarith
  · by_contra hn; push Not at hn; nlinarith

lemma abs_eP_le {M j : ℕ} (hj : j ≤ M) : |eP x M j| ≤ 256 := by
  obtain ⟨hq0, hq1⟩ := qbin_bounds hx hj
  have hp0 := (poch_abs_ge hx (s := M + 2 - j) (by omega) j)
  have hp1 := poch_abs_le hx (s := M + 2 - j) (by omega) j
  have hxc : |x| ^ (j.choose 2) ≤ 1 := pow_le_one₀ (abs_nonneg x) (by linarith)
  rw [eP, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
    abs_of_nonneg hq0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ poch x (M + 2 - j) j)]
  calc |x| ^ (j.choose 2) * qbin x M j * poch x (M + 2 - j) j ≤ 1 * 64 * 4 := by gcongr
    _ = 256 := by norm_num

lemma abs_QM_le (M : ℕ) {z : ℝ} (hz : |z| ≤ 1) : |QM x M z| ≤ 256 * (M + 1) := by
  unfold QM
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ j ∈ range (M + 1), |eP x M j * z ^ j| ≤ 256 := fun j hj ↦ by
    rw [abs_mul, abs_pow]
    calc |eP x M j| * |z| ^ j ≤ 256 * 1 := by
          gcongr
          · exact abs_eP_le hx (Nat.lt_succ_iff.1 (mem_range.1 hj))
          · exact pow_le_one₀ (abs_nonneg z) hz
      _ = 256 := by ring
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

lemma abs_Bp_le (M k : ℕ) : |Bp x M k| ≤ 1024 * (M + 1) := by
  rw [Bp, abs_mul, Vk_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (qc_pos' hx k)]
  have h1 := abs_QM_le hx M (z := x ^ (k + 1))
    (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) (by linarith))
  calc |QM x M (x ^ (k + 1))| * qc x k ≤ 256 * (M + 1) * 4 :=
        mul_le_mul h1 (qc_le hx k) (qc_pos' hx k).le (by positivity)
    _ = _ := by ring

end bounds

/-! ### The series -/

/-- `G(z) = Σ (x; x)_n zⁿ`. -/
noncomputable def Gs (x z : ℝ) : ℝ := ∑' n, qc x n * z ^ n

section series

variable {x : ℝ} (hx : |x| ≤ 1 / 2)
include hx

lemma norm_qc_mul_le (z : ℝ) (n : ℕ) : ‖qc x n * z ^ n‖ ≤ 4 * |z| ^ n := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (qc_pos' hx n)]
  gcongr; exact qc_le hx n

lemma hasSum_Gs {z : ℝ} (hz1 : |z| < 1) :
    HasSum (fun n ↦ qc x n * z ^ n) (Gs x z) :=
  (Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg z) hz1).mul_left 4)
    (norm_qc_mul_le hx z)).hasSum

lemma Gs_func {z : ℝ} (hz1 : |z| < 1) :
    (1 - z) * Gs x z + x * z * Gs x (x * z) - 1 = 0 := by
  have hxz1 : |x * z| < 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg z]
  have t1 := (hasSum_Gs hx hz1).tendsto_sum_nat
  have t2 := (hasSum_Gs hx hxz1).tendsto_sum_nat
  have hL : Tendsto (fun L ↦ (1 - z) * Gt x L z + x * z * Gt x L (x * z) - 1) atTop
      (𝓝 ((1 - z) * Gs x z + x * z * Gs x (x * z) - 1)) :=
    ((t1.const_mul _).add (t2.const_mul _)).sub_const _
  have hR : Tendsto (fun L ↦ -(qc x L * z ^ L)) atTop (𝓝 0) := by
    have hz : Tendsto (fun L ↦ 4 * |z| ^ L) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg z) hz1).const_mul 4
    have : Tendsto (fun L ↦ qc x L * z ^ L) atTop (𝓝 0) :=
      squeeze_zero_norm (norm_qc_mul_le hx z) hz
    simpa using this.neg
  exact tendsto_nhds_unique (hL.congr fun L ↦ Gt_func x z L) hR

/-- Euler's product: `(x; x)_N → 1 − x G(x)`. -/
lemma tendsto_qc : Tendsto (fun N ↦ qc x N) atTop (𝓝 (1 - x * Gs x x)) := by
  have e : ∀ N, qc x N = 1 - x * ∑ n ∈ range N, qc x n * x ^ n := by
    intro N
    induction N with
    | zero => simp [qc, poch]
    | succ N ih => rw [qc_succ, sum_range_succ, ih]; ring
  have h := ((hasSum_Gs hx (by linarith)).tendsto_sum_nat.const_mul x).const_sub 1
  exact h.congr fun N ↦ (e N).symm

/-- The terms `r_{2M+1+t} z^{2M+1+t}` of `R_M(z)` (Lemma P320 (b) at `a = 0`). -/
noncomputable def Tr (x : ℝ) (M : ℕ) (z : ℝ) (t : ℕ) : ℝ :=
  x ^ (M * (M + 1)) * qc x (M + 1 + t) * poch x (t + 1) M * z ^ (2 * M + 1 + t)

/-- `Q_M(z) G(z) − P_M(z) = Σ_t r_{2M+1+t} z^{2M+1+t}`. -/
lemma hasSum_Tr (M : ℕ) {z : ℝ} (hz1 : |z| < 1) :
    HasSum (Tr x M z) (QM x M z * Gs x z - PM x M z) := by
  have hG := hasSum_Gs hx hz1
  set f : ℕ → ℕ → ℝ := fun j m ↦ if j ≤ m then eP x M j * qc x (m - j) * z ^ m else 0
  have hf : ∀ j ∈ range (M + 1), HasSum (f j) (eP x M j * z ^ j * Gs x z) := by
    intro j _
    rw [← hasSum_nat_add_iff' j]
    have h0 : ∑ i ∈ range j, f j i = 0 :=
      sum_eq_zero fun i hi ↦ by simp [f, show ¬ j ≤ i by have := mem_range.1 hi; omega]
    rw [h0, sub_zero]
    have := hG.mul_left (eP x M j * z ^ j)
    refine this.congr_fun fun n ↦ ?_
    simp only [f, ite_eq_left (show j ≤ n + j by omega), Nat.add_sub_cancel, pow_add]; ring
  have hQG := hasSum_sum hf
  rw [← sum_mul] at hQG
  have hP : HasSum (fun m ↦ if m < M + 1 then pP x M m * z ^ m else 0) (PM x M z) := by
    have : HasSum (fun m ↦ if m < M + 1 then pP x M m * z ^ m else 0)
        (∑ m ∈ range (M + 1), if m < M + 1 then pP x M m * z ^ m else 0) :=
      hasSum_sum_of_ne_finset_zero (fun m hm ↦ by simp only [mem_range] at hm; simp [hm])
    rw [PM]; convert this using 1
    exact sum_congr rfl fun m hm ↦ by simp [mem_range.1 hm]
  have hD := hQG.sub hP
  have hcoef : ∀ m, ∑ j ∈ range (M + 1), f j m - (if m < M + 1 then pP x M m * z ^ m else 0) =
      if m < M + 1 then 0 else Sc x M m * z ^ m := by
    intro m
    simp only [f]
    rw [← sum_filter]
    split_ifs with hm
    · rw [show (range (M + 1)).filter (· ≤ m) = range (m + 1) by
        ext j; simp only [mem_filter, mem_range]; omega, pP, sum_mul, sub_self]
    · rw [filter_true_of_mem fun j hj ↦ by have := mem_range.1 hj; omega, Sc, sum_mul,
        sub_zero]
  rw [QM]
  simp_rw [hcoef] at hD
  have h0 : ∑ i ∈ range (M + 1), (if i < M + 1 then (0 : ℝ) else Sc x M i * z ^ i) = 0 :=
    sum_eq_zero fun i hi ↦ ite_eq_left (mem_range.1 hi)
  rw [← hasSum_nat_add_iff' (M + 1), h0, sub_zero] at hD
  have h1 : ∑ n ∈ range M, (if n + (M + 1) < M + 1 then (0 : ℝ) else
      Sc x M (n + (M + 1)) * z ^ (n + (M + 1))) = 0 := sum_eq_zero fun n hn ↦ by
    rw [ite_eq_right (by omega), add_comm n (M + 1), Sc_eq, ite_eq_left (mem_range.1 hn),
      zero_mul]
  rw [← hasSum_nat_add_iff' M, h1, sub_zero] at hD
  refine hD.congr_fun fun t ↦ ?_
  rw [ite_eq_right (by omega), show t + M + (M + 1) = M + 1 + (M + t) by omega, Sc_eq,
    ite_eq_right (by omega), Tr, show M + t + 1 = M + 1 + t by omega,
    show M + 1 + t - M = t + 1 by omega, show M + 1 + (M + t) = 2 * M + 1 + t by omega]

lemma abs_Tr_succ_le (M : ℕ) {z : ℝ} (hz : |z| ≤ 1 / 18) (t : ℕ) :
    |Tr x M z (t + 1)| ≤ |Tr x M z t| / 4 := by
  unfold Tr
  have hy0 := abs_nonneg x
  have hq : |qc x (M + 1 + (t + 1))| ≤ 3 / 2 * |qc x (M + 1 + t)| := by
    rw [show M + 1 + (t + 1) = M + 1 + t + 1 by omega, qc_succ, abs_mul]
    have : |1 - x ^ (M + 1 + t + 1)| ≤ 3 / 2 := by
      have := abs_sub (1 : ℝ) (x ^ (M + 1 + t + 1))
      have : |x ^ (M + 1 + t + 1)| ≤ 1 / 2 := by
        rw [abs_pow]; exact (pow_le_of_le_one hy0 (by linarith) (by omega)).trans hx
      rw [abs_one] at *; linarith
    have := abs_nonneg (qc x (M + 1 + t))
    nlinarith
  have hpe : poch x (t + 1 + 1) M * (1 - x ^ (t + 1)) =
      poch x (t + 1) M * (1 - x ^ (t + 1 + M)) := by
    have a := poch_add x (t + 1) 1 M
    have b := poch_add x (t + 1) M 1
    rw [add_comm 1 M] at a
    simp only [poch, range_one, prod_singleton, add_zero] at a b
    simp only [poch]
    linear_combination b - a
  have hp : |poch x (t + 1 + 1) M| ≤ 3 * |poch x (t + 1) M| := by
    have e := congrArg abs hpe
    rw [abs_mul, abs_mul] at e
    have h1 : 1 / 2 ≤ |1 - x ^ (t + 1)| := by
      have := abs_sub_abs_le_abs_sub 1 (x ^ (t + 1))
      have : |x ^ (t + 1)| ≤ 1 / 2 := by
        rw [abs_pow]; exact (pow_le_of_le_one hy0 (by linarith) (by omega)).trans hx
      rw [abs_one] at *; linarith
    have h2 : |1 - x ^ (t + 1 + M)| ≤ 3 / 2 := by
      have := abs_sub (1 : ℝ) (x ^ (t + 1 + M))
      have : |x ^ (t + 1 + M)| ≤ 1 / 2 := by
        rw [abs_pow]; exact (pow_le_of_le_one hy0 (by linarith) (by omega)).trans hx
      rw [abs_one] at *; linarith
    have := abs_nonneg (poch x (t + 1) M)
    have := abs_nonneg (poch x (t + 1 + 1) M)
    nlinarith
  rw [show 2 * M + 1 + (t + 1) = 2 * M + 1 + t + 1 by omega, pow_succ]
  simp only [abs_mul, abs_pow]
  have h0 : 0 ≤ |x| ^ (M * (M + 1)) := pow_nonneg hy0 _
  have hw : 0 ≤ |z| ^ (2 * M + 1 + t) := pow_nonneg (abs_nonneg z) _
  calc |x| ^ (M * (M + 1)) * |qc x (M + 1 + (t + 1))| * |poch x (t + 1 + 1) M| *
        (|z| ^ (2 * M + 1 + t) * |z|)
      ≤ |x| ^ (M * (M + 1)) * (3 / 2 * |qc x (M + 1 + t)|) * (3 * |poch x (t + 1) M|) *
        (|z| ^ (2 * M + 1 + t) * (1 / 18)) := by gcongr
    _ = _ := by ring

lemma abs_Tr_le (M : ℕ) {z : ℝ} (hz : |z| ≤ 1 / 18) :
    ∀ t, |Tr x M z t| ≤ |Tr x M z 0| * (1 / 4) ^ t
  | 0 => by simp
  | t + 1 => by
    have := abs_Tr_succ_le hx M hz t
    have := abs_Tr_le M hz t
    rw [pow_succ]; linarith

/-- `(2/3)|T_0| ≤ |R_M(z)| ≤ (4/3)|T_0|`. -/
lemma R_bounds (M : ℕ) {z : ℝ} (hz : |z| ≤ 1 / 18) :
    2 / 3 * |Tr x M z 0| ≤ |QM x M z * Gs x z - PM x M z| ∧
      |QM x M z * Gs x z - PM x M z| ≤ 4 / 3 * |Tr x M z 0| := by
  have hR := hasSum_Tr hx M (z := z) (by linarith)
  have hR1 := (hasSum_nat_add_iff' 1).2 hR
  simp only [range_one, sum_singleton] at hR1
  have hg : HasSum (fun t ↦ |Tr x M z 0| * (1 / 4) ^ (t + 1)) (|Tr x M z 0| / 3) := by
    have := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (|Tr x M z 0| * (1 / 4))
    convert this using 1
    · ext t; ring
    · norm_num; ring
  have hle := hR1.norm_le_of_bounded hg fun t ↦ by
    rw [Real.norm_eq_abs]; exact abs_Tr_le hx M hz (t + 1)
  rw [Real.norm_eq_abs] at hle
  have a1 := abs_sub_abs_le_abs_sub (QM x M z * Gs x z - PM x M z) (Tr x M z 0)
  have a2 := abs_sub_abs_le_abs_sub (Tr x M z 0) (QM x M z * Gs x z - PM x M z)
  rw [abs_sub_comm (Tr x M z 0)] at a2
  constructor <;> linarith

lemma Tr_zero_bounds (M : ℕ) (z : ℝ) :
    |x| ^ (M * (M + 1)) * |z| ^ (2 * M + 1) / 16 ≤ |Tr x M z 0| ∧
      |Tr x M z 0| ≤ 16 * (|x| ^ (M * (M + 1)) * |z| ^ (2 * M + 1)) := by
  unfold Tr
  have e : poch x (0 + 1) M = qc x M := rfl
  rw [e, add_zero]
  simp only [abs_mul, abs_pow]
  rw [abs_of_pos (qc_pos' hx (M + 1)), abs_of_pos (qc_pos' hx M)]
  have h1 := qc_ge' hx (M + 1); have h2 := qc_ge' hx M
  have h3 := qc_le hx (M + 1); have h4 := qc_le hx M
  have ha : 0 ≤ |x| ^ (M * (M + 1)) * |z| ^ (2 * M + 1) := by positivity
  constructor
  · nlinarith [mul_le_mul h1 h2 (by norm_num) (by linarith)]
  · nlinarith [mul_le_mul h3 h4 (by linarith) (by norm_num)]

/-- **(2.1) of v239** at `δ = 1`, `a = 0`: `B_{M,k} ξ − A_{M,k} = W_k R_M(z_k)`, `ξ = G(x)`. -/
theorem Bp_xi_sub_Ap (M k : ℕ) :
    Bp x M k * Gs x x - Ap x M k =
      Wk x k * (QM x M (x ^ (k + 1)) * Gs x (x ^ (k + 1)) - PM x M (x ^ (k + 1))) := by
  set g : ℕ → ℝ := fun i ↦ Gs x (x ^ (i + 1))
  have hg : ∀ i, (1 - x ^ (i + 1)) * g i = 1 - x ^ (i + 2) * g (i + 1) := by
    intro i
    have h := Gs_func hx (z := x ^ (i + 1))
      (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) (by linarith) (by omega))
    rw [show x * x ^ (i + 1) = x ^ (i + 2) by ring] at h
    simp only [g]
    linear_combination h
  have hit := iterate x g hg k
  simp only [g, zero_add, pow_one] at hit
  rw [Bp, Ap, Vk_eq] at *
  linear_combination (-(QM x M (x ^ (k + 1)))) * hit

end series

end MockTheta.V239
