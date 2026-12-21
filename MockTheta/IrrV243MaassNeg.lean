module

public import MockTheta.IrrV243MaassThm
import Mathlib.Tactic

/-!
# v243 Theorem 261 (e) for every `|b| ≥ 2`

`IrrV243MaassThm` proves Theorem 261 (e) for `b ≥ 2`; its real bounds use `0 < x = 1/b`. Here
they are redone for `0 < |x| ≤ 1/2`, with absolute values throughout:

* `1/3 ≤ |(a Q^k; Q)_n| ≤ 3` whenever `|a| Q^k ≤ 1/2`, `0 ≤ Q ≤ 1/4` (`mn243_abs_apoch`), which
  replaces the positivity of all `q`-Pochhammer symbols;
* `G_{Qb}(z; Q)` converges for `|z| < 1`, `|b| ≤ 1/2`, and satisfies v239 Lemma P320 (a)
  (`mn243_GA_func`), so `B_{M,k} ξ − A_{M,k} = W_k R_M(z_k)` (`mn243_xi_sub`);
* the terms `T_t` of `R_M(z)` satisfy `|T_{t+1}| ≤ |T_t|/5` for `|z| ≤ 1/8` (the paper's ratio
  `(1 + |q|²)²|q|^{2k+1}/((1 − |q|²)(1 − |q|ˢ))`), so `(3/4)|T_0| ≤ |R_M(z)| ≤ (5/4)|T_0|`, and
  `|x|^{E}/4096 ≤ |W_k R_M(z_k)| ≤ 4096 |x|^{E}` (`mn243_WA_RA_bounds`); `|B_{M,k}| ≤ 2304 (M+1)`;
* Fine's transformation `G_{−q³}(q; q²) = (1 + q)/(1 − q) · K(q)`, hence
  `W₂(q) = −2q/(1 + q) · G_{−q³}(q; q²)`, for `|q| ≤ 1/2` (`mn243_W2s_eq`), and
  `L(q) = q/(1 + q²) · G_{−q⁴}(q; q²)` for every `q` (`mn243_Ls_eq`);
* the criterion `irr_of_pade_abs` then gives Theorem 261 (e) for `|b| ≥ 2` (`theorem261e_abs`).
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace MockTheta.V243

open MockTheta.V239

/-! ### `|(a Q^k; Q)_n|` -/

/-- `1/3 ≤ |(a Q^k; Q)_n| ≤ 3` when `|a| Q^k ≤ 1/2` and `0 ≤ Q ≤ 1/4`. -/
lemma mn243_abs_apoch {a Q : ℝ} (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 / 4) {k : ℕ}
    (hk : |a| * Q ^ k ≤ 1 / 2) (n : ℕ) :
    1 / 3 ≤ |apoch a Q k n| ∧ |apoch a Q k n| ≤ 3 := by
  set y : ℕ → ℝ := fun i ↦ |a| * Q ^ k * Q ^ i with hy
  have hck0 : 0 ≤ |a| * Q ^ k := by positivity
  have hy0 : ∀ i, 0 ≤ y i := fun i ↦ by positivity
  have hy1 : ∀ i, y i ≤ 1 / 2 := fun i ↦ by
    have : Q ^ i ≤ 1 := pow_le_one₀ hQ0 (by linarith)
    simp only [hy]; nlinarith [pow_nonneg hQ0 i]
  have hS : ∑ i ∈ range n, y i ≤ 2 / 3 := by
    have hg : (∑ i ∈ range n, Q ^ i) * (1 - Q) = 1 - Q ^ n := geom_sum_mul_neg Q n
    have hs0 : 0 ≤ ∑ i ∈ range n, Q ^ i := sum_nonneg fun i _ ↦ pow_nonneg hQ0 i
    have : ∑ i ∈ range n, Q ^ i ≤ 4 / 3 := by nlinarith [pow_nonneg hQ0 n]
    simp only [hy]; rw [← mul_sum]; nlinarith
  have habs : |apoch a Q k n| = ∏ i ∈ range n, |1 - a * Q ^ (k + i)| := by
    rw [apoch, abs_prod]
  have hf : ∀ i, 1 - y i ≤ |1 - a * Q ^ (k + i)| ∧ |1 - a * Q ^ (k + i)| ≤ 1 + y i := by
    intro i
    have e : |a * Q ^ (k + i)| = y i := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hQ0 _)]; simp only [hy]; ring
    constructor
    · have := abs_sub_abs_le_abs_sub 1 (a * Q ^ (k + i)); rw [abs_one, e] at this; exact this
    · have := abs_sub (1 : ℝ) (a * Q ^ (k + i)); rw [abs_one, e] at this; exact this
  rw [habs]
  constructor
  · calc (1 : ℝ) / 3 ≤ 1 - ∑ i ∈ range n, y i := by linarith
      _ ≤ ∏ i ∈ range n, (1 - y i) :=
        one_sub_sum_le_prod y hy0 (fun i ↦ by linarith [hy1 i]) n
      _ ≤ ∏ i ∈ range n, |1 - a * Q ^ (k + i)| :=
        prod_le_prod₀ (fun i _ ↦ by linarith [hy1 i]) fun i _ ↦ (hf i).1
  · calc ∏ i ∈ range n, |1 - a * Q ^ (k + i)| ≤ ∏ i ∈ range n, (1 + y i) :=
          prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ (hf i).2
      _ ≤ 3 := by
        have h1 := re_prod_one_add_mul_le y hy0 n
        have hP : 0 ≤ ∏ i ∈ range n, (1 + y i) := prod_nonneg fun i _ ↦ by linarith [hy0 i]
        nlinarith

/-! ### The series `G_{Qb}(z; Q)` for `|b| ≤ 1/2` -/

section series

variable {Q b : ℝ} (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 / 4) (hb : |b| ≤ 1 / 2)
include hQ0 hQ hb

lemma mn243_abs_Qb : |Q * b| ≤ 1 / 8 := by
  rw [abs_mul, abs_of_nonneg hQ0]; nlinarith [abs_nonneg b]

lemma mn243_abs_apoch_Qb (k n : ℕ) :
    1 / 3 ≤ |apoch (Q * b) Q k n| ∧ |apoch (Q * b) Q k n| ≤ 3 :=
  mn243_abs_apoch hQ0 hQ (by
    have := mn243_abs_Qb hQ0 hQ hb
    have : Q ^ k ≤ 1 := pow_le_one₀ hQ0 (by linarith)
    nlinarith [abs_nonneg (Q * b), pow_nonneg hQ0 k]) n

lemma mn243_apoch_Qb_ne (k n : ℕ) : apoch (Q * b) Q k n ≠ 0 := fun h ↦ by
  have := (mn243_abs_apoch_Qb hQ0 hQ hb k n).1
  rw [h, abs_zero] at this; linarith

lemma mn243_abs_cA_le (n : ℕ) : |qc Q n / apoch (Q * b) Q 0 n| ≤ 3 := by
  have h1 := (mn243_abs_apoch_Qb hQ0 hQ hb 0 n).1
  have q0 : 0 ≤ qc Q n := poch_nonneg' hQ0 (by linarith) 1 n
  have q1 : qc Q n ≤ 1 := poch_le_one' hQ0 (by linarith) 1 n
  rw [abs_div, abs_of_nonneg q0, div_le_iff₀ (by linarith)]
  linarith

lemma mn243_hasSum_GA {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n ↦ qc Q n / apoch (Q * b) Q 0 n * z ^ n) (GA Q (Q * b) z) :=
  (Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg z) hz).mul_left 3)
    fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right (mn243_abs_cA_le hQ0 hQ hb n) (by positivity)).hasSum

/-- **Lemma P320 (a)** for `|b| ≤ 1/2`: `(1 − z) G(z) = (1 − b) + (b − Qz) G(Qz)`, `a = Qb`. -/
lemma mn243_GA_func {z : ℝ} (hz : |z| < 1) :
    (1 - z) * GA Q (Q * b) z = (1 - b) + (b - Q * z) * GA Q (Q * b) (Q * z) := by
  have hne : ∀ n, apoch (Q * b) Q 0 n ≠ 0 := mn243_apoch_Qb_ne hQ0 hQ hb 0
  have hQz : |Q * z| < 1 := by
    rw [abs_mul, abs_of_nonneg hQ0]; nlinarith [abs_nonneg z]
  have t1 := (mn243_hasSum_GA hQ0 hQ hb hz).tendsto_sum_nat
  have t2 := (mn243_hasSum_GA hQ0 hQ hb hQz).tendsto_sum_nat
  have hL := ((t1.const_mul (1 - z)).sub_const (1 - b)).sub (t2.const_mul (b - Q * z))
  have hR : Tendsto (fun L ↦ -(qc Q L / apoch (Q * b) Q 0 L * (1 - b * Q ^ L) * z ^ L))
      atTop (𝓝 0) := by
    have hg : Tendsto (fun L : ℕ ↦ 5 * |z| ^ L) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg z) hz).const_mul 5
    have : Tendsto (fun L ↦ qc Q L / apoch (Q * b) Q 0 L * (1 - b * Q ^ L) * z ^ L) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm (fun L ↦ ?_) hg
      have h1 := mn243_abs_cA_le hQ0 hQ hb L
      have hq2 : |1 - b * Q ^ L| ≤ 3 / 2 := by
        have : |b * Q ^ L| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hQ0 L)]
          have : Q ^ L ≤ 1 := pow_le_one₀ hQ0 (by linarith)
          nlinarith [abs_nonneg b, pow_nonneg hQ0 L]
        have := abs_sub (1 : ℝ) (b * Q ^ L); rw [abs_one] at this; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      calc |qc Q L / apoch (Q * b) Q 0 L| * |1 - b * Q ^ L| * |z| ^ L
          ≤ 3 * (3 / 2) * |z| ^ L := by gcongr
        _ ≤ 5 * |z| ^ L := by nlinarith [pow_nonneg (abs_nonneg z) L]
    simpa using this.neg
  have := tendsto_nhds_unique (hL.congr fun L ↦ re_GA_partial hne z L) hR
  linear_combination this

lemma mn243_abs_GA_le {z : ℝ} (hz : |z| ≤ 1 / 2) : |GA Q (Q * b) z| ≤ 6 := by
  have h := tsum_geom_bound (f := fun n ↦ qc Q n / apoch (Q * b) Q 0 n * z ^ n) (C := 3)
    (r := 1 / 2) (by norm_num) (by norm_num) fun n ↦ by
      rw [abs_mul, abs_pow]
      have := mn243_abs_cA_le hQ0 hQ hb n
      have : |z| ^ n ≤ (1 / 2) ^ n := pow_le_pow_left₀ (abs_nonneg z) hz n
      gcongr
  have e : (3 : ℝ) / (1 - 1 / 2) = 6 := by norm_num
  unfold GA; linarith [h.2]

/-! ### The remainder for `|b| ≤ 1/2` -/

/-- Given Lemma P320 (b) (`hr`): `R_M(z) = Σ_t r_{2M+1+t} z^{2M+1+t}`. -/
lemma mn243_hasSum_TA
    (hr : ∀ (Q b : ℝ) (M m : ℕ), M ≤ m → rA Q (Q * b) M m = apoch b Q 0 M * Sc Q M m)
    (M : ℕ) {z : ℝ} (hz : |z| < 1) : HasSum (re_TA Q b M z) (RA Q (Q * b) M z) := by
  set a := Q * b
  have hne : ∀ k n, apoch a Q k n ≠ 0 := mn243_apoch_Qb_ne hQ0 hQ hb
  have hG := mn243_hasSum_GA hQ0 hQ hb hz
  set f : ℕ → ℕ → ℝ := fun j m ↦
    if j ≤ m then eA Q a M j * (qc Q (m - j) / apoch a Q 0 (m - j)) * z ^ m else 0
  have hf : ∀ j ∈ range (M + 1), HasSum (f j) (eA Q a M j * z ^ j * GA Q a z) := by
    intro j _
    rw [← hasSum_nat_add_iff' j]
    have h0 : ∑ i ∈ range j, f j i = 0 :=
      sum_eq_zero fun i hi ↦ by simp [f, show ¬ j ≤ i by have := mem_range.1 hi; omega]
    rw [h0, sub_zero]
    have := hG.mul_left (eA Q a M j * z ^ j)
    refine this.congr_fun fun n ↦ ?_
    simp only [f, ite_eq_left (show j ≤ n + j by omega), Nat.add_sub_cancel, pow_add]; ring
  have hQG := hasSum_sum hf
  rw [← sum_mul] at hQG
  have hP : HasSum (fun m ↦ if m < M + 1 then pA Q a M m * z ^ m else 0) (PA Q a M z) := by
    have : HasSum (fun m ↦ if m < M + 1 then pA Q a M m * z ^ m else 0)
        (∑ m ∈ range (M + 1), if m < M + 1 then pA Q a M m * z ^ m else 0) :=
      hasSum_sum_of_ne_finset_zero (fun m hm ↦ by simp only [mem_range] at hm; simp [hm])
    rw [PA]; convert this using 1
    exact sum_congr rfl fun m hm ↦ by simp [mem_range.1 hm]
  have hD := hQG.sub hP
  have hcoef : ∀ m, ∑ j ∈ range (M + 1), f j m -
      (if m < M + 1 then pA Q a M m * z ^ m else 0) =
      if m < M + 1 then 0 else rA Q a M m / apoch a Q M (m - M) * z ^ m := by
    intro m
    simp only [f]
    rw [← sum_filter]
    split_ifs with hm
    · rw [show (range (M + 1)).filter (· ≤ m) = range (m + 1) by
        ext j; simp only [mem_filter, mem_range]; omega, pA, sum_mul, sub_eq_zero]
      exact sum_congr rfl fun j hj ↦ by
        rw [re_coefA_low hne (Nat.lt_succ_iff.1 (mem_range.1 hj)) (by omega)]
    · rw [filter_true_of_mem fun j hj ↦ by have := mem_range.1 hj; omega, sub_zero, rA,
        sum_div, sum_mul]
      exact sum_congr rfl fun j hj ↦ by
        rw [re_coefA_high hne (Nat.lt_succ_iff.1 (mem_range.1 hj)) (by omega)]
  rw [RA, QA]
  simp_rw [hcoef] at hD
  have h0 : ∑ i ∈ range (M + 1),
      (if i < M + 1 then (0 : ℝ) else rA Q a M i / apoch a Q M (i - M) * z ^ i) = 0 :=
    sum_eq_zero fun i hi ↦ ite_eq_left (mem_range.1 hi)
  rw [← hasSum_nat_add_iff' (M + 1), h0, sub_zero] at hD
  have h1 : ∑ n ∈ range M, (if n + (M + 1) < M + 1 then (0 : ℝ) else
      rA Q a M (n + (M + 1)) / apoch a Q M (n + (M + 1) - M) * z ^ (n + (M + 1))) = 0 :=
    sum_eq_zero fun n hn ↦ by
      rw [ite_eq_right (by omega), hr Q b M _ (by omega), add_comm n (M + 1), Sc_eq,
        ite_eq_left (mem_range.1 hn), mul_zero, zero_div, zero_mul]
  rw [← hasSum_nat_add_iff' M, h1, sub_zero] at hD
  refine hD.congr_fun fun t ↦ ?_
  rw [ite_eq_right (by omega), hr Q b M _ (by omega),
    show t + M + (M + 1) = M + 1 + (M + t) by omega, Sc_eq, ite_eq_right (by omega), re_TA,
    show M + t + 1 = M + 1 + t by omega, show M + 1 + t - M = t + 1 by omega,
    show M + 1 + (M + t) - M = M + 1 + t by omega,
    show M + 1 + (M + t) = 2 * M + 1 + t by omega]
  ring

/-- The ratio of consecutive terms of `R_M(z)`. -/
lemma mn243_TA_succ_eq (M : ℕ) (z : ℝ) (t : ℕ) :
    re_TA Q b M z (t + 1) * (1 - Q ^ (t + 1)) * (1 - Q * b * Q ^ (M + (M + 1 + t))) =
      re_TA Q b M z t * z * ((1 - Q ^ (M + 1 + t + 1)) * (1 - Q ^ (t + 1 + M))) := by
  set a := Q * b
  have e1 : qc Q (M + 1 + (t + 1)) = qc Q (M + 1 + t) * (1 - Q ^ (M + 1 + t + 1)) := by
    rw [show M + 1 + (t + 1) = M + 1 + t + 1 by omega, qc_succ]
  have e2 : poch Q (t + 1 + 1) M * (1 - Q ^ (t + 1)) =
      poch Q (t + 1) M * (1 - Q ^ (t + 1 + M)) := by
    have a1 := poch_add Q (t + 1) 1 M
    have b1 := poch_add Q (t + 1) M 1
    rw [add_comm 1 M] at a1
    simp only [poch, range_one, prod_singleton, add_zero] at a1 b1
    simp only [poch]
    linear_combination b1 - a1
  have e3 : apoch a Q M (M + 1 + (t + 1)) =
      apoch a Q M (M + 1 + t) * (1 - a * Q ^ (M + (M + 1 + t))) := by
    rw [show M + 1 + (t + 1) = M + 1 + t + 1 by omega, apoch, prod_range_succ]; rfl
  have hD := mn243_apoch_Qb_ne hQ0 hQ hb M (M + 1 + t)
  have hf : 1 - a * Q ^ (M + (M + 1 + t)) ≠ 0 := by
    have := mn243_apoch_Qb_ne hQ0 hQ hb M (M + 1 + (t + 1))
    rw [e3] at this; exact right_ne_zero_of_mul this
  unfold re_TA
  rw [e1, e3, show 2 * M + 1 + (t + 1) = 2 * M + 1 + t + 1 by omega, pow_succ]
  set K := apoch b Q 0 M * Q ^ (M * (M + 1))
  set q0 := qc Q (M + 1 + t)
  set u1 := 1 - Q ^ (M + 1 + t + 1)
  set p0 := poch Q (t + 1) M
  set u2 := 1 - Q ^ (t + 1 + M)
  set D := apoch a Q M (M + 1 + t)
  set f := 1 - a * Q ^ (M + (M + 1 + t))
  set w := z ^ (2 * M + 1 + t)
  calc _ = K * q0 * u1 * (poch Q (t + 1 + 1) M * (1 - Q ^ (t + 1))) / D * (w * z) := by
        field_simp
        simp only [u1, w]; ring
    _ = K * q0 * u1 * (p0 * u2) / D * (w * z) := by rw [e2]
    _ = _ := by ring

lemma mn243_abs_TA_succ_le (M : ℕ) {z : ℝ} (hz : |z| ≤ 1 / 8) (t : ℕ) :
    |re_TA Q b M z (t + 1)| ≤ 1 / 5 * |re_TA Q b M z t| := by
  have h := congrArg abs (mn243_TA_succ_eq hQ0 hQ hb M z t)
  simp only [abs_mul] at h
  have hQ1 : Q ≤ 1 := by linarith
  have hg : 3 / 4 ≤ |1 - Q ^ (t + 1)| := by
    have : Q ^ (t + 1) ≤ 1 / 4 := (pow_le_of_le_one hQ0 hQ1 (by omega)).trans hQ
    rw [abs_of_nonneg (by linarith)]; linarith
  have hf : 7 / 8 ≤ |1 - Q * b * Q ^ (M + (M + 1 + t))| := by
    have h1 : |Q * b * Q ^ (M + (M + 1 + t))| ≤ 1 / 8 := by
      rw [abs_mul (Q * b), abs_of_nonneg (pow_nonneg hQ0 _)]
      have := mn243_abs_Qb hQ0 hQ hb
      have : Q ^ (M + (M + 1 + t)) ≤ 1 := pow_le_one₀ hQ0 hQ1
      nlinarith [abs_nonneg (Q * b), pow_nonneg hQ0 (M + (M + 1 + t))]
    have := abs_sub_abs_le_abs_sub 1 (Q * b * Q ^ (M + (M + 1 + t)))
    rw [abs_one] at this; linarith
  have hu1 : |1 - Q ^ (M + 1 + t + 1)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.2 (pow_le_one₀ hQ0 hQ1))]
    linarith [pow_nonneg hQ0 (M + 1 + t + 1)]
  have hu2 : |1 - Q ^ (t + 1 + M)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.2 (pow_le_one₀ hQ0 hQ1))]
    linarith [pow_nonneg hQ0 (t + 1 + M)]
  set T1 := |re_TA Q b M z (t + 1)|
  set T0 := |re_TA Q b M z t|
  have hT1 : 0 ≤ T1 := abs_nonneg _
  have hT0 : 0 ≤ T0 := abs_nonneg _
  have hgf : 21 / 32 ≤ |1 - Q ^ (t + 1)| * |1 - Q * b * Q ^ (M + (M + 1 + t))| := by nlinarith
  have hL : T1 * (21 / 32) ≤ T1 * |1 - Q ^ (t + 1)| * |1 - Q * b * Q ^ (M + (M + 1 + t))| := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hgf hT1
  have hu : |1 - Q ^ (M + 1 + t + 1)| * |1 - Q ^ (t + 1 + M)| ≤ 1 := by
    nlinarith [abs_nonneg (1 - Q ^ (M + 1 + t + 1)), abs_nonneg (1 - Q ^ (t + 1 + M))]
  have hzu : |z| * (|1 - Q ^ (M + 1 + t + 1)| * |1 - Q ^ (t + 1 + M)|) ≤ 1 / 8 := by
    nlinarith [abs_nonneg z, abs_nonneg (1 - Q ^ (M + 1 + t + 1)),
      abs_nonneg (1 - Q ^ (t + 1 + M))]
  have hR : T0 * |z| * (|1 - Q ^ (M + 1 + t + 1)| * |1 - Q ^ (t + 1 + M)|) ≤ T0 * (1 / 8) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hzu hT0
  nlinarith

lemma mn243_abs_TA_le_geom (M : ℕ) {z : ℝ} (hz : |z| ≤ 1 / 8) :
    ∀ t, |re_TA Q b M z t| ≤ |re_TA Q b M z 0| * (1 / 5) ^ t
  | 0 => by simp
  | t + 1 => by
    have ih := mn243_abs_TA_le_geom M hz t
    have h1 := mn243_abs_TA_succ_le hQ0 hQ hb M hz t
    rw [pow_succ]; nlinarith

/-- `(3/4)|T_0| ≤ |R_M(z)| ≤ (5/4)|T_0|` for `|z| ≤ 1/8`. -/
lemma mn243_RA_bounds
    (hr : ∀ (Q b : ℝ) (M m : ℕ), M ≤ m → rA Q (Q * b) M m = apoch b Q 0 M * Sc Q M m)
    (M : ℕ) {z : ℝ} (hz : |z| ≤ 1 / 8) :
    3 / 4 * |re_TA Q b M z 0| ≤ |RA Q (Q * b) M z| ∧
      |RA Q (Q * b) M z| ≤ 5 / 4 * |re_TA Q b M z 0| := by
  have hR := mn243_hasSum_TA hQ0 hQ hb hr M (z := z) (by linarith)
  have hR1 := (hasSum_nat_add_iff' 1).2 hR
  simp only [range_one, sum_singleton] at hR1
  have hg : HasSum (fun t ↦ |re_TA Q b M z 0| * (1 / 5) ^ (t + 1)) (|re_TA Q b M z 0| / 4) := by
    have := (hasSum_geometric_of_lt_one (r := (1 / 5 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (|re_TA Q b M z 0| * (1 / 5))
    convert this using 1
    · ext t; ring
    · ring
  have hle := hR1.norm_le_of_bounded hg fun t ↦ by
    rw [Real.norm_eq_abs]; exact mn243_abs_TA_le_geom hQ0 hQ hb M hz (t + 1)
  rw [Real.norm_eq_abs] at hle
  have h1 := abs_sub_abs_le_abs_sub (RA Q (Q * b) M z) (re_TA Q b M z 0)
  have h2 := abs_sub_abs_le_abs_sub (re_TA Q b M z 0) (RA Q (Q * b) M z)
  rw [abs_sub_comm] at h2
  constructor <;> linarith

end series

/-! ### The sizes at `Q = x²`, `a = −xˢ`, `|x| ≤ 1/2` -/

lemma mn243_sq_le {x : ℝ} (hx : |x| ≤ 1 / 2) : x ^ 2 ≤ 1 / 4 := by
  rw [← sq_abs]; nlinarith [abs_nonneg x]

lemma mn243_abs_b {x : ℝ} (hx : |x| ≤ 1 / 2) {n : ℕ} (hn : 1 ≤ n) : |-(x ^ n)| ≤ 1 / 2 := by
  rw [abs_neg, abs_pow]
  exact (pow_le_of_le_one (abs_nonneg x) (by linarith) (by omega)).trans hx

/-- **(2.1) of v239** at `a = −xˢ`, `Q = x²`, `|x| ≤ 1/2`: `B_{M,k} ξ − A_{M,k} = W_k R_M(z_k)`. -/
theorem mn243_xi_sub {x : ℝ} (hx : |x| ≤ 1 / 2) {s : ℕ} (hs : 3 ≤ s) (M k : ℕ) :
    BA (x ^ 2) x (-(x ^ (s - 2))) M k * GA (x ^ 2) (-(x ^ s)) x -
        AA (x ^ 2) x (-(x ^ (s - 2))) M k =
      WA (x ^ 2) x (-(x ^ (s - 2))) k * RA (x ^ 2) (-(x ^ s)) M (x * (x ^ 2) ^ k) := by
  have hQ0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hQ := mn243_sq_le hx
  have hb := mn243_abs_b hx (n := s - 2) (by omega)
  rw [← re_Qb_eq x (by omega : 2 ≤ s)]
  set b := -(x ^ (s - 2))
  set g : ℕ → ℝ := fun i ↦ GA (x ^ 2) (x ^ 2 * b) (x * (x ^ 2) ^ i)
  have hz : ∀ i, |x * (x ^ 2) ^ i| < 1 := fun i ↦ by
    rw [abs_mul, abs_pow, abs_of_nonneg hQ0]
    have : (x ^ 2) ^ i ≤ 1 := pow_le_one₀ hQ0 (by linarith)
    nlinarith [abs_nonneg x, pow_nonneg hQ0 i]
  have hg : ∀ i, (1 - x * (x ^ 2) ^ i) * g i =
      (1 - b) + (b - x * (x ^ 2) ^ (i + 1)) * g (i + 1) := by
    intro i
    have h := mn243_GA_func hQ0 hQ hb (hz i)
    rw [show x ^ 2 * (x * (x ^ 2) ^ i) = x * (x ^ 2) ^ (i + 1) by ring] at h
    exact h
  have hit := re_iterateA (x ^ 2) x b g hg k
  simp only [g, pow_zero, mul_one] at hit
  rw [BA, AA, RA]
  linear_combination (-(QA (x ^ 2) (x ^ 2 * b) M (x * (x ^ 2) ^ k))) * hit

/-- `|x|^{E_s(M,k)}/4096 ≤ |W_k R_M(z_k)| ≤ 4096 |x|^{E_s(M,k)}` for `k ≥ 1`, `|x| ≤ 1/2`. -/
theorem mn243_WA_RA_bounds {x : ℝ} (hx : |x| ≤ 1 / 2) {s M k : ℕ} (hs : s = 3 ∨ s = 4)
    (hk : 1 ≤ k) :
    |x| ^ mk243_E s M k / 4096 ≤
        |WA (x ^ 2) x (-(x ^ (s - 2))) k * RA (x ^ 2) (-(x ^ s)) M (x * (x ^ 2) ^ k)| ∧
      |WA (x ^ 2) x (-(x ^ (s - 2))) k * RA (x ^ 2) (-(x ^ s)) M (x * (x ^ 2) ^ k)| ≤
        4096 * |x| ^ mk243_E s M k := by
  have hQ0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hQ := mn243_sq_le hx
  have hQ1 : x ^ 2 ≤ 1 / 2 := by linarith
  have hb := mn243_abs_b hx (n := s - 2) (by omega)
  rw [← re_Qb_eq x (by omega : 2 ≤ s)]
  set z := x * (x ^ 2) ^ k
  have hz : |z| ≤ 1 / 8 := by
    rw [abs_mul, abs_pow, abs_of_nonneg hQ0]
    have : (x ^ 2) ^ k ≤ x ^ 2 := pow_le_of_le_one hQ0 (by linarith) (by omega)
    calc |x| * (x ^ 2) ^ k ≤ 1 / 2 * (1 / 4) :=
          mul_le_mul hx (this.trans hQ) (by positivity) (by norm_num)
      _ = 1 / 8 := by norm_num
  obtain ⟨hR1, hR2⟩ := mn243_RA_bounds hQ0 hQ hb (fun Q b' _ _ hm ↦ rA_eq Q b' hm) M hz
  -- `W_k`
  have hW := re_WA_eq (x ^ 2) x (x ^ (5 - s)) (x ^ (s - 2)) (fun i ↦ by
    rcases hs with rfl | rfl <;> norm_num <;> ring) k
  set P := apoch (-(x ^ (5 - s))) (x ^ 2) 0 k
  have hP := mn243_abs_apoch hQ0 hQ (a := -(x ^ (5 - s))) (k := 0)
    (by rw [pow_zero, mul_one]; exact mn243_abs_b hx (by omega)) k
  -- `T_0`
  set F := apoch (-(x ^ (s - 2))) (x ^ 2) 0 M * qc (x ^ 2) (M + 1) * qc (x ^ 2) M /
    apoch (x ^ 2 * -(x ^ (s - 2))) (x ^ 2) M (M + 1)
  set core := (x ^ 2) ^ (M * (M + 1)) * z ^ (2 * M + 1)
  have hT : re_TA (x ^ 2) (-(x ^ (s - 2))) M z 0 = F * core := by
    simp only [re_TA, F, core, add_zero, zero_add, qc]; ring
  have hA := mn243_abs_apoch hQ0 hQ (a := -(x ^ (s - 2))) (k := 0)
    (by rw [pow_zero, mul_one]; exact hb) M
  have hD := mn243_abs_apoch_Qb hQ0 hQ hb M (M + 1)
  have hq1 := qc_ge hQ0 hQ1 (M + 1)
  have hq2 := qc_ge hQ0 hQ1 M
  have hq1' : qc (x ^ 2) (M + 1) ≤ 1 := poch_le_one' hQ0 hQ1 1 (M + 1)
  have hq2' : qc (x ^ 2) M ≤ 1 := poch_le_one' hQ0 hQ1 1 M
  have hFabs : |F| = |apoch (-(x ^ (s - 2))) (x ^ 2) 0 M| *
      (qc (x ^ 2) (M + 1) * qc (x ^ 2) M) / |apoch (x ^ 2 * -(x ^ (s - 2))) (x ^ 2) M (M + 1)| := by
    simp only [F]
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ qc (x ^ 2) (M + 1)),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ qc (x ^ 2) M)]
    ring
  have hDpos : 0 < |apoch (x ^ 2 * -(x ^ (s - 2))) (x ^ 2) M (M + 1)| := by linarith
  have hqq1 : 1 / 16 ≤ qc (x ^ 2) (M + 1) * qc (x ^ 2) M := by nlinarith
  have hqq3 : qc (x ^ 2) (M + 1) * qc (x ^ 2) M ≤ 1 := by nlinarith
  have hF1 : 1 / 144 ≤ |F| := by
    rw [hFabs, le_div_iff₀ hDpos]; nlinarith
  have hF3 : |F| ≤ 9 := by
    rw [hFabs, div_le_iff₀ hDpos]; nlinarith
  -- the exponent
  have hexp : x ^ ((s - 2) * k) * core = x ^ mk243_E s M k := by
    simp only [core, z]
    rcases hs with rfl | rfl <;> simp only [mk243_E] <;> ring
  have hAc : |x ^ ((s - 2) * k)| * |core| = |x| ^ mk243_E s M k := by
    rw [← abs_mul, hexp, abs_pow]
  have hWabs : |WA (x ^ 2) x (-(x ^ (s - 2))) k| = |x ^ ((s - 2) * k)| * |P| := by
    rw [hW, abs_mul, abs_pow, abs_neg, ← abs_pow, ← pow_mul]
  set R := RA (x ^ 2) (x ^ 2 * -(x ^ (s - 2))) M z
  set A := |x ^ ((s - 2) * k)|
  rw [abs_mul, hWabs]
  rw [hT, abs_mul] at hR1 hR2
  have hc : 0 ≤ |core| := abs_nonneg _
  have hA0 : 0 ≤ A := abs_nonneg _
  have hRc1 : |core| / 192 ≤ |R| := by linarith [mul_le_mul_of_nonneg_right hF1 hc]
  have hRc3 : |R| ≤ 45 / 4 * |core| := by linarith [mul_le_mul_of_nonneg_right hF3 hc]
  have hPR1 : |core| / 576 ≤ |P| * |R| := by
    linarith [mul_le_mul hP.1 hRc1 (by positivity) (abs_nonneg P)]
  have hPR3 : |P| * |R| ≤ 135 / 4 * |core| := by
    linarith [mul_le_mul hP.2 hRc3 (abs_nonneg R) (by norm_num : (0 : ℝ) ≤ 3)]
  have hl := mul_le_mul_of_nonneg_left hPR1 hA0
  have hu := mul_le_mul_of_nonneg_left hPR3 hA0
  have hE : 0 ≤ A * |core| := mul_nonneg hA0 hc
  rw [← hAc]
  constructor
  · calc A * |core| / 4096 ≤ A * (|core| / 576) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hA0
      _ ≤ A * |P| * |R| := by rw [mul_assoc]; exact hl
  · calc A * |P| * |R| = A * (|P| * |R|) := by ring
      _ ≤ A * (135 / 4 * |core|) := hu
      _ ≤ 4096 * (A * |core|) := by linarith

lemma mn243_VA_eq (Q x b : ℝ) : ∀ k, VA Q x b k = apoch x Q 0 k
  | 0 => by simp [VA, apoch]
  | k + 1 => by
    rw [VA, mn243_VA_eq Q x b k, apoch, apoch, prod_range_succ, zero_add, mul_comm]

/-- `|B_{M,k}| ≤ 2304 (M + 1)` at `Q = x²`, `a = −xˢ`, `|x| ≤ 1/2`. -/
theorem mn243_abs_BA_le {x : ℝ} (hx : |x| ≤ 1 / 2) {s : ℕ} (hs : 3 ≤ s) (M k : ℕ) :
    |BA (x ^ 2) x (-(x ^ (s - 2))) M k| ≤ 2304 * (M + 1) := by
  have hQ0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hQ := mn243_sq_le hx
  have hQa : |x ^ 2| ≤ 1 / 2 := by rw [abs_of_nonneg hQ0]; linarith
  have hb := mn243_abs_b hx (n := s - 2) (by omega)
  have hV : |VA (x ^ 2) x (-(x ^ (s - 2))) k| ≤ 3 := by
    rw [mn243_VA_eq]
    exact (mn243_abs_apoch hQ0 hQ (k := 0) (by rw [pow_zero, mul_one]; linarith) k).2
  set z := x * (x ^ 2) ^ k
  have hz : |z| ≤ 1 := by
    rw [abs_mul, abs_pow, abs_of_nonneg hQ0]
    have : (x ^ 2) ^ k ≤ 1 := pow_le_one₀ hQ0 (by linarith)
    nlinarith [abs_nonneg x, pow_nonneg hQ0 k]
  have he : ∀ j ∈ range (M + 1),
      |eA (x ^ 2) (x ^ 2 * -(x ^ (s - 2))) M j * z ^ j| ≤ 768 := fun j hj ↦ by
    have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [abs_mul, abs_pow, eA, abs_mul]
    have h1 := abs_eP_le hQa hj'
    have h3 := (mn243_abs_apoch_Qb hQ0 hQ hb 0 (2 * M - j)).2
    calc |eP (x ^ 2) M j| * |apoch (x ^ 2 * -(x ^ (s - 2))) (x ^ 2) 0 (2 * M - j)| * |z| ^ j
        ≤ 256 * 3 * 1 := by
          gcongr
          exact pow_le_one₀ (abs_nonneg z) hz
      _ = 768 := by norm_num
  have hQA : |QA (x ^ 2) (x ^ 2 * -(x ^ (s - 2))) M z| ≤ 768 * (M + 1) := by
    unfold QA
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  rw [BA, abs_mul]
  have := mul_le_mul hQA hV (abs_nonneg _) (by positivity)
  linarith

/-! ### `W₂(q)` and `L(q)` for `|q| ≤ 1/2` -/

/-- `L(q) = q/(1 + q²) · G_{−q⁴}(q; q²)` for every real `q`. -/
theorem mn243_Ls_eq (q : ℝ) : Ls q = q / (1 + q ^ 2) * GA (q ^ 2) (-(q ^ 4)) q := by
  have hterm : ∀ n, qc (q ^ 2) n * q ^ (n + 1) / apoch (-(q ^ 2)) (q ^ 2) 0 (n + 1) =
      q / (1 + q ^ 2) * (qc (q ^ 2) n / apoch (-(q ^ 4)) (q ^ 2) 0 n * q ^ n) := by
    intro n
    rw [apoch_succ_zero, show -(q ^ 2) * q ^ 2 = -(q ^ 4) by ring]
    simp only [div_eq_mul_inv, mul_inv, pow_succ]
    ring
  rw [Ls, tsum_congr hterm, tsum_mul_left]
  rfl

section fine

variable {q : ℝ} (hq : |q| ≤ 1 / 2)
include hq

lemma mn243_abs_q2_mul (W : ℝ) : |q ^ 2 * W| ≤ 1 / 4 * |W| := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg q)]
  exact mul_le_mul_of_nonneg_right (mn243_sq_le hq) (abs_nonneg W)

lemma mn243_GA_fine_func {Z : ℝ} (hZ : |Z| < 1) :
    (1 - Z) * GA (q ^ 2) (-(q ^ 3)) Z =
      (1 + q) - (q + q ^ 2 * Z) * GA (q ^ 2) (-(q ^ 3)) (q ^ 2 * Z) := by
  have h := mn243_GA_func (sq_nonneg q) (mn243_sq_le hq) (by rwa [abs_neg]) hZ
  rw [show q ^ 2 * -q = -(q ^ 3) by ring] at h
  linear_combination h

lemma mn243_abs_GA_fine_le {Z : ℝ} (hZ : |Z| ≤ 1 / 2) : |GA (q ^ 2) (-(q ^ 3)) Z| ≤ 6 := by
  have h := mn243_abs_GA_le (sq_nonneg q) (mn243_sq_le hq) (b := -q) (by rwa [abs_neg]) hZ
  rwa [show q ^ 2 * -q = -(q ^ 3) by ring] at h

lemma mn243_abs_tK_le {Z : ℝ} (hZ : |Z| ≤ 1 / 2) (n : ℕ) : |tK q Z n| ≤ 9 * (1 / 2) ^ n := by
  have hQ0 := sq_nonneg q
  have hQ := mn243_sq_le hq
  have hn := (mn243_abs_apoch hQ0 hQ (a := -(q * Z)) (k := 0) (by
    rw [pow_zero, mul_one, abs_neg, abs_mul]; nlinarith [abs_nonneg q, abs_nonneg Z]) n).2
  have hd := (mn243_abs_apoch hQ0 hQ (a := q ^ 2 * Z) (k := 0) (by
    rw [pow_zero, mul_one]; nlinarith [mn243_abs_q2_mul hq Z]) n).1
  have hdp : 0 < |apoch (q ^ 2 * Z) (q ^ 2) 0 n| := by linarith
  have hqn : |(-q) ^ n| ≤ (1 / 2) ^ n := by
    rw [abs_pow, abs_neg]; exact pow_le_pow_left₀ (abs_nonneg q) hq n
  rw [tK, abs_div, abs_mul, div_le_iff₀ hdp]
  have hr : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  calc |apoch (-(q * Z)) (q ^ 2) 0 n| * |(-q) ^ n| ≤ 3 * (1 / 2) ^ n := by gcongr
    _ ≤ 9 * (1 / 2) ^ n * |apoch (q ^ 2 * Z) (q ^ 2) 0 n| := by
        nlinarith [mul_le_mul_of_nonneg_left hd hr]

lemma mn243_KF_bound {Z : ℝ} (hZ : |Z| ≤ 1 / 2) : Summable (tK q Z) ∧ |KF q Z| ≤ 18 := by
  have h := tsum_geom_bound (by norm_num) (by norm_num) (mn243_abs_tK_le hq hZ)
  refine ⟨h.1, ?_⟩
  have e : (9 : ℝ) / (1 - 1 / 2) = 18 := by norm_num
  rw [KF]; linarith [h.2]

omit hq in
lemma mn243_one_sub_ne {W : ℝ} (hW : |W| ≤ 1 / 2) : 1 - W ≠ 0 := by
  have := (abs_le.1 hW).2
  intro h; linarith

lemma mn243_tK_succ {Z : ℝ} (hZ : |Z| ≤ 1 / 2) (n : ℕ) :
    tK q Z (n + 1) = -q * (1 + q * Z) / (1 - q ^ 2 * Z) * tK q (q ^ 2 * Z) n := by
  have hQ0 := sq_nonneg q
  have hQ := mn243_sq_le hq
  have h2 := mn243_abs_q2_mul hq Z
  have h3 := mn243_abs_q2_mul hq (q ^ 2 * Z)
  have hd := (mn243_abs_apoch hQ0 hQ (a := q ^ 2 * (q ^ 2 * Z)) (k := 0) (by
    rw [pow_zero, mul_one]; linarith [abs_nonneg Z]) n).1
  have hdp : apoch (q ^ 2 * (q ^ 2 * Z)) (q ^ 2) 0 n ≠ 0 := fun h ↦ by
    rw [h, abs_zero] at hd; linarith
  have h1 : 1 - q ^ 2 * Z ≠ 0 := mn243_one_sub_ne (by linarith [abs_nonneg Z])
  rw [tK, tK, apoch_succ_zero, apoch_succ_zero, show -(q * Z) * q ^ 2 = -(q * (q ^ 2 * Z)) by ring,
    show q ^ 2 * Z * q ^ 2 = q ^ 2 * (q ^ 2 * Z) by ring]
  field_simp
  ring

lemma mn243_KF_func {Z : ℝ} (hZ : |Z| ≤ 1 / 2) :
    KF q Z = 1 - q * (1 + q * Z) / (1 - q ^ 2 * Z) * KF q (q ^ 2 * Z) := by
  have s1 := (mn243_KF_bound hq hZ).1
  rw [KF, s1.tsum_eq_zero_add]
  simp_rw [mn243_tK_succ hq hZ]
  rw [tsum_mul_left, ← KF]
  have : tK q Z 0 = 1 := by simp [tK, apoch]
  rw [this]; ring

lemma mn243_HF_func {Z : ℝ} (hZ : |Z| ≤ 1 / 2) :
    (1 - Z) * HF q Z = (1 + q) - (q + q ^ 2 * Z) * HF q (q ^ 2 * Z) := by
  have h1 : 1 - q ^ 2 * Z ≠ 0 :=
    mn243_one_sub_ne (by linarith [mn243_abs_q2_mul hq Z, abs_nonneg Z])
  have h2 : 1 - Z ≠ 0 := mn243_one_sub_ne hZ
  have e := mn243_KF_func hq hZ
  rw [HF, HF, e]
  field_simp

lemma mn243_HF_bound {Z : ℝ} (hZ : |Z| ≤ 1 / 2) : |HF q Z| ≤ 54 := by
  have hK := (mn243_KF_bound hq hZ).2
  have h2 : 1 / 2 ≤ |1 - Z| := by
    have := abs_sub_abs_le_abs_sub 1 Z; rw [abs_one] at this; linarith
  have h3 : |1 + q| ≤ 3 / 2 := by
    have := abs_add_le 1 q; rw [abs_one] at this; linarith
  rw [HF, abs_div, abs_mul, div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg (1 + q), abs_nonneg (KF q Z), mul_le_mul h3 hK (abs_nonneg _) (by norm_num)]

/-- **Fine's transformation** at `Z = q`, `|q| ≤ 1/2`: `G_{−q³}(q; q²) = (1 + q) K(q)/(1 − q)`. -/
lemma mn243_GA_eq_HF : GA (q ^ 2) (-(q ^ 3)) q = HF q q := by
  set D : ℝ → ℝ := fun Z ↦ GA (q ^ 2) (-(q ^ 3)) Z - HF q Z
  set Zn : ℕ → ℝ := fun n ↦ q * (q ^ 2) ^ n
  have hQ0 := sq_nonneg q
  have hQ := mn243_sq_le hq
  have hZn : ∀ n, |Zn n| ≤ 1 / 2 := fun n ↦ by
    simp only [Zn]
    rw [abs_mul, abs_pow, abs_of_nonneg hQ0]
    have : (q ^ 2) ^ n ≤ 1 := pow_le_one₀ hQ0 (by linarith)
    nlinarith [abs_nonneg q, pow_nonneg hQ0 n]
  have hsucc : ∀ n, Zn (n + 1) = q ^ 2 * Zn n := fun n ↦ by simp only [Zn]; ring
  have hD : ∀ n, (1 - Zn n) * D (Zn n) = -((q + q ^ 2 * Zn n) * D (Zn (n + 1))) := by
    intro n
    have h1 := mn243_GA_fine_func hq (Z := Zn n) (by linarith [hZn n])
    have h2 := mn243_HF_func hq (hZn n)
    simp only [D]
    rw [hsucc]
    linear_combination h1 - h2
  have hB : ∀ n, |D (Zn n)| ≤ 60 := fun n ↦ by
    have h1 := mn243_abs_GA_fine_le hq (hZn n)
    have h2 := mn243_HF_bound hq (hZn n)
    simp only [D]
    calc _ ≤ |GA (q ^ 2) (-(q ^ 3)) (Zn n)| + |HF q (Zn n)| := abs_sub _ _
      _ ≤ 60 := by linarith
  have hstep : ∀ n, 1 ≤ n → |D (Zn n)| ≤ 17 / 28 * |D (Zn (n + 1))| := by
    intro n hn
    have hsmall : |Zn n| ≤ 1 / 8 := by
      simp only [Zn]
      rw [abs_mul, abs_pow, abs_of_nonneg hQ0]
      have h1 : (q ^ 2) ^ n ≤ q ^ 2 := pow_le_of_le_one hQ0 (by linarith) (by omega)
      calc |q| * (q ^ 2) ^ n ≤ 1 / 2 * (1 / 4) :=
            mul_le_mul hq (h1.trans hQ) (by positivity) (by norm_num)
        _ = 1 / 8 := by norm_num
    have h := congrArg abs (hD n)
    rw [abs_mul, abs_neg, abs_mul] at h
    have ha := abs_nonneg (D (Zn n))
    have hb := abs_nonneg (D (Zn (n + 1)))
    have h1 : 7 / 8 ≤ |1 - Zn n| := by
      have := abs_sub_abs_le_abs_sub 1 (Zn n); rw [abs_one] at this; linarith
    have h2 : |q + q ^ 2 * Zn n| ≤ 17 / 32 := by
      have := abs_add_le q (q ^ 2 * Zn n)
      have := mn243_abs_q2_mul hq (Zn n)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h1 ha, mul_le_mul_of_nonneg_right h2 hb]
  have hall : ∀ k n, 1 ≤ n → |D (Zn n)| ≤ (17 / 28) ^ k * 60 := by
    intro k
    induction k with
    | zero => intro n _; simpa using hB n
    | succ k ih =>
      intro n hn
      calc |D (Zn n)| ≤ 17 / 28 * |D (Zn (n + 1))| := hstep n hn
        _ ≤ 17 / 28 * ((17 / 28) ^ k * 60) := by gcongr; exact ih _ (by omega)
        _ = _ := by ring
  have hlim : Tendsto (fun k : ℕ ↦ (17 / 28 : ℝ) ^ k * 60) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 17 / 28)
      (by norm_num)).mul_const (60 : ℝ)
  have h1 : D (Zn 1) = 0 := by
    have : |D (Zn 1)| ≤ 0 := ge_of_tendsto' hlim fun k ↦ hall k 1 le_rfl
    exact abs_nonpos_iff.1 this
  have h0 := hD 0
  rw [h1, mul_zero, neg_zero] at h0
  have hZ0 : Zn 0 = q := by simp [Zn]
  rw [hZ0] at h0
  have : D q = 0 := (mul_eq_zero.1 h0).resolve_left (mn243_one_sub_ne hq)
  simpa [D, sub_eq_zero] using this

/-- `W₂(q) = −2q/(1 + q) · G_{−q³}(q; q²)` for `|q| ≤ 1/2`. -/
theorem mn243_W2s_eq : W2s q = -2 * q / (1 + q) * GA (q ^ 2) (-(q ^ 3)) q := by
  have h1 : 1 - q ≠ 0 := mn243_one_sub_ne hq
  have h1' : 1 + q ≠ 0 := by
    have := (abs_le.1 hq).1
    intro h; linarith
  have hterm : ∀ n, apoch (-1) (q ^ 2) 0 (n + 1) * (-q) ^ (n + 1) / apoch q (q ^ 2) 0 (n + 1) =
      -2 * q / (1 - q) * tK q q n := by
    intro n
    have hd := (mn243_abs_apoch (sq_nonneg q) (mn243_sq_le hq) (a := q ^ 2 * q) (k := 0) (by
      rw [pow_zero, mul_one]; linarith [mn243_abs_q2_mul hq q]) n).1
    have hdp : apoch (q ^ 2 * q) (q ^ 2) 0 n ≠ 0 := fun h ↦ by
      rw [h, abs_zero] at hd; linarith
    rw [apoch_succ_zero, apoch_succ_zero, tK, show (-1 : ℝ) * q ^ 2 = -(q * q) by ring,
      show q * q ^ 2 = q ^ 2 * q by ring]
    field_simp
    ring
  rw [W2s, tsum_congr hterm, tsum_mul_left, ← KF, mn243_GA_eq_HF hq, HF]
  field_simp

end fine

/-! ### The theorem -/

/-- For `ξ_s = G_{−xˢ}(x; x²)`, `x = 1/b`, `|b| ≥ 2`, `s ∈ {3, 4}`: every `ξ'` with
`u ξ' = v ξ_s` (`u, v ≠ 0`) is irrational with `μ(ξ') ≤ μ*`. -/
theorem mn243_irr_of_GA_abs {b : ℤ} (hb : 2 ≤ |b|) {s : ℕ} (hs : s = 3 ∨ s = 4) {ξ' : ℝ}
    (u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : (u : ℝ) * ξ' = v * GA ((b : ℝ)⁻¹ ^ 2) (-((b : ℝ)⁻¹ ^ s)) (b : ℝ)⁻¹) :
    Irrational ξ' ∧ IrrExpLe ξ' mk243_mu := by
  set κ := kap243_kstarE with hκ
  obtain ⟨hk1, hk2⟩ := mk243_kstar_bounds
  rw [← hκ] at hk1 hk2
  set x : ℝ := (b : ℝ)⁻¹ with hxdef
  have hbR : (2 : ℝ) ≤ |(b : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hb
  have hxa : |x| ≤ 1 / 2 := by
    rw [hxdef, abs_inv, one_div]; exact inv_anti₀ (by norm_num) hbR
  obtain ⟨hβ, hmu, -⟩ := kap243_thm261e
  rw [← hκ] at hβ hmu
  set d0 := 4 + 2 * κ ^ 2
  set e0 := 2 + 4 * κ
  set c0 := kap243_C0 + (κ ^ 2 + (2 - 8 * κ ^ 2) / π ^ 2)
  have hbeq : e0 - d0 + c0 = kap243_betaE κ := by
    unfold kap243_betaE kap243_Ee kap243_De
    rw [ite_eq_left hk2.le, hκ, mk243_C2_kstar]
    simp only [d0, e0, c0, ← hκ]
    ring
  have hc0 : c0 < d0 := by
    have h8 : 0 < 8 / π ^ 2 := by positivity
    have h2 : 2 / π ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith [pi_gt_three]
    have : (2 - 8 * κ ^ 2) / π ^ 2 ≤ 2 / π ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    simp only [c0, d0, kap243_C0]
    nlinarith
  have hβ' : 0 < e0 - d0 + c0 := by rw [hbeq]; exact hβ
  have hμ : 1 + (d0 - c0) / (e0 - d0 + c0) = mk243_mu := by
    rw [mk243_mu, ← hmu, kap243_muE, ← hbeq]
    field_simp
    simp only [kap243_Ee, e0]
    ring
  have h := irr_of_pade_abs hb (ξ := GA (x ^ 2) (-(x ^ s)) x)
    (fun M ↦ AA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M (mk243_k M))
    (fun M ↦ BA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M (mk243_k M))
    (fun M ↦ mk243_g s M (mk243_k M)) (fun M ↦ mk243_D s M (mk243_k M))
    (fun M ↦ mk243_E s M (mk243_k M)) (K := 4096) (d0 := d0) (e0 := e0) (c0 := c0)
    (by norm_num) (fun M ↦ mk243_g_monic s M _) (fun M ↦ (mk243_g_dvd hs _).1)
    (fun M ↦ (mk243_g_dvd hs _).2) (fun M ↦ mk243_natDegree_AA_le hs M _)
    (fun M ↦ mk243_natDegree_BA_le hs M _) ?_ ?_ ?_ ?_ (mk243_tendsto_D s) (mk243_tendsto_E s)
    (mk243_tendsto_g hs) hc0 hβ' u v 0 hu hv (by rw [huv]; push_cast; ring)
  · rwa [hμ] at h
  · intro M _
    rw [mk243_eval_BA]
    have := mn243_abs_BA_le hxa (s := s) (by omega) M (mk243_k M)
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    linarith
  · intro M _
    rw [mk243_eval_BA, mk243_eval_AA, mn243_xi_sub hxa (by omega)]
    exact (mn243_WA_RA_bounds hxa hs (M := M) (mk243_one_le_k M)).1
  · intro M _
    rw [mk243_eval_BA, mk243_eval_AA, mn243_xi_sub hxa (by omega)]
    exact (mn243_WA_RA_bounds hxa hs (M := M) (mk243_one_le_k M)).2
  · intro M
    obtain ⟨h0, hl⟩ := mk243_abs_log_g_le hxa s M (mk243_k M)
    refine ⟨h0, hl.trans ?_⟩
    have : 0 ≤ (M : ℝ) * (1 + log M) := by
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp
      · have : 0 ≤ log (M : ℝ) := log_nonneg (by exact_mod_cast hM)
        positivity
    nlinarith

/-- **v243 Theorem 261 (e)**: for every integer `b` with `|b| ≥ 2`, the `ℚ(√2)` Maass companions
`W₂(1/b)` and `L(1/b)` (as in v239 Theorem 254) are irrational, with irrationality exponent at
most `4π²/(5π² + 8 − √((π² + 8)(35π² + 96)/3)) = 6.5037…`.

[formalises: v243 Theorem 261 (e)]

The construction of v239 Theorem 254 / v240 Theorem 257 at depth `k = max(1, ⌊κ* M⌋)`,
`κ* = (−1 + √((35π² + 96)/(3(π² + 8))))/2`, with the divisor `g_M^{(0,♯)} g_{M,k}^{(1)}`
(`mn243_irr_of_GA_abs`), with the real bounds taken in absolute value so that `b ≤ −2` is
included. -/
theorem theorem261e_abs {b : ℤ} (hb : 2 ≤ |b|) :
    (Irrational (W2s (b : ℝ)⁻¹) ∧ IrrExpLe (W2s (b : ℝ)⁻¹)
      (4 * π ^ 2 / (5 * π ^ 2 + 8 - √((π ^ 2 + 8) * (35 * π ^ 2 + 96) / 3)))) ∧
    (Irrational (Ls (b : ℝ)⁻¹) ∧ IrrExpLe (Ls (b : ℝ)⁻¹)
      (4 * π ^ 2 / (5 * π ^ 2 + 8 - √((π ^ 2 + 8) * (35 * π ^ 2 + 96) / 3)))) := by
  have hbR : (2 : ℝ) ≤ |(b : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hb
  have hx : |(b : ℝ)⁻¹| ≤ 1 / 2 := by
    rw [abs_inv, one_div]; exact inv_anti₀ (by norm_num) hbR
  have hb0' : b ≠ 0 := by rintro rfl; simp at hb
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb0'
  have hb1 : b + 1 ≠ 0 := by
    intro h
    rw [show b = -1 by omega] at hb
    norm_num at hb
  have hb1R : (b : ℝ) + 1 ≠ 0 := by exact_mod_cast hb1
  constructor
  · refine mn243_irr_of_GA_abs hb (Or.inl rfl) (b + 1) (-2) hb1 (by norm_num) ?_
    rw [mn243_W2s_eq hx]
    have : (1 : ℝ) + (b : ℝ)⁻¹ ≠ 0 := by
      rw [show (1 : ℝ) + (b : ℝ)⁻¹ = ((b : ℝ) + 1) / b by field_simp]
      exact div_ne_zero hb1R hb0
    push_cast
    field_simp
  · refine mn243_irr_of_GA_abs hb (Or.inr rfl) (b ^ 2 + 1) b (by positivity) hb0' ?_
    rw [mn243_Ls_eq]
    have : (1 : ℝ) + (b : ℝ)⁻¹ ^ 2 ≠ 0 := by positivity
    push_cast
    field_simp

end MockTheta.V243
