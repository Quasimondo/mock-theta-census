module

public import MockTheta.IrrMockDefs
public import MockTheta.IrrMaassReal
import Mathlib.Tactic

/-!
# v240 Lemma P323 (b1): the real side for `H_u(z; Q)` at `Q = x²`

For `0 < x ≤ 1/2`, `Q = x²`, `|u|, |z| ≤ x`:

* `H_u(z; Q) = Σ (u; Q)_n zⁿ` converges for `|z| < 1` and satisfies
  `(1 − z) H(z) = 1 − u z H(Qz)`; iterating it along `z_i = Qⁱ z` gives
  `B_{M,k} H(z) − A_{M,k} = W_k R_M(Q^k z)`;
* given the remainder formula of Lemma P323 (a) (the hypothesis `hr`), `R_M(w)` is the series
  of the terms `r_m w^m`, `m ≥ 2M + 1`, each of absolute value at most `1/4` of the previous
  one at `w = Q^M z`, so `|R_M(w) − T_0| ≤ |T_0|/3`; at `u = ±x^{u'}`, `z = ±x^{z'}`
  (`u', z' ∈ {1, 2}`) this gives `x^{E}/64 ≤ |W_M R_M(Q^M z)| ≤ 64 x^{E}`;
* `|B_{M,M}| ≤ 4096 (M + 1)`.
-/

@[expose] public section

open Finset Filter Topology

namespace MockTheta.V239

/-! ### Bounds for `(u; Q)_n` -/

lemma hr_abs_apoch_le {u Q : ℝ} (hQ0 : 0 ≤ Q) (k n : ℕ) :
    |apoch u Q k n| ≤ apoch (-|u|) Q k n := by
  rw [apoch, apoch, abs_prod]
  refine prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  have hq := pow_nonneg hQ0 (k + i)
  have h1 : |u * Q ^ (k + i)| = |u| * Q ^ (k + i) := by rw [abs_mul, abs_of_nonneg hq]
  have h2 := le_abs_self (u * Q ^ (k + i))
  have h3 := neg_abs_le (u * Q ^ (k + i))
  rw [abs_le]; constructor <;> nlinarith

lemma hr_geom_le {Q : ℝ} (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 / 4) (n : ℕ) :
    ∑ i ∈ range n, Q ^ i ≤ 4 / 3 := by
  have hg : (∑ i ∈ range n, Q ^ i) * (1 - Q) = 1 - Q ^ n := geom_sum_mul_neg Q n
  have hs0 : 0 ≤ ∑ i ∈ range n, Q ^ i := sum_nonneg fun i _ ↦ pow_nonneg hQ0 i
  nlinarith [pow_nonneg hQ0 n]

section apoch

variable {u Q : ℝ} (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 / 4) (hu : |u| ≤ 1 / 2)
include hQ0 hQ hu

lemma hr_abs_apoch_le_three (k n : ℕ) : |apoch u Q k n| ≤ 3 := by
  refine (hr_abs_apoch_le hQ0 k n).trans (re_apoch_le_three (abs_nonneg u) hQ0 hQ ?_ n)
  have : Q ^ k ≤ 1 := pow_le_one₀ hQ0 (by linarith)
  nlinarith [abs_nonneg u]

lemma hr_apoch_lower : ∀ n, 1 - |u| * ∑ i ∈ range n, Q ^ i ≤ apoch u Q 0 n
  | 0 => by simp [apoch]
  | n + 1 => by
    have ih := hr_apoch_lower n
    have hS := hr_geom_le hQ0 hQ (n + 1)
    rw [sum_range_succ] at hS
    rw [apoch, prod_range_succ, ← apoch, sum_range_succ, zero_add]
    set S := ∑ i ∈ range n, Q ^ i
    set P := apoch u Q 0 n
    have hq := pow_nonneg hQ0 n
    have hS0 : 0 ≤ S := sum_nonneg fun i _ ↦ pow_nonneg hQ0 i
    have hua := abs_nonneg u
    have h1 : u * Q ^ n ≤ |u| * Q ^ n := mul_le_mul_of_nonneg_right (le_abs_self u) hq
    have h2 : |u| * (S + Q ^ n) ≤ 2 / 3 := by nlinarith
    have hP0 : 0 ≤ P := by nlinarith
    have h3 : 0 ≤ 1 - |u| * Q ^ n := by nlinarith
    nlinarith [mul_nonneg hP0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 ih) h3,
      mul_nonneg (mul_nonneg hua hS0) (mul_nonneg hua hq)]

lemma hr_apoch_ge_third (n : ℕ) : 1 / 3 ≤ apoch u Q 0 n := by
  have h1 := hr_apoch_lower hQ0 hQ hu n
  have h2 := hr_geom_le hQ0 hQ n
  nlinarith [abs_nonneg u]

/-! ### The series `H_u(z; Q)` -/

lemma hr_norm_c_le (z : ℝ) (n : ℕ) : ‖apoch u Q 0 n * z ^ n‖ ≤ 3 * |z| ^ n := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (hr_abs_apoch_le_three hQ0 hQ hu 0 n) (by positivity)

lemma hr_hasSum_Hs {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n ↦ apoch u Q 0 n * z ^ n) (Hs Q u z) :=
  (Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg z) hz).mul_left 3)
    (hr_norm_c_le hQ0 hQ hu z)).hasSum

omit hQ0 hQ hu in
lemma hr_Hs_partial (z : ℝ) : ∀ L,
    (1 - z) * (∑ n ∈ range L, apoch u Q 0 n * z ^ n) - 1 +
      u * z * (∑ n ∈ range L, apoch u Q 0 n * (Q * z) ^ n) = -(apoch u Q 0 L * z ^ L)
  | 0 => by simp [apoch]
  | L + 1 => by
    have ih := hr_Hs_partial z L
    have hc : apoch u Q 0 (L + 1) = apoch u Q 0 L * (1 - u * Q ^ (0 + L)) := by
      rw [apoch, prod_range_succ]; rfl
    simp only [sum_range_succ]
    rw [hc, zero_add]
    linear_combination ih

/-- `(1 − z) H(z) = 1 − u z H(Qz)`. -/
lemma hr_Hs_func {z : ℝ} (hz : |z| < 1) :
    (1 - z) * Hs Q u z = 1 - u * z * Hs Q u (Q * z) := by
  have hQz : |Q * z| < 1 := by
    rw [abs_mul, abs_of_nonneg hQ0]; nlinarith [abs_nonneg z]
  have t1 := (hr_hasSum_Hs hQ0 hQ hu hz).tendsto_sum_nat
  have t2 := (hr_hasSum_Hs hQ0 hQ hu hQz).tendsto_sum_nat
  have hL := ((t1.const_mul (1 - z)).sub_const 1).add (t2.const_mul (u * z))
  have hR : Tendsto (fun L ↦ -(apoch u Q 0 L * z ^ L)) atTop (𝓝 0) := by
    have hg : Tendsto (fun L : ℕ ↦ 3 * |z| ^ L) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg z) hz).const_mul 3
    simpa using (squeeze_zero_norm (hr_norm_c_le hQ0 hQ hu z) hg).neg
  have := tendsto_nhds_unique (hL.congr fun L ↦ hr_Hs_partial z L) hR
  linear_combination this

end apoch

/-! ### The iteration -/

/-- If `(1 − Qⁱz) g_i = 1 − u Qⁱ z g_{i+1}` then `W_k g_k = U_k + V_k g_0`. -/
lemma hr_iterate (Q u z : ℝ) (g : ℕ → ℝ)
    (hg : ∀ i, (1 - Q ^ i * z) * g i = 1 - u * Q ^ i * z * g (i + 1)) :
    ∀ k, WH Q u z k * g k = UH Q u z k + VH Q z k * g 0
  | 0 => by simp [WH, UH, VH]
  | k + 1 => by
    have ih := hr_iterate Q u z g hg k
    simp only [WH, UH, VH]
    linear_combination (WH Q u z k) * hg k - (1 - Q ^ k * z) * ih

/-- **(b1) of v240 Lemma P323**: `B_{M,k} H(z) − A_{M,k} = W_k R_M(Q^k z)`. -/
theorem BH_Hs_sub_AH {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) {u z : ℝ} (hu : |u| ≤ x)
    (hz : |z| ≤ x) (M k : ℕ) :
    BH (x ^ 2) u z M k * Hs (x ^ 2) u z - AH (x ^ 2) u z M k =
      WH (x ^ 2) u z k * RH (x ^ 2) u M ((x ^ 2) ^ k * z) := by
  have hQ0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hQ : x ^ 2 ≤ 1 / 4 := by nlinarith
  have hu' : |u| ≤ 1 / 2 := hu.trans hx
  set g : ℕ → ℝ := fun i ↦ Hs (x ^ 2) u ((x ^ 2) ^ i * z)
  have hzi : ∀ i, |(x ^ 2) ^ i * z| < 1 := fun i ↦ by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hQ0 i)]
    have : (x ^ 2) ^ i ≤ 1 := pow_le_one₀ hQ0 (by linarith)
    nlinarith [abs_nonneg z]
  have hg : ∀ i, (1 - (x ^ 2) ^ i * z) * g i = 1 - u * (x ^ 2) ^ i * z * g (i + 1) := by
    intro i
    have h := hr_Hs_func hQ0 hQ hu' (hzi i)
    rw [show x ^ 2 * ((x ^ 2) ^ i * z) = (x ^ 2) ^ (i + 1) * z by ring] at h
    simp only [g]; linear_combination h
  have hit := hr_iterate (x ^ 2) u z g hg k
  simp only [g, pow_zero, one_mul] at hit
  rw [BH, AH, RH]
  linear_combination (-(QH (x ^ 2) u M ((x ^ 2) ^ k * z))) * hit

/-! ### The remainder as a series -/

/-- The terms `r_{2M+1+t} w^{2M+1+t}` of `R_M(w)` (Lemma P323 (a)). -/
noncomputable def hr_TH (Q u : ℝ) (M : ℕ) (w : ℝ) (t : ℕ) : ℝ :=
  u ^ M * Q ^ (M ^ 2) * apoch Q Q t M * apoch u Q 0 (M + 1 + t) * w ^ (2 * M + 1 + t)

section remainder

variable {Q u : ℝ} (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 / 4) (hu : |u| ≤ 1 / 2)
include hQ0 hQ hu

/-- Given Lemma P323 (a) (`hr`): `R_M(w) = Σ_t r_{2M+1+t} w^{2M+1+t}`. -/
lemma hr_hasSum_TH (hr : ∀ (Q u : ℝ) (M m : ℕ), M < m →
      rH Q u M m = if m ≤ 2 * M then 0 else
      u ^ M * Q ^ (M ^ 2) * apoch Q Q (m - 2 * M - 1) M * apoch u Q 0 (m - M))
    (M : ℕ) {w : ℝ} (hw : |w| < 1) : HasSum (hr_TH Q u M w) (RH Q u M w) := by
  have hG := hr_hasSum_Hs hQ0 hQ hu hw
  set f : ℕ → ℕ → ℝ := fun j m ↦
    if j ≤ m then eH Q u M j * apoch u Q 0 (m - j) * w ^ m else 0
  have hf : ∀ j ∈ range (M + 1), HasSum (f j) (eH Q u M j * w ^ j * Hs Q u w) := by
    intro j _
    rw [← hasSum_nat_add_iff' j]
    have h0 : ∑ i ∈ range j, f j i = 0 :=
      sum_eq_zero fun i hi ↦ by simp [f, show ¬ j ≤ i by have := mem_range.1 hi; omega]
    rw [h0, sub_zero]
    have := hG.mul_left (eH Q u M j * w ^ j)
    refine this.congr_fun fun n ↦ ?_
    simp only [f, ite_eq_left (show j ≤ n + j by omega), Nat.add_sub_cancel, pow_add]; ring
  have hQG := hasSum_sum hf
  rw [← sum_mul] at hQG
  have hP : HasSum (fun m ↦ if m < M + 1 then pH Q u M m * w ^ m else 0) (PH Q u M w) := by
    have : HasSum (fun m ↦ if m < M + 1 then pH Q u M m * w ^ m else 0)
        (∑ m ∈ range (M + 1), if m < M + 1 then pH Q u M m * w ^ m else 0) :=
      hasSum_sum_of_ne_finset_zero (fun m hm ↦ by simp only [mem_range] at hm; simp [hm])
    rw [PH]; convert this using 1
    exact sum_congr rfl fun m hm ↦ by simp [mem_range.1 hm]
  have hD := hQG.sub hP
  have hcoef : ∀ m, ∑ j ∈ range (M + 1), f j m -
      (if m < M + 1 then pH Q u M m * w ^ m else 0) =
      if m < M + 1 then 0 else rH Q u M m * w ^ m := by
    intro m
    simp only [f]
    rw [← sum_filter]
    split_ifs with hm
    · rw [show (range (M + 1)).filter (· ≤ m) = range (m + 1) by
        ext j; simp only [mem_filter, mem_range]; omega, pH, sum_mul, sub_self]
    · rw [filter_true_of_mem fun j hj ↦ by have := mem_range.1 hj; omega, sub_zero, rH,
        sum_mul]
  rw [RH, QH]
  simp_rw [hcoef] at hD
  have h0 : ∑ i ∈ range (M + 1),
      (if i < M + 1 then (0 : ℝ) else rH Q u M i * w ^ i) = 0 :=
    sum_eq_zero fun i hi ↦ ite_eq_left (mem_range.1 hi)
  rw [← hasSum_nat_add_iff' (M + 1), h0, sub_zero] at hD
  have h1 : ∑ n ∈ range M, (if n + (M + 1) < M + 1 then (0 : ℝ) else
      rH Q u M (n + (M + 1)) * w ^ (n + (M + 1))) = 0 :=
    sum_eq_zero fun n hn ↦ by
      have := mem_range.1 hn
      rw [ite_eq_right (by omega), hr Q u M _ (by omega), ite_eq_left (by omega), zero_mul]
  rw [← hasSum_nat_add_iff' M, h1, sub_zero] at hD
  refine hD.congr_fun fun t ↦ ?_
  rw [ite_eq_right (by omega), hr Q u M _ (by omega), ite_eq_right (by omega), hr_TH,
    show t + M + (M + 1) - 2 * M - 1 = t by omega, show t + M + (M + 1) - M = M + 1 + t by omega,
    show t + M + (M + 1) = 2 * M + 1 + t by omega]

omit hQ0 hQ hu in
lemma hr_TH_succ (M : ℕ) (w : ℝ) (t : ℕ) :
    hr_TH Q u M w (t + 1) * (1 - Q ^ (t + 1)) =
      hr_TH Q u M w t * ((1 - u * Q ^ (M + 1 + t)) * w * (1 - Q ^ (t + 1 + M))) := by
  have e1 : apoch Q Q (t + 1) M * (1 - Q ^ (t + 1)) = apoch Q Q t M * (1 - Q ^ (t + 1 + M)) := by
    have a1 : apoch Q Q t (M + 1) = apoch Q Q t M * (1 - Q * Q ^ (t + M)) := by
      rw [apoch, prod_range_succ]; rfl
    have a2 : apoch Q Q t (M + 1) = apoch Q Q (t + 1) M * (1 - Q * Q ^ (t + 0)) := by
      rw [apoch, prod_range_succ', apoch]
      congr 1; exact prod_congr rfl fun i _ ↦ by ring_nf
    have b1 : Q * Q ^ (t + M) = Q ^ (t + 1 + M) := by ring
    have b2 : Q * Q ^ (t + 0) = Q ^ (t + 1) := by ring
    rw [b1] at a1; rw [b2] at a2
    rw [← a2, a1]
  have e2 : apoch u Q 0 (M + 1 + (t + 1)) =
      apoch u Q 0 (M + 1 + t) * (1 - u * Q ^ (M + 1 + t)) := by
    rw [show M + 1 + (t + 1) = M + 1 + t + 1 by omega, apoch, prod_range_succ, ← apoch,
      zero_add]
  unfold hr_TH
  rw [e2, show 2 * M + 1 + (t + 1) = 2 * M + 1 + t + 1 by omega, pow_succ]
  linear_combination (u ^ M * Q ^ (M ^ 2) * apoch u Q 0 (M + 1 + t) *
    (1 - u * Q ^ (M + 1 + t)) * (w ^ (2 * M + 1 + t) * w)) * e1

lemma hr_TH_succ_le (M : ℕ) {w : ℝ} (hw : |w| ≤ 1 / 8) (t : ℕ) :
    |hr_TH Q u M w (t + 1)| ≤ |hr_TH Q u M w t| / 4 := by
  have h := congrArg abs (hr_TH_succ (Q := Q) (u := u) M w t)
  have hq1 : Q ^ (t + 1) ≤ 1 / 4 := (pow_le_of_le_one hQ0 (by linarith) (by omega)).trans hQ
  have hq1' := pow_nonneg hQ0 (t + 1)
  have hq2 : Q ^ (M + 1 + t) ≤ 1 := pow_le_one₀ hQ0 (by linarith)
  have hq2' := pow_nonneg hQ0 (M + 1 + t)
  have hq3 : Q ^ (t + 1 + M) ≤ 1 := pow_le_one₀ hQ0 (by linarith)
  have hq3' := pow_nonneg hQ0 (t + 1 + M)
  have ha : |1 - u * Q ^ (M + 1 + t)| ≤ 3 / 2 := by
    have := (hr_abs_apoch_le_three hQ0 hQ hu (M + 1 + t) 0)
    have h1 : |u * Q ^ (M + 1 + t)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hq2']; nlinarith [abs_nonneg u]
    have := abs_sub (1 : ℝ) (u * Q ^ (M + 1 + t))
    rw [abs_one] at this; linarith
  rw [abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - Q ^ (t + 1)),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - Q ^ (t + 1 + M))] at h
  set A := |hr_TH Q u M w (t + 1)|
  set B := |hr_TH Q u M w t|
  have hA := abs_nonneg (hr_TH Q u M w (t + 1))
  have hB := abs_nonneg (hr_TH Q u M w t)
  have hX : |1 - u * Q ^ (M + 1 + t)| * |w| * (1 - Q ^ (t + 1 + M)) ≤ 3 / 16 := by
    have := abs_nonneg w
    have := abs_nonneg (1 - u * Q ^ (M + 1 + t))
    calc |1 - u * Q ^ (M + 1 + t)| * |w| * (1 - Q ^ (t + 1 + M)) ≤ 3 / 2 * (1 / 8) * 1 := by
          gcongr; linarith
      _ = 3 / 16 := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left hX hB]

lemma hr_TH_le_geom (M : ℕ) {w : ℝ} (hw : |w| ≤ 1 / 8) :
    ∀ t, |hr_TH Q u M w t| ≤ |hr_TH Q u M w 0| * (1 / 4) ^ t
  | 0 => by simp
  | t + 1 => by
    have ih := hr_TH_le_geom M hw t
    have h1 := hr_TH_succ_le hQ0 hQ hu M hw t
    rw [pow_succ]; linarith

/-- `|R_M(w) − T_0| ≤ |T_0|/3` for `|w| ≤ 1/8`. -/
lemma hr_RH_bounds (hr : ∀ (Q u : ℝ) (M m : ℕ), M < m →
      rH Q u M m = if m ≤ 2 * M then 0 else
      u ^ M * Q ^ (M ^ 2) * apoch Q Q (m - 2 * M - 1) M * apoch u Q 0 (m - M))
    (M : ℕ) {w : ℝ} (hw : |w| ≤ 1 / 8) :
    |RH Q u M w - hr_TH Q u M w 0| ≤ |hr_TH Q u M w 0| / 3 := by
  have hR := hr_hasSum_TH hQ0 hQ hu hr M (w := w) (by linarith)
  have hR1 := (hasSum_nat_add_iff' 1).2 hR
  simp only [range_one, sum_singleton] at hR1
  have hg : HasSum (fun t ↦ |hr_TH Q u M w 0| * (1 / 4) ^ (t + 1))
      (|hr_TH Q u M w 0| / 3) := by
    have := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (|hr_TH Q u M w 0| * (1 / 4))
    convert this using 1
    · ext t; ring
    · norm_num; ring
  exact hR1.norm_le_of_bounded hg fun t ↦ hr_TH_le_geom hQ0 hQ hu M hw (t + 1)

end remainder

/-! ### The sizes at `Q = x²`, `u = ±x^{u'}`, `z = ±x^{z'}` -/

lemma hr_WH_mul (x u z : ℝ) : ∀ M, WH (x ^ 2) u z M * x ^ M = u ^ M * z ^ M * x ^ (M * M)
  | 0 => by simp [WH]
  | M + 1 => by
    have ih := hr_WH_mul x u z M
    have hexp : (x ^ 2) ^ M * x * x ^ (M * M) = x ^ ((M + 1) * (M + 1)) := by
      rw [← pow_mul, ← pow_succ, ← pow_add]; congr 1; ring
    rw [WH]
    linear_combination (u * (x ^ 2) ^ M * z * x) * ih + u ^ (M + 1) * z ^ (M + 1) * hexp

lemma hr_abs_sign {x s : ℝ} (hx0 : 0 < x) (hs : s = 1 ∨ s = -1) (p : ℕ) :
    |s * x ^ p| = x ^ p := by
  rcases hs with rfl | rfl <;> simp [abs_of_pos (pow_pos hx0 p)]

/-- `x^{E}/64 ≤ |W_M R_M(Q^M z)| ≤ 64 x^{E}` (v240 Lemma P323 (b1)), given the remainder
formula of Lemma P323 (a) (`hr`). -/
theorem WH_RH_bounds {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) {us zs : ℝ}
    (hus : us = 1 ∨ us = -1) (hzs : zs = 1 ∨ zs = -1) {up zp M : ℕ}
    (hup : up = 1 ∨ up = 2) (hzp : zp = 1 ∨ zp = 2) (hM : 1 ≤ M)
    (hr : ∀ (Q u : ℝ) (M m : ℕ), M < m → rH Q u M m = if m ≤ 2 * M then 0 else
      u ^ M * Q ^ (M ^ 2) * apoch Q Q (m - 2 * M - 1) M * apoch u Q 0 (m - M)) :
    x ^ EH up zp M / 64 ≤
        |WH (x ^ 2) (us * x ^ up) (zs * x ^ zp) M *
          RH (x ^ 2) (us * x ^ up) M ((x ^ 2) ^ M * (zs * x ^ zp))| ∧
      |WH (x ^ 2) (us * x ^ up) (zs * x ^ zp) M *
          RH (x ^ 2) (us * x ^ up) M ((x ^ 2) ^ M * (zs * x ^ zp))| ≤ 64 * x ^ EH up zp M := by
  have hQ0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hQ : x ^ 2 ≤ 1 / 4 := by nlinarith
  have hQa : |x ^ 2| ≤ 1 / 2 := by rw [abs_of_nonneg hQ0]; linarith
  have hx1 : x ≤ 1 := by linarith
  set u := us * x ^ up
  set z := zs * x ^ zp
  set w := (x ^ 2) ^ M * z
  have hua : |u| = x ^ up := hr_abs_sign hx0 hus up
  have hza : |z| = x ^ zp := hr_abs_sign hx0 hzs zp
  have hu : |u| ≤ 1 / 2 := by
    rw [hua]; exact (pow_le_of_le_one hx0.le hx1 (by omega)).trans hx
  have hwa : |w| = x ^ (2 * M + zp) := by
    rw [abs_mul, hza, abs_of_nonneg (pow_nonneg hQ0 M), ← pow_mul, ← pow_add]
  have hw : |w| ≤ 1 / 8 := by
    rw [hwa]
    calc x ^ (2 * M + zp) ≤ x ^ 3 := pow_le_pow_of_le_one hx0.le hx1 (by omega)
      _ ≤ (1 / 2) ^ 3 := by gcongr
      _ = 1 / 8 := by norm_num
  have hRb := hr_RH_bounds hQ0 hQ hu hr M hw
  set T := hr_TH (x ^ 2) u M w 0
  set R := RH (x ^ 2) u M w
  have hR1 : 2 / 3 * |T| ≤ |R| := by
    have := abs_sub_abs_le_abs_sub T R; rw [abs_sub_comm] at this; linarith
  have hR2 : |R| ≤ 4 / 3 * |T| := by
    have := abs_sub_abs_le_abs_sub R T; linarith
  -- `T_0`
  have hP0 : 1 / 4 ≤ apoch (x ^ 2) (x ^ 2) 0 M ∧ apoch (x ^ 2) (x ^ 2) 0 M ≤ 1 := by
    have e : apoch (x ^ 2) (x ^ 2) 0 M = poch (x ^ 2) 1 M := by
      rw [apoch, poch]; exact prod_congr rfl fun i _ ↦ by ring
    rw [e]
    exact ⟨poch_abs_ge hQa le_rfl M, poch_le_one' hQ0 (by linarith) 1 M⟩
  have hA1 := hr_apoch_ge_third hQ0 hQ hu (M + 1)
  have hA3 := (abs_le.1 (hr_abs_apoch_le_three hQ0 hQ hu 0 (M + 1))).2
  set F := apoch (x ^ 2) (x ^ 2) 0 M * apoch u (x ^ 2) 0 (M + 1)
  have hF1 : 1 / 12 ≤ F := by nlinarith
  have hF3 : F ≤ 3 := by nlinarith
  set P2 := x ^ (up * M) * (x ^ 2) ^ (M ^ 2) * (x ^ (2 * M + zp)) ^ (2 * M + 1)
  have hT : |T| = F * P2 := by
    simp only [T, hr_TH, add_zero]
    simp only [abs_mul, abs_pow, hua, hwa, abs_of_nonneg hQ0,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ apoch (x ^ 2) (x ^ 2) 0 M),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ apoch u (x ^ 2) 0 (M + 1)), F, P2]
    ring
  -- `W_M`
  set P1 := x ^ (up * M) * x ^ (zp * M) * x ^ (M * M)
  have hW : |WH (x ^ 2) u z M| * x ^ M = P1 := by
    have := congrArg abs (hr_WH_mul x u z M)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx0.le M), abs_mul, abs_mul, abs_pow, abs_pow, hua,
      hza, abs_of_nonneg (pow_nonneg hx0.le _), ← pow_mul, ← pow_mul] at this
    exact this
  have hE : P1 * P2 = x ^ EH up zp M * x ^ M := by
    simp only [P1, P2, ← pow_mul, ← pow_add]; congr 1; simp only [EH]; ring
  have hX := pow_pos hx0 M
  have hEp := pow_pos hx0 (EH up zp M)
  have hP2 : 0 ≤ P2 := by positivity
  have hP1 : 0 ≤ P1 := by positivity
  set a := |WH (x ^ 2) u z M|
  rw [abs_mul]
  have ha := abs_nonneg (WH (x ^ 2) u z M)
  constructor
  · rw [← mul_le_mul_iff_of_pos_right hX]
    have h1 : P1 * (2 / 3 * (F * P2)) ≤ P1 * |R| := by
      rw [← hT]; exact mul_le_mul_of_nonneg_left hR1 hP1
    have h2 : 1 / 18 * (P1 * P2) ≤ P1 * (2 / 3 * (F * P2)) := by
      have := mul_nonneg hP1 hP2; nlinarith
    calc x ^ EH up zp M / 64 * x ^ M ≤ 1 / 18 * (P1 * P2) := by
          rw [hE]; nlinarith [mul_pos hEp hX]
      _ ≤ P1 * |R| := h2.trans h1
      _ = a * |R| * x ^ M := by rw [← hW]; ring
  · rw [← mul_le_mul_iff_of_pos_right hX]
    have h1 : P1 * |R| ≤ P1 * (4 / 3 * (F * P2)) := by
      rw [← hT]; exact mul_le_mul_of_nonneg_left hR2 hP1
    have h2 : P1 * (4 / 3 * (F * P2)) ≤ 4 * (P1 * P2) := by
      have := mul_nonneg hP1 hP2; nlinarith
    calc a * |R| * x ^ M = P1 * |R| := by rw [← hW]; ring
      _ ≤ 4 * (P1 * P2) := h1.trans h2
      _ ≤ 64 * x ^ EH up zp M * x ^ M := by rw [hE]; nlinarith [mul_pos hEp hX]

/-! ### `|B_{M,M}|` -/

lemma hr_abs_VH_le {Q z : ℝ} (hQ0 : 0 ≤ Q) : ∀ k, |VH Q z k| ≤ apoch (-|z|) Q 0 k
  | 0 => by simp [VH, apoch]
  | k + 1 => by
    have ih := hr_abs_VH_le (z := z) hQ0 k
    have hq := pow_nonneg hQ0 k
    have h0 : 0 ≤ apoch (-|z|) Q 0 k := (abs_nonneg _).trans ih
    rw [VH, apoch, prod_range_succ, ← apoch, abs_mul, abs_neg, zero_add]
    have h1 : |1 - Q ^ k * z| ≤ 1 - -|z| * Q ^ k := by
      have := abs_sub (1 : ℝ) (Q ^ k * z)
      rw [abs_one, abs_mul, abs_of_nonneg hq] at this; linarith
    calc |1 - Q ^ k * z| * |VH Q z k| ≤ (1 - -|z| * Q ^ k) * apoch (-|z|) Q 0 k :=
          mul_le_mul h1 ih (abs_nonneg _) (by nlinarith [abs_nonneg z])
      _ = apoch (-|z|) Q 0 k * (1 - -|z| * Q ^ k) := by ring

/-- `|B_{M,M}| ≤ 4096 (M + 1)` at `Q = x²`, `|u|, |z| ≤ x`. -/
theorem abs_BH_le {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) {u z : ℝ} (hu : |u| ≤ x)
    (hz : |z| ≤ x) (M : ℕ) : |BH (x ^ 2) u z M M| ≤ 4096 * (M + 1) := by
  have hQ0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hQ : x ^ 2 ≤ 1 / 4 := by nlinarith
  have hQa : |x ^ 2| ≤ 1 / 2 := by rw [abs_of_nonneg hQ0]; linarith
  have hu' : |u| ≤ 1 / 2 := hu.trans hx
  have hV : |VH (x ^ 2) z M| ≤ 3 :=
    (hr_abs_VH_le hQ0 M).trans (re_apoch_le_three (abs_nonneg z) hQ0 hQ
      (by rw [pow_zero, mul_one]; linarith) M)
  set w := (x ^ 2) ^ M * z
  have hw : |w| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hQ0 M)]
    have : (x ^ 2) ^ M ≤ 1 := pow_le_one₀ hQ0 (by linarith)
    nlinarith [abs_nonneg z]
  have he : ∀ j ∈ range (M + 1), |eH (x ^ 2) u M j * w ^ j| ≤ 192 := fun j hj ↦ by
    have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    obtain ⟨hq0, hq1⟩ := qbin_bounds hQa hj'
    have h1 := hr_abs_apoch_le_three hQ0 hQ hu' (M + 1 - j) j
    have h2 : (x ^ 2) ^ (j.choose 2) ≤ 1 := pow_le_one₀ hQ0 (by linarith)
    rw [abs_mul, abs_pow, eH, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_pow, abs_of_nonneg hQ0, abs_of_nonneg hq0]
    calc (x ^ 2) ^ (j.choose 2) * qbin (x ^ 2) M j * |apoch u (x ^ 2) (M + 1 - j) j| * |w| ^ j
        ≤ 1 * 64 * 3 * 1 := by
          gcongr
          exact pow_le_one₀ (abs_nonneg w) hw
      _ = 192 := by norm_num
  have hQH : |QH (x ^ 2) u M w| ≤ 192 * (M + 1) := by
    unfold QH
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  rw [BH, abs_mul]
  have : (0 : ℝ) ≤ M := M.cast_nonneg
  nlinarith [abs_nonneg (QH (x ^ 2) u M w), abs_nonneg (VH (x ^ 2) z M)]

end MockTheta.V239
