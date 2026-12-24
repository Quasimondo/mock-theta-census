module

public import RogersRamanujan.NumberTheory.QTheory.Defs
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
import RogersRamanujan.NumberTheory.QTheory.Basic
import QSeries.Analytic.EulerExpansion
import Mathlib.Tactic

/-!
# `Σ_n (a; q)_n zⁿ = Σ_k (−az)^k q^{k(k−1)/2}/(z; q)_{k+1}` over `ℂ`

For `a, q, z ∈ ℂ` with `|q| < 1` and `|z| < 1` (`pochPow_hasSum`). Both sides satisfy
`(1 − z)F(z) = 1 − az·F(qz)`; their difference `D` then satisfies
`(z; q)_n·D(z) = (−az)^n q^{n(n−1)/2}·D(qⁿz)`, and `D` is bounded on `|w| ≤ |z|`, so `D = 0`.
Auxiliary bounds: `|(a; q)_n| ≤ e^{|a|/(1−|q|)}` (`pochPow_norm_le`) and
`|(w; q)_n| ≥ exp(−r/((1 − r)(1 − |q|)))` for `|w| ≤ r < 1` (`pochPow_norm_ge`).
-/

@[expose] public section

open Finset Filter Topology

noncomputable section

namespace QSeries.Analytic

variable {a q : ℂ}

/-- `e^{−x/(1−x)} ≤ 1 − x` for `x < 1`. -/
lemma pochPow_exp_le {x : ℝ} (h1 : x < 1) : Real.exp (-(x / (1 - x))) ≤ 1 - x := by
  have hp : 0 < 1 - x := by linarith
  have h := Real.add_one_le_exp (x / (1 - x))
  have e : x / (1 - x) + 1 = 1 / (1 - x) := by field_simp; ring
  rw [e] at h
  rw [Real.exp_neg]
  calc (Real.exp (x / (1 - x)))⁻¹ ≤ (1 / (1 - x))⁻¹ := inv_anti₀ (by positivity) h
    _ = 1 - x := by rw [one_div, inv_inv]

/-- `|(a; q)_n| ≤ e^{|a|/(1−|q|)}`. -/
lemma pochPow_norm_le (hq : ‖q‖ < 1) (n : ℕ) :
    ‖qPochhammer a q n‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
  have hq0 := norm_nonneg q
  rw [qPochhammer, norm_prod]
  calc ∏ i ∈ range n, ‖1 - a * q ^ i‖ ≤ ∏ i ∈ range n, Real.exp (‖a‖ * ‖q‖ ^ i) :=
        prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
          have h1 := norm_sub_le (1 : ℂ) (a * q ^ i)
          rw [norm_one, norm_mul, norm_pow] at h1
          linarith [Real.add_one_le_exp (‖a‖ * ‖q‖ ^ i)]
    _ = Real.exp (∑ i ∈ range n, ‖a‖ * ‖q‖ ^ i) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one hq0 hq, ← tsum_mul_left]
        exact ((summable_geometric_of_lt_one hq0 hq).mul_left _).sum_le_tsum _
          (fun i _ ↦ by positivity)

/-- `|(w; q)_n| ≥ exp(−r/((1 − r)(1 − |q|)))` for `|w| ≤ r < 1`. -/
lemma pochPow_norm_ge {w : ℂ} {r : ℝ} (hr : r < 1) (hw : ‖w‖ ≤ r) (hq : ‖q‖ < 1) (n : ℕ) :
    Real.exp (-(r / ((1 - r) * (1 - ‖q‖)))) ≤ ‖qPochhammer w q n‖ := by
  have hr0 : 0 ≤ r := (norm_nonneg w).trans hw
  have hq0 := norm_nonneg q
  have hr1 : 0 < 1 - r := by linarith
  have hq1 : 0 < 1 - ‖q‖ := by linarith
  have hfac : ∀ i ∈ range n, Real.exp (-(r * ‖q‖ ^ i / (1 - r))) ≤ ‖1 - w * q ^ i‖ := by
    intro i _
    have hqi : ‖q‖ ^ i ≤ 1 := pow_le_one₀ hq0 hq.le
    have hx0 : 0 ≤ r * ‖q‖ ^ i := by positivity
    have hx1 : r * ‖q‖ ^ i ≤ r := mul_le_of_le_one_right hr0 hqi
    have h1 := norm_sub_norm_le (1 : ℂ) (w * q ^ i)
    rw [norm_one, norm_mul, norm_pow] at h1
    have h2 : ‖w‖ * ‖q‖ ^ i ≤ r * ‖q‖ ^ i := by gcongr
    have h3 := pochPow_exp_le (x := r * ‖q‖ ^ i) (by linarith)
    have h4 : r * ‖q‖ ^ i / (1 - r * ‖q‖ ^ i) ≤ r * ‖q‖ ^ i / (1 - r) :=
      div_le_div_of_nonneg_left hx0 hr1 (by linarith)
    calc Real.exp (-(r * ‖q‖ ^ i / (1 - r)))
        ≤ Real.exp (-(r * ‖q‖ ^ i / (1 - r * ‖q‖ ^ i))) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 - r * ‖q‖ ^ i := h3
      _ ≤ _ := by linarith
  rw [qPochhammer, norm_prod]
  calc Real.exp (-(r / ((1 - r) * (1 - ‖q‖))))
      ≤ Real.exp (∑ i ∈ range n, -(r * ‖q‖ ^ i / (1 - r))) := by
        apply Real.exp_le_exp.2
        rw [sum_neg_distrib, neg_le_neg_iff]
        have hs := (summable_geometric_of_lt_one hq0 hq).mul_left (r / (1 - r))
        calc ∑ i ∈ range n, r * ‖q‖ ^ i / (1 - r) = ∑ i ∈ range n, r / (1 - r) * ‖q‖ ^ i :=
              sum_congr rfl fun i _ ↦ by ring
          _ ≤ ∑' i, r / (1 - r) * ‖q‖ ^ i := hs.sum_le_tsum _ (fun i _ ↦ by positivity)
          _ = r / ((1 - r) * (1 - ‖q‖)) := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq]; field_simp
    _ = ∏ i ∈ range n, Real.exp (-(r * ‖q‖ ^ i / (1 - r))) := Real.exp_sum _ _
    _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hfac

/-- The term `(−aw)^k q^{k(k−1)/2}/(w; q)_{k+1}`. -/
def pochPowT (a q w : ℂ) (k : ℕ) : ℂ := (-(a * w)) ^ k * q ^ k.choose 2 / qPochhammer w q (k + 1)

/-- The bound `|(−aw)^k q^{k(k−1)/2}/(w; q)_{k+1}| ≤ e^{c}·ρ^{k(k−1)/2}(|a|r)^k`. -/
lemma pochPowT_norm_le {w : ℂ} {r : ℝ} (hr : r < 1) (hw : ‖w‖ ≤ r) (hq : ‖q‖ < 1) (k : ℕ) :
    ‖pochPowT a q w k‖ ≤ Real.exp (r / ((1 - r) * (1 - ‖q‖))) *
      (((1 + ‖q‖) / 2) ^ k.choose 2 * (‖a‖ * r) ^ k) := by
  have hm := pochPow_norm_ge hr hw hq (k + 1)
  have hm0 : 0 < ‖qPochhammer w q (k + 1)‖ := (Real.exp_pos _).trans_le hm
  have hq0 := norm_nonneg q
  rw [pochPowT, norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_mul,
    div_le_iff₀ hm0]
  have h1 : ‖q‖ ^ k.choose 2 ≤ ((1 + ‖q‖) / 2) ^ k.choose 2 := by gcongr; linarith
  have h2 : (‖a‖ * ‖w‖) ^ k ≤ (‖a‖ * r) ^ k := by gcongr
  have he : Real.exp (r / ((1 - r) * (1 - ‖q‖))) * Real.exp (-(r / ((1 - r) * (1 - ‖q‖)))) =
      1 := by rw [← Real.exp_add]; simp
  have hr0 : 0 ≤ r := (norm_nonneg w).trans hw
  set c := r / ((1 - r) * (1 - ‖q‖))
  set X := ((1 + ‖q‖) / 2) ^ k.choose 2 * (‖a‖ * r) ^ k
  have hX : 0 ≤ X := mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (norm_nonneg _) hr0) _)
  calc (‖a‖ * ‖w‖) ^ k * ‖q‖ ^ k.choose 2 ≤ (‖a‖ * r) ^ k * ((1 + ‖q‖) / 2) ^ k.choose 2 := by
        gcongr
    _ = Real.exp c * X * Real.exp (-c) := by
        rw [show Real.exp c * X * Real.exp (-c) = (Real.exp c * Real.exp (-c)) * X by ring, he]
        simp only [X]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (mul_nonneg (Real.exp_pos _).le hX)

lemma pochPow_summable_bound (hq : ‖q‖ < 1) (R : ℝ) :
    Summable fun k : ℕ ↦ ((1 + ‖q‖) / 2) ^ k.choose 2 * R ^ k :=
  summable_pow_choose_two_mul_pow (by positivity) (by linarith) R

lemma pochPowT_summable {w : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    Summable (pochPowT a q w) :=
  Summable.of_norm_bounded ((pochPow_summable_bound hq _).mul_left _)
    (pochPowT_norm_le hw le_rfl hq)

lemma pochPow_summable_R {w : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    Summable fun n : ℕ ↦ qPochhammer a q n * w ^ n :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left (Real.exp (‖a‖ / (1 - ‖q‖))))
    fun n ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pochPow_norm_le hq n) (by positivity)

/-- `(1 − w)·R(w) = 1 − aw·R(qw)` for `R(w) = Σ (a; q)_n wⁿ`. -/
lemma pochPow_R_fe {w : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    (1 - w) * ∑' n : ℕ, qPochhammer a q n * w ^ n =
      1 - a * w * ∑' n : ℕ, qPochhammer a q n * (q * w) ^ n := by
  have hqw : ‖q * w‖ < 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg q, norm_nonneg w]
  have h1 := (pochPow_summable_R (a := a) hq hw).hasSum
  have h2 := (pochPow_summable_R (a := a) hq hqw).hasSum
  have hs := (hasSum_nat_add_iff' 1).mpr h1
  simp only [range_one, sum_singleton, qPochhammer_zero, pow_zero, mul_one] at hs
  have h3 := (h1.mul_left w).sub (h2.mul_left (a * w))
  have e : ∀ n : ℕ, qPochhammer a q (n + 1) * w ^ (n + 1) =
      w * (qPochhammer a q n * w ^ n) - a * w * (qPochhammer a q n * (q * w) ^ n) := by
    intro n; rw [qPochhammer_succ']; ring
  simp_rw [e] at hs
  have := hs.unique h3
  linear_combination this

/-- `(1 − w)·L(w) = 1 − aw·L(qw)` for `L(w) = Σ_k (−aw)^k q^{k(k−1)/2}/(w; q)_{k+1}`. -/
lemma pochPow_L_fe {w : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    (1 - w) * ∑' k : ℕ, pochPowT a q w k = 1 - a * w * ∑' k : ℕ, pochPowT a q (q * w) k := by
  have hqw : ‖q * w‖ < 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg q, norm_nonneg w]
  have hw1 : (1 : ℂ) - w ≠ 0 := by
    intro h; have := congrArg norm (sub_eq_zero.1 h); rw [norm_one] at this; linarith
  have h1 := (pochPowT_summable (a := a) hq hw).hasSum.mul_left (1 - w)
  have h2 := (pochPowT_summable (a := a) hq hqw).hasSum
  have hs := (hasSum_nat_add_iff' 1).mpr h1
  have e0 : (1 - w) * pochPowT a q w 0 = 1 := by
    simp only [pochPowT, pow_zero, zero_add, one_mul, qPochhammer_succ',
      qPochhammer_zero, Nat.choose, pow_zero, mul_one]
    field_simp
  simp only [range_one, sum_singleton, e0] at hs
  have e : ∀ k : ℕ, (1 - w) * pochPowT a q w (k + 1) = -(a * w) * pochPowT a q (q * w) k := by
    intro k
    have hP : qPochhammer w q (k + 1 + 1) = (1 - w) * qPochhammer (q * w) q (k + 1) := by
      rw [qPochhammer_succ, mul_comm w q]
    have hne := (pochPow_norm_ge hqw le_rfl hq (k + 1))
    have hne0 : qPochhammer (q * w) q (k + 1) ≠ 0 := by
      rw [← norm_pos_iff]; exact (Real.exp_pos _).trans_le (by simpa using hne)
    rw [pochPowT, pochPowT, hP, Nat.choose_succ_succ', Nat.choose_one_right]
    field_simp
    ring
  simp_rw [e] at hs
  have := hs.unique (h2.mul_left (-(a * w)))
  linear_combination this

/-- **`Σ_n (a; q)_n zⁿ = Σ_k (−az)^k q^{k(k−1)/2}/(z; q)_{k+1}`** for `|q| < 1`, `|z| < 1`. -/
theorem pochPow_hasSum {z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ (-(a * z)) ^ k * q ^ k.choose 2 / qPochhammer z q (k + 1))
      (∑' n : ℕ, qPochhammer a q n * z ^ n) := by
  set r := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hq0 := norm_nonneg q
  set D : ℂ → ℂ := fun w ↦ ∑' n : ℕ, qPochhammer a q n * w ^ n - ∑' k : ℕ, pochPowT a q w k
  -- the bound of `D` on `|w| ≤ r`
  set B := Real.exp (‖a‖ / (1 - ‖q‖)) * (1 - r)⁻¹ + Real.exp (r / ((1 - r) * (1 - ‖q‖))) *
    ∑' k : ℕ, ((1 + ‖q‖) / 2) ^ k.choose 2 * (‖a‖ * r) ^ k
  have hDB : ∀ w : ℂ, ‖w‖ ≤ r → ‖D w‖ ≤ B := by
    intro w hw
    have hw1 : ‖w‖ < 1 := hw.trans_lt hz
    have hR : ‖∑' n : ℕ, qPochhammer a q n * w ^ n‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) * (1 - r)⁻¹ := by
      refine tsum_of_norm_bounded
        ((hasSum_geometric_of_lt_one hr0 hz).mul_left (Real.exp (‖a‖ / (1 - ‖q‖)))) fun n ↦ ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul (pochPow_norm_le hq n) (pow_le_pow_left₀ (norm_nonneg _) hw n)
        (by positivity) (by positivity)
    have hL : ‖∑' k : ℕ, pochPowT a q w k‖ ≤ Real.exp (r / ((1 - r) * (1 - ‖q‖))) *
        ∑' k : ℕ, ((1 + ‖q‖) / 2) ^ k.choose 2 * (‖a‖ * r) ^ k :=
      tsum_of_norm_bounded ((pochPow_summable_bound hq _).hasSum.mul_left _)
        (pochPowT_norm_le hz hw hq)
    calc ‖D w‖ ≤ _ := norm_sub_le _ _
      _ ≤ B := add_le_add hR hL
  -- the functional equation of `D`
  have hfe : ∀ w : ℂ, ‖w‖ < 1 → (1 - w) * D w = -(a * w) * D (q * w) := by
    intro w hw
    have h1 := pochPow_R_fe (a := a) hq hw
    have h2 := pochPow_L_fe (a := a) hq hw
    simp only [D]
    linear_combination h1 - h2
  have hqn : ∀ n : ℕ, ‖q ^ n * z‖ ≤ r := fun n ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left hr0 (pow_le_one₀ hq0 hq.le)
  have hit : ∀ n : ℕ, qPochhammer z q n * D z =
      (-(a * z)) ^ n * q ^ n.choose 2 * D (q ^ n * z) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hfe (q ^ n * z) ((hqn n).trans_lt hz)
      rw [show q * (q ^ n * z) = q ^ (n + 1) * z by ring] at h
      rw [qPochhammer_succ', mul_comm (qPochhammer z q n), mul_assoc, ih,
        Nat.choose_succ_succ', Nat.choose_one_right]
      have e : (1 - z * q ^ n) = 1 - q ^ n * z := by ring
      rw [e]
      linear_combination ((-(a * z)) ^ n * q ^ n.choose 2) * h
  -- `D(z) = 0`
  set m := Real.exp (-(r / ((1 - r) * (1 - ‖q‖))))
  have hm : 0 < m := Real.exp_pos _
  have hlim : Tendsto (fun n : ℕ ↦ ((1 + ‖q‖) / 2) ^ n.choose 2 * (‖a‖ * r) ^ n * B) atTop
      (𝓝 0) := by
    simpa using ((pochPow_summable_bound hq (‖a‖ * r)).tendsto_atTop_zero).mul_const B
  have hb : ∀ n : ℕ, m * ‖D z‖ ≤ ((1 + ‖q‖) / 2) ^ n.choose 2 * (‖a‖ * r) ^ n * B := by
    intro n
    have h1 := congrArg norm (hit n)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_mul] at h1
    have h2 := pochPow_norm_ge hz le_rfl hq n
    have h3 : ‖q‖ ^ n.choose 2 ≤ ((1 + ‖q‖) / 2) ^ n.choose 2 := by gcongr; linarith
    have h4 := hDB _ (hqn n)
    calc m * ‖D z‖ ≤ ‖qPochhammer z q n‖ * ‖D z‖ := by gcongr
      _ = (‖a‖ * r) ^ n * ‖q‖ ^ n.choose 2 * ‖D (q ^ n * z)‖ := h1
      _ ≤ (‖a‖ * r) ^ n * ((1 + ‖q‖) / 2) ^ n.choose 2 * B := by gcongr
      _ = _ := by ring
  have hD0 : m * ‖D z‖ ≤ 0 := ge_of_tendsto' hlim hb
  have hDz : D z = 0 := by
    have : ‖D z‖ ≤ 0 := by nlinarith [norm_nonneg (D z)]
    exact norm_le_zero_iff.1 this
  have hS := (pochPowT_summable (a := a) hq hz).hasSum
  have e : ∑' n : ℕ, qPochhammer a q n * z ^ n = ∑' k : ℕ, pochPowT a q z k := by
    simpa [D, sub_eq_zero] using hDz
  rw [e]
  exact hS

end QSeries.Analytic
