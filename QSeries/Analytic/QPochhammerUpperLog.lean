module

public import QSeries.Analytic.QPochhammerInf
import Mathlib.Tactic

/-!
# An upper bound for `|(v; q)_∞|` with the sharp Gaussian rate in `log |v|`

* `prod_one_add_le_log`: for `X ≥ 1`, `0 < r < 1`, `𝖫 = log(1/r)` and every `n`,
  `∏_{j<n} (1 + X·rʲ) ≤ 2·e^{1/(1−r)}·exp(𝖫/8 + (log X)²/(2𝖫) + (1/2 + log 2/𝖫)·log X)`.
  The factors with `X·rʲ ≥ 1` (`j < N = ⌊log X/𝖫⌋ + 1`) are at most `2X·rʲ`, and their product
  `2ᴺXᴺr^{N(N−1)/2}` is bounded by completing the square; the others are at most `1 + r^{j−N}`.
* `norm_qPochhammerInf_le_log`: hence, for `‖v‖ ≥ 1`, `0 < ‖q‖ < 1`, `𝖫 = log(1/‖q‖)`,
  `‖(v; q)_∞‖ ≤ 2·e^{1/(1−‖q‖)}·exp(𝖫/8 + (log‖v‖)²/(2𝖫) + (1/2 + log 2/𝖫)·log‖v‖)`;
  `norm_qPochhammerInf_le_logPos`: the same for every `v` with `log⁺‖v‖ = max(log‖v‖, 0)`.
-/

@[expose] public section

open Finset Filter Topology

noncomputable section

namespace QSeries.Analytic

lemma prod_two_mul_pow_eq {X L : ℝ} (hX : 0 < X) (N : ℕ) :
    ∏ j ∈ range N, (2 * X * Real.exp (-L) ^ j) =
      Real.exp (N * (Real.log 2 + Real.log X) - L * (N * (N - 1) / 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, ih, ← Real.exp_nat_mul,
      show 2 * X = Real.exp (Real.log 2 + Real.log X) by
        rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hX],
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast; ring

lemma prod_one_add_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∏ k ∈ range n, (1 + r ^ k) ≤ Real.exp (1 / (1 - r)) := by
  have hg := summable_geometric_of_lt_one hr0 hr1
  calc ∏ k ∈ range n, (1 + r ^ k) ≤ ∏ k ∈ range n, Real.exp (r ^ k) :=
        prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ by
          linarith [Real.add_one_le_exp (r ^ k)]
    _ = Real.exp (∑ k ∈ range n, r ^ k) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
        gcongr
        refine (hg.sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq ?_
        rw [tsum_geometric_of_lt_one hr0 hr1, one_div]

/-- `∏_{j<n}(1 + X·rʲ) ≤ 2·e^{1/(1−r)}·exp(𝖫/8 + (log X)²/(2𝖫) + (1/2 + log 2/𝖫)·log X)` for
`X ≥ 1`, `0 < r < 1`, `𝖫 = log(1/r)`. -/
theorem prod_one_add_le_log {X r : ℝ} (hX : 1 ≤ X) (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    ∏ j ∈ range n, (1 + X * r ^ j) ≤ 2 * Real.exp (1 / (1 - r)) *
      Real.exp (Real.log r⁻¹ / 8 + Real.log X ^ 2 / (2 * Real.log r⁻¹) +
        (1 / 2 + Real.log 2 / Real.log r⁻¹) * Real.log X) := by
  set L := Real.log r⁻¹ with hL
  have hL0 : 0 < L := Real.log_pos (one_lt_inv_iff₀.2 ⟨hr0, hr1⟩)
  have hrL : r = Real.exp (-L) := by rw [hL, Real.log_inv, neg_neg, Real.exp_log hr0]
  have hX0 : 0 < X := by linarith
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  set a := Real.log X
  set N := ⌊a / L⌋₊ + 1 with hN
  have hNle : (N : ℝ) ≤ a / L + 1 := by
    rw [hN]; push_cast; linarith [Nat.floor_le (div_nonneg hlX hL0.le)]
  have hNgt : a / L < N := by rw [hN]; push_cast; exact Nat.lt_floor_add_one _
  have hf1 : ∀ j, 1 ≤ 1 + X * r ^ j := fun j ↦ by have := pow_pos hr0 j; nlinarith
  -- enlarge the range to `N + n`
  have hsub : ∏ j ∈ range n, (1 + X * r ^ j) ≤ ∏ j ∈ range (N + n), (1 + X * r ^ j) :=
    (monotone_nat_of_le_succ (f := fun m ↦ ∏ j ∈ range m, (1 + X * r ^ j)) fun m ↦ by
      show ∏ j ∈ range m, (1 + X * r ^ j) ≤ ∏ j ∈ range (m + 1), (1 + X * r ^ j)
      rw [prod_range_succ]
      have := prod_nonneg fun j (_ : j ∈ range m) ↦ zero_le_one.trans (hf1 j)
      nlinarith [hf1 m]) (by omega : n ≤ N + n)
  refine hsub.trans ?_
  rw [prod_range_add]
  -- the first `N` factors
  have h1 : ∏ j ∈ range N, (1 + X * r ^ j) ≤
      Real.exp (N * (Real.log 2 + a) - L * (N * (N - 1) / 2)) := by
    rw [← prod_two_mul_pow_eq hX0 N, ← hrL]
    refine prod_le_prod₀ (fun j _ ↦ (zero_le_one.trans (hf1 j))) fun j hj ↦ ?_
    have hj' : (j : ℝ) ≤ a / L := by
      have : j ≤ ⌊a / L⌋₊ := by rw [mem_range] at hj; omega
      exact (Nat.cast_le.2 this).trans (Nat.floor_le (div_nonneg hlX hL0.le))
    have hrj : 1 ≤ X * r ^ j := by
      rw [hrL, ← Real.exp_nat_mul, ← Real.exp_log hX0, ← Real.exp_add, Real.one_le_exp_iff]
      rw [le_div_iff₀ hL0] at hj'; nlinarith
    linarith
  have h1' : N * (Real.log 2 + a) - L * (N * (N - 1) / 2) ≤
      Real.log 2 + (L / 8 + a ^ 2 / (2 * L) + (1 / 2 + Real.log 2 / L) * a) := by
    have hsq : 0 ≤ (a + L / 2 - L * N) ^ 2 / (2 * L) := by positivity
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have e1 : (a + L / 2 - L * N) ^ 2 / (2 * L) =
        (a + L / 2) ^ 2 / (2 * L) - N * (a + L / 2) + L * N ^ 2 / 2 := by
      field_simp; ring
    have e2 : (a + L / 2) ^ 2 / (2 * L) = L / 8 + a ^ 2 / (2 * L) + a / 2 := by
      field_simp; ring
    have hN2 : N * Real.log 2 ≤ Real.log 2 + Real.log 2 / L * a := by
      have := mul_le_mul_of_nonneg_right hNle hl2
      have e3 : (a / L + 1) * Real.log 2 = Real.log 2 + Real.log 2 / L * a := by
        field_simp; ring
      linarith
    nlinarith
  -- the remaining factors
  have h2 : ∏ k ∈ range n, (1 + X * r ^ (N + k)) ≤ Real.exp (1 / (1 - r)) := by
    refine le_trans (prod_le_prod₀ (fun k _ ↦ zero_le_one.trans (hf1 _)) fun k _ ↦ ?_)
      (prod_one_add_pow_le hr0.le hr1 n)
    have hXN : X * r ^ N ≤ 1 := by
      rw [hrL, ← Real.exp_nat_mul, ← Real.exp_log hX0, ← Real.exp_add, Real.exp_le_one_iff]
      rw [div_lt_iff₀ hL0] at hNgt; nlinarith
    rw [pow_add, ← mul_assoc]
    have := pow_nonneg hr0.le k
    nlinarith
  calc (∏ j ∈ range N, (1 + X * r ^ j)) * ∏ k ∈ range n, (1 + X * r ^ (N + k))
      ≤ Real.exp (N * (Real.log 2 + a) - L * (N * (N - 1) / 2)) * Real.exp (1 / (1 - r)) :=
        mul_le_mul h1 h2 (prod_nonneg fun k _ ↦ zero_le_one.trans (hf1 _)) (Real.exp_pos _).le
    _ ≤ Real.exp (Real.log 2 + (L / 8 + a ^ 2 / (2 * L) + (1 / 2 + Real.log 2 / L) * a)) *
        Real.exp (1 / (1 - r)) := by gcongr
    _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num)]; ring

/-- `‖(v; q)_∞‖ ≤ 2·e^{1/(1−‖q‖)}·exp(𝖫/8 + (log‖v‖)²/(2𝖫) + (1/2 + log 2/𝖫)·log‖v‖)` for
`‖v‖ ≥ 1`, `0 < ‖q‖ < 1`, `𝖫 = log(1/‖q‖)`. -/
theorem norm_qPochhammerInf_le_log {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {v q : 𝕜}
    (hv : 1 ≤ ‖v‖) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ‖qPochhammerInf v q‖ ≤ 2 * Real.exp (1 / (1 - ‖q‖)) *
      Real.exp (Real.log ‖q‖⁻¹ / 8 + Real.log ‖v‖ ^ 2 / (2 * Real.log ‖q‖⁻¹) +
        (1 / 2 + Real.log 2 / Real.log ‖q‖⁻¹) * Real.log ‖v‖) := by
  refine le_of_tendsto (tendsto_qPochhammer_qPochhammerInf v hq).norm
    (Eventually.of_forall fun n ↦ ?_)
  refine le_trans ?_ (prod_one_add_le_log hv (norm_pos_iff.2 hq0) hq n)
  rw [qPochhammer]
  refine (Finset.norm_prod_le _ _).trans (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_)
  calc ‖1 - v * q ^ k‖ ≤ ‖(1 : 𝕜)‖ + ‖v * q ^ k‖ := norm_sub_le _ _
    _ = 1 + ‖v‖ * ‖q‖ ^ k := by rw [norm_one, norm_mul, norm_pow]

/-- The bound of `norm_qPochhammerInf_le_log` for every `v`, with `log⁺‖v‖ = max(log‖v‖, 0)`. -/
theorem norm_qPochhammerInf_le_logPos {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {v q : 𝕜}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ‖qPochhammerInf v q‖ ≤ 2 * Real.exp (1 / (1 - ‖q‖)) *
      Real.exp (Real.log ‖q‖⁻¹ / 8 + max (Real.log ‖v‖) 0 ^ 2 / (2 * Real.log ‖q‖⁻¹) +
        (1 / 2 + Real.log 2 / Real.log ‖q‖⁻¹) * max (Real.log ‖v‖) 0) := by
  have hL0 : 0 < Real.log ‖q‖⁻¹ :=
    Real.log_pos (one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 hq0, hq⟩)
  rcases le_or_gt 1 ‖v‖ with hv | hv
  · rw [max_eq_left (Real.log_nonneg hv)]; exact norm_qPochhammerInf_le_log hv hq0 hq
  · rw [max_eq_right (Real.log_nonpos (norm_nonneg _) hv.le)]
    refine (norm_qPochhammerInf_le v hq).trans ?_
    have h1q : 0 < 1 - ‖q‖ := by linarith
    have h1 : Real.exp (‖v‖ / (1 - ‖q‖)) ≤ Real.exp (1 / (1 - ‖q‖)) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right hv.le h1q.le)
    have h2 : 1 ≤ Real.exp (Real.log ‖q‖⁻¹ / 8 + 0 ^ 2 / (2 * Real.log ‖q‖⁻¹) +
        (1 / 2 + Real.log 2 / Real.log ‖q‖⁻¹) * 0) := Real.one_le_exp (by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
        mul_zero]; positivity)
    have h3 := Real.exp_pos (1 / (1 - ‖q‖))
    nlinarith

end QSeries.Analytic
