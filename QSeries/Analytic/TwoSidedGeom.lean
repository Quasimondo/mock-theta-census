module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# The two-sided geometric sum `Σ_{n≥0} e^{−a|n − v|}`

`tsum_exp_neg_abs_sub_le`: for `a > 0` and real `v`, `Σ_{n≥0} e^{−a|n − v|}` converges and is at
most `2eᵃ/(1 − e^{−a})`, uniformly in `v`. The terms are compared with `eᵃ·e^{−a|n − m|}`,
`m = ⌈v⌉₊`, whose sum splits into two geometric sums.
-/

@[expose] public section

open Finset

noncomputable section

namespace QSeries.Analytic

private lemma abs_sub_ceil_le (n : ℕ) (v : ℝ) : |(n : ℝ) - ⌈v⌉₊| - 1 ≤ |(n : ℝ) - v| := by
  rcases le_or_gt v 0 with hv | hv
  · rw [Nat.ceil_eq_zero.2 hv, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg n)]
    rw [abs_of_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
    linarith
  · have h1 := Nat.le_ceil v
    have h2 := Nat.ceil_lt_add_one hv.le
    have := abs_sub_le (n : ℝ) v ⌈v⌉₊
    rw [abs_of_nonpos (by linarith : v - ⌈v⌉₊ ≤ 0)] at this
    linarith

/-- `Σ_{n≥0} e^{−a|n − v|} ≤ 2eᵃ/(1 − e^{−a})` for `a > 0`, and the series converges. -/
theorem tsum_exp_neg_abs_sub_le {a : ℝ} (ha : 0 < a) (v : ℝ) :
    Summable (fun n : ℕ ↦ Real.exp (-(a * |(n : ℝ) - v|))) ∧
      ∑' n : ℕ, Real.exp (-(a * |(n : ℝ) - v|)) ≤ 2 * Real.exp a / (1 - Real.exp (-a)) := by
  set m : ℕ := ⌈v⌉₊
  set r : ℝ := Real.exp (-a) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set g : ℕ → ℝ := fun n ↦ Real.exp (-(a * |(n : ℝ) - m|)) with hg
  have hgm : ∀ n, g (n + m) = r ^ n := fun n ↦ by
    simp only [hg, hr, Nat.cast_add, add_sub_cancel_right]
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← Real.exp_nat_mul]; ring_nf
  have hgs : Summable g := by
    rw [← summable_nat_add_iff m]
    simp only [hgm]
    exact summable_geometric_of_lt_one hr0 hr1
  have hlow : ∀ n ∈ range m, g n ≤ r ^ (m - 1 - n) := fun n hn ↦ by
    have hn' : n < m := mem_range.1 hn
    simp only [hg, hr]
    rw [← Real.exp_nat_mul, Real.exp_le_exp, abs_of_neg (by
      have : (n : ℝ) < m := by exact_mod_cast hn'
      linarith)]
    have : ((m - 1 - n : ℕ) : ℝ) = (m : ℝ) - 1 - n := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [this]; nlinarith
  have hsum_low : ∑ n ∈ range m, g n ≤ 1 / (1 - r) := by
    refine (sum_le_sum hlow).trans ?_
    rw [sum_range_reflect (fun i ↦ r ^ i) m]
    rw [le_div_iff₀ (by linarith), mul_comm, mul_neg_geom_sum]
    linarith [pow_nonneg hr0 m]
  have htg : ∑' n, g n ≤ 2 / (1 - r) := by
    rw [← hgs.sum_add_tsum_nat_add m]
    simp only [hgm]
    rw [tsum_geometric_of_lt_one hr0 hr1]
    have : (1 - r)⁻¹ = 1 / (1 - r) := by rw [one_div]
    rw [this]
    have : 2 / (1 - r) = 1 / (1 - r) + 1 / (1 - r) := by ring
    linarith
  have hfg : ∀ n : ℕ, Real.exp (-(a * |(n : ℝ) - v|)) ≤ Real.exp a * g n := fun n ↦ by
    simp only [hg]
    rw [← Real.exp_add, Real.exp_le_exp]
    have := abs_sub_ceil_le n v
    nlinarith
  have hfs : Summable (fun n : ℕ ↦ Real.exp (-(a * |(n : ℝ) - v|))) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hfg (hgs.mul_left _)
  refine ⟨hfs, ?_⟩
  calc ∑' n : ℕ, Real.exp (-(a * |(n : ℝ) - v|)) ≤ ∑' n, Real.exp a * g n :=
        hfs.tsum_le_tsum hfg (hgs.mul_left _)
    _ = Real.exp a * ∑' n, g n := tsum_mul_left
    _ ≤ Real.exp a * (2 / (1 - r)) := mul_le_mul_of_nonneg_left htg (Real.exp_pos _).le
    _ = _ := by ring

end QSeries.Analytic
