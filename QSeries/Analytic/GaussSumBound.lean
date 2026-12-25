module

public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# Sums of a Gaussian over the integers `n ≥ 0`

`tsum_exp_quad_le`: for `ε > 0` and real `a`, `Σ_{n≥0} e^{−εn² + an}` converges and is at most
`(1 + √(π/ε))·e^{a²/(4ε)}`: the terms are values of the unimodal function `e^{−εx² + ax}`, whose
maximum is `e^{a²/(4ε)}` and whose integral over the line is `√(π/ε)·e^{a²/(4ε)}`; the sum of the
values of a unimodal function at the integers is at most its maximum plus its integral.
-/

@[expose] public section

open Real Set MeasureTheory intervalIntegral Finset

noncomputable section

namespace QSeries.Analytic

/-- The shifted Gaussian `e^{−ε(x − c)²}`. -/
private def gs (ε c x : ℝ) : ℝ := Real.exp (-ε * (x - c) ^ 2)

private lemma gs_le_one {ε : ℝ} (hε : 0 < ε) (c x : ℝ) : gs ε c x ≤ 1 := by
  unfold gs; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (x - c)]

private lemma gs_nonneg (ε c x : ℝ) : 0 ≤ gs ε c x := (Real.exp_pos _).le

private lemma gs_mono {ε : ℝ} (hε : 0 < ε) (c : ℝ) : MonotoneOn (gs ε c) (Iic c) := by
  intro x hx y hy hxy
  unfold gs; rw [Real.exp_le_exp]
  simp only [Set.mem_Iic] at hx hy
  have : (y - c) ^ 2 ≤ (x - c) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hε.le]

private lemma gs_anti {ε : ℝ} (hε : 0 < ε) (c : ℝ) : AntitoneOn (gs ε c) (Ici c) := by
  intro x hx y hy hxy
  unfold gs; rw [Real.exp_le_exp]
  simp only [Set.mem_Ici] at hx hy
  have : (x - c) ^ 2 ≤ (y - c) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hε.le]

private lemma gs_integrable {ε : ℝ} (hε : 0 < ε) (c : ℝ) : Integrable (gs ε c) := by
  have := (integrable_exp_neg_mul_sq hε).comp_sub_right c
  refine this.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [gs]

private lemma gs_integral {ε : ℝ} (c : ℝ) : ∫ x, gs ε c x = √(π / ε) := by
  have := integral_sub_right_eq_self (μ := volume) (fun x : ℝ ↦ Real.exp (-ε * x ^ 2)) c
  rw [← integral_gaussian ε, ← this]; rfl

private lemma gs_partial {ε : ℝ} (hε : 0 < ε) (c : ℝ) (N : ℕ) :
    ∑ n ∈ range N, gs ε c n ≤ 1 + √(π / ε) := by
  set m := ⌊c⌋₊ with hm
  have hmc : (m : ℝ) ≤ c ∨ m = 0 := by
    rcases le_or_gt 0 c with h | h
    · exact Or.inl (Nat.floor_le h)
    · exact Or.inr (Nat.floor_eq_zero.2 (by linarith))
  have hcm : c < (m : ℝ) + 1 := Nat.lt_floor_add_one c
  have hint := gs_integrable hε c
  have hii : ∀ a b : ℝ, IntervalIntegrable (gs ε c) volume a b :=
    fun a b ↦ hint.intervalIntegrable
  -- left part
  have hL : ∑ i ∈ range m, gs ε c (0 + i) ≤ ∫ x in (0 : ℝ)..0 + m, gs ε c x := by
    refine MonotoneOn.sum_le_integral ?_
    rcases hmc with h | h
    · exact (gs_mono hε c).mono fun x hx ↦ by
        simp only [Set.mem_Icc, zero_add] at hx; exact Set.mem_Iic.2 (by linarith)
    · simp [h]
  -- right part
  have hR : ∑ i ∈ range N, gs ε c ((m + 1 : ℝ) + ↑(i + 1)) ≤
      ∫ x in (m + 1 : ℝ)..(m + 1) + N, gs ε c x :=
    AntitoneOn.sum_le_integral ((gs_anti hε c).mono fun x hx ↦ by
      simp only [Set.mem_Icc] at hx; exact Set.mem_Ici.2 (by linarith))
  -- middle part
  have hM : gs ε c m + gs ε c (m + 1) ≤ 1 + ∫ x in (m : ℝ)..m + 1, gs ε c x := by
    have hmin : ∀ x ∈ Icc (m : ℝ) (m + 1), min (gs ε c m) (gs ε c (m + 1)) ≤ gs ε c x := by
      intro x hx
      rcases le_total x c with h | h
      · exact (min_le_left _ _).trans (gs_mono hε c (hx.1.trans h) h hx.1)
      · exact (min_le_right _ _).trans (gs_anti hε c h (show c ≤ (m : ℝ) + 1 by linarith) hx.2)
    have hI : min (gs ε c m) (gs ε c (m + 1)) ≤ ∫ x in (m : ℝ)..m + 1, gs ε c x := by
      have := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hii _ _)
        hmin
      simpa using this
    have h1 : max (gs ε c m) (gs ε c (m + 1)) ≤ 1 :=
      max_le (gs_le_one hε c _) (gs_le_one hε c _)
    linarith [min_add_max (gs ε c m) (gs ε c (m + 1))]
  -- assemble
  have hsplit : ∑ n ∈ range N, gs ε c n ≤ ∑ n ∈ range (m + 2 + N), gs ε c n :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
      fun _ _ _ ↦ gs_nonneg _ _ _
  have hdecomp : ∑ n ∈ range (m + 2 + N), gs ε c n = ∑ i ∈ range m, gs ε c (0 + i) +
      (gs ε c m + gs ε c (m + 1)) + ∑ i ∈ range N, gs ε c ((m + 1 : ℝ) + ↑(i + 1)) := by
    rw [sum_range_add, sum_range_succ, sum_range_succ]
    have : ∀ i : ℕ, ((m + 2 + i : ℕ) : ℝ) = (m + 1 : ℝ) + ↑(i + 1) := fun i ↦ by push_cast; ring
    simp only [this, zero_add]; push_cast; ring
  have hfull : ∫ x in (0 : ℝ)..(m + 1) + N, gs ε c x ≤ √(π / ε) := by
    rw [← gs_integral c, intervalIntegral.integral_of_le (by positivity)]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun x ↦ gs_nonneg _ _ _)
  have hadd : (∫ x in (0 : ℝ)..0 + m, gs ε c x) + (∫ x in (m : ℝ)..m + 1, gs ε c x) +
      (∫ x in (m + 1 : ℝ)..(m + 1) + N, gs ε c x) = ∫ x in (0 : ℝ)..(m + 1) + N, gs ε c x := by
    rw [zero_add, intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _),
      intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)]
  linarith

/-- `Σ_{n≥0} e^{−εn² + an} ≤ (1 + √(π/ε))·e^{a²/(4ε)}` for `ε > 0`, and the series converges. -/
theorem tsum_exp_quad_le {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    Summable (fun n : ℕ ↦ Real.exp (-ε * n ^ 2 + a * n)) ∧
      ∑' n : ℕ, Real.exp (-ε * n ^ 2 + a * n) ≤ (1 + √(π / ε)) * Real.exp (a ^ 2 / (4 * ε)) := by
  set c := a / (2 * ε)
  have he : ∀ x : ℝ, Real.exp (-ε * x ^ 2 + a * x) = Real.exp (a ^ 2 / (4 * ε)) * gs ε c x := by
    intro x
    rw [gs, ← Real.exp_add]; congr 1; simp only [c]; field_simp; ring
  have hpart : ∀ N, ∑ n ∈ range N, Real.exp (-ε * (n : ℝ) ^ 2 + a * n) ≤
      (1 + √(π / ε)) * Real.exp (a ^ 2 / (4 * ε)) := fun N ↦ by
    simp_rw [he]
    rw [← mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (gs_partial hε c N) (Real.exp_pos _).le
  have hs : Summable (fun n : ℕ ↦ Real.exp (-ε * n ^ 2 + a * n)) :=
    summable_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) hpart
  exact ⟨hs, Real.tsum_le_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) hpart⟩

end QSeries.Analytic
