module

public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# The sharp bound for `Σ_{n≥0} e^{−an²}`

`tsum_exp_neg_mul_sq_le_sharp`: for `a > 0`, `Σ_{n≥0} e^{−an²}` converges and is at most
`1 + ½√(π/a)`: the terms with `n ≥ 1` are at most `∫₀^∞ e^{−ax²} dx = ½√(π/a)`, since
`x ↦ e^{−ax²}` decreases on `[0, ∞)`.
-/

@[expose] public section

open Real Set MeasureTheory Finset

noncomputable section

namespace QSeries.Analytic

/-- `Σ_{n≥0} e^{−an²} ≤ 1 + ½√(π/a)` for `a > 0`, and the series converges. -/
theorem tsum_exp_neg_mul_sq_le_sharp {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ ↦ Real.exp (-a * n ^ 2)) ∧
      ∑' n : ℕ, Real.exp (-a * n ^ 2) ≤ 1 + √(π / a) / 2 := by
  set f : ℝ → ℝ := fun x ↦ Real.exp (-a * x ^ 2) with hf
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    simp only [hf, Real.exp_le_exp]
    simp only [Set.mem_Ici] at hx hy
    nlinarith [mul_le_mul hxy hxy hx hy]
  have hint : IntegrableOn f (Ioi 0) := (integrable_exp_neg_mul_sq ha).integrableOn
  have hpart : ∀ N : ℕ, ∑ i ∈ range N, f (0 + ↑(i + 1)) ≤ √(π / a) / 2 := by
    intro N
    refine (AntitoneOn.sum_le_integral (hanti.mono fun x hx ↦ by
      simp only [Set.mem_Icc] at hx; exact Set.mem_Ici.2 hx.1)).trans ?_
    rw [← integral_gaussian_Ioi a, zero_add, intervalIntegral.integral_of_le (by positivity)]
    exact setIntegral_mono_set hint (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le)
      (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
  have hs1 : Summable (fun n : ℕ ↦ f (n + 1)) := by
    refine summable_of_sum_range_le (fun n ↦ (Real.exp_pos _).le) (c := √(π / a) / 2)
      fun N ↦ ?_
    have := hpart N
    simpa [zero_add, Nat.cast_add, Nat.cast_one] using this
  have hs : Summable (fun n : ℕ ↦ Real.exp (-a * n ^ 2)) :=
    (summable_nat_add_iff 1).1 (by simpa [hf] using hs1)
  refine ⟨hs, ?_⟩
  rw [hs.tsum_eq_zero_add]
  have h1 : ∑' n : ℕ, f (n + 1) ≤ √(π / a) / 2 :=
    Real.tsum_le_of_sum_range_le (fun n ↦ (Real.exp_pos _).le) fun N ↦ by
      simpa [zero_add, Nat.cast_add, Nat.cast_one] using hpart N
  simp only [hf] at h1
  simpa using h1

end QSeries.Analytic
