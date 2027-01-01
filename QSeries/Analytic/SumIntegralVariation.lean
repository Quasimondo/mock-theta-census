module

public import Mathlib
import Mathlib.Tactic

/-!
# Sums versus integrals via total variation

For `f` with continuous derivative `f′` and a step `h > 0`:

* `step_mul_le_integral_add_variation`: `(b − a)f(b) ≤ ∫_a^b f + (b − a)∫_a^b |f′|`;
* `sum_le_integral_div_add_variation`:
  `Σ_{j<k} f((j + 1)h) ≤ (1/h)∫_0^{kh} f + ∫_0^{kh} |f′|`.
-/

@[expose] public section

open Real Set Filter Topology Finset MeasureTheory

namespace QSeries.Analytic

/-- One step: `h·f(b) ≤ ∫_a^b f + h·∫_a^b |f′|` for `b = a + h`. -/
lemma step_mul_le_integral_add_variation {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f')
    {a b : ℝ} (hab : a ≤ b) :
    (b - a) * f b ≤ (∫ x in a..b, f x) + (b - a) * ∫ x in a..b, |f' x| := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt
  have hia : ∀ c d : ℝ, IntervalIntegrable (fun x ↦ |f' x|) volume c d := fun c d ↦
    (continuous_abs.comp hf').intervalIntegrable c d
  set τ := ∫ x in a..b, |f' x| with hτ
  have hpt : ∀ x ∈ Icc a b, f b ≤ f x + τ := by
    intro x hx
    have h1 : ∫ y in x..b, f' y = f b - f x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hf y) (hf'.intervalIntegrable _ _)
    have h2 : ∫ y in x..b, f' y ≤ ∫ y in x..b, |f' y| :=
      intervalIntegral.integral_mono_on hx.2 (hf'.intervalIntegrable _ _) (hia _ _)
        fun y _ ↦ le_abs_self _
    have h3 : ∫ y in x..b, |f' y| ≤ τ :=
      intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
        (Eventually.of_forall fun y ↦ abs_nonneg _) (hia _ _)
    linarith
  have h := intervalIntegral.integral_mono_on (μ := volume) hab intervalIntegrable_const
    ((hfc.intervalIntegrable a b).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hfc.intervalIntegrable a b)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at h
  linarith

/-- Sum versus integral: `Σ_{j<k} f((j+1)h) ≤ (1/h)∫_0^{kh} f + ∫_0^{kh} |f′|`. -/
theorem sum_le_integral_div_add_variation {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f')
    {h : ℝ} (hh : 0 < h) (k : ℕ) :
    ∑ j ∈ range k, f ((j + 1) * h) ≤
      (∫ x in (0 : ℝ)..k * h, f x) / h + ∫ x in (0 : ℝ)..k * h, |f' x| := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt
  have hs : ∀ j ∈ range k, f ((j + 1) * h) ≤
      (∫ x in (j * h)..((j + 1) * h), f x) / h +
        ∫ x in (j * h)..((j + 1) * h), |f' x| := by
    intro j _
    have := step_mul_le_integral_add_variation hf hf' (a := j * h) (b := (j + 1) * h) (by nlinarith)
    rw [show (j + 1) * h - j * h = h by ring] at this
    rw [div_add' _ _ _ hh.ne', le_div_iff₀ hh]
    linarith
  refine (sum_le_sum hs).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← sum_div]
  have e1 := intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ ↦ (j : ℝ) * h)
    (f := f) (μ := volume) (n := k) fun j _ ↦ hfc.intervalIntegrable _ _
  have e2 := intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ ↦ (j : ℝ) * h)
    (f := fun x ↦ |f' x|) (μ := volume) (n := k)
    fun j _ ↦ (continuous_abs.comp hf').intervalIntegrable _ _
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] at e1 e2
  rw [e1, e2]

end QSeries.Analytic
