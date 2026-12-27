module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Cauchy's coefficient formula on the circle `|q| = e^{−t}`

If `f(x) = Σ_m c_m x^m` for all `|x| < 1`, then for every `t > 0`, `a ∈ ℝ` and `n ∈ ℕ`

  `c_n = (1/2π)∫_a^{a+2π} f(e^{−(t − iθ)})·e^{n(t − iθ)} dθ`   (`coeff_eq_integral_exp`).

The series converges absolutely on `|x| = e^{−t}` (its terms at `e^{−t/2}` are bounded), so it
may be integrated termwise (dominated convergence); `∫ e^{ikθ} = 2π·[k = 0]` over a period.
-/

@[expose] public section

open Complex Set Filter MeasureTheory
open scoped Real Interval

noncomputable section

namespace QSeries.Analytic

lemma integral_exp_int_period (a : ℝ) (k : ℤ) :
    ∫ θ in a..a + 2 * π, cexp ((k * I) * θ) = if k = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
    rw [integral_exp_mul_complex hc, show (k : ℂ) * I * ((a + 2 * π : ℝ) : ℂ) =
      k * I * a + k * (2 * π * I) by push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

/-- Absolute convergence on `|x| = e^{−t}`. -/
lemma summable_norm_coeff_exp {c : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ x : ℂ, ‖x‖ < 1 → HasSum (fun m ↦ c m * x ^ m) (f x)) {t : ℝ} (ht : 0 < t) :
    Summable fun m : ℕ ↦ ‖c m‖ * Real.exp (-(m * t)) := by
  set r : ℝ := Real.exp (-(t / 2))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := (Real.exp_lt_exp.2 (by linarith)).trans_eq Real.exp_zero
  have h := (hf (r : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1))
  obtain ⟨B, hB⟩ := h.summable.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one hr0.le hr1).mul_left |B|)
  have hm := hB ⟨m, rfl⟩
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] at hm
  have he : Real.exp (-(m * t)) = r ^ m * r ^ m := by
    simp only [r, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [he, ← mul_assoc]
  gcongr
  exact hm.trans (le_abs_self B)

/-- **Cauchy's coefficient formula**: `c_n = (1/2π)∫_a^{a+2π} f(e^{−(t−iθ)})e^{n(t−iθ)}dθ`. -/
theorem coeff_eq_integral_exp {c : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ x : ℂ, ‖x‖ < 1 → HasSum (fun m ↦ c m * x ^ m) (f x)) {t : ℝ} (ht : 0 < t) (a : ℝ)
    (n : ℕ) :
    c n = (2 * π)⁻¹ * ∫ θ in a..a + 2 * π,
      f (cexp (-((t : ℂ) - θ * I))) * cexp (n * ((t : ℂ) - θ * I)) := by
  set F : ℕ → ℝ → ℂ := fun m θ ↦
    c m * cexp (-(m : ℂ) * ((t : ℂ) - θ * I)) * cexp (n * ((t : ℂ) - θ * I))
  have hFc : ∀ m, Continuous (F m) := fun m ↦ by simp only [F]; fun_prop
  have hnF : ∀ m θ, ‖F m θ‖ = ‖c m‖ * Real.exp (-(m * t)) * Real.exp (n * t) := fun m θ ↦ by
    simp only [F, norm_mul, Complex.norm_exp]
    congr 3 <;> simp
  have hlim : ∀ θ : ℝ, HasSum (fun m ↦ F m θ)
      (f (cexp (-((t : ℂ) - θ * I))) * cexp (n * ((t : ℂ) - θ * I))) := fun θ ↦ by
    have hx : ‖cexp (-((t : ℂ) - θ * I))‖ < 1 := by
      rw [Complex.norm_exp]; exact (Real.exp_lt_exp.2 (by simp [ht])).trans_eq Real.exp_zero
    refine ((hf _ hx).mul_right _).congr_fun fun m ↦ ?_
    simp only [F, ← Complex.exp_nat_mul]
    ring_nf
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := a) (b := a + 2 * π) (F := F)
    (fun m _ ↦ ‖c m‖ * Real.exp (-(m * t)) * Real.exp (n * t))
    (fun m ↦ (hFc m).aestronglyMeasurable)
    (fun m ↦ Eventually.of_forall fun θ _ ↦ (hnF m θ).le)
    (Eventually.of_forall fun _ _ ↦ (summable_norm_coeff_exp hf ht).mul_right _)
    intervalIntegrable_const (Eventually.of_forall fun θ _ ↦ hlim θ)
  have hint : ∀ m, ∫ θ in a..a + 2 * π, F m θ = if m = n then 2 * π * c n else 0 := fun m ↦ by
    have e : ∀ θ : ℝ, F m θ = c m * cexp ((n - m : ℂ) * t) *
        cexp ((((m : ℤ) - n : ℤ) : ℂ) * I * θ) := fun θ ↦ by
      simp only [F, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, integral_exp_int_period]
    by_cases h : m = n
    · subst h; simp; ring
    · have h' : ((m : ℤ) - n : ℤ) ≠ 0 := by omega
      simp [h, h']
  simp only [hint] at hs
  have hu := (hasSum_ite_eq n (2 * π * c n)).unique hs
  rw [← hu]
  have : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  push_cast
  field_simp

end QSeries.Analytic
