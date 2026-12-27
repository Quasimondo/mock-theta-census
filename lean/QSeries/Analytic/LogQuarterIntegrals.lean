module

public import Mathlib
import Mathlib.Tactic

/-!
# Two logarithmic integrals over quarter periods

* `integral_log_norm_one_add_exp_ge`: for `0 ≤ r < 1`,
  `∫_0^{π/2} log|1 + re^{iθ}| dθ ≥ r − r³/9` (termwise integration of the Taylor series of
  `log(1 + z)` gives `Ti₂(r) = Σ_j (−1)ʲr^{2j+1}/(2j + 1)²`, an alternating series);
* `integral_log_sin_pi_div_two_pi`, `integral_log_sin_pi_three_pi_div_two`:
  `∫_{π/2}^{π} log sin = ∫_{π}^{3π/2} log sin = −(π/2) log 2` (with `log |x| = log x`).
-/

@[expose] public section

open Real Complex Set Filter Topology Finset MeasureTheory

namespace QSeries.Analytic

lemma re_taylor_log_one_add_exp (r θ : ℝ) (n : ℕ) :
    ((-1) ^ (n + 1) * ((r : ℂ) * cexp (θ * I)) ^ n / n).re =
      (-1) ^ (n + 1) * r ^ n * Real.cos (n * θ) / n := by
  rw [mul_pow, ← Complex.exp_nat_mul]
  rw [show (n : ℂ) * (θ * I) = ((n * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have : ((-1 : ℂ) ^ (n + 1) * ((r : ℂ) ^ n * ((Real.cos (n * θ) : ℂ) +
      (Real.sin (n * θ) : ℂ) * I)) / (n : ℂ)) =
      (((-1) ^ (n + 1) * r ^ n * Real.cos (n * θ) / n : ℝ) : ℂ) +
      (((-1) ^ (n + 1) * r ^ n * Real.sin (n * θ) / n : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  ring

lemma integral_cos_nat_mul_zero_pi_div_two (n : ℕ) (hn : n ≠ 0) :
    ∫ θ in (0 : ℝ)..π / 2, Real.cos (n * θ) = Real.sin (n * (π / 2)) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) hn', integral_cos]
  simp [div_eq_inv_mul]

lemma sin_odd_mul_pi_div_two (j : ℕ) : Real.sin (((2 * j + 1 : ℕ) : ℝ) * (π / 2)) = (-1) ^ j := by
  rw [show (((2 * j + 1 : ℕ) : ℝ) * (π / 2)) = (j : ℝ) * π + π / 2 by push_cast; ring,
    Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

lemma sin_even_mul_pi_div_two (j : ℕ) : Real.sin (((2 * j : ℕ) : ℝ) * (π / 2)) = 0 := by
  rw [show (((2 * j : ℕ) : ℝ) * (π / 2)) = (j : ℝ) * π by push_cast; ring, Real.sin_nat_mul_pi]

theorem integral_log_norm_one_add_exp_ge {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    r - r ^ 3 / 9 ≤ ∫ θ in (0 : ℝ)..π / 2, Real.log ‖1 + (r : ℂ) * cexp (θ * I)‖ := by
  set c : ℕ → ℝ := fun n ↦ (-1) ^ (n + 1) * r ^ n * Real.sin (n * (π / 2)) / n ^ 2 with hc
  have hz : ∀ θ : ℝ, ‖(r : ℂ) * cexp (θ * I)‖ < 1 := fun θ ↦ by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg h0]
    linarith
  have hS : HasSum c (∫ θ in (0 : ℝ)..π / 2, Real.log ‖1 + (r : ℂ) * cexp (θ * I)‖) := by
    have hI : ∀ n : ℕ, ∫ θ in (0 : ℝ)..π / 2, (-1) ^ (n + 1) * r ^ n * Real.cos (n * θ) / n
        = c n := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [hc]
      · have : (fun θ : ℝ ↦ (-1) ^ (n + 1) * r ^ n * Real.cos (n * θ) / n) =
            fun θ ↦ ((-1) ^ (n + 1) * r ^ n / n) * Real.cos (n * θ) := by
          funext θ; ring
        rw [this, intervalIntegral.integral_const_mul,
          integral_cos_nat_mul_zero_pi_div_two n hn, hc]
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        field_simp
    have hc' : c = fun n : ℕ ↦ ∫ θ in (0 : ℝ)..π / 2,
        (-1) ^ (n + 1) * r ^ n * Real.cos (n * θ) / n := by
      funext n; exact (hI n).symm
    rw [hc']
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ r ^ n)
      (fun n ↦ ?_) (fun n ↦ ?_) ?_ ?_ ?_
    · exact (by fun_prop : Continuous fun θ : ℝ ↦
        (-1) ^ (n + 1) * r ^ n * Real.cos (n * θ) / n).aestronglyMeasurable
    · refine Eventually.of_forall fun θ _ ↦ ?_
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_pow, abs_of_nonneg h0, Nat.abs_cast]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
        rw [div_le_iff₀ (by linarith)]
        have := Real.abs_cos_le_one (n * θ)
        have hp : 0 ≤ r ^ n := pow_nonneg h0 n
        nlinarith
    · exact Eventually.of_forall fun θ _ ↦ summable_geometric_of_lt_one h0 h1
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ ↦ ?_
      have h := (hasSum_taylorSeries_log (hz θ)).mapL Complex.reCLM
      simp only [Complex.reCLM_apply, Complex.log_re] at h
      simpa only [re_taylor_log_one_add_exp] using h
  -- reindex to odd terms
  set g : ℕ → ℝ := fun j ↦ r ^ (2 * j + 1) / (2 * j + 1) ^ 2 with hg
  have hodd : HasSum (fun j : ℕ ↦ (-1) ^ j * g j)
      (∫ θ in (0 : ℝ)..π / 2, Real.log ‖1 + (r : ℂ) * cexp (θ * I)‖) := by
    have hinj : Function.Injective (fun j : ℕ ↦ 2 * j + 1) := fun a b h ↦ by
      simp only at h; omega
    have hzero : ∀ n ∉ Set.range (fun j : ℕ ↦ 2 * j + 1), c n = 0 := by
      intro n hn
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
      · simp only [hc]; rw [sin_even_mul_pi_div_two]; simp
      · exact absurd ⟨j, rfl⟩ hn
    have := (hinj.hasSum_iff hzero).2 hS
    convert this using 1
    funext j
    simp only [Function.comp_apply, hc, hg, sin_odd_mul_pi_div_two]
    push_cast
    rw [show (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 by
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul]; norm_num]
    ring
  have hanti : Antitone g := by
    refine antitone_nat_of_succ_le fun j ↦ ?_
    simp only [hg]
    push_cast
    have hp : r ^ (2 * (j + 1) + 1) ≤ r ^ (2 * j + 1) :=
      pow_le_pow_of_le_one h0 h1.le (by omega)
    have hp0 : 0 ≤ r ^ (2 * (j + 1) + 1) := pow_nonneg h0 _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((2 : ℝ) * j + 1) ^ 2 ≤ (2 * (j + 1) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ j := j.cast_nonneg
      nlinarith
    nlinarith [mul_le_mul hp this (by positivity) (pow_nonneg h0 _)]
  have := hanti.alternating_series_le_tendsto hodd.tendsto_sum_nat 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hg] at this
  norm_num at this
  linarith

/-- `∫_{π/2}^{π} −log sin = ∫_{π}^{3π/2} −log|sin| = (π/2) log 2`. -/
lemma integral_log_sin_pi_div_two_pi :
    ∫ x in (π / 2)..π, Real.log (Real.sin x) = -Real.log 2 * π / 2 := by
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (intervalIntegrable_log_sin (a := 0) (b := π / 2))
    (intervalIntegrable_log_sin (a := π / 2) (b := π))
  simp only [Function.comp_def] at h
  rw [integral_log_sin_zero_pi, integral_log_sin_zero_pi_div_two] at h
  linarith

lemma integral_log_sin_pi_three_pi_div_two :
    ∫ x in π..(3 * π / 2), Real.log (Real.sin x) = -Real.log 2 * π / 2 := by
  have h := intervalIntegral.integral_comp_add_right (fun x ↦ Real.log (Real.sin x)) π
    (a := 0) (b := π / 2)
  simp only [zero_add] at h
  rw [show π / 2 + π = 3 * π / 2 by ring] at h
  rw [← h]
  simp only [Real.sin_add_pi, Real.log_neg_eq_log]
  exact integral_log_sin_zero_pi_div_two

end QSeries.Analytic
