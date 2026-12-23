module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# A lower bound for `|1 − e^ξ|` by the distance of `ξ` to `2πiℤ`

* `exists_int_exp_neg_one_mul_min_le_norm_one_sub_exp`: for every `ξ ∈ ℂ` there is `k ∈ ℤ`
  with `e⁻¹·min(1, |ξ − 2πik|) ≤ |1 − e^ξ|`. In particular
  `|1 − e^ξ| ≥ e⁻¹·min(1, dist(ξ, 2πiℤ))`.

Source: `MockTheta/N4P90.lean` (v110 Lemma P90 (ii), the bound of `δ` by `ρ`).
-/

@[expose] public section

namespace QSeries.Analytic

open Complex
open scoped Real

/-- `e⁻¹·|s| ≤ |e^s − 1|` for `|s| ≤ 1`. -/
theorem exp_neg_one_mul_abs_le_abs_exp_sub_one {s : ℝ} (hs : |s| ≤ 1) :
    Real.exp (-1) * |s| ≤ |Real.exp s - 1| := by
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9; linarith
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.add_one_le_exp s])]
    have := Real.add_one_le_exp s
    nlinarith
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h])]
    have h1 := Real.add_one_le_exp (-s)
    have h2 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos s
    have hs1 : -1 ≤ s := by have := neg_abs_le s; rw [abs_of_nonpos h] at hs; linarith
    -- `e^s(1 − s) ≤ 1`
    have h4 : Real.exp s * (1 - s) ≤ 1 := by nlinarith
    have h5 : Real.exp (-1) ≤ Real.exp s := Real.exp_le_exp.2 hs1
    nlinarith

/-- For every `ξ` there is `k ∈ ℤ` with `e⁻¹·min(1, |ξ − 2πik|) ≤ |1 − e^ξ|`. -/
theorem exists_int_exp_neg_one_mul_min_le_norm_one_sub_exp (ξ : ℂ) :
    ∃ k : ℤ, Real.exp (-1) * min 1 ‖ξ - 2 * π * I * k‖ ≤ ‖1 - cexp ξ‖ := by
  have hpi := Real.pi_pos
  set k : ℤ := round (ξ.im / (2 * π)) with hk
  refine ⟨k, ?_⟩
  set η := ξ - 2 * π * I * k with hη
  have hexp : cexp ξ = cexp η := by
    rw [hη, Complex.exp_sub, show 2 * π * I * (k : ℂ) = k * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, div_one]
  have hre : η.re = ξ.re := by simp [hη]
  have him : η.im = ξ.im - 2 * π * k := by simp [hη]
  have ht : |η.im| ≤ π := by
    rw [him]
    have h := abs_sub_round (ξ.im / (2 * π))
    rw [← hk] at h
    have e : ξ.im - 2 * π * k = 2 * π * (ξ.im / (2 * π) - k) := by field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    nlinarith
  have he1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9; linarith
  rw [hexp]
  rcases le_or_gt 1 |η.re| with hs | hs
  · -- `|Re η| ≥ 1`: `|1 − e^η| ≥ 1 − e⁻¹`
    have h1 := norm_sub_norm_le (1 : ℂ) (cexp η)
    have h2 := norm_sub_norm_le (cexp η) (1 : ℂ)
    rw [norm_one, norm_exp] at h1 h2
    rw [norm_sub_rev] at h2
    have hm : Real.exp (-1) * min 1 ‖η‖ ≤ Real.exp (-1) :=
      mul_le_of_le_one_right (Real.exp_pos _).le (min_le_left _ _)
    rcases le_abs'.1 hs with h | h
    · have : Real.exp η.re ≤ Real.exp (-1) := Real.exp_le_exp.2 h
      linarith
    · have : Real.exp 1 ≤ Real.exp η.re := Real.exp_le_exp.2 h
      have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      linarith
  · -- `|Re η| < 1`: `|1 − e^η|² ≥ e⁻²|η|²`
    set s := η.re
    set t := η.im
    set E := Real.exp s
    have hE : Real.exp (-1) ≤ E := Real.exp_le_exp.2 (by linarith [neg_abs_le s])
    have hsq : ‖1 - cexp η‖ ^ 2 = (E - 1) ^ 2 + 2 * E * (1 - Real.cos t) := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im, Complex.exp_re, Complex.exp_im]
      have := Real.sin_sq_add_cos_sq t
      simp only [s, t, E]
      nlinarith [this]
    have h1 := exp_neg_one_mul_abs_le_abs_exp_sub_one hs.le
    have h1' : Real.exp (-1) ^ 2 * s ^ 2 ≤ (E - 1) ^ 2 := by
      have := mul_le_mul h1 h1 (by positivity) (abs_nonneg _)
      rw [← sq_abs (E - 1), ← sq_abs s]
      nlinarith
    have hc := Real.cos_le_one_sub_mul_cos_sq ht
    have hpi2 : π ^ 2 < 4 * Real.exp 1 := by
      have := Real.pi_lt_d2; have := Real.exp_one_gt_d9; nlinarith
    have ha : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have hapi : Real.exp (-1) * π ^ 2 ≤ 4 := by
      have := mul_lt_mul_of_pos_left hpi2 (Real.exp_pos (-1)); nlinarith
    have hpi2' : 0 < π ^ 2 := by positivity
    have h2 : Real.exp (-1) ^ 2 * t ^ 2 ≤ 2 * E * (1 - Real.cos t) := by
      have h3 : 2 * Real.exp (-1) * (2 / π ^ 2 * t ^ 2) ≤ 2 * E * (1 - Real.cos t) := by
        have : 0 ≤ 2 / π ^ 2 * t ^ 2 := by positivity
        have h7 : 2 / π ^ 2 * t ^ 2 ≤ 1 - Real.cos t := by linarith
        have := mul_le_mul hE h7 this (by linarith [Real.exp_pos (-1)])
        linarith
      refine le_trans ?_ h3
      have e : 2 * Real.exp (-1) * (2 / π ^ 2 * t ^ 2) =
          Real.exp (-1) * t ^ 2 * 4 / π ^ 2 := by ring
      rw [e, le_div_iff₀ hpi2']
      have := sq_nonneg t
      have := Real.exp_pos (-1)
      have : Real.exp (-1) * t ^ 2 * (Real.exp (-1) * π ^ 2) ≤ Real.exp (-1) * t ^ 2 * 4 :=
        mul_le_mul_of_nonneg_left hapi (by positivity)
      nlinarith
    have hn : ‖η‖ ^ 2 = s ^ 2 + t ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; ring
    have h5 : (Real.exp (-1) * ‖η‖) ^ 2 ≤ ‖1 - cexp η‖ ^ 2 := by
      rw [mul_pow, hn, hsq]; nlinarith
    have h6 : Real.exp (-1) * ‖η‖ ≤ ‖1 - cexp η‖ :=
      (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h5
    exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le) h6

end QSeries.Analytic
