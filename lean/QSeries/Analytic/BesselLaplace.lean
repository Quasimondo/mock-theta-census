module

public import QSeries.Analytic.LaplaceAmp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# The Bessel integral at large complex argument

For an integer `k` and `ξ ∈ ℂ` in a sector `Re ξ ≥ c₀|ξ|` (`c₀ > 0`), the Bessel integral
`∫_{−π}^{π} e^{ξ cos s}e^{iks} ds = 2π·I_k(ξ)` satisfies

  `|∫_{−π}^{π} e^{ξ cos s}e^{iks} ds − (2π/ξ)^{1/2}e^ξ| ≤ K·|ξ|^{−3/2}|e^ξ|`   for `|ξ| ≥ R`

(`besselInt_asymp`, `R`, `K` depending on `c₀`, `k`). This is Laplace's method
(`laplace_amp`) with `t = 1/ξ`, exponent `V = cos` on `[−π, π]` (continued linearly outside),
amplitude `e^{iks}`; it is the classical `I_k(ξ) = e^ξ(2πξ)^{−1/2}(1 + O(1/|ξ|))` in
`|arg ξ| ≤ arccos c₀`.
-/

@[expose] public section

open Complex Real Set Filter MeasureTheory
open scoped Interval

noncomputable section

namespace QSeries.Analytic

/-- The exponent: `cos s` on `[−π, π]`, continued by `−1 − (|s| − π)`. -/
def besselV (s : ℝ) : ℝ := if |s| ≤ π then Real.cos s else -1 - (|s| - π)

lemma besselV_measurable : Measurable besselV := by
  unfold besselV
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop)
    (by fun_prop)

lemma one_sub_besselV_ge (s : ℝ) : 2 / π ^ 2 * min (s ^ 2) |s| ≤ 1 - besselV s := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  unfold besselV
  split_ifs with h
  · -- `1 − cos s = 2sin²(s/2) ≥ 2s²/π²`
    have h1 : 1 - Real.cos s = 2 * Real.sin (|s| / 2) ^ 2 := by
      rw [← Real.cos_abs s]
      have e : Real.cos |s| = 1 - 2 * Real.sin (|s| / 2) ^ 2 := by
        rw [show |s| = 2 * (|s| / 2) by ring, Real.cos_two_mul, Real.cos_sq']; ring_nf
      linarith
    have h2 : 2 / π * (|s| / 2) ≤ Real.sin (|s| / 2) :=
      Real.mul_le_sin (by positivity) (by linarith)
    have h3 : 0 ≤ 2 / π * (|s| / 2) := by positivity
    have h4 : (2 / π * (|s| / 2)) ^ 2 ≤ Real.sin (|s| / 2) ^ 2 := pow_le_pow_left₀ h3 h2 2
    have h5 : (2 / π * (|s| / 2)) ^ 2 = s ^ 2 / π ^ 2 := by
      rw [mul_pow, div_pow, div_pow, sq_abs]; ring
    have h6 : min (s ^ 2) |s| ≤ s ^ 2 := min_le_left _ _
    have h7 : 2 / π ^ 2 * min (s ^ 2) |s| ≤ 2 / π ^ 2 * s ^ 2 :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    have h8 : 2 / π ^ 2 * s ^ 2 = 2 * (s ^ 2 / π ^ 2) := by ring
    linarith
  · push Not at h
    have h6 : min (s ^ 2) |s| ≤ |s| := min_le_right _ _
    have h7 : 2 / π ^ 2 * min (s ^ 2) |s| ≤ 2 / π ^ 2 * |s| :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    have ha1 : 2 / π ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have haπ : 2 / π ^ 2 * π ≤ 2 := by
      rw [show 2 / π ^ 2 * π = 2 / π by field_simp, div_le_iff₀ hπ]; linarith
    have h8 : 2 / π ^ 2 * (|s| - π) ≤ |s| - π := by
      nlinarith [mul_le_mul_of_nonneg_right ha1 (show 0 ≤ |s| - π by linarith)]
    nlinarith

/-- **The Bessel integral at large complex argument**: for `Re ξ ≥ c₀|ξ|`, `|ξ| ≥ R`,
`|∫_{−π}^{π} e^{ξ cos s}e^{iks} ds − (2π/ξ)^{1/2}e^ξ| ≤ K|ξ|^{−3/2}|e^ξ|`. -/
theorem besselInt_asymp {c₀ : ℝ} (hc₀ : 0 < c₀) (k : ℤ) :
    ∃ R > 0, ∃ K : ℝ, ∀ ξ : ℂ, R ≤ ‖ξ‖ → c₀ * ‖ξ‖ ≤ ξ.re →
      ‖(∫ s in (-π)..π, cexp (ξ * Real.cos s) * cexp (k * s * I)) -
          (2 * π / ξ) ^ (1 / 2 : ℂ) * cexp ξ‖ ≤ K * ‖ξ‖⁻¹ ^ (3 / 2 : ℝ) * ‖cexp ξ‖ := by
  have hπ := Real.pi_pos
  set r : ℝ := 1 / (|(k : ℝ)| + 1)
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [div_le_one (by positivity)]; linarith [abs_nonneg (k : ℝ)]
  have hkr : |(k : ℝ)| * r ≤ 1 := by
    simp only [r]; rw [mul_one_div, div_le_one (by positivity)]; linarith
  set c := 2 / π ^ 2 * c₀
  have hc : 0 < c := by positivity
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_amp (c := c) (r := r) (C₄ := 5 / 96) (Φ3 := 0) (C := 1)
    (G0 := 1) (G1 := |(k : ℝ)|) (L := (k : ℝ) ^ 2) hc hr (by norm_num) le_rfl zero_le_one
    zero_le_one (abs_nonneg _) (sq_nonneg _)
  refine ⟨1 / T₀, by positivity, K, fun ξ hξR hξc ↦ ?_⟩
  have hξ0 : 0 < ‖ξ‖ := lt_of_lt_of_le (by positivity) hξR
  have hξne : ξ ≠ 0 := norm_pos_iff.1 hξ0
  set t : ℂ := ξ⁻¹
  have ht : t ≠ 0 := inv_ne_zero hξne
  have htT : ‖t‖ ≤ T₀ := by
    rw [norm_inv]; exact inv_le_of_inv_le₀ hT₀ (by rwa [one_div] at hξR)
  set g : ℝ → ℂ := fun s ↦ cexp (k * s * I)
  set V : ℝ → ℂ := fun s ↦ (besselV s : ℂ)
  set f : ℝ → ℂ := (Icc (-π) π).indicator fun s ↦ cexp (ξ * Real.cos s) * g s
  have hVt : ∀ s, V s / t = besselV s * ξ := fun s ↦ by simp only [V, t]; rw [div_inv_eq_mul]
  have hVin : ∀ s ∈ Icc (-π) π, besselV s = Real.cos s := fun s hs ↦ by
    unfold besselV; rw [if_pos (abs_le.2 hs)]
  have hg1 : ∀ s, ‖g s‖ = 1 := fun s ↦ by
    simp only [g]; rw [show (k : ℂ) * s * I = ((k * s : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hfeq : ∀ s ∈ Icc (-π) π, f s = cexp (V s / t) * g s := fun s hs ↦ by
    simp only [f, Set.indicator_of_mem hs, hVt, hVin s hs]; ring_nf
  have hTay : ∀ s : ℝ, |s| ≤ r → ‖V s - 1 - (-1) / 2 * s ^ 2 - 0 * s ^ 3‖ ≤ 5 / 96 * s ^ 4 := by
    -- Taylor
    intro s hs
    have hs' : s ∈ Icc (-π) π := abs_le.1 (hs.trans (hr1.trans (by linarith [Real.pi_gt_three])))
    simp only [V, hVin s hs']
    have hb := Real.cos_bound (hs.trans hr1)
    have e : ((Real.cos s : ℝ) : ℂ) - 1 - (-1) / 2 * (s : ℂ) ^ 2 - 0 * (s : ℂ) ^ 3 =
        ((Real.cos s - (1 - s ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    have h4 : |s| ^ 4 = s ^ 4 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
    refine hb.trans (le_of_eq ?_)
    rw [h4]; ring
  have hL1 : ∀ s : ℝ, ((V s - 1) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|) := by
    -- (L1)
    intro s
    have hu : ((‖t‖ : ℝ) : ℂ) / t = ((‖ξ‖⁻¹ : ℝ) : ℂ) * ξ := by
      simp only [t, norm_inv]; rw [div_inv_eq_mul]
    rw [hu]
    have e : ((V s - 1) * (((‖ξ‖⁻¹ : ℝ) : ℂ) * ξ)).re = (besselV s - 1) * (‖ξ‖⁻¹ * ξ.re) := by
      simp only [V]; simp
    rw [e]
    have h1 := one_sub_besselV_ge s
    have h2 : c₀ ≤ ‖ξ‖⁻¹ * ξ.re := by
      rw [inv_mul_eq_div, le_div_iff₀ hξ0]; linarith
    have h3 : 0 ≤ min (s ^ 2) |s| := le_min (sq_nonneg _) (abs_nonneg _)
    have h4 : 0 ≤ 1 - besselV s := le_trans (by positivity) h1
    simp only [c]
    nlinarith [mul_le_mul h1 h2 (by positivity) h4]
  have hamp : ∀ s : ℝ, |s| ≤ r → ‖g s - 1 - (k * I) * s‖ ≤ (k : ℝ) ^ 2 * s ^ 2 := by
    -- the amplitude near `0`
    intro s hs
    simp only [g]
    have hx : ‖(k : ℂ) * s * I‖ ≤ 1 := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_real,
        Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans hkr
    have h := Complex.norm_exp_sub_one_sub_id_le hx
    rw [show (k : ℂ) * I * (s : ℂ) = (k : ℂ) * s * I by ring]
    refine h.trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
  have hgb : ∀ s : ℝ, ‖g s‖ ≤ 1 * Real.exp (1 * |s|) := by
    intro s; rw [hg1]; simp only [one_mul]; exact Real.one_le_exp (by positivity)
  have hfb : ∀ s : ℝ, ‖f s‖ ≤ 1 * Real.exp (1 * |s|) * ‖cexp (V s / t)‖ := by
    intro s
    by_cases hs : s ∈ Icc (-π) π
    · rw [hfeq s hs, norm_mul, hg1, mul_one, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
    · simp only [f, Set.indicator_of_notMem hs, norm_zero]; positivity
  have hfl : ∀ s : ℝ, |s| ≤ r → ‖f s - cexp (V s / t) * g s‖ ≤ 1 * ‖t‖ * ‖cexp (V s / t)‖ := by
    intro s hs
    have hs' : s ∈ Icc (-π) π := abs_le.1 (hs.trans (hr1.trans (by linarith [Real.pi_gt_three])))
    rw [hfeq s hs', sub_self, norm_zero]; positivity
  obtain ⟨hfi, hb⟩ := hK t ht htT 1 (-1) 0 1 (k * I) V f g (by simp) (by simp)
    (by simp) (Complex.measurable_ofReal.comp besselV_measurable) (by fun_prop)
    ((Measurable.indicator (by fun_prop) measurableSet_Icc).aestronglyMeasurable)
    hTay hL1 hamp hgb hfb hfl
  have hint : (∫ s, f s) = ∫ s in (-π)..π, cexp (ξ * Real.cos s) * cexp (k * s * I) := by
    rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by linarith),
      integral_Icc_eq_integral_Ioc]
  rw [hint] at hb
  have e1 : (2 * π * t / -(-1 : ℂ)) = 2 * π / ξ := by simp only [t]; ring
  have e2 : cexp ((1 : ℂ) / t) = cexp ξ := by simp [t]
  rw [e1, e2, mul_one, norm_inv] at hb
  exact hb

end QSeries.Analytic
