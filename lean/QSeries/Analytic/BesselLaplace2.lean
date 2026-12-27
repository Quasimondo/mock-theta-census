module

public import QSeries.Analytic.BesselLaplace
public import QSeries.Analytic.LaplaceAllOrders
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# The Bessel integral at large complex argument to second order

For an integer `k` and `ξ ∈ ℂ` in a sector `Re ξ ≥ c₀|ξ|` (`c₀ > 0`):

* `besselInt_asymp2`: `∫_{−π}^{π} e^{ξ cos s}e^{iks} ds = (2π/ξ)^{1/2}e^ξ(1 + (1/8 − k²/2)/ξ) +
  O(|ξ|^{−5/2}|e^ξ|)` for `|ξ| ≥ R`, i.e. the classical
  `I_k(ξ) = e^ξ(2πξ)^{−1/2}(1 − (4k² − 1)/(8ξ) + O(ξ^{−2}))`; this is the all-orders Laplace
  method `lao_laplace_all_orders` with `N = 2` and `t = 1/ξ`, the coefficient from
  `lao_coeff_one`;
* `besselInt_norm_le`: the bound `|∫_{−π}^{π} e^{ξ cos s}g(s) ds| ≤ (π³/(2 Re ξ))^{1/2}e^{Re ξ}`
  for every amplitude `|g| ≤ 1` and `Re ξ > 0` (uniform in `k`).
-/

@[expose] public section

open Complex Real Set Filter MeasureTheory
open scoped Interval

noncomputable section

namespace QSeries.Analytic

/-- `1 − cos s ≥ 2s²/π²` on `[−π, π]`. -/
lemma one_sub_cos_ge_sq {s : ℝ} (hs : |s| ≤ π) : 2 / π ^ 2 * s ^ 2 ≤ 1 - Real.cos s := by
  have h := one_sub_besselV_ge s
  have hπ3 := Real.pi_gt_three
  unfold besselV at h
  rw [if_pos hs] at h
  rcases le_total (s ^ 2) |s| with h1 | h1
  · rwa [min_eq_left h1] at h
  · -- `|s| ≤ s²`, i.e. `|s| ≥ 1`: use `2sin²(s/2) ≥ 2(s/π)²` directly
    have h1' : 1 - Real.cos s = 2 * Real.sin (|s| / 2) ^ 2 := by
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
    have h8 : 2 / π ^ 2 * s ^ 2 = 2 * (s ^ 2 / π ^ 2) := by ring
    linarith

/-- **Uniform bound**: `|∫_{−π}^{π} e^{ξ cos s}g(s) ds| ≤ (π³/(2 Re ξ))^{1/2}e^{Re ξ}` for
`|g| ≤ 1`, `Re ξ > 0`. -/
theorem besselInt_norm_le (g : ℝ → ℂ) (hg : ∀ s, ‖g s‖ ≤ 1) {ξ : ℂ} (hξ : 0 < ξ.re) :
    ‖∫ s in (-π)..π, cexp (ξ * Real.cos s) * g s‖ ≤ √(π ^ 3 / (2 * ξ.re)) * Real.exp ξ.re := by
  have hπ := Real.pi_pos
  set x := ξ.re
  set b : ℝ := 2 * x / π ^ 2
  have hb : 0 < b := by positivity
  set G : ℝ → ℝ := fun s ↦ Real.exp x * Real.exp (-b * s ^ 2)
  have hGi : Integrable G := (integrable_exp_neg_mul_sq hb).const_mul _
  have hpt : ∀ s ∈ Ioc (-π) π, ‖cexp (ξ * Real.cos s) * g s‖ ≤ G s := by
    intro s hs
    have hs' : |s| ≤ π := abs_le.2 ⟨hs.1.le, hs.2⟩
    rw [norm_mul, Complex.norm_exp]
    have hre : (ξ * (Real.cos s : ℂ)).re = x * Real.cos s := Complex.re_mul_ofReal _ _
    rw [hre]
    have h1 := one_sub_cos_ge_sq hs'
    have h2 : x * Real.cos s ≤ x + -b * s ^ 2 := by
      simp only [b]
      have : x * (2 / π ^ 2 * s ^ 2) ≤ x * (1 - Real.cos s) :=
        mul_le_mul_of_nonneg_left h1 hξ.le
      have e : 2 * x / π ^ 2 * s ^ 2 = x * (2 / π ^ 2 * s ^ 2) := by ring
      nlinarith
    calc Real.exp (x * Real.cos s) * ‖g s‖ ≤ Real.exp (x * Real.cos s) * 1 := by
          gcongr; exact hg s
      _ ≤ Real.exp (x + -b * s ^ 2) := by rw [mul_one]; exact Real.exp_le_exp.2 h2
      _ = G s := by simp only [G]; rw [Real.exp_add]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -π ≤ π)
    (Eventually.of_forall hpt) hGi.intervalIntegrable
  refine h1.trans ?_
  rw [intervalIntegral.integral_of_le (by linarith)]
  have h2 : (∫ s in Ioc (-π) π, G s) ≤ ∫ s, G s :=
    setIntegral_le_integral hGi (Eventually.of_forall fun s ↦ by positivity)
  refine h2.trans (le_of_eq ?_)
  simp only [G]
  rw [integral_const_mul, integral_gaussian, mul_comm]
  congr 1
  simp only [b]
  congr 1
  field_simp

/-- `cos s = 1 − s²/2 + s⁴/24 + O(s⁶)` on `|s| ≤ 1`. -/
lemma cos_taylor_six {s : ℝ} (hs : |s| ≤ 1) :
    |Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24)| ≤ 7 / 4320 * |s| ^ 6 := by
  have hx : ‖(s : ℂ) * I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hs
  have h := Complex.exp_bound hx (n := 6) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 6, ((s : ℂ) * I) ^ m / (m.factorial : ℂ) =
      ((1 - s ^ 2 / 2 + s ^ 4 / 24 : ℝ) : ℂ) + ((s - s ^ 3 / 6 + s ^ 5 / 120 : ℝ) : ℂ) * I := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    have h2 : I ^ 2 = -1 := I_sq
    have h3 : I ^ 3 = -I := by rw [pow_succ, h2]; ring
    have h4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
    have h5 : I ^ 5 = I := by rw [pow_succ, h4, one_mul]
    simp only [mul_pow, h2, h3, h4, h5]
    ring
  have hre : (cexp ((s : ℂ) * I) - ∑ m ∈ Finset.range 6, ((s : ℂ) * I) ^ m /
      (m.factorial : ℂ)).re = Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24) := by
    rw [hsum, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  rw [← hre]
  refine (Complex.abs_re_le_norm _).trans (h.trans (le_of_eq ?_))
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  simp [Nat.factorial]
  norm_num
  ring

/-- `e^x = 1 + x + x²/2 + x³/6 + O(x⁴)` on `|x| ≤ 1`. -/
lemma exp_taylor_four {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖cexp x - ∑ l ∈ Finset.range 4, x ^ l / (l.factorial : ℂ)‖ ≤ 5 / 96 * ‖x‖ ^ 4 := by
  refine (Complex.exp_bound hx (n := 4) (by norm_num)).trans (le_of_eq ?_)
  simp [Nat.factorial]; norm_num; ring

/-- The second-order coefficient: `lao_coeff 2 (−1) A B 1 = 1/8 − k²/2` for the data of the
Bessel integral. -/
lemma besselInt_coeff_one (k : ℤ) :
    lao_coeff 2 (-1) (fun j ↦ if j = 4 then (1 / 24 : ℂ) else 0)
      (fun m l ↦ if m = 0 then ((k : ℂ) * I) ^ l / (l.factorial : ℂ) else 0) 1 =
      1 / 8 - (k : ℂ) ^ 2 / 2 := by
  rw [lao_coeff_one le_rfl]
  simp only [one_ne_zero, if_false, if_true, show (3 : ℕ) ≠ 4 by norm_num,
    show (2 : ℕ) ≠ 0 by norm_num]
  simp only [Nat.factorial, pow_zero, pow_one, mul_pow, I_sq]
  push_cast
  ring

/-- **The Bessel integral to second order**: for `Re ξ ≥ c₀|ξ|`, `|ξ| ≥ R`,
`|∫_{−π}^{π} e^{ξ cos s}e^{iks} ds − (2π/ξ)^{1/2}e^ξ(1 + (1/8 − k²/2)/ξ)| ≤ K|ξ|^{−5/2}|e^ξ|`. -/
theorem besselInt_asymp2 {c₀ : ℝ} (hc₀ : 0 < c₀) (k : ℤ) :
    ∃ R > 0, ∃ K : ℝ, ∀ ξ : ℂ, R ≤ ‖ξ‖ → c₀ * ‖ξ‖ ≤ ξ.re →
      ‖(∫ s in (-π)..π, cexp (ξ * Real.cos s) * cexp (k * s * I)) -
          (2 * π / ξ) ^ (1 / 2 : ℂ) * cexp ξ * (1 + (1 / 8 - (k : ℂ) ^ 2 / 2) / ξ)‖ ≤
        K * ‖ξ‖⁻¹ ^ (5 / 2 : ℝ) * ‖cexp ξ‖ := by
  have hπ := Real.pi_pos
  set κ : ℝ := |(k : ℝ)| + 1
  have hκ1 : 1 ≤ κ := by simp only [κ]; linarith [abs_nonneg (k : ℝ)]
  set r : ℝ := 1 / κ
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [div_le_one (by positivity)]; exact hκ1
  have hkr : |(k : ℝ)| * r ≤ 1 := by
    simp only [r, κ]; rw [mul_one_div, div_le_one (by positivity)]; linarith
  set c := 2 / π ^ 2 * c₀
  have hc : 0 < c := by positivity
  set C : ℝ := κ ^ 4
  have hC1 : 1 ≤ C := one_le_pow₀ hκ1
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨T₀, hT₀, K, hK⟩ := lao_laplace_all_orders (N := 2) (by norm_num) (c := c) (r := r)
    (C := C) (A := 1) hc hr hC0 one_pos
  refine ⟨1 / T₀, by positivity, K * √(2 * π), fun ξ hξR hξc ↦ ?_⟩
  have hξ0 : 0 < ‖ξ‖ := lt_of_lt_of_le (by positivity) hξR
  have hξne : ξ ≠ 0 := norm_pos_iff.1 hξ0
  set t : ℂ := ξ⁻¹
  have ht : t ≠ 0 := inv_ne_zero hξne
  have htT : ‖t‖ ≤ T₀ := by
    rw [norm_inv]; exact inv_le_of_inv_le₀ hT₀ (by rwa [one_div] at hξR)
  set g : ℝ → ℂ := fun s ↦ cexp (k * s * I)
  set V : ℝ → ℂ := fun s ↦ (besselV s : ℂ)
  set f : ℝ → ℂ := (Icc (-π) π).indicator fun s ↦ cexp (ξ * Real.cos s) * g s
  set Aj : ℕ → ℂ := fun j ↦ if j = 4 then (1 / 24 : ℂ) else 0
  set B : ℕ → ℕ → ℂ := fun m l ↦ if m = 0 then ((k : ℂ) * I) ^ l / (l.factorial : ℂ) else 0
  have hVt : ∀ s, V s / t = besselV s * ξ := fun s ↦ by simp only [V, t]; rw [div_inv_eq_mul]
  have hVin : ∀ s ∈ Icc (-π) π, besselV s = Real.cos s := fun s hs ↦ by
    unfold besselV; rw [if_pos (abs_le.2 hs)]
  have hg1 : ∀ s, ‖g s‖ = 1 := fun s ↦ by
    simp only [g]; rw [show (k : ℂ) * s * I = ((k * s : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hfeq : ∀ s ∈ Icc (-π) π, f s = cexp (V s / t) * g s := fun s hs ↦ by
    simp only [f, Set.indicator_of_mem hs, hVt, hVin s hs]; ring_nf
  have hsr : ∀ s : ℝ, |s| ≤ r → s ∈ Icc (-π) π := fun s hs ↦
    abs_le.1 (hs.trans (hr1.trans (by linarith [Real.pi_gt_three])))
  -- bounds on the data
  have hAj : ∀ j < 2 * 2 - 1, ‖Aj (j + 3)‖ ≤ C := by
    intro j _
    simp only [Aj]
    split_ifs
    · norm_num; linarith
    · simpa using hC0
  have hB : ∀ m < 2, ∀ l < 2 * 2, ‖B m l‖ ≤ C := by
    intro m _ l hl
    simp only [B]
    split_ifs
    · rw [norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
        Complex.norm_natCast]
      have hf : (1 : ℝ) ≤ l.factorial := by exact_mod_cast l.factorial_pos
      have h1 : |(k : ℝ)| ^ l ≤ κ ^ l := pow_le_pow_left₀ (abs_nonneg _) (by simp [κ]) l
      have h2 : κ ^ l ≤ κ ^ 4 := pow_le_pow_right₀ hκ1 (by omega)
      calc |(k : ℝ)| ^ l / l.factorial ≤ |(k : ℝ)| ^ l := div_le_self (by positivity) hf
        _ ≤ C := h1.trans h2
    · simpa using hC0
  have hTay : ∀ s : ℝ, |s| ≤ r → ‖V s - 1 - (-1) / 2 * (s : ℂ) ^ 2 -
      ∑ j ∈ Finset.range (2 * 2 - 1), Aj (j + 3) * (s : ℂ) ^ (j + 3)‖ ≤ C * |s| ^ (2 * 2 + 2) := by
    intro s hs
    simp only [V, hVin s (hsr s hs)]
    have hsum : ∑ j ∈ Finset.range (2 * 2 - 1), Aj (j + 3) * (s : ℂ) ^ (j + 3) =
        (1 / 24 : ℂ) * (s : ℂ) ^ 4 := by
      simp [Aj, Finset.sum_range_succ]
    rw [hsum]
    have e : ((Real.cos s : ℝ) : ℂ) - 1 - (-1) / 2 * (s : ℂ) ^ 2 - 1 / 24 * (s : ℂ) ^ 4 =
        ((Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    refine (cos_taylor_six (hs.trans hr1)).trans ?_
    have : (7 / 4320 : ℝ) ≤ C := by linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hL1 : ∀ s : ℝ, ((V s - 1) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|) := by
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
  have hfb : ∀ s : ℝ, ‖f s‖ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖ := by
    intro s
    by_cases hs : s ∈ Icc (-π) π
    · rw [hfeq s hs, norm_mul, hg1, mul_one]
      have : 1 ≤ C * Real.exp (C * |s|) :=
        one_le_mul_of_one_le_of_one_le hC1 (Real.one_le_exp (by positivity))
      exact le_mul_of_one_le_left (norm_nonneg _) this
    · simp only [f, Set.indicator_of_notMem hs, norm_zero]; positivity
  have hfl : ∀ s : ℝ, |s| ≤ r → ‖f s - cexp (V s / t) * ∑ m ∈ Finset.range 2,
      ∑ l ∈ Finset.range (2 * 2), B m l * (s : ℂ) ^ l * t ^ m‖ ≤
        C * (‖t‖ + s ^ 2) ^ 2 * ‖cexp (V s / t)‖ := by
    intro s hs
    set x : ℂ := (k : ℂ) * s * I
    have hP : ∑ m ∈ Finset.range 2, ∑ l ∈ Finset.range (2 * 2), B m l * (s : ℂ) ^ l * t ^ m =
        ∑ l ∈ Finset.range 4, x ^ l / (l.factorial : ℂ) := by
      simp only [B, x, Finset.sum_range_succ, Finset.sum_range_zero]
      simp only [mul_pow]
      norm_num
      ring
    rw [hP, hfeq s (hsr s hs), ← mul_sub, norm_mul, mul_comm]
    gcongr
    have hx : ‖x‖ ≤ 1 := by
      simp only [x]
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_real,
        Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans hkr
    refine (exp_taylor_four hx).trans ?_
    have hxn : ‖x‖ = |(k : ℝ)| * |s| := by
      simp only [x]
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_real,
        Real.norm_eq_abs]
    rw [hxn, mul_pow]
    have h1 : |(k : ℝ)| ^ 4 ≤ C := pow_le_pow_left₀ (abs_nonneg _) (by simp [κ]) 4
    have h2 : |s| ^ 4 ≤ (‖t‖ + s ^ 2) ^ 2 := by
      have : |s| ^ 4 = (s ^ 2) ^ 2 := by
        rw [show |s| ^ 4 = (|s| ^ 2) ^ 2 by ring, sq_abs]
      rw [this]
      exact pow_le_pow_left₀ (sq_nonneg _) (by linarith [norm_nonneg t]) 2
    have h3 : 5 / 96 * (|(k : ℝ)| ^ 4 * |s| ^ 4) ≤ |(k : ℝ)| ^ 4 * |s| ^ 4 := by
      have : 0 ≤ |(k : ℝ)| ^ 4 * |s| ^ 4 := by positivity
      linarith
    exact h3.trans (mul_le_mul h1 h2 (by positivity) hC0)
  obtain ⟨-, hb⟩ := hK t ht htT 1 (-1) Aj B V f (by simp) hAj hB
    ((Measurable.indicator (by fun_prop) measurableSet_Icc).aestronglyMeasurable)
    hTay hL1 hfb hfl
  have hint : (∫ s, f s) = ∫ s in (-π)..π, cexp (ξ * Real.cos s) * cexp (k * s * I) := by
    rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by linarith),
      integral_Icc_eq_integral_Ioc]
  rw [hint] at hb
  have hc0 : lao_coeff 2 (-1) Aj B 0 = 1 := by
    rw [lao_coeff_zero (by norm_num)]; simp [B]
  have hc1 : lao_coeff 2 (-1) Aj B 1 = 1 / 8 - (k : ℂ) ^ 2 / 2 := besselInt_coeff_one k
  have hsum : ∑ k ∈ Finset.range 2, lao_coeff 2 (-1) Aj B k * t ^ k =
      1 + (1 / 8 - (k : ℂ) ^ 2 / 2) / ξ := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1]
    simp only [t]; ring
  have e1 : (2 * π * t / -(-1 : ℂ)) = 2 * π / ξ := by simp only [t]; ring
  have e2 : cexp ((1 : ℂ) / t) = cexp ξ := by simp [t]
  rw [hsum, e1, e2] at hb
  refine hb.trans (le_of_eq ?_)
  -- `‖(2π/ξ)^{1/2}‖ = √(2π)·‖ξ‖^{−1/2}`
  have hX0 : (2 * π / ξ : ℂ) ≠ 0 := div_ne_zero (by exact_mod_cast (by positivity : 2 * π ≠ 0))
    hξne
  have hpow : ‖(2 * π / ξ : ℂ) ^ (1 / 2 : ℂ)‖ = √(2 * π) * ‖ξ‖⁻¹ ^ (1 / 2 : ℝ) := by
    rw [norm_cpow_of_ne_zero hX0]
    simp only [one_div, inv_re, re_ofNat, normSq_ofNat, inv_im, im_ofNat, neg_zero,
      zero_div, mul_zero, Real.exp_zero, div_one]
    have h2π : ‖(2 * π : ℂ)‖ = 2 * π := by
      rw [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg hπ.le]
    rw [norm_div, h2π]
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow]
    norm_num
  rw [norm_mul, hpow, norm_inv]
  have h52 : ‖ξ‖⁻¹ ^ (5 / 2 : ℝ) = ‖ξ‖⁻¹ ^ (2 : ℕ) * ‖ξ‖⁻¹ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]; norm_num
  rw [h52]
  ring

end QSeries.Analytic
