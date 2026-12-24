module

public import MockTheta.N75MT181f
import Mathlib.Tactic

/-!
# v178 Theorem 181: the left and right sides, and convergence

The left side of the rectangle (`n75_m_left_int`, from Lemma P172 (d)), the right side
(`n75_m_right_le`, tending to `0`), and the absolute convergence of `Σ_k (−1)^k g_r(k)`
(`n75_m_summable`).
-/

@[expose] public section

open Complex Finset Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ} {α δ b : ℤ}

/-- The left side. -/
theorem n75_m_left_int (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα : 1 ≤ α) {σ : ℂ}
    (hσ : σ ^ 2 = 1) :
    ∃ p : ℕ, ∀ J : ℕ, 1 ≤ J → ∃ C c₁ : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ g r : ℕ,
      r < 2 * M →
      ‖∫ y in (-(n75_Θ0 α / ((2 * M : ℝ) ^ 2 * t)))..(n75_Θ0 α / ((2 * M : ℝ) ^ 2 * t)),
          n75_m_G M ζ α δ b σ t g r ((((-1 / 2 : ℝ) : ℂ) + y * I) - J) *
            altKer (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
        C * t ^ J / t ^ (p + 1) * Real.exp (c₁ * (g * t)) := by
  obtain ⟨p, hL⟩ := n75_m_G_left (δ := δ) (b := b) hζ hM hα hσ
  refine ⟨p, fun J hJ ↦ ?_⟩
  obtain ⟨C, c₁, hC, hG⟩ := hL J hJ
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hΘ0 := n75_m_Θ0_pos hα
  have hΘπ := n75_m_Θ0_le hα
  refine ⟨C * (2 * π / (2 * M : ℝ) ^ 2), c₁, by positivity, fun t ht ht1 g r hr ↦ ?_⟩
  have hN2 : (0 : ℝ) < (2 * M : ℝ) ^ 2 * t := by positivity
  set η : ℝ := n75_Θ0 α / ((2 * M : ℝ) ^ 2 * t) with hη
  have hη0 : 0 < η := by positivity
  have hpt : ∀ y ∈ Set.uIoc (-η) η,
      ‖n75_m_G M ζ α δ b σ t g r ((((-1 / 2 : ℝ) : ℂ) + y * I) - J) *
          altKer (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ C * t ^ J / t ^ p * Real.exp (c₁ * (g * t)) := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hy' : |y| ≤ η := abs_le.2 ⟨hy.1.le, hy.2⟩
    have hyΘ : (2 * M : ℝ) ^ 2 * t * |y| ≤ n75_Θ0 α := by
      have := mul_le_mul_of_nonneg_left hy' hN2.le
      rwa [hη, mul_div_cancel₀ _ hN2.ne'] at this
    have e : (((-1 / 2 : ℝ) : ℂ) + y * I) - J = (((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + y * I := by
      push_cast; ring
    rw [e, norm_mul, altKer_left, norm_div, norm_I]
    have hc : ‖((2 * Real.cosh (π * y) : ℝ) : ℂ)‖ = 2 * Real.cosh (π * y) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hc' : (2 * (Real.cosh (π * y) : ℂ)) = ((2 * Real.cosh (π * y) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc', hc]
    exact hG t ht ht1 g r hr y hyΘ
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  refine h.trans ?_
  have hl : |η - -η| ≤ 2 * π / (2 * M : ℝ) ^ 2 * (1 / t) := by
    rw [abs_of_nonneg (by linarith), hη]
    rw [show n75_Θ0 α / ((2 * M : ℝ) ^ 2 * t) - -(n75_Θ0 α / ((2 * M : ℝ) ^ 2 * t)) =
      2 * n75_Θ0 α / (2 * M : ℝ) ^ 2 * (1 / t) by field_simp; ring]
    gcongr
  calc C * t ^ J / t ^ p * Real.exp (c₁ * (g * t)) * |η - -η|
      ≤ C * t ^ J / t ^ p * Real.exp (c₁ * (g * t)) * (2 * π / (2 * M : ℝ) ^ 2 * (1 / t)) := by
        gcongr
    _ = _ := by field_simp; ring

/-- The right side: for `N²t(K + ½ − J) ≥ L(1 + V)`. -/
theorem n75_m_right_le (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα : 1 ≤ α) {σ : ℂ}
    (hσ : σ ^ 2 = 1) :
    ∃ C c₁ : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ g r : ℕ, r < 2 * M → ∀ J K : ℕ,
      n75_m_L b * (1 + 2 * M * (g * t)) ≤ (2 * M : ℝ) ^ 2 * t * ((K : ℝ) + 1 / 2 - J) →
      ‖∫ y in (-(n75_Θ0 α / ((2 * M : ℝ) ^ 2 * t)))..(n75_Θ0 α / ((2 * M : ℝ) ^ 2 * t)),
          n75_m_G M ζ α δ b σ t g r (((((K : ℝ) + 1 / 2 : ℝ)) : ℂ) + y * I - J) *
            altKer ((((K : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
        C / t ^ (p + 1) * Real.exp (α * n75_Θ0 α ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t)) *
          Real.exp (c₁ * (g * t)) * Real.exp (-((2 * M : ℝ) ^ 2 * t * ((K : ℝ) + 1 / 2 - J))) := by
  obtain ⟨C, c₁, p, hC, hG⟩ := n75_m_G_far (δ := δ) (b := b) hζ hM hα hσ
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hΘ0 := n75_m_Θ0_pos hα
  have hΘπ := n75_m_Θ0_le hα
  refine ⟨C * (2 * π / (2 * M : ℝ) ^ 2), c₁, p, by positivity,
    fun t ht ht1 g r hr J K hK ↦ ?_⟩
  have hN2 : (0 : ℝ) < (2 * M : ℝ) ^ 2 * t := by positivity
  set η : ℝ := n75_Θ0 α / ((2 * M : ℝ) ^ 2 * t) with hη
  have hη0 : 0 < η := by positivity
  set B : ℝ := C / t ^ p * Real.exp (α * n75_Θ0 α ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t)) *
    Real.exp (c₁ * (g * t)) * Real.exp (-((2 * M : ℝ) ^ 2 * t * ((K : ℝ) + 1 / 2 - J))) with hB
  have hpt : ∀ y ∈ Set.uIoc (-η) η,
      ‖n75_m_G M ζ α δ b σ t g r (((((K : ℝ) + 1 / 2 : ℝ)) : ℂ) + y * I - J) *
          altKer ((((K : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ B := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hy' : |y| ≤ η := abs_le.2 ⟨hy.1.le, hy.2⟩
    have hyΘ : (2 * M : ℝ) ^ 2 * t * |y| ≤ n75_Θ0 α := by
      have := mul_le_mul_of_nonneg_left hy' hN2.le
      rwa [hη, mul_div_cancel₀ _ hN2.ne'] at this
    have hre : (((((K : ℝ) + 1 / 2 : ℝ)) : ℂ) + y * I - J).re = (K : ℝ) + 1 / 2 - J := by simp
    have him : (((((K : ℝ) + 1 / 2 : ℝ)) : ℂ) + y * I - J).im = y := by simp
    have h1 := hG t ht ht1 g r hr (((((K : ℝ) + 1 / 2 : ℝ)) : ℂ) + y * I - J)
      (by rw [hre]; exact hK) (by rw [him]; exact hyΘ)
    rw [hre] at h1
    have h2 := norm_altKer_le_one_of_re_half (x := (((K : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I)
      (k := (K : ℤ)) (by simp)
    rw [norm_mul]
    calc _ ≤ ‖n75_m_G M ζ α δ b σ t g r (((((K : ℝ) + 1 / 2 : ℝ)) : ℂ) + y * I - J)‖ * 1 := by
          gcongr
      _ ≤ B := by rw [mul_one]; exact h1
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  refine h.trans ?_
  have hl : |η - -η| ≤ 2 * π / (2 * M : ℝ) ^ 2 * (1 / t) := by
    rw [abs_of_nonneg (by linarith), hη]
    rw [show n75_Θ0 α / ((2 * M : ℝ) ^ 2 * t) - -(n75_Θ0 α / ((2 * M : ℝ) ^ 2 * t)) =
      2 * n75_Θ0 α / (2 * M : ℝ) ^ 2 * (1 / t) by field_simp; ring]
    gcongr
  calc B * |η - -η| ≤ B * (2 * π / (2 * M : ℝ) ^ 2 * (1 / t)) := by
        gcongr
    _ = _ := by rw [hB]; field_simp; ring

/-- `Σ_k (−1)^k g_r(k)` converges absolutely. -/
theorem n75_m_summable (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα : 1 ≤ α) {σ : ℂ}
    (hσ : σ ^ 2 = 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (g r : ℕ) (hr : r < 2 * M) :
    Summable (fun k : ℕ ↦ (-1) ^ k * n75_m_G M ζ α δ b σ t g r k) := by
  obtain ⟨C, c₁, p, hC, hG⟩ := n75_m_G_far (δ := δ) (b := b) hζ hM hα hσ
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hΘ0 := n75_m_Θ0_pos hα
  have hN2 : (0 : ℝ) < (2 * M : ℝ) ^ 2 * t := by positivity
  set B : ℝ := C / t ^ p * Real.exp (α * n75_Θ0 α ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t)) *
    Real.exp (c₁ * (g * t)) with hB
  have hgeo : Summable (fun k : ℕ ↦ B * Real.exp (-((2 * M : ℝ) ^ 2 * t)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))).mul_left B
  refine Summable.of_norm_bounded_eventually hgeo ?_
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (n75_m_L b * (1 + 2 * M * (g * t)) / ((2 * M : ℝ) ^ 2 * t))
  rw [Nat.cofinite_eq_atTop, eventually_atTop]
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hk' : n75_m_L b * (1 + 2 * M * (g * t)) ≤ (2 * M : ℝ) ^ 2 * t * ((k : ℂ).re) := by
    rw [Complex.natCast_re]
    have : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_iff₀ hN2] at hk₀
    nlinarith
  have h1 := hG t ht ht1 g r hr k hk' (by simp only [natCast_im, abs_zero, mul_zero]; exact hΘ0.le)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← Real.exp_nat_mul]
  rw [Complex.natCast_re] at h1
  refine h1.trans (le_of_eq ?_)
  rw [hB]; congr 2; ring

end MockTheta.N75
