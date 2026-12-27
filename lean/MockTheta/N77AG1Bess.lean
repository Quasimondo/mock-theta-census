module

public import MockTheta.Z7P194
public import QSeries.Analytic.BesselLaplace
import Mathlib.Tactic

/-!
# The Bessel terms `𝔅_j(A, n)` at large argument

* `n77_ag1_bess_int`: for `τ₀ ≠ 0` with `nτ₀² = A`, the circle `|τ| = |τ₀|` in
  `𝔅_j(A, n) = (1/2πi)∮ e^{A/τ+nτ}τ^j dτ`, parametrised as `τ = τ₀e^{iφ}`, gives the Bessel integral
  `𝔅_j(A, n) = τ₀^{j+1}/(2π)·∫_{−π}^{π} e^{ξ cos φ}e^{i(j+1)φ}dφ`, `ξ = 2nτ₀`;
* `n77_ag1_bess_asymp`: with `QSeries.Analytic.besselInt_asymp`, for `Re ξ ≥ c₀|ξ|`, `|ξ| ≥ R`:
  `|𝔅_j(A, n) − τ₀^{j+1}/(2π)·(2π/ξ)^{1/2}e^ξ| ≤ K|τ₀|^{j+1}|ξ|^{−3/2}|e^ξ|`.
-/

@[expose] public section

open Complex Real Set Filter MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.Z7

/-- **The Bessel integral**: `𝔅_j(A, n) = τ₀^{j+1}/(2π)·∫_{−π}^{π} e^{2nτ₀ cos φ}e^{i(j+1)φ}dφ` for
`nτ₀² = A`, `τ₀ ≠ 0`. -/
theorem n77_ag1_bess_int (A : ℂ) (n : ℝ) (j : ℕ) {τ₀ : ℂ} (h0 : τ₀ ≠ 0)
    (hA : (n : ℂ) * τ₀ ^ 2 = A) :
    z7_bess A n j = τ₀ ^ (j + 1) / (2 * π) * ∫ φ in (-π)..π,
      cexp (2 * n * τ₀ * Real.cos φ) * cexp ((((j + 1 : ℕ) : ℤ) : ℂ) * φ * I) := by
  have hR : 0 < ‖τ₀‖ := norm_pos_iff.2 h0
  set R := ‖τ₀‖
  set α := Complex.arg τ₀
  set f : ℂ → ℂ := fun z ↦ cexp (A / z + n * z) * z ^ j
  set g : ℝ → ℂ := fun θ ↦ deriv (circleMap 0 R) θ • f (circleMap 0 R θ)
  have hB := Bj_radius A n j hR
  have hper : Function.Periodic g (2 * π) := fun θ ↦ by
    simp only [g, deriv_circleMap, periodic_circleMap 0 R θ]
  have h1 : (∮ z in C(0, R), f z) = ∫ θ in (α - π)..(α - π + 2 * π), g θ := by
    rw [circleIntegral]
    have := hper.intervalIntegral_add_eq 0 (α - π)
    rw [zero_add] at this
    exact this
  have h2 : (∫ θ in (α - π)..(α - π + 2 * π), g θ) = ∫ φ in (-π)..π, g (φ + α) := by
    rw [intervalIntegral.integral_comp_add_right g α]
    congr 1 <;> ring
  have hpt : ∀ φ : ℝ, g (φ + α) = I * τ₀ ^ (j + 1) *
      (cexp (2 * n * τ₀ * Real.cos φ) * cexp ((((j + 1 : ℕ) : ℤ) : ℂ) * φ * I)) := fun φ ↦ by
    have hc : circleMap 0 R (φ + α) = τ₀ * cexp (φ * I) := by
      rw [circleMap, zero_add, ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, mul_comm _
        (cexp (φ * I)), mul_assoc, Complex.norm_mul_exp_arg_mul_I]; ring
    have hz : τ₀ * cexp (φ * I) ≠ 0 := mul_ne_zero h0 (Complex.exp_ne_zero _)
    simp only [g, deriv_circleMap, smul_eq_mul, hc, f]
    have he : A / (τ₀ * cexp (φ * I)) + n * (τ₀ * cexp (φ * I)) = 2 * n * τ₀ * Real.cos φ := by
      rw [← hA, ofReal_cos, Complex.cos, neg_mul, Complex.exp_neg]
      field_simp
      ring
    rw [he, mul_pow, ← Complex.exp_nat_mul]
    have hk : (((j + 1 : ℕ) : ℤ) : ℂ) * φ * I = (j : ℂ) * (φ * I) + φ * I := by push_cast; ring
    rw [hk, Complex.exp_add]
    ring
  have h3 : (∫ φ in (-π)..π, g (φ + α)) = I * τ₀ ^ (j + 1) * ∫ φ in (-π)..π,
      cexp (2 * n * τ₀ * Real.cos φ) * cexp ((((j + 1 : ℕ) : ℤ) : ℂ) * φ * I) := by
    simp_rw [hpt]; rw [intervalIntegral.integral_const_mul]
  rw [← z7_Bj_eq_bess]
  have h2π : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have : Bj A n j = (2 * π * I)⁻¹ * ∮ z in C(0, R), f z := by
    rw [hB]; field_simp
  rw [this, h1, h2, h3]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- **`𝔅_j(A, n)` at large argument**: for `nτ₀² = A`, `ξ = 2nτ₀` with `Re ξ ≥ c₀|ξ|`, `|ξ| ≥ R`:
`|𝔅_j(A, n) − τ₀^{j+1}/(2π)·(2π/ξ)^{1/2}e^ξ| ≤ K|τ₀|^{j+1}|ξ|^{−3/2}|e^ξ|`. -/
theorem n77_ag1_bess_asymp {c₀ : ℝ} (hc₀ : 0 < c₀) (j : ℕ) :
    ∃ R > 0, ∃ K : ℝ, ∀ (A : ℂ) (n : ℝ) (τ₀ : ℂ), τ₀ ≠ 0 → (n : ℂ) * τ₀ ^ 2 = A →
      R ≤ ‖2 * n * τ₀‖ → c₀ * ‖2 * n * τ₀‖ ≤ (2 * n * τ₀).re →
      ‖z7_bess A n j - τ₀ ^ (j + 1) / (2 * π) * ((2 * π / (2 * n * τ₀)) ^ (1 / 2 : ℂ) *
          cexp (2 * n * τ₀))‖ ≤
        K * ‖τ₀‖ ^ (j + 1) * (‖2 * n * τ₀‖⁻¹ ^ (3 / 2 : ℝ) * ‖cexp (2 * n * τ₀)‖) := by
  obtain ⟨R, hR, K, hK⟩ := QSeries.Analytic.besselInt_asymp hc₀ ((j + 1 : ℕ) : ℤ)
  refine ⟨R, hR, K / (2 * π), fun A n τ₀ h0 hA hξR hξc ↦ ?_⟩
  have h := hK (2 * n * τ₀) hξR hξc
  rw [n77_ag1_bess_int A n j h0 hA, ← mul_sub, norm_mul, norm_div, norm_pow]
  have hn2 : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le]
  rw [hn2]
  have hπ := Real.pi_pos
  calc ‖τ₀‖ ^ (j + 1) / (2 * π) * ‖_‖
      ≤ ‖τ₀‖ ^ (j + 1) / (2 * π) * (K * ‖2 * n * τ₀‖⁻¹ ^ (3 / 2 : ℝ) * ‖cexp (2 * n * τ₀)‖) := by
        gcongr
    _ = _ := by ring

end MockTheta.N77
