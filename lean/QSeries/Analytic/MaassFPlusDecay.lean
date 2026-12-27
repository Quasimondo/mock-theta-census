module

public import QSeries.Analytic.MaassPeriod
import Mathlib.Tactic

/-!
# Exponential decay of the holomorphic parts of a vector of Maass forms

For K-Bessel data `D` (`|λ| ≥ δ > 0` where `c_λ ≠ 0`), the holomorphic functions
`F⁺_k(z) = Σ_{λ>0} λ^ν c_λ e^{2πiλz}` and `F⁻_k(z) = −Σ_{λ<0} |λ|^ν c_λ e^{2πiλz}` decay like
`e^{−2πδ|Im z|}` for `|Im z| ≥ 1`, with the sign of `Im z` positive resp. negative
(`norm_maassFPlus_le_exp`, `norm_maassFMinus_le_exp`).
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Set Filter Topology
open scoped Real

variable {ι J : Type*} [Fintype ι] [Countable J]

/-- `|F⁺_k(z)| ≤ C e^{−2πδ Im z}` for `Im z ≥ 1`. -/
theorem norm_maassFPlus_le_exp (D : ι → MaassCoeffs J) (s : ℂ) (k : ι) :
    ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im →
      ‖maassFPlus D s k z‖ ≤ C * Real.exp (-(2 * π * (D k).δ * z.im)) := by
  set a : J → ℝ := fun j ↦
    ‖(D k).c j‖ * |(D k).lam j| ^ (s.re - 1 / 2) * Real.exp (-(2 * π * |(D k).lam j|))
  have ha : Summable a := (D k).summable_mul_exp _ (by positivity)
  refine ⟨Real.exp (2 * π * (D k).δ) * ∑' j, a j, fun z hz ↦ ?_⟩
  have hb : ∀ j, ‖maassFPlusTerm D s k z j‖ ≤
      Real.exp (2 * π * (D k).δ) * Real.exp (-(2 * π * (D k).δ * z.im)) * a j := by
    intro j
    refine (norm_maassFPlusTerm_le D s k (le_refl z.im) j).trans ?_
    by_cases hc : (D k).c j = 0
    · simp [a, hc]
    have hl := (D k).hlam j hc
    have hδ := (D k).hδ
    simp only [a]
    have e : Real.exp (-(2 * π * z.im * |(D k).lam j|)) ≤
        Real.exp (2 * π * (D k).δ) * Real.exp (-(2 * π * (D k).δ * z.im)) *
          Real.exp (-(2 * π * |(D k).lam j|)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : 0 ≤ z.im - 1 := by linarith
      have h2 : (D k).δ * (z.im - 1) ≤ |(D k).lam j| * (z.im - 1) :=
        mul_le_mul_of_nonneg_right hl h1
      nlinarith [Real.pi_pos]
    calc ‖(D k).c j‖ * |(D k).lam j| ^ (s.re - 1 / 2) *
          Real.exp (-(2 * π * z.im * |(D k).lam j|))
        ≤ ‖(D k).c j‖ * |(D k).lam j| ^ (s.re - 1 / 2) *
          (Real.exp (2 * π * (D k).δ) * Real.exp (-(2 * π * (D k).δ * z.im)) *
            Real.exp (-(2 * π * |(D k).lam j|))) := by gcongr
      _ = _ := by ring
  have hs : Summable fun j ↦ Real.exp (2 * π * (D k).δ) *
      Real.exp (-(2 * π * (D k).δ * z.im)) * a j := ha.mul_left _
  calc ‖maassFPlus D s k z‖ ≤ ∑' j, ‖maassFPlusTerm D s k z j‖ :=
        norm_tsum_le_tsum_norm (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb)
    _ ≤ ∑' j, Real.exp (2 * π * (D k).δ) * Real.exp (-(2 * π * (D k).δ * z.im)) * a j :=
        (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb).tsum_le_tsum hb hs
    _ = _ := by rw [tsum_mul_left]; ring

/-- `|F⁻_k(z)| ≤ C e^{−2πδ|Im z|}` for `Im z ≤ −1`. -/
theorem norm_maassFMinus_le_exp (D : ι → MaassCoeffs J) (s : ℂ) (k : ι) :
    ∃ C : ℝ, ∀ z : ℂ, z.im ≤ -1 →
      ‖maassFMinus D s k z‖ ≤ C * Real.exp (-(2 * π * (D k).δ * |z.im|)) := by
  obtain ⟨C, hC⟩ := norm_maassFPlus_le_exp (fun k ↦ (D k).reflect) s k
  refine ⟨C, fun z hz ↦ ?_⟩
  rw [maassFMinus_eq, norm_neg, abs_of_neg (by linarith)]
  have := hC (-z) (by simp; linarith)
  simpa [MaassCoeffs.reflect] using this

end QSeries.Analytic
