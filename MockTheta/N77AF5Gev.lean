module

public import MockTheta.N77AF5Patch
import Mathlib.Tactic

/-!
# v290 Lemma P413 (1) for a generic phase: the factor `e^{τ/8}`

`n77_af5_patch`: under the hypotheses of `n77_af5_main` (a good phase `E` with a critical point
`x₀`, a descent patch `(θ, [φ₁, φ₂])` with `Re(e^{−iφ}𝔣(λe^{iθ})) ≥ κmin(λ², |λ|)`), there are
coefficients `γ_j` and `C, A` with
`|c₀(τ)·∫_{x₀+e^{iθ}ℝ}…/e^{E(x₀)/τ} − Σ_{j<J}γ_jτ^j| ≤ C·A^J·J!·|τ|^J` for `τ = ρe^{iφ}`,
`0 < ρ ≤ 1/2`, `φ ∈ [φ₁, φ₂]`, `J ≥ 1` (`c₀ = (2πτ)^{−1/2}e^{τ/8}`, `n77_af2_c0`): the Cauchy
product of `e^{τ/8}` with the expansion of `n77_af5_main` (`QSeries.Analytic.gevrey_exp_mul`,
coefficient bounds from `QSeries.Analytic.gevrey_coeff_le`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N76

/-- **Uniform Gevrey-1 bounds on a patch, with `c₀ = (2πτ)^{−1/2}e^{τ/8}`.** -/
theorem n77_af5_patch {E : ℂ → ℂ} (hE : n77_af2_Good E) {x₀ : ℝ}
    (hx : ∀ k : ℤ, π / 3 ≤ |x₀ - 2 * π * k|) (hx0 : 0 < x₀) (hx1 : x₀ < 2 * π)
    (hd : HasDerivAt E 0 (x₀ : ℂ)) {θ φ₁ φ₂ κ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π)
    (h12 : φ₁ ≤ φ₂) (hr1 : -(π / 2) < φ₁) (hr2 : φ₂ < 3 * π / 2)
    (hc : ∀ φ ∈ Icc φ₁ φ₂, 0 < Real.cos (φ - θ)) (h2 : ∀ φ ∈ Icc φ₁ φ₂, |2 * θ - φ| < π / 2)
    (hκ : 0 < κ)
    (hh : ∀ φ ∈ Icc φ₁ φ₂, ∀ l : ℝ, κ * min (l ^ 2) |l| ≤
      (cexp (-(φ * I)) * n77_af5_g E x₀ (l * cexp (θ * I))).re) :
    ∃ (γ : ℕ → ℂ) (C A : ℝ), ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → φ ∈ Icc φ₁ φ₂ →
      ∀ J : ℕ, 1 ≤ J →
        ‖n77_af2_c0 (ρ * cexp (φ * I)) * n77_af2_LI E x₀ θ (ρ * cexp (φ * I)) /
            cexp (E x₀ / (ρ * cexp (φ * I))) -
            ∑ j ∈ Finset.range J, γ j * (ρ * cexp (φ * I)) ^ j‖ ≤
          C * A ^ J * J.factorial * ρ ^ J := by
  obtain ⟨γt, A1, B1, hA1, hB1, hmain⟩ :=
    n77_af5_main hE hx hx0 hx1 hd hθ0 hθ1 h12 hr1 hr2 hc h2 hκ hh
  set A := A1 + A1 * B1 + ‖γt 0‖ with hA
  have hA0 : 0 ≤ A := by positivity
  have hall : ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → φ ∈ Icc φ₁ φ₂ → ∀ K : ℕ,
      ‖n77_af5_f E x₀ θ (ρ * cexp (φ * I)) -
          ∑ j ∈ Finset.range K, γt j * (ρ * cexp (φ * I)) ^ j‖ ≤
        A * K.factorial * (B1 * ‖(ρ * cexp (φ * I) : ℂ)‖) ^ K := by
    intro ρ φ hρ hρ2 hφ K
    have hn : ‖(ρ * cexp (φ * I) : ℂ)‖ = ρ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hρ.le]
    rw [hn]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have h1 := hmain ρ φ hρ hρ2 hφ 1 le_rfl
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
        Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at h1
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.factorial_zero,
        Nat.cast_one, mul_one, pow_zero]
      have h3 := norm_le_norm_add_norm_sub' (n77_af5_f E x₀ θ (ρ * cexp (φ * I))) (γt 0)
      have h4 : A1 * (B1 * ρ) ≤ A1 * B1 := by
        rw [← mul_assoc]; exact mul_le_of_le_one_right (by positivity) (by linarith)
      rw [hA]
      have := norm_sub_rev (n77_af5_f E x₀ θ (ρ * cexp (φ * I))) (γt 0)
      linarith
    · have h1 := hmain ρ φ hρ hρ2 hφ K hK
      refine h1.trans ?_
      gcongr
      rw [hA]; nlinarith [norm_nonneg (γt 0), mul_nonneg hA1 hB1.le]
  have hcoef : ∀ k, ‖γt k‖ ≤ 2 * A * k.factorial * B1 ^ k := by
    intro k
    refine QSeries.Analytic.gevrey_coeff_le hA0 hB1 (r₀ := 1 / 2) (by norm_num) (fun r hr hr2 ↦
      ⟨r * cexp (φ₁ * I), n77_af5_f E x₀ θ (r * cexp (φ₁ * I)), ?_, fun K ↦ ?_⟩) k
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
    · exact hall r φ₁ hr hr2 ⟨le_rfl, h12⟩ K
  refine ⟨QSeries.Analytic.gevreyExpMul (1 / 8) γt, Real.exp (1 / 16) * (A + 2 * A),
    2 * max B1 (1 / 8), fun ρ φ hρ hρ2 hφ J hJ ↦ ?_⟩
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  have hn : ‖τ‖ = ρ := by
    rw [hτ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
  have hb := QSeries.Analytic.gevrey_exp_mul (β := 1 / 8) (t := τ)
    (f := n77_af5_f E x₀ θ τ) hA0 (by positivity : (0 : ℝ) ≤ 2 * A) hB1.le
    (hall ρ φ hρ hρ2 hφ) hcoef J
  have e : n77_af2_c0 τ * n77_af2_LI E x₀ θ τ / cexp (E x₀ / τ) =
      cexp (1 / 8 * τ) * n77_af5_f E x₀ θ τ := by
    rw [n77_af2_c0, n77_af5_f, show (1 / 8 : ℂ) * τ = τ / 8 by ring]
    ring
  rw [e]
  refine hb.trans ?_
  have h8 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
  rw [h8, hn]
  have hexp : Real.exp (1 / 8 * ρ) ≤ Real.exp (1 / 16) := Real.exp_le_exp.2 (by linarith)
  calc Real.exp (1 / 8 * ρ) * (A + 2 * A) * J.factorial * (2 * max B1 (1 / 8) * ρ) ^ J
      ≤ Real.exp (1 / 16) * (A + 2 * A) * J.factorial * (2 * max B1 (1 / 8) * ρ) ^ J := by
        gcongr
    _ = _ := by rw [mul_pow]; ring

end MockTheta.N77
