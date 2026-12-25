module

public import MockTheta.N67CCoef
public import MockTheta.N66GThm1
public import MockTheta.N66EThm8
import Mathlib.Tactic

/-!
# v14 Theorem 1, v15 Theorem 2, v16 Theorem 3, v17 Theorems 4 and 5, v19 Theorem 8 with the
# coefficients of `Φ` of v13

The existing formalisations (`N66.n66_thm1`, `N66.n66_thm2`, `N62.n62_s_thm3`, `N66.n66_thm4`,
`N66.n66_thm5`, `N66.n66_thm8`) use `ãₖ = Σ_{n≥0} (−1)ⁿ[tᵏ]τₙ` (`n62_s_a`, `n62_s_a0`). By
`n67_c_a_eq`, `n67_c_a0_eq` (`MockTheta.N67CCoef`) these are the coefficients `n67_c_phi`,
`n67_c_phi0` of `Φ` given by the closed formula of v13 §1, so the theorems hold as stated in the
text, with the coefficients of `Φ`. Each theorem below is the existing one rewritten.
-/

@[expose] public section

open Complex Set Filter Topology Metric MockTheta.Z9 QSeries.Modular QSeries.Borel
open scoped Real Nat

noncomputable section

namespace MockTheta.N67

open MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N43 MockTheta.N62 MockTheta.N66

lemma n67_c_ha : n62_s_a = n67_c_phi := funext n67_c_a_eq

lemma n67_c_ha0 : n62_s_a0 = n67_c_phi0 := funext n67_c_a0_eq

/-- **v14 Theorem 1** with the coefficients of `Φ` (v13 §1): for every `ε > 0` and `K ≥ 0` there
are `C`, `x₀ > 0` with `|P·J(1/(2b)) − Σ_{k<K} aₖtᵏ| ≤ C|t|ᴷ` and
`|P·q^{1/2}·J(b + 1/(2b)) − Σ_{k<K} a⁰ₖtᵏ| ≤ C|t|ᴷ` for `0 < |x| ≤ x₀`, `|arg x| ≤ 90° − ε`.

Scope: the sector `−180° + ε ≤ arg t ≤ −ε` contains the text's `−90° + ε ≤ arg t ≤ −θ₀ − ε`;
`δ = 10°`, `J = n29_FJ (π/18) x`, `aₖ`, `a⁰ₖ` are v13's closed formula (`n67_c_phi`,
`n67_c_phi0`). The proof is not the text's (window and concavity) but `N66.n66_thm1` (v15–v17)
and `n67_c_a_eq`; the Corollary of v14 is not restated.
[formalises: v14 Theorem 1] -/
theorem n67_c_thm1 {ε : ℝ} (hε : 0 < ε) (K : ℕ) : ∃ C x₀ : ℝ, 0 ≤ C ∧ 0 < x₀ ∧ ∀ x : ℂ,
    x ≠ 0 → ‖x‖ ≤ x₀ → |arg x| ≤ π / 2 - ε →
    ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n67_c_phi k * n62_s_t x ^ k‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
    ‖n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n67_c_phi0 k * n62_s_t x ^ k‖ ≤ C * ‖n62_s_t x‖ ^ K := by
  rw [← n67_c_ha, ← n67_c_ha0]; exact N66.n66_thm1 hε K

/-- **v15 Theorem 2** on `Re x > 0` with the coefficients of `Φ` (v13 §1): for every `K` there is
`C` with `|P·J − Σ_{k<K} aₖtᵏ| ≤ C·|t|ᴷ` on `n66_S`, for `ψ₁*` and `ψ₀*`.

Scope: `n66_S` is `0 < |x| ≤ 1/(200π)`, `Re x > 0`, `Re(1/x) > ½` (`−180° < arg t < 0°`), which
also covers the excluded wedge `|arg t + 90°| < ε`; `δ = 10°`, `J = n29_FJ (π/18) x`, `aₖ` are
v13's (`n67_c_phi`, `n67_c_phi0`). Not formalised: the part `Re x ≤ 0` of the text's sector
`−210° ≤ arg t ≤ 10°`. A corollary of `N66.n66_thm2` and `n67_c_a_eq`.
[formalises: v15 Theorem 2 (for Re x > 0)] -/
theorem n67_c_thm2 (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n66_S,
    ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n67_c_phi k * n62_s_t x ^ k‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
    ‖n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n67_c_phi0 k * n62_s_t x ^ k‖ ≤ C * ‖n62_s_t x‖ ^ K := by
  rw [← n67_c_ha, ← n67_c_ha0]; exact N66.n66_thm2 K

/-- **v16 Theorem 3** with the coefficients of `Φ` (v13 §1): for every `K` there is `C` with
`|P·J − Σ_{k<K} aₖtᵏ| ≤ C·|t|ᴷ` for `−150° ≤ arg t ≤ −30°` (`|arg x| ≤ 60°`), `|t| ≤ 0.01`,
both versions.

Scope: `0 < |x| ≤ 1/(200π)` (`t₀ = 0.01`), `|arg x| ≤ 60°`, `δ = 10°`, `J = n29_FJ (π/18) x`,
`Φ_b` Faddeev's integral; `aₖ` are v13's (`n67_c_phi`, `n67_c_phi0`). A corollary of
`N62.n62_s_thm3` and `n67_c_a_eq`.
[formalises: v16 Theorem 3] -/
theorem n67_c_thm3 (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n62_s_cone,
    ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n67_c_phi k * n62_s_t x ^ k‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
    ‖n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n67_c_phi0 k * n62_s_t x ^ k‖ ≤ C * ‖n62_s_t x‖ ^ K := by
  rw [← n67_c_ha, ← n67_c_ha0]; exact N62.n62_s_thm3 K

/-- **v17 Theorem 4** on `Re x > 0`: there is `A` with `|P·J − Σ_{k<K} aₖtᵏ| ≤ A·K!·(240|t|)ᴷ`
for all `x ∈ n66_S` and `K ≥ 0`, for `ψ₁*` and `ψ₀*`, with the coefficients `aₖ` of `Φ` (v13 §1);
moreover `aₖ = Σ_{n≥0} (−1)ⁿ[tᵏ]τₙ` (and `a⁰ₖ = Σ (−1)ⁿ[tᵏ]τ⁰ₙ`).

Scope: `n66_S` is `0 < |x| ≤ 1/(200π)`, `Re x > 0`, `Re(1/x) > ½` (`−180° < arg t < 0°`) instead
of `−210° ≤ arg t ≤ 10°`; `δ = 10°`, `J = n29_FJ (π/18) x`. The last claim is proved directly
(`n67_c_a_eq`, the termwise identity of v13 §1), not by uniqueness of asymptotic expansions.
Not formalised: the directions with `Re x ≤ 0`.
[formalises: v17 Theorem 4 (for Re x > 0)] -/
theorem n67_c_thm4 : (∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ n66_S, ∀ K : ℕ,
    ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n67_c_phi k * n62_s_t x ^ k‖ ≤
      A * K ! * (240 * ‖n62_s_t x‖) ^ K ∧
    ‖n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n67_c_phi0 k * n62_s_t x ^ k‖ ≤
      A * K ! * (240 * ‖n62_s_t x‖) ^ K) ∧
    ∀ k : ℕ, n67_c_phi k = n62_s_a k ∧ n67_c_phi0 k = n62_s_a0 k := by
  refine ⟨?_, fun k ↦ ⟨(n67_c_a_eq k).symm, (n67_c_a0_eq k).symm⟩⟩
  rw [← n67_c_ha, ← n67_c_ha0]; exact N66.n66_thm4

/-- **v17 Theorem 5 in the direction `θ₀ = −90°`** with the coefficients of `Φ` (v13 §1): the
statement of `N66.n66_thm5` with `B(ξ) = Σ aₖξᵏ/k!`, `B⁰(ξ) = Σ a⁰ₖξᵏ/k!` the Borel transforms
of `Φ`, `Φ⁰`; `P·J = 𝒮_{−90°}[Φ]` and `P·q^{1/2}·J(b + 1/(2b)) = 𝒮_{−90°}[Φ⁰]` on
`Re(1/(2πx)) > 100`.

Scope: one direction `θ₀ = −90°`, `R = 1/100`, `δ = 10°`, `J = n29_FJ (π/18) x`; `aₖ` are v13's
(`n67_c_phi`, `n67_c_phi0`). Not formalised: the directions `θ₀ ∈ [−120°, −80°] \ {−90°}` and
(i) on the sector `Σ₀`, which need Theorem 4 for `Re x ≤ 0`.
[formalises: v17 Theorem 5 (θ₀ = −90°)] -/
theorem n67_c_thm5 : ∃ B B0 : ℂ → ℂ,
    DifferentiableOn ℂ B {ξ : ℂ | cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * ξ ∈ borelStrip 240⁻¹} ∧
    DifferentiableOn ℂ B0 {ξ : ℂ | cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * ξ ∈ borelStrip 240⁻¹} ∧
    (∀ ξ ∈ ball (0 : ℂ) 240⁻¹, HasSum (fun k ↦ n67_c_phi k * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
    (∀ ξ ∈ ball (0 : ℂ) 240⁻¹, HasSum (fun k ↦ n67_c_phi0 k * ξ ^ k / (k ! : ℂ)) (B0 ξ)) ∧
    (∀ σ' > (240 : ℝ), ∃ K : ℝ, ∀ ξ : ℂ,
      cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * ξ ∈ borelStrip σ'⁻¹ →
        ‖B ξ‖ ≤ K * Real.exp (‖ξ‖ / (1 / 100)) ∧ ‖B0 ξ‖ ≤ K * Real.exp (‖ξ‖ / (1 / 100))) ∧
    ∀ x : ℂ, (2 * π * x : ℂ) ∈ borelDisc (1 / 100) →
      n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) = borelSum (-(π / 2)) B (n62_s_t x) ∧
      n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) =
        borelSum (-(π / 2)) B0 (n62_s_t x) := by
  rw [← n67_c_ha, ← n67_c_ha0]; exact N66.n66_thm5

/-- **v19 Theorem 8** with the Borel sum of `Φ` with the coefficients of v13 §1: the statement of
`N66.n66_thm8` with `B(ξ) = Σ aₖξᵏ/k!`, `B⁰(ξ) = Σ a⁰ₖξᵏ/k!` (`aₖ = n67_c_phi k`,
`a⁰ₖ = n67_c_phi0 k`), `𝒮[Φ] = borelSum (−π/2) B`.

Scope: `Im x > 0`, `0 < arg x ≤ 10°`, `O(t)` written `C·|x|`, `e^{t/6}` and `q^{1/2}` kept exact,
as in `N66.n66_thm8`; the Borel direction is `θ₀ = −90°`. A corollary of `N66.n66_thm8` and
`n67_c_a_eq`.
[formalises: v19 Theorem 8] -/
theorem n67_c_thm8 : ∃ B B0 : ℂ → ℂ,
    DifferentiableOn ℂ B {ξ : ℂ | cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * ξ ∈ borelStrip 240⁻¹} ∧
    DifferentiableOn ℂ B0 {ξ : ℂ | cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * ξ ∈ borelStrip 240⁻¹} ∧
    (∀ ξ ∈ ball (0 : ℂ) 240⁻¹, HasSum (fun k ↦ n67_c_phi k * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
    (∀ ξ ∈ ball (0 : ℂ) 240⁻¹, HasSum (fun k ↦ n67_c_phi0 k * ξ ^ k / (k ! : ℂ)) (B0 ξ)) ∧
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, ‖x‖ ≤ x₁ → 0 < arg x → arg x ≤ π / 18 →
    ∃ e₁ e₂ e₃ e₄ : ℂ, ‖e₁‖ ≤ C * ‖x‖ ∧ ‖e₂‖ ≤ C * ‖x‖ ∧ ‖e₃‖ ≤ C * ‖x‖ ∧ ‖e₄‖ ≤ C * ‖x‖ ∧
    let t : ℂ := -2 * π * I * x
    let p := n21_p x
    let E := cexp (t / 6)
    n21_F (qOf x) (-1) = borelSum (-(π / 2)) B t +
      n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (5 * π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_W p 1 *
            ((1 + e₁) * E) +
          cexp (-(5 * π * I / 12)) * cexp (-n62_S / t) * (p * n21_W p (p ^ 2)) *
            ((1 + e₃) * E)) ∧
    qOf x * n21_F (qOf x) (-qOf x) = borelSum (-(π / 2)) B0 t -
      n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_W p 1 *
            ((1 + e₂) * E * qOf (x / 2)) +
          cexp (-(π * I / 12)) * cexp (-n62_S / t) * (p * n21_W p (p ^ 2)) *
            ((1 + e₄) * E * qOf (x / 2))) ∧
    n21_Fc (qOf x) (-1) = 2 * borelSum (-(π / 2)) B t -
      2 * n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (5 * π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_Fa p *
            ((1 + e₁) * E) +
          cexp (-(5 * π * I / 12)) * cexp (-n62_S / t) * n21_Fb p * ((1 + e₃) * E)) ∧
    n21_Fc (qOf x) (-(qOf x)⁻¹) = 2 * borelSum (-(π / 2)) B0 t +
      2 * n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_Fa p *
            ((1 + e₂) * E * qOf (x / 2)) +
          cexp (-(π * I / 12)) * cexp (-n62_S / t) * n21_Fb p *
            ((1 + e₄) * E * qOf (x / 2))) := by
  rw [← n67_c_ha, ← n67_c_ha0]; exact N66.n66_thm8

end MockTheta.N67
