module

public import MockTheta.N45Kernel
public import QSeries.Analytic.LogisticLine
import Mathlib.Tactic

/-!
# v262 Lemma P356: the value of the endpoint integral `A_a`

With `γ = log 2/(2π)` (`N45.n45_gamma`), `ℓ = e^{−iπ/4}ℝ` (oriented from the upper left to the
lower right, `s = r·e^{−iπ/4}`), `σ(s) = e^s/(1 + e^s)` (`N45.n45_sigma`) and `−1 + γ < a < γ`:
`A_a = ∫_ℓ e^{(a − iγ)s}σ(s) ds = π/sin(π(1 + a − iγ)) = −π/sin(π(a − iγ))`, absolutely
convergent. The integrand is `e^{μs}/(1 + e^s)` with `μ = 1 + a − iγ`, and
`QSeries.Analytic.integral_logistic_line` applies: `Re(μe^{−iπ/4}) = (1 + a − γ)/√2 > 0` and
`Re((μ − 1)e^{−iπ/4}) = (a − γ)/√2 < 0`. (The proof moves `ℓ` by `2πi` across the pole `iπ`
instead of the text's analytic continuation in `μ`.) The identities and the bounds of the
integrand are `N45.n45_lemmaP356`.
-/

@[expose] public section

open Complex MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N50

open MockTheta.N45 QSeries.Analytic

lemma n50_line_re (z : ℂ) :
    (z * cexp (-(π / 4 * I))).re = (z.re + z.im) * (√2 / 2) := by
  rw [show -((π : ℂ) / 4 * I) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  simp [Complex.mul_re]; ring

lemma n50_P356_integrand (a : ℝ) (s : ℂ) :
    cexp ((a - n45_gamma * I) * s) * n45_sigma s =
      logisticKer (1 + a - n45_gamma * I) s := by
  unfold n45_sigma logisticKer
  rw [show (1 + a - n45_gamma * I) * s = s + (a - n45_gamma * I) * s by ring, Complex.exp_add]
  ring

/-- `A_a = ∫_ℓ e^{(a − iγ)s}σ(s) ds` converges absolutely and equals `π/sin(π(1 + a − iγ))`. -/
theorem n50_P356_value {a : ℝ} (h0 : -1 + n45_gamma < a) (h1 : a < n45_gamma) :
    Integrable (fun r : ℝ ↦ cexp ((a - n45_gamma * I) * (r * cexp (-(π / 4 * I)))) *
        n45_sigma (r * cexp (-(π / 4 * I))) * cexp (-(π / 4 * I))) ∧
      ∫ r : ℝ, cexp ((a - n45_gamma * I) * (r * cexp (-(π / 4 * I)))) *
          n45_sigma (r * cexp (-(π / 4 * I))) * cexp (-(π / 4 * I)) =
        π / Complex.sin (π * (1 + a - n45_gamma * I)) := by
  have hs2 : 0 < √2 := by positivity
  have he : 0 < (cexp (-(π / 4 * I))).re := by
    have := n50_line_re 1; simp only [one_mul] at this; rw [this]; simp
  have hμ1 : 0 < ((1 + a - n45_gamma * I) * cexp (-(π / 4 * I))).re := by
    rw [n50_line_re]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
      Complex.one_im, Complex.ofReal_im, Complex.mul_im]
    exact mul_pos (by linarith) (by positivity)
  have hμ2 : (((1 + a - n45_gamma * I) - 1) * cexp (-(π / 4 * I))).re < 0 := by
    rw [n50_line_re]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
      Complex.one_im, Complex.ofReal_im, Complex.mul_im]
    exact mul_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨hi, hv⟩ := integral_logistic_line he hμ1 hμ2
  simp only [n50_P356_integrand]
  exact ⟨hi, hv⟩

/-- [formalises: v262 Lemma P356]

With `γ = log 2/(2π)`, `ℓ = e^{−iπ/4}ℝ`, `σ(s) = e^s/(1 + e^s)` and `−1 + γ < a < γ`: (i) `A_a`
converges absolutely and `A_a = π/sin(π(1 + a − iγ)) = −π/sin(π(a − iγ))`; (ii) for
`a ≤ a₁ < γ`, `η = (γ − a₁)/√2`: `|e^{(a − iγ)s}σ(s)| ≤ 1.075·e^{−η|s|}` on the right half of
`ℓ`, and for `0 ≤ a`: `≤ 1.075·e^{−|s|/(2√2)}` on the left half; (iii)
`2√2·sin(π(a − iγ)) = 3·sin πa − i·cos πa` and `i·e^{−πia}/(2√2·sin(π(a − iγ))) = 1/(1 − 2z)`.

Scope: `A_a = ∫ e^{(a − iγ)s}σ(s)·e^{−iπ/4} dr` at `s = r·e^{−iπ/4}`, `r ∈ ℝ` increasing (the
orientation of the text); in (ii) `r ≥ 0` (right half) or `r ≤ 0` (left half), `|s| = |r|`, and
(ii), (iii) hold for every real `a` with the stated side conditions. -/
theorem n50_lemmaP356 {a : ℝ} (h0 : -1 + n45_gamma < a) (h1 : a < n45_gamma) :
    (Integrable (fun r : ℝ ↦ cexp ((a - n45_gamma * I) * (r * cexp (-(π / 4 * I)))) *
        n45_sigma (r * cexp (-(π / 4 * I))) * cexp (-(π / 4 * I))) ∧
      (∫ r : ℝ, cexp ((a - n45_gamma * I) * (r * cexp (-(π / 4 * I)))) *
          n45_sigma (r * cexp (-(π / 4 * I))) * cexp (-(π / 4 * I)) =
        π / Complex.sin (π * (1 + a - n45_gamma * I))) ∧
      π / Complex.sin (π * (1 + a - n45_gamma * I)) =
        -(π / Complex.sin (π * (a - n45_gamma * I)))) ∧
    2 * (√2 : ℝ) * Complex.sin (π * (a - n45_gamma * I)) =
      3 * Complex.sin (π * a) - I * Complex.cos (π * a) ∧
    I * cexp (-(π * a * I)) / (2 * (√2 : ℝ) * Complex.sin (π * (a - n45_gamma * I))) =
      1 / (1 - 2 * cexp (2 * π * a * I)) ∧
    (∀ a₁ : ℝ, a ≤ a₁ → a₁ < n45_gamma → ∀ r : ℝ, 0 ≤ r →
      ‖cexp ((a - n45_gamma * I) * (r * cexp (-(π / 4 * I)))) *
        n45_sigma (r * cexp (-(π / 4 * I)))‖ ≤
        1.075 * Real.exp (-((n45_gamma - a₁) / √2 * |r|))) ∧
    (0 ≤ a → ∀ r : ℝ, r ≤ 0 →
      ‖cexp ((a - n45_gamma * I) * (r * cexp (-(π / 4 * I)))) *
        n45_sigma (r * cexp (-(π / 4 * I)))‖ ≤ 1.075 * Real.exp (-(|r| / (2 * √2)))) := by
  obtain ⟨hi, hv⟩ := n50_P356_value h0 h1
  refine ⟨⟨hi, hv, ?_⟩, n45_lemmaP356 a⟩
  rw [show (π : ℂ) * (1 + a - n45_gamma * I) = π * (a - n45_gamma * I) + π by ring,
    Complex.sin_add_pi, div_neg]

end MockTheta.N50
