module

public import MockTheta.LemmaP238
import Mathlib.Tactic

/-!
# v210: Lemma P241 (a), the bound of `Re(Φ/τ)` by `H`

For `τ = t(1 + iσ)`, `t > 0`, `σ` real: `t·Re(Φ/τ) = (Re Φ + σ·Im Φ)/(1 + σ²) ≤ H = (|Φ| + Re Φ)/2`.
Part (b) of the lemma and Lemma P240 are certified computations (ball arithmetic at grid points,
part C of `psi_star/v210/borel.py`) and are not formalised.
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.V210

/-- `Φ(u) = −u²/2 + Li₂(e^{iu})/2`. -/
def Phi (u : ℂ) : ℂ := -u ^ 2 / 2 + Li2 (cexp (I * u)) / 2

/-- `H(u) = (|Φ(u)| + Re Φ(u))/2`. -/
def Hf (u : ℂ) : ℝ := (‖Phi u‖ + (Phi u).re) / 2

lemma re_div_tau (Φ : ℂ) {t σ : ℝ} (ht : 0 < t) :
    t * (Φ / ((t : ℂ) * (1 + σ * I))).re = (Φ.re + σ * Φ.im) / (1 + σ ^ 2) := by
  have h1 : (1 : ℝ) + σ ^ 2 ≠ 0 := by positivity
  have ht' : t ≠ 0 := ht.ne'
  rw [div_re]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im, one_re, one_im, I_re, I_im,
    normSq_apply]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_add]
  rw [show t * t + t * σ * (t * σ) = t ^ 2 * (1 + σ ^ 2) by ring]
  field_simp

lemma H_bound (Φ : ℂ) (σ : ℝ) : (Φ.re + σ * Φ.im) / (1 + σ ^ 2) ≤ (‖Φ‖ + Φ.re) / 2 := by
  have h1 : (0 : ℝ) < 1 + σ ^ 2 := by positivity
  have hN : ‖Φ‖ = √(Φ.re ^ 2 + Φ.im ^ 2) := by
    rw [Complex.norm_def, normSq_apply]; congr 1; ring
  have key : |(σ ^ 2 - 1) * Φ.re - 2 * σ * Φ.im| ≤ (1 + σ ^ 2) * ‖Φ‖ := by
    rw [hN, show (1 + σ ^ 2) * √(Φ.re ^ 2 + Φ.im ^ 2) =
      √((1 + σ ^ 2) ^ 2 * (Φ.re ^ 2 + Φ.im ^ 2)) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq h1.le]]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (2 * σ * Φ.re + (σ ^ 2 - 1) * Φ.im)])
  rw [div_le_div_iff₀ h1 two_pos]
  nlinarith [neg_abs_le ((σ ^ 2 - 1) * Φ.re - 2 * σ * Φ.im)]

/-- **Lemma P241 (a)**: for every real `σ`, with `τ = t(1 + iσ)`, `t > 0`:
`t·Re(Φ(u)/τ) = (Re Φ + σ·Im Φ)/(1 + σ²) ≤ H(u)`.

Scope: the inequality holds for every complex value in place of `Φ(u)` (`H_bound`); here it is
stated for `Φ(u) = −u²/2 + Li₂(e^{iu})/2` with `Li₂` the series `Σ z^m/m²` (`Li2`, convergent for
`|e^{iu}| ≤ 1`, that is `Im u ≥ 0`, which is where the addendum uses it), for every `u ∈ ℂ`.

[formalises: v210 Lemma P241 (a)] -/
theorem lemmaP241_a (u : ℂ) {t σ : ℝ} (ht : 0 < t) :
    t * (Phi u / ((t : ℂ) * (1 + σ * I))).re = ((Phi u).re + σ * (Phi u).im) / (1 + σ ^ 2) ∧
      ((Phi u).re + σ * (Phi u).im) / (1 + σ ^ 2) ≤ Hf u :=
  ⟨re_div_tau _ ht, H_bound _ σ⟩

end MockTheta.V210
