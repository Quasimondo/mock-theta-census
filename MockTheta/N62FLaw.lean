module

public import MockTheta.N62FExact
public import MockTheta.N62FConv
import Mathlib.Tactic

/-!
# v19 Theorem 8 at one point `x`: the four laws from the four main terms

Notation of `N62FExact.lean`, `N62FConv.lean`; `t = −2πix`, `q^{1/2} = e(x/2)`. If, at one `x`
with `Im x > 0`, the four state integrals are their main terms up to factors `1 + eⱼ`:
`I(−1/(2b)) = M_g(1 + e₁)`, `I(b − 1/(2b)) = e^{2πi/3}M_g(1 + e₂)`, `I(1/(2b)) = M_d(1 + e₃)`,
`I(b + 1/(2b)) = e^{−2πi/3}M_d(1 + e₄)`, then (`n62_f_law_at`)

* `ψ₁* = P·J(1/(2b)) + A·t^{−1/2}·[e^{5πi/12}e^{−S̄/t}·W(p)·g₁ + e^{−5πi/12}e^{−S/t}·p·W₃(p)·g₃]`,
* `ψ₀* = q^{1/2}P·J(b + 1/(2b)) − A·t^{−1/2}·[e^{iπ/12}e^{−S̄/t}·W(p)·h₂ +
  e^{−iπ/12}e^{−S/t}·p·W₃(p)·h₄]`,
* `f₁* = 2P·J(1/(2b)) − 2A·t^{−1/2}·[e^{5πi/12}e^{−S̄/t}·F_a(p)·g₁ +
  e^{−5πi/12}e^{−S/t}·F_b(p)·g₃]`,
* `f₀* = 2q^{1/2}P·J(b + 1/(2b)) + 2A·t^{−1/2}·[e^{iπ/12}e^{−S̄/t}·F_a(p)·h₂ +
  e^{−iπ/12}e^{−S/t}·F_b(p)·h₄]`,

with `gⱼ = (1 + eⱼ)·e^{t/6}`, `hⱼ = (1 + eⱼ)·e^{t/6}·q^{1/2}`.
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.N21

lemma n62_f_e1 : cexp (2 * π * I / 3) * cexp (5 * π * I / 12) = -cexp (π * I / 12) := by
  rw [← Complex.exp_add, show 2 * π * I / 3 + 5 * π * I / 12 = π * I + π * I / 12 by ring,
    Complex.exp_add, exp_pi_mul_I]; ring

lemma n62_f_e2 : cexp (-(2 * π * I / 3)) * cexp (-(5 * π * I / 12)) = -cexp (-(π * I / 12)) := by
  rw [← Complex.exp_add,
    show -(2 * π * I / 3) + -(5 * π * I / 12) = -(π * I) + -(π * I / 12) by ring,
    Complex.exp_add, Complex.exp_neg (π * I), exp_pi_mul_I]; ring

/-- **The four laws at one point.** -/
theorem n62_f_law_at {x : ℂ} {δ : ℝ} (hxi : 0 < x.im) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b x)) {e₁ e₂ e₃ e₄ : ℂ}
    (h1 : n21_I x δ (-1 / (2 * z9_b x)) = n62_gM6 x * (1 + e₁))
    (h2 : n21_I x δ (z9_b x - 1 / (2 * z9_b x)) = cexp (2 * π * I / 3) * n62_gM6 x * (1 + e₂))
    (h3 : n21_I x δ (1 / (2 * z9_b x)) = n62_dM6 x * (1 + e₃))
    (h4 : n21_I x δ (z9_b x + 1 / (2 * z9_b x)) =
      cexp (-(2 * π * I / 3)) * n62_dM6 x * (1 + e₄)) :
    let t : ℂ := -2 * π * I * x
    let p := n21_p x
    let E := cexp (t / 6)
    n21_F (qOf x) (-1) = n21_P x * n21_J x δ (1 / (2 * z9_b x)) +
      n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (5 * π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_W p 1 *
            ((1 + e₁) * E) +
          cexp (-(5 * π * I / 12)) * cexp (-n62_S / t) * (p * n21_W p (p ^ 2)) *
            ((1 + e₃) * E)) ∧
    qOf x * n21_F (qOf x) (-qOf x) =
      qOf (x / 2) * n21_P x * n21_J x δ (z9_b x + 1 / (2 * z9_b x)) -
      n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_W p 1 *
            ((1 + e₂) * E * qOf (x / 2)) +
          cexp (-(π * I / 12)) * cexp (-n62_S / t) * (p * n21_W p (p ^ 2)) *
            ((1 + e₄) * E * qOf (x / 2))) ∧
    n21_Fc (qOf x) (-1) = 2 * (n21_P x * n21_J x δ (1 / (2 * z9_b x))) -
      2 * n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (5 * π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_Fa p *
            ((1 + e₁) * E) +
          cexp (-(5 * π * I / 12)) * cexp (-n62_S / t) * n21_Fb p * ((1 + e₃) * E)) ∧
    n21_Fc (qOf x) (-(qOf x)⁻¹) =
      2 * (qOf (x / 2) * n21_P x * n21_J x δ (z9_b x + 1 / (2 * z9_b x))) +
      2 * n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_Fa p *
            ((1 + e₂) * E * qOf (x / 2)) +
          cexp (-(π * I / 12)) * cexp (-n62_S / t) * n21_Fb p *
            ((1 + e₄) * E * qOf (x / 2))) := by
  intro t p E
  obtain ⟨X1, X2, X3, X4⟩ := n62_f_exact hxi hδ hδ'
  have hd := n62_f_P_dM6 hxi
  have hg := n62_f_P_gM6 hxi
  have f1 := n62_f_e1
  have f2 := n62_f_e2
  rw [X1, X2, X3, X4, h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-(1 + e₁) * n21_W (n21_p x) 1) * hg +
      ((1 + e₃) * (n21_p x * n21_W (n21_p x) (n21_p x ^ 2))) * hd
  · linear_combination (-(qOf (x / 2)) * cexp (2 * π * I / 3) * (1 + e₂) *
      n21_W (n21_p x) 1) * hg +
      (qOf (x / 2) * cexp (-(2 * π * I / 3)) * (1 + e₄) *
        (n21_p x * n21_W (n21_p x) (n21_p x ^ 2))) * hd +
      (n62_A * t ^ (-(1 / 2) : ℂ) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_W p 1 *
        ((1 + e₂) * E * qOf (x / 2))) * f1 +
      (n62_A * t ^ (-(1 / 2) : ℂ) * cexp (-n62_S / t) * (p * n21_W p (p ^ 2)) *
        ((1 + e₄) * E * qOf (x / 2))) * f2
  · linear_combination (2 * (1 + e₁) * n21_Fa (n21_p x)) * hg +
      (-2 * (1 + e₃) * n21_Fb (n21_p x)) * hd
  · linear_combination (2 * qOf (x / 2) * cexp (2 * π * I / 3) * (1 + e₂) *
      n21_Fa (n21_p x)) * hg +
      (-2 * qOf (x / 2) * cexp (-(2 * π * I / 3)) * (1 + e₄) * n21_Fb (n21_p x)) * hd +
      (-2 * (n62_A * t ^ (-(1 / 2) : ℂ) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_Fa p *
        ((1 + e₂) * E * qOf (x / 2)))) * f1 +
      (-2 * (n62_A * t ^ (-(1 / 2) : ℂ) * cexp (-n62_S / t) * n21_Fb p *
        ((1 + e₄) * E * qOf (x / 2)))) * f2

end MockTheta.N62
