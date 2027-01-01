module

public import MockTheta.N45T289
import Mathlib.Tactic

/-!
# v259 Corollary 123: the four fifth-order functions through `J` and the base values

Theorem Z of v18 at `a = 0` and `a = x` (`N21.n21_Z_special`, where `T = p`) together with the
four base values of v259 Theorem 289 (`N45.n45_theorem289`): `ψ₁`, `f₁` and `ψ₀`, `f₀` are the
kernel integral `J(0)`, resp. `J(b)`, plus `I(0)`, resp. `I(b)`, times a combination of
Ramanujan's `φ₀(−p)`, `φ₁(−p)`, resp. `F₀(p)`, `F₁(p)`, with the coefficients `(1, φ⁻¹)` and
`(1, −φ)`. Eliminating `J` gives the two relations without integrals of v259 §5.
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular MockTheta.N21 MockTheta.N6
open scoped Real

noncomputable section

namespace MockTheta.N50

variable {x : ℂ} {δ : ℝ}

/-- `e^{2πi/(5x)}·p = e^{−3πi/(5x)}`. -/
lemma n50_c123_exp (x : ℂ) :
    cexp (2 * π * I / (5 * x)) * n21_p x = cexp (-(3 * π * I / (5 * x))) := by
  rw [n21_p_eq, ← Complex.exp_add]; congr 1; ring

/-- **v259 Corollary 123.** For `Im x > 0`, with `I(0) = e^{−πi/4}e^{−πi(x+1/x)/30}/(2 sin(π/5))`
and `I(b) = φ⁻¹e^{−3πix/5}I(0)`:
`ψ₁(q) = iP[J(0) + I(0)(φ₀(−p) − 1 + φ⁻¹e^{2πi/(5x)}φ₁(−p))]`,
`f₁(q) = −2iP[J(0) − I(0)(F₀(p) − φ⁻¹e^{−3πi/(5x)}F₁(p))]`,
`ψ₀(q)/q = iPe^{−πix}[J(b) + I(b)(φ₀(−p) − 1 − φe^{2πi/(5x)}φ₁(−p))]`,
`f₀(q) = −2iPe^{πix}[J(b) − I(b)(F₀(p) + φe^{−3πi/(5x)}F₁(p))]`; and, eliminating `J`,
`ψ₁ + f₁/2 = iP·I(0)[φ₀(−p) − 1 + F₀(p) + φ⁻¹(e^{2πi/(5x)}φ₁(−p) − e^{−3πi/(5x)}F₁(p))]`,
`q^{−1/2}(ψ₀ + f₀/2) = iP·I(b)[φ₀(−p) − 1 + F₀(p) − φ(e^{2πi/(5x)}φ₁(−p) − e^{−3πi/(5x)}F₁(p))]`.

[formalises: v259 Corollary 123]

Scope: `ψ₁, f₁, ψ₀, f₀, φ₀, φ₁, F₀, F₁` are `N6.n6_c101_psi1` etc. (Ramanujan's series),
`q = qOf x`, `p = n21_p x = e^{−πi/x}`, `P = n21_P x`, `I`, `J` are `n21_I x δ`, `n21_J x δ`
over `L = e^{−iδ}ℝ` (any `0 < δ < π/2 − arg b`), `b = z9_b x`, `q^{−1/2} = e^{−πix}`. The two
relations without `J` follow the corollary in the text (§5) and are added here. -/
theorem n50_cor123 (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    n21_I x δ 0 = cexp (-(π * I / 4)) * cexp (-(π * I * (x + 1 / x) / 30)) /
      (2 * Real.sin (π / 5)) ∧
    n21_I x δ (z9_b x) = (Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I * x / 5)) *
      n21_I x δ 0 ∧
    n6_c101_psi1 (qOf x) = I * n21_P x * (n21_J x δ 0 + n21_I x δ 0 *
      (n6_c101_phi0 (-n21_p x) - 1 + (Real.goldenRatio : ℂ)⁻¹ * cexp (2 * π * I / (5 * x)) *
        n6_c101_phi1 (-n21_p x))) ∧
    n6_c101_f1 (qOf x) = -(2 * I) * n21_P x * (n21_J x δ 0 - n21_I x δ 0 *
      (n6_c101_F0 (n21_p x) - (Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I / (5 * x))) *
        n6_c101_F1 (n21_p x))) ∧
    n6_c101_psi0 (qOf x) / qOf x = I * n21_P x * cexp (-(π * I * x)) *
      (n21_J x δ (z9_b x) + n21_I x δ (z9_b x) * (n6_c101_phi0 (-n21_p x) - 1 -
        (Real.goldenRatio : ℂ) * cexp (2 * π * I / (5 * x)) * n6_c101_phi1 (-n21_p x))) ∧
    n6_c101_f0 (qOf x) = -(2 * I) * n21_P x * cexp (π * I * x) *
      (n21_J x δ (z9_b x) - n21_I x δ (z9_b x) * (n6_c101_F0 (n21_p x) +
        (Real.goldenRatio : ℂ) * cexp (-(3 * π * I / (5 * x))) * n6_c101_F1 (n21_p x))) ∧
    n6_c101_psi1 (qOf x) + n6_c101_f1 (qOf x) / 2 = I * n21_P x * n21_I x δ 0 *
      (n6_c101_phi0 (-n21_p x) - 1 + n6_c101_F0 (n21_p x) + (Real.goldenRatio : ℂ)⁻¹ *
        (cexp (2 * π * I / (5 * x)) * n6_c101_phi1 (-n21_p x) -
          cexp (-(3 * π * I / (5 * x))) * n6_c101_F1 (n21_p x))) ∧
    cexp (-(π * I * x)) * (n6_c101_psi0 (qOf x) + n6_c101_f0 (qOf x) / 2) =
      I * n21_P x * n21_I x δ (z9_b x) *
      (n6_c101_phi0 (-n21_p x) - 1 + n6_c101_F0 (n21_p x) - (Real.goldenRatio : ℂ) *
        (cexp (2 * π * I / (5 * x)) * n6_c101_phi1 (-n21_p x) -
          cexp (-(3 * π * I / (5 * x))) * n6_c101_F1 (n21_p x))) := by
  obtain ⟨t0, t1, tb, tb1⟩ := N45.n45_theorem289 hx hδ hδ'
  obtain ⟨⟨p1, f1⟩, p0, f0⟩ := n21_Z_special hx hδ hδ'
  have hp := n21_p_ne x
  have hφ : (Real.goldenRatio : ℂ) ≠ 0 := by exact_mod_cast Real.goldenRatio_ne_zero
  have hW : n21_W (n21_p x) (n21_p x) = -n6_c101_phi1 (-n21_p x) / n21_p x := by
    rw [eq_div_iff hp, mul_comm, n21_W_self]
  have hE := n50_c123_exp x
  have hq2 := qOf_ne_zero (x / 2)
  have e5 : cexp (-(π * I * x)) = (qOf (x / 2))⁻¹ := by
    rw [qOf, ← Complex.exp_neg]; congr 1; ring
  have e6 : cexp (π * I * x) = qOf (x / 2) := by rw [qOf]; congr 1; ring
  have e8 : qOf x = qOf (x / 2) * qOf (x / 2) := by rw [← qOf_add]; congr 1; ring
  have e3 : cexp (-(3 * π * I * (x + 1 / x) / 5)) =
      cexp (-(3 * π * I * x / 5)) * cexp (-(3 * π * I / (5 * x))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hbb : n21_I x δ (z9_b x + 1 / z9_b x) = -((Real.goldenRatio : ℂ) *
      cexp (-(3 * π * I / (5 * x))) * n21_I x δ (z9_b x)) := by
    rw [tb1, tb, e3]; field_simp
  have A1 : n6_c101_psi1 (qOf x) = I * n21_P x * (n21_J x δ 0 + n21_I x δ 0 *
      (n6_c101_phi0 (-n21_p x) - 1 + (Real.goldenRatio : ℂ)⁻¹ * cexp (2 * π * I / (5 * x)) *
        n6_c101_phi1 (-n21_p x))) := by
    rw [p1, t1, hW, ← hE]; field_simp; ring
  have A2 : n6_c101_f1 (qOf x) = -(2 * I) * n21_P x * (n21_J x δ 0 - n21_I x δ 0 *
      (n6_c101_F0 (n21_p x) - (Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I / (5 * x))) *
        n6_c101_F1 (n21_p x))) := by
    rw [f1, t1]; ring
  have A3 : n6_c101_psi0 (qOf x) / qOf x = I * n21_P x * cexp (-(π * I * x)) *
      (n21_J x δ (z9_b x) + n21_I x δ (z9_b x) * (n6_c101_phi0 (-n21_p x) - 1 -
        (Real.goldenRatio : ℂ) * cexp (2 * π * I / (5 * x)) * n6_c101_phi1 (-n21_p x))) := by
    rw [p0, hbb, hW, ← hE, e5, e8]; field_simp; ring
  have A4 : n6_c101_f0 (qOf x) = -(2 * I) * n21_P x * cexp (π * I * x) *
      (n21_J x δ (z9_b x) - n21_I x δ (z9_b x) * (n6_c101_F0 (n21_p x) +
        (Real.goldenRatio : ℂ) * cexp (-(3 * π * I / (5 * x))) * n6_c101_F1 (n21_p x))) := by
    rw [f0, hbb, e6]; ring
  refine ⟨t0, tb, A1, A2, A3, A4, ?_, ?_⟩
  · rw [A1, A2]; ring
  · have A3' : n6_c101_psi0 (qOf x) = qOf x * (I * n21_P x * cexp (-(π * I * x)) *
        (n21_J x δ (z9_b x) + n21_I x δ (z9_b x) * (n6_c101_phi0 (-n21_p x) - 1 -
        (Real.goldenRatio : ℂ) * cexp (2 * π * I / (5 * x)) * n6_c101_phi1 (-n21_p x)))) := by
      rw [← A3]; field_simp [qOf_ne_zero x]
    rw [A3', A4, e5, e6, e8]; field_simp; ring

end MockTheta.N50
