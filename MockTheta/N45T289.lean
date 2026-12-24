module

public import MockTheta.N21Thm17
import Mathlib.Tactic

/-!
# v259 Theorem 289: the state integral on the four base points of the lattice

v259 Theorem 289 is, as v259 itself notes, Proposition M of v24 in another normalisation; the
latter is `N21.n21_propM`. Here the normalisation of v259 is derived from it:
`I(0) = e^{−πi/4}e^{−πi(x + 1/x)/30}/(2·sin(π/5))`, `I(1/b) = φ⁻¹e^{−3πi/(5x)}I(0)`,
`I(b) = φ⁻¹e^{−3πix/5}I(0)`, `I(b + 1/b) = −e^{−3πi(x + 1/x)/5}I(0)`, using
`sin(π/5)·sin(2π/5) = √5/4` and `sin(2π/5)/sin(π/5) = 2cos(π/5) = φ` (`n45_sin_mul`,
`n45_sin_div`).
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular MockTheta.N21
open scoped Real

noncomputable section

namespace MockTheta.N45

/-- `sin(π/5)·sin(2π/5) = √5/4`. -/
lemma n45_sin_mul : Real.sin (π / 5) * Real.sin (2 * π / 5) = √5 / 4 := by
  have h2 : Real.sin (2 * π / 5) = 2 * Real.sin (π / 5) * Real.cos (π / 5) := by
    rw [← Real.sin_two_mul]; ring_nf
  have hs : Real.sin (π / 5) ^ 2 = 1 - Real.cos (π / 5) ^ 2 := by
    rw [← Real.sin_sq_add_cos_sq (π / 5)]; ring
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [h2, show Real.sin (π / 5) * (2 * Real.sin (π / 5) * Real.cos (π / 5)) =
    2 * Real.sin (π / 5) ^ 2 * Real.cos (π / 5) by ring, hs, Real.cos_pi_div_five]
  linear_combination (-(3 + √5) / 32) * h5

/-- `sin(2π/5) = φ·sin(π/5)`. -/
lemma n45_sin_div : Real.sin (2 * π / 5) = Real.goldenRatio * Real.sin (π / 5) := by
  have h2 : Real.sin (2 * π / 5) = 2 * Real.sin (π / 5) * Real.cos (π / 5) := by
    rw [← Real.sin_two_mul]; ring_nf
  rw [h2, Real.cos_pi_div_five, Real.goldenRatio]; ring

lemma n45_sin_pos : 0 < Real.sin (π / 5) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

/-- **v259 Theorem 289.** For `Im x > 0`:
`I(0) = e^{−πi/4}·e^{−πi(x + 1/x)/30}/(2·sin(π/5))`, `I(1/b) = φ⁻¹·e^{−3πi/(5x)}·I(0)`,
`I(b) = φ⁻¹·e^{−3πix/5}·I(0)`, `I(b + 1/b) = −e^{−3πi(x + 1/x)/5}·I(0)`.

[formalises: v259 Theorem 289]

Scope: `I` is `n21_I x δ`, the integral over `L = e^{−iδ}ℝ`, for any `0 < δ < π/2 − arg b`
(`b = z9_b x`, the principal square root of `x`). Derived from v24 Proposition M
(`n21_propM`), of which the theorem is a restatement; the six classical identities are proved
there. -/
theorem n45_theorem289 {x : ℂ} {δ : ℝ} (hx : 0 < x.im) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b x)) :
    n21_I x δ 0 = cexp (-(π * I / 4)) * cexp (-(π * I * (x + 1 / x) / 30)) /
      (2 * Real.sin (π / 5)) ∧
    n21_I x δ (1 / z9_b x) = (Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I / (5 * x))) *
      n21_I x δ 0 ∧
    n21_I x δ (z9_b x) = (Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I * x / 5)) *
      n21_I x δ 0 ∧
    n21_I x δ (z9_b x + 1 / z9_b x) = -(cexp (-(3 * π * I * (x + 1 / x) / 5)) *
      n21_I x δ 0) := by
  obtain ⟨h0, h1, hb, hb1⟩ := n21_propM hx hδ hδ'
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hs1 := n45_sin_pos
  have hs1c : ((Real.sin (π / 5) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs1.ne'
  have h5 : ((√5 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)).ne'
  have hφ : ((Real.goldenRatio : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Real.goldenRatio_pos.ne'
  have hm : ((Real.sin (2 * π / 5) : ℝ) : ℂ) = ((√5 : ℝ) : ℂ) / 4 /
      ((Real.sin (π / 5) : ℝ) : ℂ) := by
    rw [eq_div_iff hs1c]; exact_mod_cast (by rw [mul_comm]; exact n45_sin_mul)
  have hd : ((Real.sin (2 * π / 5) : ℝ) : ℂ) =
      (Real.goldenRatio : ℂ) * ((Real.sin (π / 5) : ℝ) : ℂ) := by
    rw [n45_sin_div]; push_cast; ring
  have e0 : qOf (-x / 60) * qOf (-1 / x / 60) = cexp (-(π * I * (x + 1 / x) / 30)) := by
    rw [← qOf_add, qOf]; congr 1; field_simp; ring
  have e1 : qOf (19 * (-1 / x) / 60) = qOf (-1 / x / 60) * cexp (-(3 * π * I / (5 * x))) := by
    rw [qOf, qOf, ← Complex.exp_add]; congr 1; field_simp; ring
  have e2 : qOf (-19 * x / 60) = qOf (-x / 60) * cexp (-(3 * π * I * x / 5)) := by
    rw [qOf, qOf, ← Complex.exp_add]; congr 1; field_simp; ring
  have e3 : cexp (-(3 * π * I * (x + 1 / x) / 5)) =
      cexp (-(3 * π * I * x / 5)) * cexp (-(3 * π * I / (5 * x))) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, mul_assoc _ (qOf _), e0, hm]; field_simp; ring
  · rw [h1, h0, e1, hd]; field_simp
  · rw [hb, h0, e2, hd]; field_simp
  · rw [hb1, h0, e1, e2, e3]; ring

end MockTheta.N45
