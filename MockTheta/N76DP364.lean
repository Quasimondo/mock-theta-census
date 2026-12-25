module

public import MockTheta.N63ELine
import Mathlib.Tactic

/-!
# v269 Lemma P364 (a): the window lemma

For `D ∈ ℂ` the height at the angle `ε` is `E_ε = Re(i·e^{−iε}·D) = −Im(e^{−iε}·D)`. If
`Im(e^{−iε′}·D) ≥ c·m` and `Im(e^{−iε″}·D) ≥ c·m` (`c, m ≥ 0`, `0 ≤ ε′ < ε″ ≤ 90°`), then
`E_ε ≤ −c·m` for every `ε′ ≤ ε ≤ ε″` (`n76_lemmaP364a`), from
`sin(ε″ − ε′)·e^{−iε} = sin(ε″ − ε)·e^{−iε′} + sin(ε − ε′)·e^{−iε″}` and
`sin(ε″ − ε) + sin(ε − ε′) ≥ sin(ε″ − ε′)`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N76

/-- `Im(e^{−iφ}·D) = cos φ·Im D − sin φ·Re D`. -/
lemma n76_im_rot (φ : ℝ) (D : ℂ) :
    (cexp (-((φ : ℂ) * I)) * D).im = Real.cos φ * D.im - Real.sin φ * D.re := by
  have hre := MockTheta.N63.n63_e_u_re φ
  have him := MockTheta.N63.n63_e_u_im φ
  rw [mul_im, hre, him]; ring

/-- `E_ε = Re(i·e^{−iε}·D) = −Im(e^{−iε}·D)`. -/
lemma n76_E_eq (φ : ℝ) (D : ℂ) :
    (I * cexp (-((φ : ℂ) * I)) * D).re = -(cexp (-((φ : ℂ) * I)) * D).im := by
  rw [mul_assoc, Complex.I_mul_re]

/-- **v269 Lemma P364 (a).** If `Im(e^{−iε′}·D) ≥ c·m` and `Im(e^{−iε″}·D) ≥ c·m` at a point
(`m ≥ 0`, `0 ≤ ε′ < ε″ ≤ 90°`), then `E_ε = Re(i·e^{−iε}·D) ≤ −c·m` for every `ε′ ≤ ε ≤ ε″`.

Scope: `D` is any complex number (in the text `D = V(w) − V(w₀)` at a point `w` of the contour),
`c ≥ 0` (the text: `c = 0.05`); the angles in radians.
[formalises: v269 Lemma P364 (a)] -/
theorem n76_lemmaP364a {D : ℂ} {c m ε₁ ε₂ : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (h0 : 0 ≤ ε₁)
    (h12 : ε₁ < ε₂) (h2 : ε₂ ≤ π / 2) (hD1 : c * m ≤ (cexp (-((ε₁ : ℂ) * I)) * D).im)
    (hD2 : c * m ≤ (cexp (-((ε₂ : ℂ) * I)) * D).im) {ε : ℝ} (hε1 : ε₁ ≤ ε) (hε2 : ε ≤ ε₂) :
    (I * cexp (-((ε : ℂ) * I)) * D).re ≤ -(c * m) := by
  have hpi := Real.pi_pos
  rw [n76_E_eq, neg_le_neg_iff]
  rw [n76_im_rot] at hD1 hD2 ⊢
  -- the convex combination
  have hid : Real.sin (ε₂ - ε₁) * (Real.cos ε * D.im - Real.sin ε * D.re) =
      Real.sin (ε₂ - ε) * (Real.cos ε₁ * D.im - Real.sin ε₁ * D.re) +
        Real.sin (ε - ε₁) * (Real.cos ε₂ * D.im - Real.sin ε₂ * D.re) := by
    simp only [Real.sin_sub]; ring
  have hA : 0 ≤ Real.sin (ε₂ - ε) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hB : 0 ≤ Real.sin (ε - ε₁) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hS : 0 < Real.sin (ε₂ - ε₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- `sin(A + B) ≤ sin A + sin B`
  have hsum : Real.sin (ε₂ - ε₁) ≤ Real.sin (ε₂ - ε) + Real.sin (ε - ε₁) := by
    rw [show ε₂ - ε₁ = (ε₂ - ε) + (ε - ε₁) by ring, Real.sin_add]
    have := Real.cos_le_one (ε - ε₁)
    have := Real.cos_le_one (ε₂ - ε)
    nlinarith
  have hcm : 0 ≤ c * m := mul_nonneg hc hm
  have h3 : Real.sin (ε₂ - ε₁) * (c * m) ≤
      Real.sin (ε₂ - ε₁) * (Real.cos ε * D.im - Real.sin ε * D.re) := by
    rw [hid]
    have := mul_le_mul_of_nonneg_left hD1 hA
    have := mul_le_mul_of_nonneg_left hD2 hB
    nlinarith
  exact le_of_mul_le_mul_left h3 hS

end MockTheta.N76
