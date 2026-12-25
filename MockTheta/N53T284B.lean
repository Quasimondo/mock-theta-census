module

public import MockTheta.N53T284
import Mathlib.Tactic

/-!
# v255 Theorem 284 (3), (4) from the estimates (2)

Odd `X`, `0 < a < 1`, `x = 1/X`, `z = e^{2πia}`, `Π = n53_Pi a X`, and

  `Π(1 + ρ₁) = −iPe^{−πia}I((a−1)/b)`, `Π(1 + ρ₊) = −iPe^{−πia}z^X I((a+1)/b)`,
  `E₀ = iPe^{−πia}z^X I(a/b)`, `|E₀| = |Π|·T_dec·(1 + ρ₂)`.

* `n53_t284b_rel`: `S = A + E + E′`, `|A − Π| ≤ c₁|Π|`, `|E| ≤ c₂|Π|`, `|E′| ≤ c₃|Π|` give
  `|S/Π − 1| ≤ c₁ + c₂ + c₃`;
* `n53_t284_three_four` (tagged): the bounds (3) and (4) of Theorem 284, given the estimates
  `|ρ₁|, |ρ₊|, |ρ₂| ≤ C₀/X` of (2) as hypotheses.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N53

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N50

lemma n53_t284b_rel {S A E E' Pm : ℂ} {c₁ c₂ c₃ : ℝ} (hPm : Pm ≠ 0) (hS : S = A + E + E')
    (h1 : ‖A - Pm‖ ≤ c₁ * ‖Pm‖) (h2 : ‖E‖ ≤ c₂ * ‖Pm‖) (h3 : ‖E'‖ ≤ c₃ * ‖Pm‖) :
    ‖S / Pm - 1‖ ≤ c₁ + c₂ + c₃ := by
  have hn : 0 < ‖Pm‖ := norm_pos_iff.2 hPm
  have e : S / Pm - 1 = ((A - Pm) + E + E') / Pm := by rw [hS]; field_simp; ring
  rw [e, norm_div, div_le_iff₀ hn]
  calc ‖(A - Pm) + E + E'‖ ≤ ‖A - Pm‖ + ‖E‖ + ‖E'‖ := norm_add₃_le
    _ ≤ c₁ * ‖Pm‖ + c₂ * ‖Pm‖ + c₃ * ‖Pm‖ := by gcongr
    _ = (c₁ + c₂ + c₃) * ‖Pm‖ := by ring

lemma n53_Pi_ne {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {X : ℝ} (hX : 0 < X) : n53_Pi a X ≠ 0 := by
  intro h
  have := n53_TJ_mul_norm_Pi h0 h1 hX
  rw [h, norm_zero, mul_zero] at this
  have hs : 0 < Real.sin (π * a) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have : 0 < 1 / (2 * Real.sqrt 2 * Real.sin (π * a)) := by positivity
  linarith

/-- **v255 Theorem 284 (3), (4)**, given (2). For odd `X` and `0 < a < 1`, assume the estimates
of (2): `|ρ₁| ≤ C₀/X` on `[0.15, 1)`, `|ρ₊| ≤ C₀/X` on `(0, 0.15]`, and
`|E₀| ≤ |Π|·T_dec·(1 + C₀/X)` (i.e. `ρ₂ ≤ C₀/X`). Then
`|S_X/Π − 1| ≤ C₀/X + |1 − 2z^X|·T_J + (1 + C₀/X)·T_dec` on `[0.15, 1)`,
`≤ C₀/X + |1 − 2z^X|·T_J + 2(1 + C₀/X)·T_dec` on `(0, 0.15]`, `≤ C₀/X + |1 − 2z^X|·T_J + C′·T_dec`
with `C′ = 2(1 + C₀)` on `(0, 1)`, and `|ρ₁| ≤ C₀/X + (1 + C₀/X)·T_dec` on `(0, 0.15]`.

[formalises: v255 Theorem 284 (3 and 4, given 2)]

Scope: the estimates (2) (from v252 Theorem 279 (2), not in Lean) are hypotheses, stated as
`|Π(1 + ρ) − Π| ≤ (C₀/X)|Π|`; `S_X = n50_t282_S X z`, `Π = n53_Pi a X`, `T_J = n53_TJ a X`,
`T_dec = n53_Tdec a X`, the integrals `n29_FI (π/18)`, `n29_FJ (π/18)` at `x = 1/X`; every odd
`X ≥ 1` and every `C₀ ≥ 0`. -/
theorem n53_t284_three_four {X : ℕ} (hX : Odd X) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {C₀ : ℝ}
    (hC : 0 ≤ C₀)
    (hρ₁ : 0.15 ≤ a → ‖-I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
      n29_FI (π / 18) (n46_xX X) ((a - 1) / z9_b (n46_xX X)) - n53_Pi a X‖ ≤
        C₀ / X * ‖n53_Pi a X‖)
    (hρp : a ≤ 0.15 → ‖-I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
      cexp (2 * π * I * a) ^ X * n29_FI (π / 18) (n46_xX X) ((a + 1) / z9_b (n46_xX X)) -
        n53_Pi a X‖ ≤ C₀ / X * ‖n53_Pi a X‖)
    (hρ₂ : ‖I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
      n29_FI (π / 18) (n46_xX X) (a / z9_b (n46_xX X))‖ ≤
        ‖n53_Pi a X‖ * n53_Tdec a X * (1 + C₀ / X)) :
    (0.15 ≤ a → ‖n50_t282_S X (cexp (2 * π * I * a)) / n53_Pi a X - 1‖ ≤
      C₀ / X + ‖1 - 2 * cexp (2 * π * I * a) ^ X‖ * n53_TJ a X +
        (1 + C₀ / X) * n53_Tdec a X) ∧
    (a ≤ 0.15 → ‖n50_t282_S X (cexp (2 * π * I * a)) / n53_Pi a X - 1‖ ≤
      C₀ / X + ‖1 - 2 * cexp (2 * π * I * a) ^ X‖ * n53_TJ a X +
        2 * (1 + C₀ / X) * n53_Tdec a X) ∧
    ‖n50_t282_S X (cexp (2 * π * I * a)) / n53_Pi a X - 1‖ ≤
      C₀ / X + ‖1 - 2 * cexp (2 * π * I * a) ^ X‖ * n53_TJ a X +
        2 * (1 + C₀) * n53_Tdec a X ∧
    (a ≤ 0.15 → ‖-I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
      n29_FI (π / 18) (n46_xX X) ((a - 1) / z9_b (n46_xX X)) / n53_Pi a X - 1‖ ≤
        C₀ / X + (1 + C₀ / X) * n53_Tdec a X) := by
  obtain ⟨d1, d2, dJ⟩ := n53_t284_one hX h0 h1
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX.pos
  have hX0 : (0 : ℝ) < X := by linarith
  have hPm := n53_Pi_ne h0 h1 hX0
  have hTd : 0 ≤ n53_Tdec a X := by unfold n53_Tdec; positivity
  have hCX : C₀ / X ≤ C₀ := div_le_self hC hX1
  have hCX0 : 0 ≤ C₀ / X := by positivity
  set Pm := n53_Pi a X
  set E₀ := I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
      n29_FI (π / 18) (n46_xX X) (a / z9_b (n46_xX X))
  set EJ := I * n33_P (n46_xX X) * cexp (-(π * I * a)) * (1 - 2 * cexp (2 * π * I * a) ^ X) *
      n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X))
  have hE₀ : ‖E₀‖ ≤ ((1 + C₀ / X) * n53_Tdec a X) * ‖Pm‖ := by
    calc ‖E₀‖ ≤ ‖Pm‖ * n53_Tdec a X * (1 + C₀ / X) := hρ₂
      _ = _ := by ring
  have h2E₀ : ‖2 * E₀‖ ≤ (2 * (1 + C₀ / X) * n53_Tdec a X) * ‖Pm‖ := by
    rw [norm_mul, Complex.norm_two]
    calc 2 * ‖E₀‖ ≤ 2 * (((1 + C₀ / X) * n53_Tdec a X) * ‖Pm‖) := by gcongr
      _ = _ := by ring
  have hEJ : ‖EJ‖ ≤ (‖1 - 2 * cexp (2 * π * I * a) ^ X‖ * n53_TJ a X) * ‖Pm‖ := dJ
  have hA : 0.15 ≤ a → ‖n50_t282_S X (cexp (2 * π * I * a)) / Pm - 1‖ ≤
      C₀ / X + ‖1 - 2 * cexp (2 * π * I * a) ^ X‖ * n53_TJ a X +
        (1 + C₀ / X) * n53_Tdec a X := fun ha ↦ by
    have := n53_t284b_rel hPm d1 (hρ₁ ha) hE₀ hEJ
    linarith
  have hB : a ≤ 0.15 → ‖n50_t282_S X (cexp (2 * π * I * a)) / Pm - 1‖ ≤
      C₀ / X + ‖1 - 2 * cexp (2 * π * I * a) ^ X‖ * n53_TJ a X +
        2 * (1 + C₀ / X) * n53_Tdec a X := fun ha ↦ by
    have := n53_t284b_rel hPm d2 (hρp ha) h2E₀ hEJ
    linarith
  refine ⟨hA, hB, ?_, ?_⟩
  · have hT1 : (1 + C₀ / X) * n53_Tdec a X ≤ 2 * (1 + C₀) * n53_Tdec a X := by
      apply mul_le_mul_of_nonneg_right _ hTd; linarith
    have hT2 : 2 * (1 + C₀ / X) * n53_Tdec a X ≤ 2 * (1 + C₀) * n53_Tdec a X := by
      apply mul_le_mul_of_nonneg_right _ hTd; linarith
    rcases le_total 0.15 a with ha | ha
    · linarith [hA ha]
    · linarith [hB ha]
  · intro ha
    -- ρ₁ = ρ₊ + E₀/Π: `−iPe^{−πia}I((a−1)/b) = −iPe^{−πia}z^X I((a+1)/b) + E₀`
    have e : -I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
        n29_FI (π / 18) (n46_xX X) ((a - 1) / z9_b (n46_xX X)) =
        -I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
          n29_FI (π / 18) (n46_xX X) ((a + 1) / z9_b (n46_xX X)) + E₀ + 0 := by
      have h := d1.symm.trans d2
      linear_combination h
    have := n53_t284b_rel (c₃ := 0) hPm e (hρp ha) hE₀ (by simp)
    linarith

end MockTheta.N53
