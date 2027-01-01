module

public import MockTheta.N77S10T320
import Mathlib.Tactic

/-!
# v281 Lemma P389 (1c) and (3c): the radius `ε = 90°`

At `x = iT/(2π)` (`t = T > 0` real), with `Φ_b(w) := Φ_b(w/(2πb))` (`n74_f_P`):

* (1c) `|Φ_b(w)e^{−w²/(4t)}| ≤ C·e^{Re V(w)/t}` on `Γ₋ = {r + 2πi/3 : r ≤ 0}` with
  `V(w) = −w²/4 − Li₂(−e^w)`, and on `Γ₊ = {2πi/3 + s e^{iπ/4} : s ≥ 0}` with the continuation
  `V(w) = w²/4 + π²/6 + Li₂(−e^{−w})`, for `0 < t ≤ 1` (`n77_s10_P389_1c`);
* (3c) `|A_{−r/2}| = |B_{−r/2}| ≤ 2|M_{−r/2}| ≤ C t^{−1/2}(1 + a)e^{g(a)/t}` for all `r ≥ 0`,
  `a = rt`, `0 < t ≤ 1` (`n77_s10_P389_3c`); `g(a) = sup_{x ≥ 0}(ax/2 − I₂(x))` (`n77_s10_g`),
  `I₂(0) = 0`, `I₂′(x) = ½ ln(2 cosh x − 1)` (`n77_s10_I2_zero`, `n77_s10_I2_deriv`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic MockTheta.V189 MockTheta.N74 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C

/-- **Lemma P389 (1c)**: at `ε = 90°` (`x = iT/(2π)`, `0 < T ≤ 1`),
`|Φ_b(w)e^{−w²/(4T)}| ≤ C e^{Re V(w)/T}` on `Γ₋` (with `V(w) = −w²/4 − Li₂(−e^w)`) and on `Γ₊`
(with `V(w) = w²/4 + π²/6 + Li₂(−e^{−w})`), directly from `Φ_b = N/D`.
[formalises: v281 Lemma P389 (1c)] -/
theorem n77_s10_P389_1c : ∃ C : ℝ, ∀ T : ℝ, 0 < T → T ≤ 1 →
    (∀ r : ℝ, r ≤ 0 → ∀ w : ℂ, w = r + 2 * π * I / 3 →
      ‖n74_f_P (n77_s10_x T) w * cexp (-(w ^ 2 / (4 * T)))‖ ≤
        C * Real.exp ((-(w ^ 2 / 4) - li2 (-cexp w)).re / T)) ∧
    (∀ s : ℝ, 0 ≤ s → ∀ w : ℂ, w = 2 * π * I / 3 + s * cexp ((π / 4 : ℝ) * I) →
      ‖n74_f_P (n77_s10_x T) w * cexp (-(w ^ 2 / (4 * T)))‖ ≤
        C * Real.exp ((w ^ 2 / 4 + (π : ℂ) ^ 2 / 6 + li2 (-cexp (-w))).re / T)) := by
  refine ⟨2 * Real.exp (5 / 4), fun T hT hT1 ↦ ⟨fun r hr w hw ↦ ?_, fun s hs w hw ↦ ?_⟩⟩
  · have hre : w.re ≤ 0 := by rw [hw]; simp; exact hr
    have him : w.im ≤ 2 * π / 3 := by rw [hw]; simp
    rw [norm_mul, n77_s10_norm_gauss]
    refine (mul_le_mul_of_nonneg_right (n77_s10_P_left hT hT1 hre him)
      (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    simp only [sub_re, neg_re, div_ofNat_re]
    field_simp
    ring
  · have hc : cexp ((π / 4 : ℝ) * I) = ((√2 / 2 : ℝ) : ℂ) + ((√2 / 2 : ℝ) : ℂ) * I := by
      rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
    have h2 : 0 ≤ √2 := Real.sqrt_nonneg 2
    have hre : 0 ≤ w.re := by rw [hw, hc]; simp; positivity
    have him : 2 * π / 3 ≤ w.im := by rw [hw, hc]; simp; positivity
    rw [norm_mul, n77_s10_norm_gauss]
    refine (mul_le_mul_of_nonneg_right (n77_s10_P_right hT hT1 hre him)
      (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    rw [add_re, add_re, n77_s10_re_pi]
    simp only [div_ofNat_re]
    field_simp
    ring

/-- **Lemma P389 (3c)**: at `ε = 90°` (`x = iT/(2π)`, `0 < T ≤ 1`) and all `r ≥ 0`, `a = rT`:
`|A_{−r/2}| = |B_{−r/2}| ≤ 2|M_{−r/2}| ≤ C T^{−1/2}(1 + a)e^{g(a)/T}`.
[formalises: v281 Lemma P389 (3c)] -/
theorem n77_s10_P389_3c : ∃ C : ℝ, ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ r : ℝ, 0 ≤ r →
    ‖cA (n77_s10_x T) (-(r / 2))‖ = ‖cB (n77_s10_x T) (-(r / 2))‖ ∧
    ‖cA (n77_s10_x T) (-(r / 2))‖ ≤ 2 * ‖cM (n77_s10_x T) (-(r / 2))‖ ∧
    2 * ‖cM (n77_s10_x T) (-(r / 2))‖ ≤
      C / √T * (1 + r * T) * Real.exp (n77_s10_g (r * T) / T) := by
  refine ⟨2 * n77_s10_CM, fun T hT hT1 r hr ↦ ⟨?_, n77_s10_A_le hT hT1 _, ?_⟩⟩
  · rw [n77_s10_B_eq_conj, Complex.norm_conj]
  · have h := n77_s10_M_le hT hT1 (c := -(r / 2)) (by linarith)
    rw [show -2 * -(r / 2) * T = r * T by ring] at h
    have e : 2 * n77_s10_CM / √T * (1 + r * T) * Real.exp (n77_s10_g (r * T) / T) =
        2 * (n77_s10_CM / √T * (1 + r * T) * Real.exp (n77_s10_g (r * T) / T)) := by ring
    rw [e]
    linarith

end MockTheta.N77
