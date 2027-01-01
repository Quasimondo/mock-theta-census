module

public import MockTheta.N77S11D
public import MockTheta.N77S10P389
import Mathlib.Tactic

/-!
# v281 Lemma P389 (1): the contour `Γ` for `M_c` on `[20°, 90°]`

`n77_s11_P389_1` combines (1a) `n77_s11_P389_1a`, (1b) `n77_s11_P389_1b` and (1c)
`n77_s10_P389_1c`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N47 MockTheta.N49 MockTheta.N63 MockTheta.Z9 MockTheta.Z7
  MockTheta.V118C MockTheta.N74

/-- **v281 Lemma P389 (1)**: (a) the descent of `E_ε` on `Γ₊` (`20° ≤ ε ≤ 90°`) and `Γ₋`
(`0 ≤ ε ≤ 90°`); (b) the `Φ_b` asymptotics on `Γ₋` and bound on `Γ₊` for
`0 < arg x ≤ ε_max < 90°`; (c) the bound on `Γ` at `ε = 90°`.

Scope: as in `n77_s11_P389_1a`, `n77_s11_P389_1b` (`0 < ε_max`) and `n77_s10_P389_1c`.
[formalises: v281 Lemma P389 (1)] -/
theorem n77_s11_P389_1 {εm : ℝ} (hεm0 : 0 < εm) (hεm : εm < π / 2) :
    ((∀ ε : ℝ, π / 9 ≤ ε → ε ≤ π / 2 → ∀ s : ℝ, 0 ≤ s → ∀ w : ℂ,
        w = n74_f_ws + s * cexp ((π / 4 : ℝ) * I) →
          n77_s11_E ε (n74_f_Vp w) - n77_s11_E ε (n74_f_V n74_f_ws) ≤
            -(0.02 * min (s ^ 2) s)) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ π / 2 → ∀ r : ℝ, r ≤ 0 →
        n77_s11_E ε (n74_f_V (r + n74_f_ws)) - n77_s11_E ε (n74_f_V n74_f_ws) ≤
          -(0.3374 * Real.cos ε * min (r ^ 2) |r|) - Real.sin ε * n77_s10_I2 |r|)) ∧
    (∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x → arg x ≤ εm → ‖x‖ ≤ r₀ →
      (∀ r : ℝ, r ≤ 0 → ∀ w : ℂ, w = r + n74_f_ws →
        ‖n74_f_P x w - cexp (-Li2c (-cexp w) / (-2 * π * I * x))‖ ≤
          C * ‖-2 * π * I * x‖ * ‖cexp (-Li2c (-cexp w) / (-2 * π * I * x))‖) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ w : ℂ, w = n74_f_ws + s * cexp ((π / 4 : ℝ) * I) →
        ‖n74_f_P x w‖ ≤ C * Real.exp (C * s) *
          ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-w))) / (-2 * π * I * x))‖)) ∧
    (∃ C : ℝ, ∀ T : ℝ, 0 < T → T ≤ 1 →
      (∀ r : ℝ, r ≤ 0 → ∀ w : ℂ, w = r + 2 * π * I / 3 →
        ‖n74_f_P (n77_s10_x T) w * cexp (-(w ^ 2 / (4 * T)))‖ ≤
          C * Real.exp ((-(w ^ 2 / 4) - li2 (-cexp w)).re / T)) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ w : ℂ, w = 2 * π * I / 3 + s * cexp ((π / 4 : ℝ) * I) →
        ‖n74_f_P (n77_s10_x T) w * cexp (-(w ^ 2 / (4 * T)))‖ ≤
          C * Real.exp ((w ^ 2 / 4 + (π : ℂ) ^ 2 / 6 + li2 (-cexp (-w))).re / T))) :=
  ⟨n77_s11_P389_1a, n77_s11_P389_1b hεm0 hεm, n77_s10_P389_1c⟩

end MockTheta.N77
