module

public import MockTheta.N77P9S
public import MockTheta.N77P9P361
public import MockTheta.N77P9P359
import Mathlib.Tactic

/-!
# v279 Lemma P382: the Faddeev bounds of v16, v19, v265, v266 on every sector `ε_max < 90°`

The parts are `n77_p9_lemmaP382_1` (v16 Lemma S, `N77P9S`), `n77_p9_lemmaP382_2` (v16 Lemma F,
`N77P9F`), `n77_p9_lemmaP382_3i`, `n77_p9_lemmaP382_3ii` (v19 Lemma B (i), (ii), `N77P9B`),
`n77_p9_lemmaP382_3iii` (v266 Lemma P361 (i), `N77P9P361`), `n77_p9_lemmaP382_4` (v265 Lemma
P359, `N77P9P359`); here they are stated together.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N46 MockTheta.N49
  MockTheta.N63 MockTheta.N76

/-- **v279 Lemma P382**: for `0 ≤ ε_max < 90°` and `κ = max(2, 1/cos ε_max)`, on
`|arg x| ≤ ε_max`, `0 < |x| ≤ min(¼, ½cos ε_max)`: (1) v16 Lemma S (every `K ≥ 2`, `ε₁ > 0`);
(2) v16 Lemma F with `C₁ = (10κ + 1)π`; (3) (i) `|1/Φ_b| ≤ e^{(30κ+3)π}|e^{Li₂(−e^w)/t}|` on the
closed strip, (ii) `1/Φ_b = e^{Li₂/t}(1 + O(|t|))` on `|Im w| ≤ π − ε₁`, (iii) one step above the
strip with the factor `1 + |p·e^{w/x}|`, (iv) the bound of v265 Lemma P359 on the double sectors
`S_δ` (for `0 ≤ arg x ≤ ε_max`, `|x| ≤ min(¼, ⅓cos ε_max)`).

Scope: as in the parts (`Λ = fadInt x · (1/2)`, `1/Φ_b = n29_Psi x (1/2)`); the ranges of `|x|`
are `min(¼, ½cos ε_max)` and `min(¼, ⅓cos ε_max)` for (iv) (the text: `½cos ε_max`), and
`|arg x| ≤ ε_max` in place of `0 ≤ arg x ≤ ε_max` for (1)–(3).
[formalises: v279 Lemma P382] -/
theorem n77_p9_lemmaP382 {εm : ℝ} (hεm : εm < π / 2) :
    (∀ K : ℕ, 2 ≤ K → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ, x ≠ 0 → |arg x| ≤ εm → ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) →
        ∀ w : ℂ, |w.im| ≤ π - ε →
          ‖-fadInt x w (1 / 2) - n63_f_S K (-2 * π * I * x) w‖ ≤
            C * ‖-2 * π * I * x‖ ^ (2 * K - 1)) ∧
    (∀ x : ℂ, x ≠ 0 → |arg x| ≤ εm → ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) → ∀ w : ℂ,
      w.re ≤ 0 → |w.im| ≤ π →
      ‖fadInt x w (1 / 2) + V210.Li2 (-cexp w) / (-2 * π * I * x)‖ ≤
        (10 * n77_p9_kap εm + 1) * π * Real.exp (w.re / 2)) ∧
    (∀ x : ℂ, x ≠ 0 → |arg x| ≤ εm → ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) → ∀ w : ℂ,
      |w.im| ≤ π →
      ‖cexp (-fadInt x w (1 / 2))‖ ≤
        Real.exp ((30 * n77_p9_kap εm + 3) * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ, x ≠ 0 → |arg x| ≤ εm → ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) →
        ∀ w : ℂ, |w.im| ≤ π - ε →
        ‖cexp (-fadInt x w (1 / 2)) - cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ ≤
          C * ‖-2 * π * I * x‖ * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) ∧
    (∀ x : ℂ, x ≠ 0 → |arg x| ≤ εm → ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) → ∀ w : ℂ,
      π ≤ w.im → w.im ≤ 3 * π →
      ‖n29_Psi x (1 / 2) (w / (2 * π * z9_b x))‖ ≤
        Real.exp ((30 * n77_p9_kap εm + 3) * π) * (1 + ‖n21_p x * cexp (w / x)‖) *
          ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ ∧
      ‖n21_p x * cexp (w / x)‖ =
        Real.exp ((cexp (-((arg x : ℂ) * I)) * (w - π * I)).re / ‖x‖)) ∧
    (∀ δ : ℝ, 0 < δ → δ < π / 2 → ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ min (1 / 4) (Real.cos εm / 3) →
      0 ≤ arg x → arg x ≤ εm → ∀ ρ ψ σ : ℝ, 0 < ρ → -(π / 2 - arg x - δ) ≤ ψ →
      ψ ≤ arg x / 2 → (σ = 1 ∨ σ = -1) → ∀ a : ℝ,
      ‖n76_dF x a ((σ * ρ : ℝ) * cexp (ψ * I))‖ ≤
        Real.exp ((30 * n77_p9_kap εm + 3) * π) * Real.exp (2 + 1 / Real.sin δ) *
          ‖(2 * π * z9_b x)⁻¹‖ * ‖cexp (a * ((σ * ρ : ℝ) * cexp (ψ * I)) / x)‖ *
          ‖cexp (n46_G0 ((σ * ρ : ℝ) * cexp (ψ * I)) / (-2 * π * I * x))‖) :=
  ⟨fun _ hK _ hε ↦ n77_p9_lemmaP382_1 hεm hK hε,
    fun _ hx0 harg hx _ hre him ↦ n77_p9_lemmaP382_2 hεm hx0 harg hx hre him,
    fun _ hx0 harg hx _ him ↦ n77_p9_lemmaP382_3i hεm hx0 harg hx him,
    fun _ hε ↦ n77_p9_lemmaP382_3ii hεm hε,
    fun _ hx0 harg hx _ hw1 hw3 ↦ n77_p9_lemmaP382_3iii hεm hx0 harg hx hw1 hw3,
    fun _ hδ0 hδ _ hx0 hx3 harg0 harg _ _ _ hρ hψ0 hψ1 hσ a ↦
      n77_p9_lemmaP382_4 hεm hδ0 hδ hx0 hx3 harg0 harg hρ hψ0 hψ1 hσ a⟩

end MockTheta.N77
