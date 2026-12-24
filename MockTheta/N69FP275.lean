module

public import MockTheta.N69FP275B
import Mathlib.Tactic

/-!
# v220 Lemma P275 (a), (b) and the whole Lemma P275

Parts (a) (`MockTheta.N69FP275A`) and (b) (`MockTheta.N69FP275B`) with the tags, and the
combination with part (c) (`N52.n52_ca_P275c`).
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N69

open MockTheta.N52

/-- **Lemma P275 (a)** of v220: `E⁺(Y; σ) ≤ 0.03` for `Y ≥ 0` and `|σ| ≤ 30`.

Scope: `E⁺(Y; σ) = −Y²/8 − ½·Re[(Li₂(−e^{−Yτ₁}) + π²/12)/τ₁]`, `τ₁ = 1 + iσ`, with the series
`V210.Li2` (the first form of v220); the bound holds for every real `σ` (`n69_f_Ep_le`), the
proof is analytic (derivative `−¼log(4sinh²(Y/2) + 4cos²(Yσ/2))` and Clausen bounds per
period, giving `E⁺ ≤ 0.0224`) instead of the cell certificate of the text.

[formalises: v220 Lemma P275 (a)] -/
theorem n69_f_P275a {Y σ : ℝ} (hY : 0 ≤ Y) (_hσ : |σ| ≤ 30) : n69_f_Ep Y σ ≤ 0.03 :=
  n69_f_Ep_le hY σ

/-- **Lemma P275 (b)** of v220: `E⁻(Y; σ) ≤ 0.058` for `Y ≥ 0` and `10 ≤ |σ| ≤ 30`.

Scope: `E⁻ = N52.n52_ca_Em` (the first form of v220, series `V210.Li2`); the bound holds for
every `|σ| ≥ 10` (`n69_f_Em_le`), the proof is analytic (`E⁻ ≤ K(Ys)/s` for `Ys ≤ 5/2` by
comparing derivatives, a termwise series bound beyond) instead of the cell certificate.

[formalises: v220 Lemma P275 (b)] -/
theorem n69_f_P275b {Y σ : ℝ} (hY : 0 ≤ Y) (hσ : 10 ≤ |σ|) (_hσ' : |σ| ≤ 30) :
    n52_ca_Em Y σ ≤ 0.058 :=
  n69_f_Em_le hY hσ

/-- **Lemma P275** of v220 (two inequalities), all three parts: for all `Y ≥ 0`,
(a) `E⁺(Y; σ) ≤ 0.03` for `|σ| ≤ 30`; (b) `E⁻(Y; σ) ≤ 0.058` for `10 ≤ |σ| ≤ 30`;
(c) `E⁻(Y; σ) ≤ π²/20` for all `σ`.

Scope: `E^±` by the first forms of v220 (`n69_f_Ep`, `N52.n52_ca_Em`, series `V210.Li2`);
(a) and (b) are proved analytically (`n69_f_P275a`, `n69_f_P275b`, valid for all `σ`,
resp. all `|σ| ≥ 10`), (c) is `N52.n52_ca_P275c`; nothing of the text is left out.

[formalises: v220 Lemma P275] -/
theorem n69_f_P275 {Y : ℝ} (hY : 0 ≤ Y) :
    (∀ σ : ℝ, |σ| ≤ 30 → n69_f_Ep Y σ ≤ 0.03) ∧
    (∀ σ : ℝ, 10 ≤ |σ| → |σ| ≤ 30 → n52_ca_Em Y σ ≤ 0.058) ∧
    (∀ σ : ℝ, n52_ca_Em Y σ ≤ π ^ 2 / 20) :=
  ⟨fun _ h ↦ n69_f_P275a hY h, fun _ h h' ↦ n69_f_P275b hY h h', fun σ ↦ n52_ca_P275c hY σ⟩

end MockTheta.N69
