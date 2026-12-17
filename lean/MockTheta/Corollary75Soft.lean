module

public import MockTheta.Corollary75
public import MockTheta.Theorem222
import Mathlib.Tactic

/-!
# v213 Corollary 75 (b) for Theorems 222 and 223

Theorems 222 and 223 of v211 (soft forms, `MockTheta/Theorem222.lean`) restated with the
coefficients `β_j` of the note (`betaN`) and the series `M_J = MJnote`, by Corollary 75 (a).
-/

@[expose] public section

open Complex Real

noncomputable section

namespace MockTheta.V213

open MockTheta.V210

/-- **Corollary 75 (b)** for Theorems 222 and 223 of v211: the soft forms with the series `M` and
`W` of the note.

[formalises: v213 Corollary 75 (b, for Theorems 222 and 223)]

Scope: `V211.theorem222` and `V211.theorem223` (soft: `κ*`, `c₂`, `c` not explicit) with
`W_J = WJ betaN` and `M_J = MJnote`; `J′(n) = ⌊κ/t_n⌋` (`V211.Jpn`). Theorems 224 and 225 of v212
(the explicit forms, `κ = √V/8`, `c = 0.994`) are not formalised, so their restatement is not
either. -/
theorem corollary75_b_soft :
    (∃ κs : ℝ, 0 < κs ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κs →
      ∃ c₂ : ℝ, c₂ < √Vcl ∧ ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
        ‖Wstar Vcl n - (WJ betaN (V211.Jpn κ n) n : ℂ)‖ ≤ C * Real.exp (c₂ * √(n : ℝ))) ∧
    (∃ κs : ℝ, 0 < κs ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κs →
      ∃ c : ℝ, c < √Vcl ∧ ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
        ‖(V189.OE n : ℂ) - MJnote (Jn Vcl n) n -
            (-1) ^ n * (WJ betaN (V211.Jpn κ n) n : ℂ)‖ ≤ C * Real.exp (c * √(n : ℝ))) := by
  simp only [← MJn_eq_note, ← corollary75_a.2]
  exact ⟨V211.theorem222, V211.theorem223⟩

end MockTheta.V213
