module

public import MockTheta.Corollary75
public import MockTheta.Theorem224
import Mathlib.Tactic

/-!
# v213 Corollary 75 (b) for Theorems 224 and 225

Theorems 224 (`MockTheta/Theorem224.lean`) and 225 (`MockTheta/Theorem225.lean`) of v212
restated with the coefficients `β_j` of the note (`betaN`) and the series `M_J = MJnote`, by
Corollary 75 (a).
-/

@[expose] public section

open Complex Real

noncomputable section

namespace MockTheta.V213

open MockTheta.V210

/-- **Corollary 75 (b)** for Theorems 224 and 225 of v212: the explicit forms with the series
`M` and `W` of the note.

[formalises: v213 Corollary 75 (b, for Theorems 224 and 225)]

Scope: `V211.theorem224` and `V211.theorem225` with `W_J = WJ betaN` and `M_J = MJnote`:
for `n ≥ N`, `|W*(n) − W_{⌊√n/4⌋}(n)| ≤ C·n³·e^{0.9√V√n}` and
`|OE(n) − M_{J(n)}(n) − (−1)ⁿW_{⌊√n/4⌋}(n)| ≤ C·e^{0.994√n}`, `J(n) = ⌊0.26/t_n⌋` (`Jn`). -/
theorem corollary75_b_explicit :
    (∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖Wstar Vcl n - (WJ betaN ⌊√(n : ℝ) / 4⌋₊ n : ℂ)‖ ≤
        C * (n : ℝ) ^ 3 * Real.exp (0.9 * √Vcl * √(n : ℝ))) ∧
    (∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(V189.OE n : ℂ) - MJnote (Jn Vcl n) n -
          (-1) ^ n * (WJ betaN ⌊√(n : ℝ) / 4⌋₊ n : ℂ)‖ ≤ C * Real.exp (0.994 * √(n : ℝ))) := by
  simp only [← MJn_eq_note, ← corollary75_a.2]
  exact ⟨V211.theorem224, V211.theorem225⟩

end MockTheta.V213
