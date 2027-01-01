module

public import MockTheta.N77AC1T330
import Mathlib.Tactic

/-!
# v286 Theorem 330, whole

Parts (a) and (b) of `MockTheta.N77AC1T330` combined.
-/

@[expose] public section

open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- **v286 Theorem 330**: for `0 < ‖q‖ < 1`, (a) the defining series of `χ₀`, `χ₁` at `1/q`
converge to `2 − A(q)` and `−qB(q)`, and (b) the series of `f` converges to `f⋆(q)`, so
`f⋆(q) = f(q)`. Scope: `q ≠ 0` is needed for (a), where `1/q` occurs; (b) holds for all `‖q‖ < 1`.
[formalises: v286 Theorem 330] -/
theorem n77_ac1_thm330 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (HasSum (fun n : ℕ ↦ q⁻¹ ^ n / (q⁻¹ ^ (n + 1); q⁻¹)_n) (2 - n77_ac1_FA q) ∧
      HasSum (fun n : ℕ ↦ q⁻¹ ^ n / (q⁻¹ ^ (n + 1); q⁻¹)_(n + 1)) (-q * n77_ac1_FB q)) ∧
    (HasSum (fun n : ℕ ↦ q ^ (n ^ 2) / ((-q; q)_n) ^ 2) (n77_ac1_fstar q) ∧
      n77_ac1_fstar q = n77_ac1_f q) :=
  ⟨n77_ac1_thm330_a hq0 hq, n77_ac1_thm330_b hq⟩

end MockTheta.N77
