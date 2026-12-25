module

public import MockTheta.N77LVoB
public import MockTheta.N75AObs
import Mathlib.Tactic

/-!
# Observation M71 of v186: the sizes of `Ψ°`, `V_{−1}°` and `V_1°`
-/

@[expose] public section

open Finset Complex

noncomputable section

namespace MockTheta.N77

open MockTheta.RK MockTheta.N75

/-- **Observation M71** of v186, the sizes: at `ζ = e(−1/N)`, `N` odd,
`Ψ°(ζ) = −(1/3)e^{iπ/4}N^{1/2}e^{iπN/3} + 2/3 + O(N^{−1/2})`, `V_{−1}°(ζ) = −N/2 + O(N^{3/4})`
and `V_1°(ζ) = N/2 + O(N^{3/4})`; explicitly `|V_{−1}° + N/2| ≤ 27N^{3/4}` and
`|V_1° − N/2| ≤ 28N^{3/4}` for `N ≥ 257` (`N^{3/4}` written `√(N√N)`).

Scope: `Ψ°` as in `n75_obsM71` (Corollary 54 of v193); `V_e° = rk_Vo ζ N k`, `e = 2k − 1`.
The text has `V_{∓1}° ≈ ∓N/2` from the table (a heuristic size); proved here with the error
`O(N^{3/4})` from `V_{−1}° = 1/2 − Σ_{j<M} (−1)^j e(−u_j²/N) cot(πu_j/N)` (`n77_ll_Vo_eq`),
partial sums `O(N^{1/2})` of the incomplete Gauss sum (`n77_ll_S_le`) and Leibniz.
Not formalised: the term of rate 0 of d437, d457 equal to `4Ψ°V_e°` in the mean (a numerical
mean over `N = 41, …, 113`, with a heuristic factor 4).
[formalises: v186 Observation M71 (the sizes of Ψ°, V₋₁° and V₁°)] -/
theorem n77_ll_obsM71 :
    (∃ C : ℝ, ∀ N : ℕ, Odd N →
      ‖n75_Psi (cexp (-(2 * Real.pi * I / N))) - (-(1 / 3) * cexp (Real.pi * I / 4) *
        ((√(N : ℝ) : ℝ) : ℂ) * cexp (Real.pi * I * N / 3) + 2 / 3)‖ ≤ C / √(N : ℝ)) ∧
    ∀ M : ℕ, 128 ≤ M →
      ‖rk_Vo (cexp (-(2 * Real.pi * I / ((2 * M + 1 : ℕ) : ℂ)))) (2 * M + 1) 0 +
          ((2 * M + 1 : ℕ) : ℂ) / 2‖ ≤
        27 * Real.sqrt ((2 * M + 1 : ℕ) * Real.sqrt (2 * M + 1 : ℕ)) ∧
      ‖rk_Vo (cexp (-(2 * Real.pi * I / ((2 * M + 1 : ℕ) : ℂ)))) (2 * M + 1) 1 -
          ((2 * M + 1 : ℕ) : ℂ) / 2‖ ≤
        28 * Real.sqrt ((2 * M + 1 : ℕ) * Real.sqrt (2 * M + 1 : ℕ)) :=
  ⟨n75_obsM71, fun M hM ↦ ⟨n77_ll_Vo_size M hM, n77_ll_Vo1_size M hM⟩⟩

end MockTheta.N77
