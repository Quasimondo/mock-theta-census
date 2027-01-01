module

public import MockTheta.N77AL1
public import MockTheta.N75TT234
import Mathlib.Tactic

/-!
# v221 Theorem 234 and Corollary 88 without the hypothesis (L1)

`N75.n75_t_T234`, `n75_b3_T234` and `n75_b3_C88` take Ramanujan's identity (L1) of v192 as the
hypothesis `n75_b1_L1`; it is proved in `MockTheta/N77AL1.lean` (`n77_a_L1`).
-/

@[expose] public section

open Complex Real Set Filter Topology Finset

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.V215 MockTheta.N60 MockTheta.N71 MockTheta.N44 MockTheta.N75

/-- **Theorem 234** of v221: for every fixed `J ≥ 1` and `20 ≤ Σ ≤ 70`,
`−2p(n) = 𝔄_Σ(n) + C⁽⁶⁾_J(n) + O(n^{−(J+1)/2}e^{√(Vn)/3})`; for `J = 1`,
`−2p(n) = 𝔄_Σ(n) + S₆(n) + O(n^{−1}e^{√(Vn)/3})`.

Scope: as in `N75.n75_t_T234` (`p` defined by `n75_b3_coeff p n75_b1_P`; `𝔄_Σ(n)` the complex
integral `n75_b2_A`, the norm of the complex difference), with (L1) proved (`n77_a_L1`); this
supersedes `N75.n75_t_T234` and `N75.n75_b3_T234`.
[formalises: v221 Theorem 234] -/
theorem n77_a_T234 (p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P) :
    (∀ J : ℕ, 1 ≤ J → ∀ S : ℝ, 20 ≤ S → S ≤ 70 → ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖((-2 * p n : ℝ) : ℂ) - n75_b2_A S n - (n75_t_C6 J n : ℂ)‖ ≤
        K * (((√(n : ℝ))⁻¹) ^ (J + 1) * Real.exp (n75_b2_x6 n))) ∧
    n75_b2_T234 p :=
  n75_t_T234 p hp n77_a_L1

/-- **Corollary 88** of v221: for `20 ≤ Σ ≤ 70`, (i) `−2p(n) = C_J(n) + S₆(n) + O(n^{−1}e^{x})`
and (ii) `𝔄_Σ(n) = C_J(n) + O(n^{−1}e^{x})` are equivalent; (ii) for one `Σ` is (ii) for all;
the same with `o(n^{−1/2}e^{x})`; and (i) is
`c(n) − (−1)ⁿV₁(n) = C_J(n) + S₆(n) + O(n^{−1}e^{x})`.

Scope: `p`, `V₁` are the coefficients of `P`, `v₁` (`n75_b3_coeff`); the statements are those
of `N75.n75_b2_C88`; (L1) is `n77_a_L1`; this supersedes `N75.n75_b3_C88`.
[formalises: v221 Corollary 88] -/
theorem n77_a_C88 (V1 p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) :
    (∀ S : ℝ, 20 ≤ S → S ≤ 70 → (n75_b2_C88i p ↔ n75_b2_C88ii S)) ∧
    (∀ S S' : ℝ, 20 ≤ S → S ≤ 70 → 20 ≤ S' → S' ≤ 70 → (n75_b2_C88ii S ↔ n75_b2_C88ii S')) ∧
    (∀ S : ℝ, 20 ≤ S → S ≤ 70 →
      ((∀ ε > 0, ∀ᶠ n : ℕ in atTop, |-2 * p n - N71.n71_f_C n - n75_b2_S6 n| ≤
          ε * ((√(n : ℝ))⁻¹ * Real.exp (n75_b2_x6 n))) ↔
        ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ‖n75_b2_A S n - (N71.n71_f_C n : ℂ)‖ ≤
          ε * ((√(n : ℝ))⁻¹ * Real.exp (n75_b2_x6 n)))) ∧
    (n75_b2_C88i p ↔ ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - (-1) ^ n * V1 n - N71.n71_f_C n - n75_b2_S6 n| ≤
        K * ((n : ℝ)⁻¹ * Real.exp (n75_b2_x6 n))) :=
  n75_b3_C88 V1 p hp hv n77_a_L1

end MockTheta.N77
