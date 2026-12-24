module

public import MockTheta.N75B3T234
public import MockTheta.N75B3D6
import Mathlib.Tactic

/-!
# v221 Theorem 234 and Corollary 88, given (L1) only

Theorem 234 for `J = 1` (`n75_b3_T234`): `n75_b3_T234_of` with the value `d⁻₀ = e^{iπ/4}3^{−1/12}`
(`n75_b3_d6_val`). Corollary 88 (`n75_b3_C88`): `N75.n75_b2_C88` with Theorem 234 and the identity
(L1) for the coefficients (`n75_b3_L1_seq`).
-/

@[expose] public section

open Complex Real Filter

noncomputable section

namespace MockTheta.N75

/-- **Theorem 234** of v221 for `J = 1`, given (L1): for `20 ≤ Σ ≤ 70`,
`−2p(n) = 𝔄_Σ(n) + S₆(n) + O(n^{−1}e^{√(Vn)/3})`.

Scope: `p` is the sequence of coefficients of `P` (`n75_b3_coeff p n75_b1_P`, a definition of
`p`); (L1) `θ₄𝒪 = v₁(−q) − 2P` is the hypothesis `n75_b1_L1` (literature); the statement is
`N75.n75_b2_T234 p` (`𝔄_Σ(n)` the complex integral `n75_b2_A`, the norm of the complex
difference). Only `J = 1` (`S₆`) is proved, not the series `C⁽⁶⁾_J` for `J ≥ 2`. Theorem 229 of
v216 (`N48.n48_T229`, through Corollary 87 (b), `n75_b1_C87b`), Lemmas P279, P280 and
`d⁺₀ = 0` (`N69.n69_d_dp0`) are the formalised ones; the value `d⁻₀ = e^{iπ/4}3^{−1/12}`, which
v216 only verifies numerically, is proved (`n75_b3_d6_val`); the proof is that of the text
(the sector at `ζ` with the Laplace bound and the Hankel contour of `N60.n60d_p199_a`, the
sector at `ζ̄` by conjugation, the arc at `−1`, the rest by Lemma P279 (b)).
[formalises: v221 Theorem 234 (J = 1, given L1)] -/
theorem n75_b3_T234 (p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P) (hL1 : n75_b1_L1) :
    n75_b2_T234 p :=
  n75_b3_T234_of p hp hL1 n75_b3_d6_val

/-- **Corollary 88** of v221, given (L1): for `20 ≤ Σ ≤ 70`, (i)
`−2p(n) = C_J(n) + S₆(n) + O(n^{−1}e^{x})` and (ii) `𝔄_Σ(n) = C_J(n) + O(n^{−1}e^{x})` are
equivalent; (ii) for one `Σ` is (ii) for all; the same with `o(n^{−1/2}e^{x})`; and (i) is
`c(n) − (−1)ⁿV₁(n) = C_J(n) + S₆(n) + O(n^{−1}e^{x})`.

Scope: `p`, `V₁` are the coefficients of `P`, `v₁` (`n75_b3_coeff`); (L1) for the functions is
`n75_b1_L1` (literature) and gives (L1) for the coefficients (`n75_b3_L1_seq`); Theorem 234 is
`n75_b3_T234`; the statements are those of `N75.n75_b2_C88` (see its scope line).
[formalises: v221 Corollary 88 (given L1)] -/
theorem n75_b3_C88 (V1 p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) (hL1 : n75_b1_L1) :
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
  n75_b2_C88 V1 p (n75_b3_L1_seq V1 p hp hv hL1) (n75_b3_T234 p hp hL1)

end MockTheta.N75
