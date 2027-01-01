module

public import MockTheta.N75IH273
public import MockTheta.N75GC84
import Mathlib.Tactic

/-!
# v219 Theorem 232, Corollary 84 and v220 Corollary 85 from Lemma P273 (a), (b)

The statements of `N75GT232.lean` and `N75GC84.lean` with the hypothesis Lemma P273 (c)
(`n75_g_H273c`) replaced by Lemma P273 (a), (b) (`n75_i_H273b`), via `n75_i_H273c`.
-/

@[expose] public section

noncomputable section

namespace MockTheta.N75

/-- **Theorem 232** of v219, given Lemma P273 (a), (b): with `J = ⌊√n/2⌋`, `J₄ = ⌊√n/8⌋`,
`c(n) = C_J(n) + C⁽⁴⁾_{J₄}(n) + O(e^{0.4999√n})`.

Scope: as in `N75.n75_g_T232`; the hypothesis is the Laplace form of `G_{±z}` with
`ρ⁽⁴⁾ = 0.096`, `σ₁⁽⁴⁾ = 0.05`, `κ₀⁽⁴⁾ = 0.0392` (`n75_i_H273b`, Lemma P273 (a), (b) with the
power `t^{−1}`); part (c) is proved from it (`n75_i_H273c`).
[formalises: v219 Theorem 232 (given Lemma P273 a and b)] -/
theorem n75_i_T232 (H : n75_i_H273b) : n75_b2_T232 := n75_g_T232 (n75_i_H273c H)

/-- **Corollary 84** of v219, given (L1) and Lemma P273 (a), (b): for every `c′ ≥ 0.4999`,
`(−1)ⁿV₁(n) = C⁽⁴⁾_{J₄(n)}(n) + O(e^{c′√n})` if and only if `−2p(n) = C_{J(n)}(n) + O(e^{c′√n})`.

Scope: as in `N75.n75_g_C84`, with `n75_i_H273b` for `n75_g_H273c`.
[formalises: v219 Corollary 84 (given L1 and Lemma P273 a and b)] -/
theorem n75_i_C84 (V1 p : ℕ → ℝ) (hL1 : n75_b2_L1 V1 p) (H : n75_i_H273b) {c : ℝ}
    (hc : 0.4999 ≤ c) :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(-1) ^ n * V1 n - n75_b2_C4 (n75_b2_J4 n) n| ≤ K * Real.exp (c * √(n : ℝ))) ↔
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |-2 * p n - N71.n71_f_C n| ≤ K * Real.exp (c * √(n : ℝ)) :=
  n75_g_C84 V1 p hL1 (n75_i_H273c H) hc

/-- **Corollary 85 (b)** of v220, given (L1) and Lemma P273 (a), (b):
`(−1)ⁿV₁(n) = C⁽⁴⁾_{J₄(n)}(n) + O(e^{0.4999√n})`.

Scope: as in `N75.n75_g_C85b`, with `n75_i_H273b` for `n75_g_H273c`.
[formalises: v220 Corollary 85 (b, given L1 and Lemma P273 a and b)] -/
theorem n75_i_C85b (V1 p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) (hL1 : n75_b1_L1) (H : n75_i_H273b) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(-1) ^ n * V1 n - n75_b2_C4 (n75_b2_J4 n) n| ≤ K * Real.exp (0.4999 * √(n : ℝ)) :=
  n75_g_C85b V1 p hp hv hL1 (n75_i_H273c H)

/-- **Corollary 85** of v220, both parts, given (L1) and Lemma P273 (a), (b).

Scope: as in `N75.n75_g_C85`, with `n75_i_H273b` for `n75_g_H273c`.
[formalises: v220 Corollary 85 (given L1 and Lemma P273 a and b)] -/
theorem n75_i_C85 (V1 p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) (hL1 : n75_b1_L1) (H : n75_i_H273b) :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - N71.n71_f_C n - (-1) ^ n * V1 n| ≤ K * Real.exp (0.4999 * √(n : ℝ))) ∧
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(-1) ^ n * V1 n - n75_b2_C4 (n75_b2_J4 n) n| ≤ K * Real.exp (0.4999 * √(n : ℝ)) :=
  n75_g_C85 V1 p hp hv hL1 (n75_i_H273c H)

end MockTheta.N75
