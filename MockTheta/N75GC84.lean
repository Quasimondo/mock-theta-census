module

public import MockTheta.N75GT232
import Mathlib.Tactic

/-!
# v219 Corollary 84 and v220 Corollary 85 with Theorem 232 from Lemma P273 (c)

The bookkeeping of `MockTheta/N75B2C84.lean` (`N75.n75_b2_C84`, `n75_b2_C85b`, `n75_b2_C85`) with
Theorem 232 supplied by `n75_g_T232` (given Lemma P273 (c), `n75_g_H273c`) and, for Corollary 85,
Theorem 233 by `N75.n75_b3_T233` (given (L1) for the functions, `N75.n75_b1_L1`).
-/

@[expose] public section

noncomputable section

namespace MockTheta.N75

/-- **Corollary 84** of v219, given (L1) and Lemma P273 (c): for every `c′ ≥ 0.4999`,
`(−1)ⁿV₁(n) = C⁽⁴⁾_{J₄(n)}(n) + O(e^{c′√n})` if and only if `−2p(n) = C_{J(n)}(n) + O(e^{c′√n})`.

Scope: `V₁`, `p` are arbitrary real sequences with Ramanujan's identity (L1) for the
coefficients (`n75_b2_L1`), as in `N75.n75_b2_C84`; Theorem 232 is `n75_g_T232`, so Lemma P273
(c) (`n75_g_H273c`) is the remaining hypothesis.
[formalises: v219 Corollary 84 (given L1 and Lemma P273)] -/
theorem n75_g_C84 (V1 p : ℕ → ℝ) (hL1 : n75_b2_L1 V1 p) (H : n75_g_H273c) {c : ℝ}
    (hc : 0.4999 ≤ c) :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(-1) ^ n * V1 n - n75_b2_C4 (n75_b2_J4 n) n| ≤ K * Real.exp (c * √(n : ℝ))) ↔
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |-2 * p n - N71.n71_f_C n| ≤ K * Real.exp (c * √(n : ℝ)) :=
  n75_b2_C84 V1 p hL1 (n75_g_T232 H) hc

/-- **Corollary 85 (b)** of v220, given (L1) and Lemma P273 (c):
`(−1)ⁿV₁(n) = C⁽⁴⁾_{J₄(n)}(n) + O(e^{0.4999√n})`.

Scope: `p`, `V₁` are the coefficients of `P`, `v₁` (`n75_b3_coeff`); (L1) for the functions is
`n75_b1_L1` (literature, Andrews), which gives (L1) for the coefficients (`n75_b3_L1_seq`);
Theorem 233 is `n75_b3_T233`, Theorem 232 is `n75_g_T232` (given Lemma P273 (c),
`n75_g_H273c`).
[formalises: v220 Corollary 85 (b, given L1 and Lemma P273)] -/
theorem n75_g_C85b (V1 p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) (hL1 : n75_b1_L1) (H : n75_g_H273c) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(-1) ^ n * V1 n - n75_b2_C4 (n75_b2_J4 n) n| ≤ K * Real.exp (0.4999 * √(n : ℝ)) :=
  n75_b2_C85b V1 p (n75_b3_L1_seq V1 p hp hv hL1) (n75_g_T232 H) (n75_b3_T233 p hp hL1)

/-- **Corollary 85** of v220, both parts, given (L1) and Lemma P273 (c): (a)
`c(n) = C_J(n) + (−1)ⁿV₁(n) + O(e^{0.4999√n})`; (b) `(−1)ⁿV₁(n) = C⁽⁴⁾_{J₄}(n) + O(e^{0.4999√n})`.

Scope: as in `n75_g_C85b`; part (a) needs only (L1) (`N75.n75_b3_C85a`).
[formalises: v220 Corollary 85 (given L1 and Lemma P273)] -/
theorem n75_g_C85 (V1 p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) (hL1 : n75_b1_L1) (H : n75_g_H273c) :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - N71.n71_f_C n - (-1) ^ n * V1 n| ≤ K * Real.exp (0.4999 * √(n : ℝ))) ∧
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(-1) ^ n * V1 n - n75_b2_C4 (n75_b2_J4 n) n| ≤ K * Real.exp (0.4999 * √(n : ℝ)) :=
  n75_b2_C85 V1 p (n75_b3_L1_seq V1 p hp hv hL1) (n75_g_T232 H) (n75_b3_T233 p hp hL1)

end MockTheta.N75
