module

public import MockTheta.N77AL1
public import MockTheta.N75KP273
public import MockTheta.N75B3T233
import Mathlib.Tactic

/-!
# v220 Theorem 233, Corollary 85 and v219 Corollary 84 without the hypothesis (L1)

`N75.n75_b3_T233`, `n75_b3_C85a`, `n75_k_C84`, `n75_k_C85b`, `n75_k_C85` take Ramanujan's
identity (L1) of v192 as a hypothesis (for the functions, `n75_b1_L1`, or for the coefficients,
`n75_b2_L1`); it is proved in `MockTheta/N77AL1.lean` (`n77_a_L1`), and for the coefficients it
follows by `N75.n75_b3_L1_seq`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.V215 MockTheta.N44 MockTheta.N75

/-- (L1) for the coefficients: `−2p(n) = c(n) − (−1)ⁿV₁(n)` for the coefficients `p`, `V₁` of
`P`, `v₁` (`N75.n75_b2_L1`). -/
theorem n77_a_L1_seq (V1 p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) : n75_b2_L1 V1 p :=
  n75_b3_L1_seq V1 p hp hv n77_a_L1

/-- **Theorem 233** of v220: with `J = ⌊√n/2⌋`, `−2p(n) = C_J(n) + O(e^{0.4999√n})` for the
coefficients `p(n)` of `P`.

Scope: as in `N75.n75_b3_T233` (`p` is defined by `n75_b3_coeff p n75_b1_P`; the arc at `−1` of
width `√224·t`), with (L1) proved (`n77_a_L1`); this supersedes `N75.n75_b3_T233`.
[formalises: v220 Theorem 233] -/
theorem n77_a_T233 (p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P) : n75_b2_T233 p :=
  n75_b3_T233 p hp n77_a_L1

/-- **Corollary 85 (a)** of v220: `c(n) = C_J(n) + (−1)ⁿV₁(n) + O(e^{0.4999√n})`.

Scope: `p`, `V₁` are the coefficients of `P`, `v₁` (`n75_b3_coeff`); (L1) is `n77_a_L1`; this
supersedes `N75.n75_b3_C85a`.
[formalises: v220 Corollary 85 (a)] -/
theorem n77_a_C85a (V1 p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - N71.n71_f_C n - (-1) ^ n * V1 n| ≤ K * Real.exp (0.4999 * √(n : ℝ)) :=
  n75_b3_C85a V1 p hp hv n77_a_L1

/-- **Corollary 84** of v219: for every `c′ ≥ 0.4999`,
`(−1)ⁿV₁(n) = C⁽⁴⁾_{J₄(n)}(n) + O(e^{c′√n})` if and only if `−2p(n) = C_{J(n)}(n) + O(e^{c′√n})`.

Scope: `p`, `V₁` are the coefficients of `P`, `v₁` (`n75_b3_coeff`), so (L1) for the
coefficients holds (`n77_a_L1_seq`); otherwise as in `N75.n75_k_C84` (Lemma P273 proved); this
supersedes `N75.n75_k_C84`.
[formalises: v219 Corollary 84] -/
theorem n77_a_C84 (V1 p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) {c : ℝ} (hc : 0.4999 ≤ c) :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(-1) ^ n * V1 n - n75_b2_C4 (n75_b2_J4 n) n| ≤ K * Real.exp (c * √(n : ℝ))) ↔
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |-2 * p n - N71.n71_f_C n| ≤ K * Real.exp (c * √(n : ℝ)) :=
  n75_k_C84 V1 p (n77_a_L1_seq V1 p hp hv) hc

/-- **Corollary 85 (b)** of v220: `(−1)ⁿV₁(n) = C⁽⁴⁾_{J₄(n)}(n) + O(e^{0.4999√n})`.

Scope: as in `N75.n75_k_C85b` (Lemma P273 proved), with (L1) proved (`n77_a_L1`); this
supersedes `N75.n75_k_C85b`.
[formalises: v220 Corollary 85 (b)] -/
theorem n77_a_C85b (V1 p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(-1) ^ n * V1 n - n75_b2_C4 (n75_b2_J4 n) n| ≤ K * Real.exp (0.4999 * √(n : ℝ)) :=
  n75_k_C85b V1 p hp hv n77_a_L1

/-- **Corollary 85** of v220, both parts.

Scope: as in `N75.n75_k_C85` (Lemma P273 proved), with (L1) proved (`n77_a_L1`); this
supersedes `N75.n75_k_C85`.
[formalises: v220 Corollary 85] -/
theorem n77_a_C85 (V1 p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - N71.n71_f_C n - (-1) ^ n * V1 n| ≤ K * Real.exp (0.4999 * √(n : ℝ))) ∧
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(-1) ^ n * V1 n - n75_b2_C4 (n75_b2_J4 n) n| ≤ K * Real.exp (0.4999 * √(n : ℝ)) :=
  n75_k_C85 V1 p hp hv n77_a_L1

end MockTheta.N77
