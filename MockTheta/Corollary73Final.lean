module

public import MockTheta.Corollary73OE
public import MockTheta.LemmaP241bFinal
import Mathlib.Tactic

/-!
# v210: Corollary 73 for the coefficients `OE(n)`, without hypotheses

The hypotheses `Hyp240`, `Hyp241b` of `MockTheta/Corollary73OE.lean` hold for the function
`u = uL` constructed for Lemma P240 (`hyp240_uL`, `hyp241b_uL`).
-/

@[expose] public section

open Complex Real

noncomputable section

namespace MockTheta.V210

/-- **Corollary 73 (a)** of v210 for `OE(n)`: `OE(n) = M_{J(n)}(n) + (−1)ⁿW*(n) + O(e^{0.994√n})`.

[formalises: v210 Corollary 73 (a)]

Scope: without hypotheses; `OE` the coefficients of `𝒪(q)` (`V189.OE`), `W*(n)` the arc integral
at `q = −1` (`Wstar`), `J(n) = ⌊ρ/t_n⌋`, `V = Cl₂(π/3)`, `M_J` with the coefficients `a_j` of
Lemma P192 (b) of v190. Lemmas P240 and P241 (b) are `lemmaP240` (`uL`) and `lemmaP241_b`. -/
theorem corollary73_a_final :
    ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(V189.OE n : ℂ) - MJn (Jn Vcl n) n - (-1) ^ n * Wstar Vcl n‖ ≤
        C * Real.exp (0.994 * √(n : ℝ)) :=
  corollary73_a_OE hyp240_uL hyp241b_uL

/-- **Corollary 73 (b)** of v210 for `OE(n)`: for every `J′ ≥ 1`,
`OE(n) = M_{J(n)}(n) + (−1)ⁿRe[(1 + i)(2/√3)^{1/2}Σ_{j<J′} b_jB_j(A₁, n)]
  + O(n^{−3/4−J′/2}e^{√(Vn)})`.

[formalises: v210 Corollary 73 (b)]

Scope: without hypotheses; `OE` the coefficients of `𝒪(q)` (`V189.OE`), `b_j` the coefficients of
Lemma P192 (a) of v190 (`V190.bP`, the identification with the recipe (R) not formalised),
`B_j(A, n)` the circle integral `(1/2πi)∮e^{A/τ+nτ}τ^j dτ` (its Bessel form not formalised). -/
theorem corollary73_b_final (J : ℕ) (hJ : 1 ≤ J) :
    ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(V189.OE n : ℂ) - MJn (Jn Vcl n) n - (-1) ^ n * (WJ V190.bP J n : ℂ)‖ ≤
        C * (n : ℝ) ^ (-(3 / 4) - J / 2 : ℝ) * Real.exp (√(Vcl * n)) :=
  corollary73_b_OE hyp240_uL hyp241b_uL J hJ

/-- **Corollary 73 (c)** of v210 for `OE(n)`:
`OE(n) = M_{J(n)}(n) + (−1)ⁿ(V/(6π²))^{1/4}n^{−3/4}e^{√(Vn)}[cos(√(Vn) + 3π/8) + O(n^{−1/2})]`.

[formalises: v210 Corollary 73 (c)]

Scope: without hypotheses; `OE` the coefficients of `𝒪(q)` (`V189.OE`); the error `O(n^{−1/2})`
in the bracket is written as `O(n^{−5/4}e^{√(Vn)})` outside it. -/
theorem corollary73_c_final :
    ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(V189.OE n : ℂ) - MJn (Jn Vcl n) n - (-1) ^ n * (W0 n : ℂ)‖ ≤
        C * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (√(Vcl * n)) :=
  corollary73_c_OE hyp240_uL hyp241b_uL

end MockTheta.V210
