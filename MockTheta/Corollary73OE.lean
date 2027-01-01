module

public import MockTheta.Theorem197
import Mathlib.Tactic

/-!
# v210: Corollary 73 for the coefficients `OE(n)`, given Lemmas P240 and P241 (b) only

The hypotheses `Hyp195` and `Hyp197` of `MockTheta/Corollary73.lean` are discharged for the
coefficients `OE(n)` of `𝒪(q)` (`V189.OE`) by Theorem 195 (`theorem195`) and Theorem 197
(`hyp197`, with the coefficients `b_j` of Lemma P192 (a)). What remains assumed is the pair of
Lemmas P240 and P241 (b) (`Hyp240`, `Hyp241b`), which Theorem 221 needs.
-/

@[expose] public section

open Complex Real

noncomputable section

namespace MockTheta.V210

/-- Theorem 195 in the form of the hypothesis `Hyp195` of Corollary 73. -/
theorem hyp195 : Hyp195 (fun n ↦ (V189.OE n : ℝ)) :=
  ⟨theorem195.1, by simpa using theorem195.2.1, by simpa using theorem195.2.2.2⟩

/-- **Corollary 73 (a)** of v210 for `OE(n)`: `OE(n) = M_{J(n)}(n) + (−1)ⁿW*(n) + O(e^{0.994√n})`.

[formalises: v210 Corollary 73 (a)]

Scope: given Lemmas P240 and P241 (b) (`Hyp240`, `Hyp241b`, as in Theorem 221) only; `OE` the
coefficients of `𝒪(q)` (`V189.OE`), `W*(n)` the arc integral at `q = −1` (`Wstar`),
`J(n) = ⌊ρ/t_n⌋`, `V = Cl₂(π/3)`. Theorem 195 is the formalised `theorem195`. -/
theorem corollary73_a_OE {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) :
    ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(V189.OE n : ℂ) - MJn (Jn Vcl n) n - (-1) ^ n * Wstar Vcl n‖ ≤
        C * Real.exp (0.994 * √(n : ℝ)) := by
  simpa using corollary73_a hu hb hyp195

/-- **Corollary 73 (b)** of v210 for `OE(n)`: for every `J′ ≥ 1`,
`OE(n) = M_{J(n)}(n) + (−1)ⁿRe[(1 + i)(2/√3)^{1/2}Σ_{j<J′} b_jB_j(A₁, n)]
  + O(n^{−3/4−J′/2}e^{√(Vn)})`.

[formalises: v210 Corollary 73 (b)]

Scope: given Lemmas P240 and P241 (b) (`Hyp240`, `Hyp241b`) only; `OE` the coefficients of
`𝒪(q)` (`V189.OE`), `b_j` the coefficients of Lemma P192 (a) of v190 (`V190.bP`, the identification
with the recipe (R) not formalised), `B_j(A, n)` the circle integral `(1/2πi)∮e^{A/τ+nτ}τ^j dτ`
(its Bessel form not formalised). Theorem 197 is the formalised `theorem197`. -/
theorem corollary73_b_OE {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) (J : ℕ) (hJ : 1 ≤ J) :
    ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(V189.OE n : ℂ) - MJn (Jn Vcl n) n - (-1) ^ n * (WJ V190.bP J n : ℂ)‖ ≤
        C * (n : ℝ) ^ (-(3 / 4) - J / 2 : ℝ) * Real.exp (√(Vcl * n)) := by
  simpa using corollary73_b hu hb hyp197 J hJ

/-- **Corollary 73 (c)** of v210 for `OE(n)`:
`OE(n) = M_{J(n)}(n) + (−1)ⁿ(V/(6π²))^{1/4}n^{−3/4}e^{√(Vn)}[cos(√(Vn) + 3π/8) + O(n^{−1/2})]`.

[formalises: v210 Corollary 73 (c)]

Scope: given Lemmas P240 and P241 (b) (`Hyp240`, `Hyp241b`) only; `OE` the coefficients of
`𝒪(q)` (`V189.OE`); the error `O(n^{−1/2})` in the bracket is written as `O(n^{−5/4}e^{√(Vn)})`
outside it. Theorem 195 is the formalised `theorem195`. -/
theorem corollary73_c_OE {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) :
    ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(V189.OE n : ℂ) - MJn (Jn Vcl n) n - (-1) ^ n * (W0 n : ℂ)‖ ≤
        C * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (√(Vcl * n)) := by
  simpa using corollary73_c hu hb hyp195

end MockTheta.V210
