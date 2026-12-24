module

public import MockTheta.N27T67
import Mathlib.Tactic

/-!
# v72: Observations S3 and E and Theorem 63 (a)

For `Im x < 0`, `Q = e^{−2πix}`, `P = e^{πi/x}`, with `𝒩`, `ℳ`, `Ψ = 𝒩 + ℳ·G(−P)` of v72 §1
(`MockTheta.N27.n27_calN`, `n27_calM`, `n27_Psi`): Observation S3 is Theorem 67 of v73 and
Observation E is Theorem 64 of v73 (`MockTheta.N27.n27_theorem67`, `n27_theorem64`); Theorem 63
(a) is the comparison of the two in the frame `U₊, U₋`.
-/

@[expose] public section

open Complex
open scoped QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N18 MockTheta.N20 MockTheta.N26 MockTheta.N27

variable {x : ℂ}

/-- **Observation S3** (v72): for `Im x < 0`,
`Ψ = 𝒩 + ℳ·G(−P) = X(Q)·U₊(Q) + Y(Q)·U₋(Q)`, `X = 𝔰 + (−Q; Q)∞·𝔐`, `Y = −𝔨 + ½(−Q; Q)∞`.

Scope: the identity, without hypotheses; it is Theorem 67 of v73 (`n27_theorem67`), with its
scope (`Ψ` is `n27_Psi`, `X`, `Y` are `n18_X`, `n26_t75_Y`, `U_±` are `T5.cUp`, `T5.cUm`). The
numerical bullets (agreement at three `x`, the first coefficients) are not formalised as such.
[formalises: v72 Observation S3] -/
theorem n73d_observationS3 (hx : x.im < 0) :
    n27_Psi x = n18_X (n27_Q x) • T5.cUp (n27_Q x) + n26_t75_Y (n27_Q x) • T5.cUm (n27_Q x) :=
  (n27_theorem67 hx).2.2

/-- **Observation E** (v72): for `Im x < 0`, `ℳ(x)·V₊(−P) = κ₊(x)·U₊(Q)` and
`ℳ(x)·V₋(−P) = κ₋(x)·U₋(Q)`, `κ₊ = −(ix)^{−1/2}Q^{5/24}P^{−1/6}`, `κ₋ = i·Q^{−1/4}·κ₊`.

Scope: the two identities, without hypotheses; it is Theorem 64 of v73 (`n27_theorem64`), with
its scope. The remarks (periodicity, `𝔐` in Zwegers' notation) are not formalised.
[formalises: v72 Observation E] -/
theorem n73d_observationE (hx : x.im < 0) :
    n27_calM x (n20_Vp (-n27_P x)) = n27_kapP x • T5.cUp (n27_Q x) ∧
    n27_calM x (n20_Vm (-n27_P x)) = n27_kapM x • T5.cUm (n27_Q x) :=
  n27_theorem64 hx

/-- **Theorem 63 (a)** (v72): for `Im x < 0` and `𝒩 = n₊·U₊ + n₋·U₋`:
`X(Q) = n₊(x) + ½κ₊(x)·W(−P)` and `Y(Q) = n₋(x) + ½κ₋(x)·𝔱(−P)`.

Scope: without hypotheses (S3 and E are Theorems 67 and 64 of v73 in Lean); `n₊`, `n₋` are any
complex numbers with `𝒩 = n₊·U₊ + n₋·U₋` (they are unique: the frame has determinant `Q`).
[formalises: v72 Theorem 63 (a)] -/
theorem n73d_theorem63_a (hx : x.im < 0) (np nm : ℂ)
    (h : n27_calN x = np • T5.cUp (n27_Q x) + nm • T5.cUm (n27_Q x)) :
    n18_X (n27_Q x) = np + 1 / 2 * n27_kapP x * n18_W (-n27_P x) ∧
      n26_t75_Y (n27_Q x) = nm + 1 / 2 * n27_kapM x * n20_frt (-n27_P x) := by
  obtain ⟨h1, h2⟩ := (n27_theorem67 hx).2.1 np nm h
  exact ⟨by linear_combination -h1, by linear_combination -h2⟩

end MockTheta.N73
