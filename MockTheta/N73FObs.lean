module

public import MockTheta.LemmaP80
import Mathlib.Tactic

/-!
# v92 Observation M8 and v93 Observation M9: the negative halves as double sums

Both observations are, by their own headers, the two formulas of Theorem 103 of v96, which is
formalised in `MockTheta.Theorem103` and `MockTheta.LemmaP80` (by the power series proof of
v201). Here they are restated in the form of the observations:

* `n73f_observationM8`: `P = −½(Q;Q)∞·Σ_{a,b≥1} Q^{ab}/(Q;Q)_{a+b−1}` and, equivalently,
  `P = −Ĝ(−1)` with the double sum of Theorem 94 (b) of v92 at `k = 0`;
* `n73f_observationM9`: `P₃ = −Q⁻¹Ĝ(−1/Q)` with `Ĝ(−1/Q)` the double sum of M9;
* `n73f_theorem99` (v95), `n73f_theorem97` (v94): the conclusion `g = −f` of both.
-/

@[expose] public section

open PowerSeries
open scoped QTheory PowerSeries.DiscreteTopology

noncomputable section

namespace MockTheta.N73

open MockTheta.ZS

variable {K : Type*} [Field K]

/-- **Observation M8** (v92): `P(Q) = −½·(Q;Q)∞·Σ_{a,b≥1} Q^{ab}/(Q;Q)_{a+b−1}`, equivalently
`P = −Ĝ(−1)`.

Scope: in `K[[s]]` (`K` a field with `2 ≠ 0`), `Q = s²`, `P = P₁ = 𝒩⁻_{(3,1)}` the cone sum of v85
(`Nminus 3 1`); stated times `2`: `2P = −(Q)∞·D` with `D` the double sum (a `HasSum` over
`(a − 1, b − 1) ∈ ℕ²`), and `2P = −(Q)∞·G0 = −2Ĝ(−1)` with `G0` the sum
`Σ_{a≥1}[Σ_{b≥a} + Σ_{b≥a+1}]Q^{ab}/(Q)_{a+b−1}` of Theorem 94 (b) of v92. The remarks
"the open cone is `C(1)`" and "M2 of v85" are not formalised here.

[formalises: v92 Observation M8] -/
theorem n73f_observationM8 (h2 : (2 : K) ≠ 0) :
    (∃ D : K⟦X⟧, HasSum (fun p : ℕ × ℕ ↦
        (X : K⟦X⟧) ^ (2 * ((p.1 + 1) * (p.2 + 1))) * Pinv (p.1 + p.2 + 1)) D ∧
      2 * (Nminus 3 1 : K⟦X⟧) = -(PQ * D)) ∧
    2 * (Nminus 3 1 : K⟦X⟧) = -(PQ * G0) :=
  ⟨(theorem103 h2).1, (theorem103_v96 h2).1⟩

/-- **Observation M9** (v93), the identity: `P₃(Q) = −Q⁻¹·Ĝ(−1/Q)` with
`Ĝ(−1/Q) = (Q)∞·{Σ_{a≥1} Q^{1−a}[½Σ_{b=a}^{a+2} + Σ_{b≥a+3}]Q^{ab}/(Q)_{a+b−1} − ½Q − ½Q/(1 − Q)}`.

Scope: in `K[[s]]` (`K` a field with `2 ≠ 0`), `Q = s²`, `P₃ = 𝒩⁻_{(1,1)}` (`Nminus 1 1`); stated
times `2Q`: `2Q·P₃ = −(2(Q)∞·G1 − (Q)∞·G2)` with `G1 = Σ_{a≥1, b≥a}`, `G2 = Σ_{a∈ℤ}Σ_{b=a}^{a+2}` of
`Q^{1−a+ab}/(Q)_{a+b−1}` (the terms `a = 0` of `G2` are `Q + Q/(1 − Q)`, so `2G1 − G2` is twice the
brace of M9). Not formalised: the listed coefficients of `2P₃`, the positions of its odd
coefficients and the bound `8` on its coefficients up to `Q³⁰⁰⁰` (numerical observations).

[formalises: v93 Observation M9 (the identity)] -/
theorem n73f_observationM9 (h2 : (2 : K) ≠ 0) :
    2 * X ^ 2 * (Nminus 1 1 : K⟦X⟧) = -(2 * PQ * G1 - PQ * G2) :=
  (theorem103_v96 h2).2

/-- **Theorem 99** of v95: `g = −f`, that is `P₁(Q) = −Ĝ(−1)` and `P₃(Q) = −Q⁻¹·Ĝ(−1/Q)`.

Scope: the conclusion, as identities of formal power series in `K[[s]]` (`K` a field with
`2 ≠ 0`), `Q = s²`, in the form of `theorem103_v96` (the same statement as Theorem 103 of v96):
`2P₁ = −(Q)∞·G0`, `2Q·P₃ = −(2(Q)∞·G1 − (Q)∞·G2)`. The proof is v201's power series proof, not the
text's route through (A), (B) (Theorems 100, 101 of v96), Theorem 98 and Lemma P70; the identity
of functions on `|Q| < 1` follows since both sides are convergent power series.

[formalises: v95 Theorem 99] -/
theorem n73f_theorem99 (h2 : (2 : K) ≠ 0) :
    2 * (Nminus 3 1 : K⟦X⟧) = -(PQ * G0) ∧
      2 * X ^ 2 * (Nminus 1 1 : K⟦X⟧) = -(2 * PQ * G1 - PQ * G2) :=
  theorem103_v96 h2

/-- **Theorem 97** of v94: `g = −f`, that is Observations M8 and M9: `P₁(Q) = −Ĝ(−1)` and
`P₃(Q) = −Q⁻¹·Ĝ(−1/Q)`.

Scope: the conclusion, as in `n73f_theorem99` (formal power series in `K[[s]]`, `Q = s²`,
`2 ≠ 0` in `K`); proved without the hypotheses (A), (B), (Z) of the text (v201's proof).

[formalises: v94 Theorem 97] -/
theorem n73f_theorem97 (h2 : (2 : K) ≠ 0) :
    2 * (Nminus 3 1 : K⟦X⟧) = -(PQ * G0) ∧
      2 * X ^ 2 * (Nminus 1 1 : K⟦X⟧) = -(2 * PQ * G1 - PQ * G2) :=
  theorem103_v96 h2

end MockTheta.N73

end
