module

public import MockTheta.N25Defs
import Mathlib.Tactic

/-!
# v245, v247: the classical inputs as named hypotheses, and the mod-4 law

Statements (as `Prop`s) of the results that the arithmetic part of v245/v247 takes from the
literature or proves with modular forms, in the notation of `MockTheta.N25Defs`; the theorems of
the cluster that are not proved from first principles take them as explicit hypotheses.

* `n25_HypNeg5`: the number of representations of `M ≡ ±1 (mod 5)` by `s² + 5k²` is
  `2Σ_{d∣M} χ₋₄(d)χ₅(d)` (classical: the ideals of `ℤ[√−5]`, class number `2`, genus theory;
  for `M ≡ ±1 (mod 5)` every ideal of norm `M` is principal);
* `n25_HypP333`: v245 Lemma P333 (holomorphic projection of `θ₄(5τ)ℋ̂(τ)` and the valence
  formula on `X₀(400)`);
* `n25_Mod4Law c M`: the mod-4 law of v245 Theorem 264 for a coefficient sequence `c` and
  `M(n)`, in the form `c(n) ≡ [M = s²](−1)^{⌊2s/5⌋} + 2·#{d ∣ M_odd : d ≡ 3 (mod 4)} (mod 4)`.
-/

@[expose] public section

open Finset

namespace MockTheta.N25

/-- `χ₋₄(d)`: `1, −1` for `d ≡ 1, 3 (mod 4)`, `0` for even `d`. -/
def n25_χ4 (d : ℕ) : ℤ := if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0

/-- The integer points `(s, k)` with `s² + 5k² = M` (they lie in the box `|s|, |k| ≤ M`). -/
def n25_repNeg5 (M : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(M : ℤ)) M) ×ˢ (Icc (-(M : ℤ)) M)).filter fun p : ℤ × ℤ ↦
    p.1 ^ 2 + 5 * p.2 ^ 2 = (M : ℤ)

/-- **Representations by `s² + 5k²`** (classical): for `M ≡ ±1 (mod 5)`,
`#{(s, k) ∈ ℤ² : s² + 5k² = M} = 2Σ_{d∣M} χ₋₄(d)χ₅(d)`. (Dirichlet: the two classes
`x² + 5y²`, `2x² + 2xy + 3y²` of discriminant `−20` together represent `M` in
`2Σ_{d∣M} χ₋₂₀(d)` ways, and the second class does not represent `M ≡ ±1 (mod 5)`.) -/
def n25_HypNeg5 : Prop :=
  ∀ M : ℕ, (M % 5 = 1 ∨ M % 5 = 4) →
    ((n25_repNeg5 M).card : ℤ) =
      2 * ∑ d ∈ M.divisors, n25_χ4 d * QSeries.Arithmetic.GoldenInt.chi5 d

/-- **v245 Lemma P333** as a hypothesis: for `D ≡ 3 (mod 4)`, `(D/5) = +1`,
`Σ_{y∈ℤ} (−1)^y H(D − 5y²) + nh₅(D) = ¼Σ_{d∣D} (5/d)d` (the sum over `|y| ≤ D`; `H(N) = 0` for
`N ≤ 0`). -/
def n25_HypP333 : Prop :=
  ∀ D : ℕ, D % 4 = 3 → (D % 5 = 1 ∨ D % 5 = 4) →
    ∑ y ∈ Icc (-(D : ℤ)) D, (-1 : ℚ) ^ y.natAbs * n25_H (D - 5 * y ^ 2) + n25_nh5 D =
      (n25_σχ5 D : ℚ) / 4

/-- The mod-4 law of v245 Theorem 264 for a sequence `c` and `M(n)`:
`c(n) ≡ [M(n) = s²](−1)^{⌊2s/5⌋} + 2·#{d ∣ M(n)_odd : d ≡ 3 (mod 4)} (mod 4)` whenever
`M(n) > 0`. -/
def n25_Mod4Law (c : ℕ → ℤ) (M : ℕ → ℕ) : Prop :=
  ∀ n, 0 < M n → c n ≡ n25_sqTerm (M n) + 2 * (n25_d3 (n25_oddPart (M n)) : ℤ) [ZMOD 4]

end MockTheta.N25
