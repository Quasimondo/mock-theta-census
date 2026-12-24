module

public import MockTheta.N74JAlphaP
public import MockTheta.N74HM21

/-!
# v113 Observation M21, all formulas

Combines `n74_h_obsM21_part` (`MockTheta/N74HM21.lean`: the formula for `ℱ(−1)` and
`α₋(p) = α₊(−p)`) with the product formulas for `α₊` (`n74_j_alpha_plus`), `β₊`
(`n74_j_beta_plus`) and the false theta formula for `β₋` (`n74_j_beta_minus`).
-/

open Finset
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.N74

open MockTheta.Theorem31 QSeries.Identities MockTheta.V113

variable {K : Type*} [Field K]

/-- **Observation M21 (v113)**, all four formulas: `ℱ(−1) = (1 − p)Σ_j (−1)ʲp^{j(3j+2)}(1 +
p^{2j+1})`, `α₋(p) = α₊(−p)` termwise,
`α₊ = (p¹⁴; p²⁸)_∞/Π_{n ≡ ±3,±4,±5,±7,±8,±9,±11 (28)} (1 − pⁿ)`,
`β₊ = Q^{1/2}/[Π_{m≢0,±4 (14)} (1 − Q^m) · Π_{m≡±5 (14)} (1 − Q^m)]` (`Q = p²`) and
`β₋ = Σ_{j≥0} (−1)ʲ(p^{21j²+11j+1} + p^{21j²+17j+3} + p^{21j²+25j+7} + p^{21j²+31j+11})`.

Scope: formal, in `K⸨X⸩` over any field `K` with `p = X` (`pp`), `Q^{1/2} = p`, sums unordered in
the `X`-adic topology, the products multiplied out instead of divided. The addendum's `|p| < 1`
and its power series checks are not restated; the analytic versions (by absolute convergence)
are not formalised.
[formalises: v113 Observation M21] -/
theorem n74_j_obsM21 :
    ((Summable (fun j : ℕ ↦ (-1 : K⸨X⸩) ^ j * pp ^ (j * (3 * j + 2)) * (1 + pp ^ (2 * j + 1))) ∧
      ve_F (-1 : K⸨X⸩) =
        (1 - pp) * ∑' j : ℕ, (-1 : K⸨X⸩) ^ j * pp ^ (j * (3 * j + 2)) * (1 + pp ^ (2 * j + 1)))
      ∧ ∀ l : ℕ, ve_αt (1 : K⸨X⸩) l = n74_h_alphaTerm pp l ∧
        ve_αt (-1 : K⸨X⸩) l = n74_h_alphaTerm (-pp) l) ∧
    ve_α (1 : K⸨X⸩) *
        ∏ a ∈ ({3, 4, 5, 7, 8, 9, 11, 17, 19, 20, 21, 23, 24, 25} : Finset ℕ),
          ((pp : K⸨X⸩) ^ a; (pp : K⸨X⸩) ^ 28)_∞ = ((pp : K⸨X⸩) ^ 14; (pp : K⸨X⸩) ^ 28)_∞ ∧
    ve_β (1 : K⸨X⸩) *
        (∏ m ∈ (range 14).filter (fun m ↦ m ≠ 0 ∧ m ≠ 4 ∧ m ≠ 10),
          (((pp : K⸨X⸩) ^ 2) ^ m; ((pp : K⸨X⸩) ^ 2) ^ 14)_∞) *
        ((((pp : K⸨X⸩) ^ 2) ^ 5; ((pp : K⸨X⸩) ^ 2) ^ 14)_∞ *
          (((pp : K⸨X⸩) ^ 2) ^ 9; ((pp : K⸨X⸩) ^ 2) ^ 14)_∞) = pp ∧
    (Summable (fun j : ℕ ↦ (-1 : K⸨X⸩) ^ j * (pp ^ (21 * j ^ 2 + 11 * j + 1) +
      pp ^ (21 * j ^ 2 + 17 * j + 3) + pp ^ (21 * j ^ 2 + 25 * j + 7) +
        pp ^ (21 * j ^ 2 + 31 * j + 11))) ∧
    ve_β (-1 : K⸨X⸩) = ∑' j : ℕ, (-1 : K⸨X⸩) ^ j * (pp ^ (21 * j ^ 2 + 11 * j + 1) +
      pp ^ (21 * j ^ 2 + 17 * j + 3) + pp ^ (21 * j ^ 2 + 25 * j + 7) +
        pp ^ (21 * j ^ 2 + 31 * j + 11))) :=
  ⟨n74_h_obsM21_part, n74_j_alpha_plus, n74_j_beta_plus, n74_j_beta_minus⟩

end MockTheta.N74
