module

public import MockTheta.N72P333
public import MockTheta.N25Main
public import QSeries.ClassNumber.ZagierTheorem
import Mathlib.Tactic

/-!
# v245 Lemma P333 and Theorem 266 without hypotheses

The odd Kronecker–Hurwitz relation (`QSeries.ClassNumber.khOdd`) discharges the hypothesis of
`n72_P333_of_KHOdd`, so v245 Lemma P333 holds (`n72_P333`), and with it v245 Theorem 266
(`n25_theorem266`).
-/

@[expose] public section

open Finset

namespace MockTheta.N72

open MockTheta.N25 QSeries.ClassNumber

/-- **v245 Lemma P333**: for every `D ≡ 3 (mod 4)` with `(D/5) = +1`,
`Σ_y (−1)^y H(D − 5y²) + nh₅(D) = σ₁^{χ₅}(D)/4` (`n25_HypP333`).

Scope: the proof replaces the holomorphic projection of the text by the Vignéras completion
`θ₄(5τ)Ĥ − N̂/160`, uses the Eisenstein series `(5/2πi)·R′/R` of the Rogers–Ramanujan ratio for
the right side, and the valence bound on `Γ₀(400)` with the coefficients below `130` checked by
kernel evaluation.
[formalises: v245 Lemma P333] -/
theorem n72_P333 : n25_HypP333 := n72_P333_of_KHOdd khOdd

/-- **v245 Theorem 266**: the statement of `n25_theorem266`, without hypotheses.

Scope: Lemma P333 is `n72_P333`; the other inputs are those of `n25_theorem266`.
[formalises: v245 Theorem 266] -/
theorem n72_theorem266 :
    (∀ k : ℕ, ∃ h s : ℤ, n25_H ((40 * k + 31 : ℕ) : ℤ) = h ∧ n25_σχ5 (40 * k + 31) = 2 * s ∧
      n25_cφ (8 * k + 6) ≡ 2 * h + s + 2 * n25_nh5 (40 * k + 31) +
        n25_conv n25_θ4c n25_cφ (8 * k + 6) [ZMOD 8]) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ h s : ℤ, n25_H ((40 * k - 1 : ℕ) : ℤ) = h ∧
      n25_σχ5 (40 * k - 1) = 2 * s ∧
      n25_cψ (8 * k) ≡ 2 * h + s + 2 * n25_nh5 (40 * k - 1) +
        n25_conv n25_θ4c n25_cψ (8 * k) [ZMOD 8]) :=
  n25_theorem266 n72_P333

end MockTheta.N72
