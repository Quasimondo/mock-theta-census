module

public import MockTheta.N72P330
public import MockTheta.N42T246
public import QSeries.ClassNumber.ZagierTheorem
import Mathlib.Tactic

/-!
# v244 Lemma P330 and its consequences without hypotheses

The odd Kronecker–Hurwitz relation (`QSeries.ClassNumber.khOdd`) discharges the hypothesis of
`n72_P330_of_KHOdd`, so v244 Lemma P330 holds (`n72_P330`). With it, the conditional
formalisations of v244 Theorem 263 (`n25_theorem263`), v235 Theorem 246, Corollary 100 and v244
Corollary 106 (`n42_theorem246`, `n42_corollary100`, `n42_corollary106`, through
`n40_parP330_of_hyp` and `n42_parP330W_of`) become unconditional.
-/

@[expose] public section

open Finset PowerSeries

namespace MockTheta.N72

open MockTheta.N25 MockTheta.N40 MockTheta.N42 MockTheta.N38 QSeries.ClassNumber

/-- **v244 Lemma P330**: for every `D ≡ 3 (mod 4)` with `(D/5) = +1`,
`Σ_y (−1)^y H(D − 15y²) = Σ_{15y² − x² = D, y > 0, 0 < x < 3y} (−1)^{y−1}(3y − x)`
(`n25_HypP330`).

Scope: the proof replaces the holomorphic projection of the text by the Vignéras completion
`θ₄(15τ)Ĥ − N̂/120` (holomorphic by cancellation), with Zagier's law of `Ĥ` proved by the
Kronecker–Hurwitz relations and the completed `|a − b|`-series, and the valence bound on
`Γ₀(1200)` with the coefficients below `600` checked by kernel evaluation.
[formalises: v244 Lemma P330] -/
theorem n72_P330 : n25_HypP330 := n72_P330_of_KHOdd khOdd

/-- **v244 Theorem 263**: (M0), (M0′) for `n ≥ 1` and (M1), (M1′) for `n ≥ 0`, as in
`n25_theorem263`, without hypotheses.

Scope: Lemma P330 is `n72_P330`; the other inputs are those of `n25_theorem263`.
[formalises: v244 Theorem 263] -/
theorem n72_theorem263 :
    (∀ n : ℕ, 1 ≤ n → ∃ h : ℤ, n25_H (60 * (n : ℤ) - 1) = h ∧
      n25_dcψ0 n ≡ h + 2 * (n25_dA0 (60 * n - 1) : ℤ) [ZMOD 4] ∧
      n25_dcψ0 n + n25_dcF3 n ≡
        h + ((n25_dA0 (60 * n - 1) : ℤ) + n25_dB0 (60 * n - 1)) [ZMOD 4]) ∧
    ∀ n : ℕ, ∃ h : ℤ, n25_H (60 * (n : ℤ) + 11) = h ∧
      n25_dcψ1 n ≡ h + 2 * (n25_dB1 (60 * n + 11) : ℤ) [ZMOD 4] ∧
      n25_dcψ1 n + n25_dcF1 n ≡
        h + ((n25_dA1 (60 * n + 11) : ℤ) + n25_dB1 (60 * n + 11)) [ZMOD 4] :=
  n25_theorem263 n72_P330

lemma n72_parP330W : n42_ParP330W := n42_parP330W_of (n40_parP330_of_hyp n72_P330)

/-- **v235 Theorem 246**: the statement of `n42_theorem246` (both parts, four sequences),
without hypotheses.

Scope: the hypothesis `n42_ParP330W` of `n42_theorem246` follows from `n72_P330`.
[formalises: v235 Theorem 246] -/
theorem n72_theorem246 :
    (∀ n : ℕ, 1 ≤ n → n25_Law246 (n25_dcψ0 n) (60 * n - 1)) ∧
    (∀ n : ℕ, n25_Law246 (n25_dcψ1 n) (60 * n + 11)) ∧
    (∀ m : ℕ, n25_Law246 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1)) ∧
    ∀ m : ℕ, n25_Law246 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) :=
  n42_theorem246 n72_parP330W

/-- **v235 Corollary 100**: the statement of `n42_corollary100`, without hypotheses.

Scope: the hypothesis `n42_ParP330W` of `n42_corollary100` follows from `n72_P330`.
[formalises: v235 Corollary 100] -/
theorem n72_corollary100 :
    (∀ n : ℕ, 1 ≤ n → n25_kLaw100 (n25_dcψ0 n) (60 * n - 1)) ∧
    (∀ n : ℕ, n25_kLaw100 (n25_dcψ1 n) (60 * n + 11)) ∧
    (∀ m : ℕ, n25_kLaw100 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1)) ∧
    ∀ m : ℕ, n25_kLaw100 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) :=
  n42_corollary100 n72_parP330W

/-- **v244 Corollary 106**: the statement of `n42_corollary106`, without hypotheses.

Scope: the hypothesis `n42_ParP330W` of `n42_corollary106` follows from `n72_P330`.
[formalises: v244 Corollary 106] -/
theorem n72_corollary106 :
    (∀ n : ℕ, 1 ≤ n → (Odd (n25_dcψ0 n) ↔ n25_kOne (60 * n - 1)) ∧
      n25_kLaw246 (n25_dcψ0 n) (60 * n - 1) ∧ n25_kLaw100 (n25_dcψ0 n) (60 * n - 1)) ∧
    (∀ n : ℕ, (Odd (n25_dcψ1 n) ↔ n25_kOne (60 * n + 11)) ∧
      n25_kLaw246 (n25_dcψ1 n) (60 * n + 11) ∧ n25_kLaw100 (n25_dcψ1 n) (60 * n + 11)) ∧
    (∀ m : ℕ, (Odd (coeff (2 * m + 1) n25_gf0) ↔ n25_kOne (60 * (2 * m + 1) - 1)) ∧
      n25_kLaw246 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1) ∧
      n25_kLaw100 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1)) ∧
    ∀ m : ℕ, (Odd (coeff (2 * m) n25_gf1) ↔ n25_kOne (60 * (2 * m) + 11)) ∧
      n25_kLaw246 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) ∧
      n25_kLaw100 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) :=
  n42_corollary106 n72_parP330W

end MockTheta.N72
