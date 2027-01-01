module

public import MockTheta.N72Whole333
public import MockTheta.N72T270
import Mathlib.Tactic

/-!
# v247 Corollary 111 without hypotheses

v245 Lemma P333 (`n72_P333`) and v247 Theorem 270 (1) (`n72_T270`) discharge both hypotheses of
`n25_corollary111`.
-/

@[expose] public section

open Finset

namespace MockTheta.N72

open MockTheta.N25

/-- **v247 Corollary 111**: the congruence of v245 Theorem 266 also holds for `n = 8k + 2`,
`D = 40k + 11`, `f = φ₁₀` and for `n = 8k + 4`, `D = 40k + 19`, `f = ψ₁₀` (`k ≥ 0`):
`c(f; n) ≡ 2H(D) + ½σ₁^{χ₅}(D) + 2nh₅(D) + (θ₄f)[n] (mod 8)` (statement of `n25_corollary111`).

Scope: Lemma P333 is `n72_P333`, the congruence of Theorem 270 (1) is `n72_T270`; the other
inputs are those of `n25_corollary111`.
[formalises: v247 Corollary 111] -/
theorem n72_corollary111 :
    (∀ k : ℕ, ∃ h s : ℤ, n25_H ((40 * k + 11 : ℕ) : ℤ) = h ∧ n25_σχ5 (40 * k + 11) = 2 * s ∧
      n25_cφ (8 * k + 2) ≡ 2 * h + s + 2 * n25_nh5 (40 * k + 11) +
        n25_conv n25_θ4c n25_cφ (8 * k + 2) [ZMOD 8]) ∧
    (∀ k : ℕ, ∃ h s : ℤ, n25_H ((40 * k + 19 : ℕ) : ℤ) = h ∧ n25_σχ5 (40 * k + 19) = 2 * s ∧
      n25_cψ (8 * k + 4) ≡ 2 * h + s + 2 * n25_nh5 (40 * k + 19) +
        n25_conv n25_θ4c n25_cψ (8 * k + 4) [ZMOD 8]) :=
  n25_corollary111 n72_P333 n72_T270

end MockTheta.N72
