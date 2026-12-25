module

public import MockTheta.R161
public import QSeries.Analytic.BlochWigner
import Mathlib.Tactic

/-!
# Lemma P157 (v161), whole: the saddle volumes vanish

`lemmaP157_alg` (`R161.lean`) has the algebraic part. With the Bloch–Wigner dilogarithm `D` of
`QSeries.Analytic.BlochWigner` (`D(z̄) = −D(z)`, `D = 0` on `ℝ`), the two remaining statements:
`D(−x) + D(−y) = 0` at the two solutions of (i), and `D` vanishes on the real line (ii).
-/

@[expose] public section

open Complex ComplexConjugate QSeries.Analytic

namespace MockTheta.K2P157

/-- **Lemma P157** (v161), whole: for `a = c = 2`, `b = −1`, `s₁ = s₂ = 1`, `ε₁ = ε₂ = 1`:
(i) the solutions of `x²/y = 1 + x`, `y²/x = 1 + y` with `xy ≠ 0` are `x = (−1 ± i)/2`, `y = x̄`,
and `D(−x) + D(−y) = 0`; (ii) the solutions of `x² = 1 + x` are real, and `D` vanishes on the real
line.

Scope: in `ℂ`; `D` is `QSeries.Analytic.blochWigner`: `Im Li₂(z) + arg(1 − z)·log|z|` with
`Li₂(z) = Σ zⁿ/n²` for `|z| ≤ 1` and `−D(1/z)` for `|z| > 1` (the inversion relation used as the
definition outside the closed disc; the points `−x` of (i) have `|−x| = 1/√2`, inside the disc).

[formalises: v161 Lemma P157] -/
theorem lemmaP157 :
    (∀ x y : ℂ, x ≠ 0 → y ≠ 0 → ((x ^ 2 / y = 1 + x ∧ y ^ 2 / x = 1 + y) ↔
      (x = (-1 + Complex.I) / 2 ∧ y = (-1 - Complex.I) / 2) ∨
      (x = (-1 - Complex.I) / 2 ∧ y = (-1 + Complex.I) / 2))) ∧
    (∀ x y : ℂ, x ≠ 0 → y ≠ 0 → x ^ 2 / y = 1 + x → y ^ 2 / x = 1 + y →
      y = conj x ∧ blochWigner (-x) + blochWigner (-y) = 0) ∧
    (∀ x : ℂ, x ^ 2 = 1 + x → x.im = 0) ∧ (∀ t : ℝ, blochWigner t = 0) := by
  obtain ⟨h1, h2, h3⟩ := MockTheta.RK.lemmaP157_alg
  refine ⟨h1, fun x y hx hy e1 e2 ↦ ?_, h3, blochWigner_ofReal⟩
  have hy' := h2 x y hx hy e1 e2
  refine ⟨hy', ?_⟩
  rw [hy', ← map_neg, blochWigner_add_conj]

end MockTheta.K2P157
