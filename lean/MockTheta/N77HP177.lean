module

public import MockTheta.N75FP177
import Mathlib.Tactic

/-!
# v183 Lemma P177, whole

The three parts of Lemma P177 (the saddles as elements of the Bloch group), proved in
`N75FP177.lean` (`N75.n75_P177_i`, `N75.n75_P177_ii`, `N75.n75_P177_iii`), combined into one
statement.
-/

@[expose] public section

open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N75

/-- **v183 Lemma P177.** (i) For a solution `(x, y)` of `(1 + x)^{ε₁} = s₁x^a y^b`,
`(1 + y)^{ε₂} = s₂x^b y^c` (`s₁, s₂` roots of unity) in a field `F`:
`ε₁·(−x) ∧ (1 + x) + ε₂·(−y) ∧ (1 + y) = 0` in `Λ²(F^×) ⊗ ℚ`, i.e. `δξ = 0` for
`ξ = ε₁[−x] + ε₂[−y]`; in one variable `(−x) ∧ (1 + x) = 0`. (ii) For `c ≥ 1`,
`k_c(V) = −cV²/2 + Li₂(−e^{−V}) + π²/12` has its maximum on `V ≥ 0` at `v_c = −log y_c`, `y_c`
the unique positive root of `y^c(1 + y) = 1` (it lies in `(0, 1)`), and
`k_c(v_c) = π²/12 + L(−y_c)` with the Rogers dilogarithm `L`. (iii) The mirror `X = 1/x` maps
`σx^α y^b = 1 + x` to `σX^{α−1}y^{−b}(1 + X) = 1`, and `δ` of the mirror element
`−[−X] + ε₂[−y]` equals `δξ`; `D(−1/w) = −D(−w)` for the Bloch–Wigner function.

Scope: `Λ²(F^×) ⊗ ℚ` is `⋀[ℚ]^2 (ℚ ⊗[ℤ] Additive Fˣ)` and `δ[z] = z ∧ (1 − z)` on `ℤ[F]`, as in
`N75FP177.lean`; the signs may be any roots of unity (the text: `±1`); "in the Bloch group" is
formalised as `ξ ∈ ker δ` (the Bloch group as the quotient by the five-term relations is not
defined), and the mirror identity `ξ′ = ξ` on `δ` and on `D`. Not formalised: the volumes as
values `|D(−y)|` at the complex roots (numerical field data). Corrected: in (ii) `y_c` is the
positive root (the text says "the real root"; for odd `c` there is also a real root `< −1`).
[formalises: v183 Lemma P177 (with the positive root in ii)] -/
theorem n77_hh_lemmaP177 :
    (∀ {F : Type*} [Field F] {x y s₁ s₂ : F} {ε₁ ε₂ a b c : ℤ} {n₁ n₂ : ℕ}, x ≠ 0 → y ≠ 0 →
      1 + x ≠ 0 → 1 + y ≠ 0 → 0 < n₁ → s₁ ^ n₁ = 1 → 0 < n₂ → s₂ ^ n₂ = 1 →
      (1 + x) ^ ε₁ = s₁ * x ^ a * y ^ b → (1 + y) ^ ε₂ = s₂ * x ^ b * y ^ c →
      (ε₁ • n75_wedge (-x) (1 + x) + ε₂ • n75_wedge (-y) (1 + y) = 0 ∧
        n75_delta (Finsupp.single (-x) ε₁ + Finsupp.single (-y) ε₂) = 0) ∧
      ∀ {z t : F} {ε d : ℤ} {n : ℕ}, z ≠ 0 → 1 + z ≠ 0 → ε ≠ 0 → 0 < n → t ^ n = 1 →
        (1 + z) ^ ε = t * z ^ d → n75_wedge (-z) (1 + z) = 0) ∧
    (∀ {c : ℕ}, 0 < c →
      ∃ y : ℝ, (0 < y ∧ y < 1 ∧ y ^ c * (1 + y) = 1) ∧
        (∀ z : ℝ, 0 < z → z ^ c * (1 + z) = 1 → z = y) ∧
        (∀ V : ℝ, 0 ≤ V → n75_k c V ≤ n75_k c (-Real.log y)) ∧
        n75_k c (-Real.log y) = π ^ 2 / 12 + n75_rogersL (-y)) ∧
    (∀ {F : Type*} [Field F] {σ x y : F} {α b ε₂ : ℤ}, x ≠ 0 → y ≠ 0 → σ ^ 2 = 1 →
      σ * x ^ α * y ^ b = 1 + x →
      σ * x⁻¹ ^ (α - 1) * y ^ (-b) * (1 + x⁻¹) = 1 ∧ x ^ b = x⁻¹ ^ (-b) ∧
        n75_delta (-Finsupp.single (-x⁻¹) 1 + Finsupp.single (-y) ε₂) =
          n75_delta (Finsupp.single (-x) 1 + Finsupp.single (-y) ε₂) ∧
        ∀ w : ℂ, -QSeries.Analytic.blochWigner (-w⁻¹) = QSeries.Analytic.blochWigner (-w)) :=
  ⟨fun hx hy hx1 hy1 hn₁ hs₁ hn₂ hs₂ e₁ e₂ ↦ n75_P177_i hx hy hx1 hy1 hn₁ hs₁ hn₂ hs₂ e₁ e₂,
    fun hc ↦ n75_P177_ii hc, fun hx hy hσ h ↦ n75_P177_iii hx hy hσ h⟩

end MockTheta.N77
