module

public import MockTheta.N19Law
import Mathlib.Tactic

/-!
# v24 Theorem 16 with Mordell integrals, and v233 Lemma P306 without hypotheses

* `n19_thm16`: the four transformation laws of Ramanujan's fifth-order mock theta functions
  `f₁`, `ψ₁`, `f₀`, `ψ₀` under `x → −1/x` (Theorem 16 of v24), with `M₁`, `M₀` the Mordell
  integrals of Theorem 17 of v24 (`N16.n16_M`). The kernel integrals `J` of the `z`-family, by
  which the text defines `M₁`, `M₀`, are not formalised.
* `n19_hyp1617`: the hypothesis `N16.n16_Hyp1617` of `N16.n16_p306` holds.
* `n19_p306`: Lemma P306 of v233, (a)–(d), without hypotheses.
-/

@[expose] public section

open Complex Finset Filter Topology Matrix ModularGroup
open scoped QTheory Real MatrixGroups UpperHalfPlane

noncomputable section

namespace MockTheta.N19

open N6 N11 N15 N16 QSeries.Analytic QSeries.Modular

/-- The laws of `ψ₁`, `ψ₀` (`N16.n16_Hyp1617`), without hypotheses. -/
theorem n19_hyp1617 : n16_Hyp1617 := n16_hyp_iff.2 n19_hyp1617f

/-- **Theorem 16 of v24, with the Mordell integrals of Theorem 17**: the transformation laws
of Ramanujan's fifth-order mock theta functions `f₁`, `ψ₁`, `f₀`, `ψ₀` under `x → −1/x`. For
`x` in the upper half-plane, `q = e(x)`, `t = −2πix`, `p = e(−1/(2x))`,
`c_± = (π(5 ± √5)/(10t))^{1/2}` (principal roots):

  `q^{11/60}f₁(q) = M₁ + 2c₊p^{−1/120}(F₀(p) − 1) − 2c₋p^{71/120}F₁(p)`,
  `2q^{11/60}ψ₁(q) = −M₁ + 2c₊p^{−1/120}φ₀(−p) + 2c₋p^{−49/120}φ₁(−p)`,
  `q^{−1/60}f₀(q) = M₀ + 2c₋p^{−1/120}(F₀(p) − 1) + 2c₊p^{71/120}F₁(p)`,
  `2q^{−1/60}ψ₀(q) = −M₀ + 2c₋p^{−1/120}φ₀(−p) − 2c₊p^{−49/120}φ₁(−p)`,

with `M₁ = (60t/π)^{1/2}L(2/5, 10t)`, `M₀ = (60t/π)^{1/2}L(1/5, 10t)`,
`L(r, α) = ∫₀^∞ e^{−3αu²/2}·2cosh(3(r − ½)αu)/(2cosh(αu) − 1) du`.

[formalises: v24 Theorem 16 (with the Mordell integrals of Theorem 17 as M₁, M₀)]

Scope: in the text `M₁ = 2iq^{11/60}PJ(1/b)`, `M₀ = 2iq^{29/60}PJ(b + 1/b)` are kernel integrals
of the `z`-family (Theorem Z of v18), and Theorem 17 identifies them with the Mordell integrals;
the kernel integrals `J` and the state integrals `I` are not formalised, so neither that
definition nor Theorem 17 as an identity between integrals is. Here `M₁`, `M₀` are the Mordell
integrals themselves (`N16.n16_M x 0`, `N16.n16_M x 1`, with `N16.n16_L`, `N16.n16_t`), and the
four laws are proved for them without hypotheses, not by the route of the text (the formula of
the family): the `f`-laws by Zwegers' method (the `S`-law of the indefinite theta series of
`5a² − 2b²` with Mordell integrals, `n19_indef_S`, and the Hecke-type series of Andrews for
`f₀`, `f₁`, `F₀`, `F₁`, `n19_hecke_f0` etc.), the `ψ`-laws from them by the exact `S`-law of
the bilateral vector (`N16.n16_hyp_iff`). `c₊`, `c₋` are `N16.n16_cP`, `N16.n16_cM`; the powers
of `q`, `p` are `qOf` of the multiples of `x`, `−1/x` (`p^s = qOf (s·(−1/x)/2)`). -/
theorem n19_thm16 {x : ℂ} (hx : 0 < x.im) :
    qOf (11 * x / 60) * n6_c101_f1 (qOf x) = n16_M x 0 +
      2 * n16_cP x * (qOf (-(-1 / x) / 240) * (n6_c101_F0 (qOf (-1 / x / 2)) - 1)) -
      2 * n16_cM x * (qOf (71 * (-1 / x) / 240) * n6_c101_F1 (qOf (-1 / x / 2))) ∧
    2 * (qOf (11 * x / 60) * n6_c101_psi1 (qOf x)) = -n16_M x 0 +
      2 * n16_cP x * (qOf (-(-1 / x) / 240) * n6_c101_phi0 (-qOf (-1 / x / 2))) +
      2 * n16_cM x * (qOf (-49 * (-1 / x) / 240) * n6_c101_phi1 (-qOf (-1 / x / 2))) ∧
    qOf (-x / 60) * n6_c101_f0 (qOf x) = n16_M x 1 +
      2 * n16_cM x * (qOf (-(-1 / x) / 240) * (n6_c101_F0 (qOf (-1 / x / 2)) - 1)) +
      2 * n16_cP x * (qOf (71 * (-1 / x) / 240) * n6_c101_F1 (qOf (-1 / x / 2))) ∧
    2 * (qOf (-x / 60) * n6_c101_psi0 (qOf x)) = -n16_M x 1 +
      2 * n16_cM x * (qOf (-(-1 / x) / 240) * n6_c101_phi0 (-qOf (-1 / x / 2))) -
      2 * n16_cP x * (qOf (-49 * (-1 / x) / 240) * n6_c101_phi1 (-qOf (-1 / x / 2))) := by
  obtain ⟨f1, f0⟩ := n19_hyp1617f x hx
  obtain ⟨p1, p0⟩ := n19_hyp1617 x hx
  exact ⟨f1, by simpa [n15_Psi, n16_Phi] using p1, f0, by simpa [n15_Psi, n16_Phi] using p0⟩

/-- **Lemma P306** (v233), (a)–(d), without hypotheses. (a) *The law.* For `x ∈ ℍ`:
`Ψ̃(x) = (π/t)^{1/2}·𝒮·Φ̃(−1/x) − ½·M(x)`, with the principal root. (b) *The two periods.*
`Ψ̃(x + l) = e(l/6)·ϱ(T^{−l})·Ψ̃(x)` and `Φ̃(y + 2k) = e(−k/24)·ϱ(T^{−2k})·Φ̃(y)`. (c) There is
`C₀` with `|M₁(x)|, |M₀(x)| ≤ C₀` for all `x ∈ ℍ`. (d) *The moves.* For `x ∈ ℍ` and integers
`l`, `k`, with `x′ = γ₂^{−k}·x = x/(1 − 2kx)`: (T) `Ψ̃(x + l) = e(l/6)·ϱ(ι(T^l))·Ψ̃(x)`,
(E) `Ψ̃(x′) = (1 − 2kx)^{1/2}·e(−k/24)·ϱ(ι(γ₂^{−k}))·(Ψ̃(x) + ½M(x)) − ½M(x′)`, with the
principal root, `ι(T^l) = T^{−l}` and `ι(γ₂^{−k}) = γ₂^{k}`; `γ₂ = (1 0; 2 1) = S·T^{−2}·S^{−1}`.

[formalises: v233 Lemma P306 (with M₁, M₀ the Mordell integrals of v24 Theorem 17)]

Scope: the lemma is "proved, given Theorems 16, 17 of v24" in the text; here the laws of
Theorem 16 with the Mordell integrals of Theorem 17 are proved (`n19_thm16`, `n19_hyp1617`), so
there is no hypothesis. `M₁`, `M₀` are the Mordell integrals `(60t/π)^{1/2}L(2/5, 10t)`,
`(60t/π)^{1/2}L(1/5, 10t)` (`N16.n16_M`), the form of Theorem 17 of v24 that the text uses in
(c); the text introduces them as the kernel integrals `2iq^{11/60}PJ(1/b)`,
`2iq^{29/60}PJ(b + 1/b)` of the `z`-family, and that identification (Theorem 17 of v24 as an
identity between integrals) is not formalised. `t = −2πix` is `N16.n16_t`, `Ψ̃`, `Φ̃` are
`N15.n15_Psi`, `N16.n16_Phi`, `𝒮` is `QSeries.Modular.rrS`, `ϱ` is `QSeries.Modular.rrRho`,
`ι` is `N16.n16_iota`, `γ₂` is `N16.n16_gamma2`. In (c) `C₀ = 30`; the turned ray is proved
(`QSeries.Analytic.mordellInt_eq_turned`). -/
theorem n19_p306 :
    (∀ x : ℂ, 0 < x.im → n15_Psi x = (π / n16_t x) ^ (1 / 2 : ℂ) •
      ((rrS : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n16_Phi (-1 / x)) - (1 / 2 : ℂ) • n16_M x) ∧
    ((∀ (x : ℂ) (l : ℤ), n15_Psi (x + l) = cexp (2 * π * I * l / 6) •
        ((rrRho (T ^ (-l)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n15_Psi x)) ∧
      (∀ (y : ℂ) (k : ℤ), n16_Phi (y + 2 * k) = cexp (-(2 * π * I * k / 24)) •
        ((rrRho (T ^ (-(2 * k))) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n16_Phi y))) ∧
    (∃ C₀ : ℝ, ∀ x : ℂ, 0 < x.im → ‖n16_M x 0‖ ≤ C₀ ∧ ‖n16_M x 1‖ ≤ C₀) ∧
    ((∀ (x : ℂ) (l : ℤ), n15_Psi (x + l) = cexp (2 * π * I * l / 6) •
        ((rrRho (n16_iota (T ^ l)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n15_Psi x)) ∧
      (∀ (x : ℂ) (k : ℤ), 0 < x.im → n15_Psi (x / (1 - 2 * k * x)) =
        ((1 - 2 * k * x) ^ (1 / 2 : ℂ) * cexp (-(2 * π * I * k / 24))) •
          ((rrRho (n16_iota (n16_gamma2 ^ (-k))) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
            (n15_Psi x + (1 / 2 : ℂ) • n16_M x)) -
        (1 / 2 : ℂ) • n16_M (x / (1 - 2 * k * x))) ∧
      (∀ l : ℤ, n16_iota (T ^ l) = T ^ (-l)) ∧
      (∀ k : ℤ, n16_iota (n16_gamma2 ^ (-k)) = n16_gamma2 ^ k) ∧
      (∀ (z : ℍ) (k : ℤ), ((n16_gamma2 ^ (-k) • z : ℍ) : ℂ) = z / (1 - 2 * k * z)) ∧
      (n16_gamma2 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2, 1] ∧
      n16_gamma2 = S * T ^ (-2 : ℤ) * S⁻¹) :=
  n16_p306 n19_hyp1617

end MockTheta.N19
