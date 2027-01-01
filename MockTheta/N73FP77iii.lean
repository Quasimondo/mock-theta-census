module

public import MockTheta.N73FP75
public import QSeries.Analytic.MaassLValuesFE
import Mathlib.Tactic

/-!
# v98 Lemma P77 (iii), and the whole lemma

In the setting of Lemma P71 with `s = ½`:
`D⁺(−k) = (−1)^{k+1}·(2·k!²/(2π)^{2k+2})·W·L_{k+1}(k + 1)`, the functional equation
`L*_ε(1 − ρ) = (−1)^ε W L*_ε(ρ)` at `ρ = k + 1`
(`QSeries.Analytic.maassDPlus_neg_nat`).
-/

@[expose] public section

open Complex QSeries.Analytic MockTheta.N65
open scoped Real

noncomputable section

namespace MockTheta.N73

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → ℝ} {A : ι → ℤ → ℂ}
  {W : Matrix ι ι ℂ} {U : ι → ℂ → ℂ}

/-- **v98 Lemma P77 (iii).** In the setting of Lemma P71 with `s = ½`, for every `k ≥ 0`:
`D⁺(−k) = (−1)^{k+1}·(2·k!²/(2π)^{2k+2})·Σ_j W_{ij} L_{k+1, j}(k + 1)`, with `L_ε = n73fL` and
`D⁺ = n73fDPlus` as in `n73f_lemmaP77_ii`.

Scope: setting `n73f_Setting`. `L_ε` on the right is the continuation `4L*_ε/Γ_ℝ(· + ε)²`, so the
identity is proved for every `k ≥ 0`, including `k = 0`. Where the clause for large `Re ρ` of
`n73f_lemmaP77_ii` applies (`k + 1 ≥ σ₀`), `L_{k+1}(k + 1)` is the absolutely convergent
Dirichlet series. The text's reading of `k = 0` (the series converges only conditionally there,
if at all) is not formalised as a statement about the series.
[formalises: v98 Lemma P77 (iii)] -/
theorem n73f_lemmaP77_iii (hS : n73f_Setting κ A W U) (i : ι) (k : ℕ) :
    n73fDPlus κ A i (-(k : ℂ)) = (-1) ^ (k + 1) * (2 * (k.factorial : ℂ) ^ 2 /
      (2 * π) ^ (2 * k + 2)) * ∑ j, W i j * n73fL κ A j (k + 1) ((k + 1 : ℕ) : ℂ) := by
  have hD : n73fDPlus κ A i = maassDPlus (n73fD hS) i := by
    funext ρ; simp only [n73fDPlus, maassDPlus, n73f_L_eq hS]
  simp_rw [hD, n73f_L_eq hS]
  exact maassDPlus_neg_nat (n73f_FE hS) i k

/-- **v98 Lemma P77**, all three parts: the expansion (i) of `Ψ` at `0` with the coefficients
`C_k = n73fC`, the values (ii) and the functional-equation formula (iii) for `D⁺(−k)`.

Scope: as in `n73f_lemmaP77_i`, `n73f_lemmaP77_ii` and `n73f_lemmaP77_iii`.
[formalises: v98 Lemma P77] -/
theorem n73f_lemmaP77_whole (hS : n73f_Setting κ A W U) {Φ : ι → ℂ → ℂ}
    (hd : ∀ k, DifferentiableOn ℂ (Φ k) slitPlane)
    (he : ∀ k z, z.im ≠ 0 →
      Φ k z = n65fF κ A (1 / 2) k z - z⁻¹ * ∑ j, W k j * n65fF κ A (1 / 2) j (-1 / z))
    {δ : ℝ} (hδ : 0 < δ) :
    (∀ K : ℕ, ∃ M : ℝ, ∀ k z, z ≠ 0 → |arg z| ≤ π - δ → ‖z‖ ≤ 1 →
      ‖Φ k z - ∑ j ∈ Finset.range K, n73fC κ A k j * z ^ j‖ ≤ M * ‖z‖ ^ K) ∧
    type_of% (n73f_lemmaP77_ii hS) ∧
    ∀ (i : ι) (k : ℕ), n73fDPlus κ A i (-(k : ℂ)) = (-1) ^ (k + 1) *
      (2 * (k.factorial : ℂ) ^ 2 / (2 * π) ^ (2 * k + 2)) *
        ∑ j, W i j * n73fL κ A j (k + 1) ((k + 1 : ℕ) : ℂ) :=
  ⟨n73f_lemmaP77_i hS hd he hδ, n73f_lemmaP77_ii hS, n73f_lemmaP77_iii hS⟩

end MockTheta.N73
