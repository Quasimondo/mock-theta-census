module

public import MockTheta.N76SKCert
import Mathlib.Tactic

/-!
# v225 Lemma P285 (d) and (f): the statement (K)

The five intervals `[0.35, 0.45]`, `[0.45, 0.67]`, `[0.67, 1.02]`, `[1.02, 1.54]`, `[1.54, 20]`
of `N76SKCert`, put together with `n76_ss_ivOK_spec`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.N71

/-- **Lemma P285 (d)** of v225, the statement (K): for `0.35 ≤ σ ≤ 20` and every `u` in the closed
`G″` with `Im û ≥ 0` and `ℓ_φ(u) ≤ ℓ₀ = 0.004`: `f(u) ∉ Y⁽¹⁾_φ ∪ Y⁽²⁾_φ`.

Scope: `Y⁽¹⁾_φ = n76_ss_Y1 σ`, `Y⁽²⁾_φ = n76_ss_Y2 σ` (with `γ = n76_ss_gam σ`, `θ* = arg f(p)`),
`ℓ_φ = n76_ss_ell σ`; the hypothesis `Im û ≥ 0` is not needed. The proof is not the grid of the
text: the points of `Ḡ″` with `f(u)` in the sets form a connected set through `x₀`, so it
suffices to check five lines `ℓ = ℓ₀` in ball arithmetic (`N76SKCheck`, `N76SKCert`).

[formalises: v225 Lemma P285 (d)] -/
theorem n76_lemP285_d {σ : ℝ} (h0 : 0.35 ≤ σ) (h1 : σ ≤ 20) {u : ℂ} (hu : u ∈ n76_kk_Gppc)
    (hl : n76_ss_ell σ u ≤ 0.004) : n71_fi u ∉ n76_ss_Y1 σ ∪ n76_ss_Y2 σ := by
  rcases le_total σ 0.45 with a | a
  · exact n76_ss_ivOK_spec n76_ss_iv1 (by norm_num at h0 ⊢; linarith)
      (by norm_num at a ⊢; linarith) hu hl
  rcases le_total σ 0.67 with b | b
  · exact n76_ss_ivOK_spec n76_ss_iv2 (by norm_num at a ⊢; linarith)
      (by norm_num at b ⊢; linarith) hu hl
  rcases le_total σ 1.02 with c | c
  · exact n76_ss_ivOK_spec n76_ss_iv3 (by norm_num at b ⊢; linarith)
      (by norm_num at c ⊢; linarith) hu hl
  rcases le_total σ 1.54 with d | d
  · exact n76_ss_ivOK_spec n76_ss_iv4 (by norm_num at c ⊢; linarith)
      (by norm_num at d ⊢; linarith) hu hl
  · exact n76_ss_ivOK_spec n76_ss_iv5 (by norm_num at d ⊢; linarith)
      (by norm_num at h1 ⊢; linarith) hu hl

/-- **Lemma P285 (f)** of v225: `γ < 0.3975` (for `0.35 ≤ σ ≤ 20`); the sets `Y⁽¹⁾_φ`, `Y⁽²⁾_φ` lie
in `|Ξ| ≤ 0.46`; on `Ḡ″` and for `σ ≥ 0.35`, `Im((û − 2π)e^{−iφ}) ≥ 0.17`; `ℓ_φ(u) ≥ 0.0101`
for `u ∈ Ḡ″` with `Im û ≤ 0`.

Scope: the last bound is `0.0101` (the text: `0.0102`; its own value `0.0307·sin(arctan 0.35)`
is `0.01014`, and with `Re û ≥ −1.54 + π/2 = 0.030796` it is `0.01017`).

[formalises: v225 Lemma P285 (f, with 0.0101 for the text's 0.0102)] -/
theorem n76_lemP285_f :
    (∀ σ : ℝ, 0.35 ≤ σ → σ ≤ 20 → n76_ss_gam σ < 0.3975) ∧
    (∀ σ : ℝ, 0.35 ≤ σ → σ ≤ 20 → ∀ Ξ ∈ n76_ss_Y1 σ ∪ n76_ss_Y2 σ, ‖Ξ‖ ≤ 0.46) ∧
    (∀ σ : ℝ, 0.35 ≤ σ → ∀ u ∈ n76_kk_Gppc,
      0.17 ≤ ((u + π / 2 - 2 * π) * cexp (-((Real.arctan σ : ℝ) * I))).im) ∧
    (∀ σ : ℝ, 0.35 ≤ σ → ∀ u ∈ n76_kk_Gppc, u.im ≤ 0 → 0.0101 ≤ n76_ss_ell σ u) :=
  ⟨fun _ h0 h1 ↦ n76_ss_gam_lt h0 h1, fun _ h0 h1 _ hΞ ↦ n76_ss_Y_norm h0 h1 hΞ,
    fun _ h0 _ hu ↦ n76_ss_f3 h0 hu, fun _ h0 _ hu him ↦ n76_ss_f4 h0 hu him⟩

end MockTheta.N76
