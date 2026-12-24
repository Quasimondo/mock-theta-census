module

public import MockTheta.N71GP270Main
public import MockTheta.N71CD
import Mathlib.Tactic

/-!
# v218, Lemma P270

The statement (K) of Lemma P269 (d) (`n71_c_K`, helper C) in the form `n71_gp_K`
(`n71_gp_K_holds`: the closure of `G_i` lies in the closed rectangle of `n71_c_Z`; the set
`Y⁽²⁾_φ` of `n71_gp_Y2` is empty for `θ* > φ` and lies in `Y⁽¹⁾_φ` for `θ* = φ`), and Lemma P270
for `𝔟_i = n71_e_bM n71_b_M` without hypotheses (`n71_gp_P270`).
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N71

/-- `closure G_i ∩ {Im û ≥ tan 20°·Re û} ⊆ n71_c_Z`. -/
lemma n71_gp_Z_sub {u : ℂ} (hu : u ∈ n71_gp_Z) : u ∈ n71_c_Z := by
  obtain ⟨hcl, htan⟩ := hu
  have hsub : closure n71_Gi ⊆
      {u : ℂ | -1.42 ≤ u.re} ∩ ({u : ℂ | u.re ≤ 0.55} ∩ ({u : ℂ | -1.1 ≤ u.im} ∩
        {u : ℂ | u.im ≤ 1})) :=
    closure_minimal (fun u hu ↦ ⟨hu.1.le, hu.2.1.le, hu.2.2.1.le,
      show u.im ≤ 1 by have := hu.2.2.2; norm_num at this ⊢; linarith⟩)
      ((isClosed_le continuous_const continuous_re).inter
        ((isClosed_le continuous_re continuous_const).inter
          ((isClosed_le continuous_const continuous_im).inter
            (isClosed_le continuous_im continuous_const))))
  obtain ⟨h1, h2, h3, h4⟩ := hsub hcl
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [show (20 / 180 * π : ℝ) = π / 9 by ring] at htan
  simpa using htan

/-- The statement (K) of Lemma P269 (d) in the form `n71_gp_K` (from `n71_c_K`). -/
theorem n71_gp_K_holds : n71_gp_K := by
  intro σ hσ0 hσ1 u hu hmem
  refine n71_c_K (n71_gp_Z_sub hu) ⟨hσ0, hσ1⟩ ?_
  rcases hmem with h | h
  · exact Or.inl h
  · obtain ⟨h0, h1, h2, h3⟩ := h
    rcases lt_or_ge n71_gp_th (Real.arctan σ) with hlt | hge
    · exact Or.inr ⟨hlt, h0, h1, h2, h3⟩
    · have he : arg (n71_fi u) = Real.arctan σ := le_antisymm h2 (hge.trans h1)
      exact Or.inl ⟨h0, he.ge, he ▸ (Real.arctan_lt_pi_div_two σ).le, h3⟩

/-- Scope: `𝔟_i = n71_e_bM n71_b_M` (the Morse coordinate of Lemma P248 (b) with
`ρ_G = 0.3855`, helper B), `τ = t(1 + iσ)`, `0.4 ≤ σ ≤ 8`, the form `n71_e_P270` of the
statement: `g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}[∫₀^{γe^{iφ}} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ) dξ + ε]`
with `|ε| ≤ C·t^{−k}e^{−γ/|τ|}` (the text: `C·t^{−C}`). No hypotheses.
[formalises: v218 Lemma P270] -/
theorem n71_gp_P270 : n71_e_P270 (n71_e_bM n71_b_M) :=
  n71_gp_P270_of_K n71_gp_K_holds

end MockTheta.N71
