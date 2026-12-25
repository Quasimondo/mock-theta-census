module

public import MockTheta.N71GP270Asm
public import MockTheta.N71GP2ABranch
public import MockTheta.N71GP2BRay
public import MockTheta.N71GP2CPoly
public import MockTheta.N71GP2DShift
public import MockTheta.N71GP2ENear
public import MockTheta.N71GP2FLow
public import MockTheta.N71CBflat
public import MockTheta.N71EP270c
import Mathlib.Tactic

/-!
# v218, Lemma P270: steps 1–5 and the geometry of the lifts, given (K)

The pieces of `N71GP2*` put into the assembly `n71_gp_S15_of` (`N71GP270Asm`):
`n71_gp_S15`: steps 1–5 of the proof of Lemma P270 (`n71_e_S15 M`) for every Morse coordinate
`M` with `ρ ≥ 0.3855`, given the statement (K) of Lemma P269 (d) (`n71_gp_K`); the first clause
of Lemma P269 (b) and (e1) are `n71_c_xflat_norm`, `n71_c_E1`. With the line condition on the
lifts (`n71_gp_GeomLift`, also from (K)) and step 6 (`n71_e_P270_of_S15`): Lemma P270 for
`𝔟_i = n71_e_bM n71_b_M` given (K) (`n71_gp_P270_of_K`).
-/

@[expose] public section

open Complex Set Metric

noncomputable section

namespace MockTheta.N71

/-- Lemma P269 (b), first clause, in the form `n71_gp_HypB`. -/
lemma n71_gp_HypB_holds : n71_gp_HypB := n71_c_xflat_norm

/-- Steps 1–5 of the proof of Lemma P270 for a Morse coordinate with `ρ ≥ 0.3855`, given (K). -/
theorem n71_gp_S15 (hK : n71_gp_K) {ρ : ℝ} (hρ : 0.3855 ≤ ρ) (M : n71_MorseInv ρ) :
    n71_e_S15 M := by
  have hB := n71_gp_HypB_holds
  have hE := n71_c_E1
  obtain ⟨C2, k2, h2⟩ := n71_gp2b_ray
  have hL := n71_gp2a_LamR hρ M
  have hΛ : ∀ y ∈ Icc (0 : ℝ) n71_gp_ys,
      0 ≤ (M.u (y * n71_gp_eh)).im ∧ n71_gp_x0 ≤ (M.u (y * n71_gp_eh)).re := fun y hy ↦
    ⟨(n71_gp2e_lam_pt hρ M hy.1 hy.2).2.1, (n71_gp2e_lam_pt hρ M hy.1 hy.2).2.2.1⟩
  exact n71_gp_S15_of hK hB hE hρ M hL (fun x h1 h2 ↦ n71_gp2a_left hB hE hρ M h1 h2)
    (n71_gp2f_lower hB hE hρ M)
    (fun t σ ht ht2 hσ0 hσ1 ↦ n71_gp2b_integrable ht ht2 hσ0 hσ1) n71_gp2b_left
    ⟨C2, k2, fun t σ ht ht2 hσ0 hσ1 ↦ (h2 t σ ht ht2 hσ0 hσ1).2⟩
    (n71_gp2d_shift hρ M hΛ hL.1) (n71_gp2e_far hρ M) n71_gp2e_near_real
    (n71_gp2e_near_lam hρ M) (n71_gp2c_polygon hρ M)

/-- Scope: `𝔟_i = n71_e_bM n71_b_M` (the Morse coordinate of Lemma P248 (b) with
`ρ_G = 0.3855`, helper B), `τ = t(1 + iσ)`, `0.4 ≤ σ ≤ 8`, the form `n71_e_P270` of the
statement (`g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}[∫₀^{γe^{iφ}} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ) dξ + ε]`,
`|ε| ≤ C·t^{−k}e^{−γ/|τ|}`). The statement (K) of Lemma P269 (d) is the hypothesis
`n71_gp_K`; everything else used by the proof is formalised.
[formalises: v218 Lemma P270 (given Lemma P269 (d))] -/
theorem n71_gp_P270_of_K (hK : n71_gp_K) : n71_e_P270 (n71_e_bM n71_b_M) :=
  n71_e_P270_of_S15 (by norm_num) n71_b_M (n71_gp_S15 hK le_rfl n71_b_M)
    (n71_gp_GeomLift hK le_rfl n71_b_M) (fun _ _ ↦ rfl)

end MockTheta.N71
