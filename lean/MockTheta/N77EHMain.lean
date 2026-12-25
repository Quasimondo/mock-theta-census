module

public import MockTheta.N77EHAsm
public import MockTheta.N77EH2ABranch
public import MockTheta.N77EH2BRay
public import MockTheta.N77EH2CPoly
public import MockTheta.N77EH2DShift
public import MockTheta.N77EH2ENear
public import MockTheta.N77EH2FLow
public import MockTheta.N77EGLift
import Mathlib.Tactic

/-!
# v225 Lemma P286

The pieces of `N77EH2*` (ports of `N71GP2*`, v218) put into the assembly `n77_e_hgp_S15_of`
(`N77EHAsm`): `n77_e_hgp_S15`, steps 1–5 of the proof (`n77_e_S15 M`) for every Morse
coordinate `M` with values in `G″` and `ρ ≥ 0.482`. With step 6 (`n77_e_S6_holds`,
`N77EGS6`, `N77EGLift`): Lemma P286 for `𝔟_i = n75_c2_b` (`n77_lemP286`).
-/

@[expose] public section

open Complex Set Metric

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N75 MockTheta.N76

/-- Steps 1–5 of the proof of Lemma P286 for a Morse coordinate with values in `G″` and
`ρ ≥ 0.482`. -/
theorem n77_e_hgp_S15 {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) :
    n77_e_S15 M := by
  obtain ⟨C2, k2, h2⟩ := n77_e_hgp2b_ray
  have hL := n77_e_hgp2a_LamR hρ M
  have hΛ : ∀ y ∈ Icc (0 : ℝ) n77_e_ys,
      0 ≤ (M.u (y * n77_e_eh)).im ∧ n71_gp_x0 ≤ (M.u (y * n77_e_eh)).re := fun y hy ↦
    ⟨(n77_e_hgp2e_lam_pt hρ M hy.1 hy.2).2.1, (n77_e_hgp2e_lam_pt hρ M hy.1 hy.2).2.2.1⟩
  exact n77_e_hgp_S15_of hρ M hL (fun x h1 h2 ↦ n77_e_hgp2a_left hρ M h1 h2)
    (n77_e_hgp2f_lower hρ M)
    (fun t σ ht ht2 hσ0 hσ1 ↦ n77_e_hgp2b_integrable ht ht2 hσ0 hσ1) n77_e_hgp2b_left
    ⟨C2, k2, fun t σ ht ht2 hσ0 hσ1 ↦ (h2 t σ ht ht2 hσ0 hσ1).2⟩
    (n77_e_hgp2d_shift hρ M hΛ hL.1) (n77_e_hgp2e_far hρ M) n77_e_hgp2e_near_real
    (n77_e_hgp2e_near_lam hρ M) (n77_e_hgp2c_polygon hρ M)

/-- Scope: `𝔟_i = n75_c2_b` (`e^{−iπ/4}·bB û` with the Morse coordinate `u = n75_c2_U` of
Lemma P281 (b) of v222 on `|𝗌|²/2 < 0.482`, values in `G″` by Lemma P285 (a)),
`τ = t(1 + iσ)`, `0.35 ≤ σ ≤ 20`, `γ = γ(σ)` of v225 (`n76_ss_gam`); the form `n77_e_P286`:
`g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}[∫₀^{γe^{iφ}} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ) dξ + ε]` with
`|ε| ≤ C·t^{−k}e^{−γ/|τ|}`. The proof is that of Lemma P270 of v218 (`N71GP2*`, `N71E2*`)
with the constants of v225, (K) of Lemma P285 (d), (e1)–(e7) of Lemma P285 (e), the ray bounds
of Lemma P285 (c) and Lemma P285 (f); in step 6 the pairs `(û, s)` lie in `Ω` because
`|s| ≤ γ − |f(u)| < π|û|` (Lemma P281 (c) of v222). No hypotheses.
[formalises: v225 Lemma P286] -/
theorem n77_lemP286 : n77_e_P286 n75_c2_b :=
  n77_e_P286_of_steps n77_e_M (n77_e_hgp_S15 le_rfl n77_e_M) n77_e_S6_holds
    (fun _ _ ↦ n77_e_bM_M ▸ rfl)

end MockTheta.N77
