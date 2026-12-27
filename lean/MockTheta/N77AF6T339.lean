module

public import MockTheta.N77AF6P414
import Mathlib.Tactic

/-!
# v290 Theorem 339 (1) given the Gevrey-1 bounds of `I₊` on the wedge `(0°, 0.2°]`

`n77_af6_Wedge`: for every `δ ∈ (0, 0.2°)`, `I₊/((2/√3)^{1/2}e^{iV/(2τ)})` has uniform Gevrey-1
bounds with the coefficients `β_j` on `𝒮(δ, 0.2°; 1/2)`. In the text this is Lemma P413 (1) on the
lines `θ = φ/2` with Lemma P414 (3) (constants uniform in `θ ∈ [δ/2, 0.1°]`). Glued to
`n77_af6_GevIp_02` it gives `n77_af3_GevIp` (`n77_af6_GevIp_of_wedge`), hence Theorem 339 (1).
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N48 MockTheta.N69 MockTheta.N76 MockTheta.V189

/-- The Gevrey-1 bounds of `I₊` on the wedge sectors `𝒮(δ, 0.2°; 1/2)`. -/
def n77_af6_Wedge : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < n77_af3_deg 0.2 →
    n77_af3_Gev δ (n77_af3_deg 0.2) n77_af3_Fp V190.bP

lemma n77_af6_Gev_mono {a a' b : ℝ} {F : ℂ → ℂ} {c : ℕ → ℂ} (h : n77_af3_Gev a b F c)
    (ha : a ≤ a') : n77_af3_Gev a' b F c := by
  obtain ⟨C, A, hC⟩ := h
  exact ⟨C, A, fun τ hτ h1 h2 h3 J hJ ↦ hC τ hτ (ha.trans h1) h2 h3 J hJ⟩

/-- The wedge bounds and Lemma P414 (2) give the hypothesis `n77_af3_GevIp` of Theorem 339 (1). -/
theorem n77_af6_GevIp_of_wedge (hW : n77_af6_Wedge) : n77_af3_GevIp := by
  intro δ hδ
  rcases lt_or_ge δ (n77_af3_deg 0.2) with h | h
  · exact n77_af5_glue (hW δ hδ h) n77_af6_GevIp_02 le_rfl
  · exact n77_af6_Gev_mono n77_af6_GevIp_02 h

/-- **Theorem 339 (1)** of v290, given the wedge bounds: for every `ψ ∈ (π/2, 145.5°)` the Borel
transform `Σ β_jξ^j/j!` continues to a holomorphic `B` on a strip around `e^{iψ}ℝ_{≥0}`, of
exponential type `2`, and `I₊ = 𝔖₊^{B,ψ}` on `D(ψ, 1/2)`; there `I₊ = K₊ + iK₋` when `Re τ > 0`.

Scope: as in `n77_af3_T339_one`; its hypothesis is discharged by Lemma P413 with Lemma P414 (2)
(`n77_af6_GevIp_02`) except on the wedge `(0°, 0.2°]`: the hypothesis `n77_af6_Wedge` (Gevrey-1
bounds of `I₊` on `𝒮(δ, 0.2°; 1/2)`) is what the text derives from Lemma P414 (3) and Lemma P413
(1) with constants uniform in `θ = φ/2`. Supersedes `n77_af3_T339_one`.

[formalises: v290 Theorem 339 (1, given Lemma P414 part 3)] -/
theorem n77_af6_T339_one (hW : n77_af6_Wedge) {ψ : ℝ} (hψ0 : π / 2 < ψ)
    (hψ1 : ψ < n77_af3_deg 145.5) :
    type_of% (n77_af3_T339_one (n77_af6_GevIp_of_wedge hW) hψ0 hψ1) :=
  n77_af3_T339_one (n77_af6_GevIp_of_wedge hW) hψ0 hψ1

end MockTheta.N77
