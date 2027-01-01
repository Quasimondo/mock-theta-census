module

public import MockTheta.MinusModel
public import MockTheta.LemmaP187
import Mathlib.Tactic

/-!
# Shared notation for the files `N71*` (v212, v217, v218: the chain behind Theorem 231)

* `n71_Gi`: the open rectangle `G_i = (−1.42, 0.55) × (−1.1, 1.0)` of v212 and v218 (in `u`);
* `n71_fi u = A₁ − Φ_i(u)` with the continuation `Li2c` of `Li₂` (`V189.PhiIc`), `A₁ = iV/2`
  (`f_i` of v212, `f` of v218);
* `n71_MorseInv ρ`: the output of Lemma P248 (b) of v212 (`ρ = ρ_G`): an analytic `u(𝗌)` on the
  disc `|𝗌|²/2 < ρ` with values in `G_i`, `f_i(u(𝗌)) = 𝗌²/2`, `u(0) = x₀ = −π/6`, and every
  point of `G_i` with `|f_i| < ρ` in its image;
* `n71_tau t σ = t(1 + iσ)`, `n71_Sec Λ = {τ : Re τ > 0, |Im τ| ≤ Λ·Re τ}` (`𝒮_Λ` of v217);
* `n71_gam σ = max(0, Vσ/(2m) − Vm/16) + 0.02`, `m = (1 + σ²)^{1/2}` (`γ(σ)` of v218);
* `n71_MJ J r σ`: the maximum `𝔐_J` of Lemma P271 (b) of v218 at `|τ| = r`.
-/

@[expose] public section

open Complex Set Metric

noncomputable section

namespace MockTheta.N71

/-- `G_i = (−1.42, 0.55) × (−1.1, 1.0)` (in the variable `u`). -/
def n71_Gi : Set ℂ := {u | -1.42 < u.re ∧ u.re < 0.55 ∧ -1.1 < u.im ∧ u.im < 1.0}

/-- `f_i(u) = A₁ − Φ_i(u)`, with the continuation of `Li₂` to `ℂ ∖ [1, ∞)`. -/
def n71_fi (u : ℂ) : ℂ := V211.A1 - V189.PhiIc u

/-- The output of Lemma P248 (b) of v212 with `ρ_G = ρ`. -/
structure n71_MorseInv (ρ : ℝ) where
  u : ℂ → ℂ
  diff : DifferentiableOn ℂ u (ball 0 (√(2 * ρ)))
  mapsTo : MapsTo u (ball 0 (√(2 * ρ))) n71_Gi
  eq : ∀ s ∈ ball (0 : ℂ) (√(2 * ρ)), n71_fi (u s) = s ^ 2 / 2
  zero : u 0 = ((-(Real.pi / 6) : ℝ) : ℂ)
  deriv_zero : deriv u 0 = ((√(2 / √3) : ℝ) : ℂ) * cexp (-(((Real.pi / 12 : ℝ) : ℂ) * I))
  surj : ∀ w ∈ n71_Gi, ‖n71_fi w‖ < ρ → ∃ s ∈ ball (0 : ℂ) (√(2 * ρ)), u s = w

/-- `τ = t(1 + iσ)`. -/
def n71_tau (t σ : ℝ) : ℂ := (t : ℂ) * (1 + σ * I)

/-- The closed sector `𝒮_Λ = {τ : Re τ > 0, |Im τ| ≤ Λ·Re τ}`. -/
def n71_Sec (Λ : ℝ) : Set ℂ := {τ | 0 < τ.re ∧ |τ.im| ≤ Λ * τ.re}

/-- `γ(σ) = max(0, Vσ/(2m) − Vm/16) + 0.02`, `m = (1 + σ²)^{1/2}` (v218). -/
def n71_gam (σ : ℝ) : ℝ :=
  max 0 (V210.Vcl * σ / (2 * √(1 + σ ^ 2)) - V210.Vcl * √(1 + σ ^ 2) / 16) + 0.02

/-- `𝔐_J = sup{Γ(x + ½)·(r/R)^x : min(J, 0.9γ(σ)/r) ≤ x ≤ J}` with `R = 0.385`, `r = |τ|`
(Lemma P271 (b) of v218). -/
def n71_MJ (J : ℕ) (r σ : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ Real.Gamma (x + 1 / 2) * (r / 0.385) ^ x) ''
    Icc (min (J : ℝ) (0.9 * n71_gam σ / r)) J)

end MockTheta.N71
