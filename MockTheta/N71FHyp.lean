module

public import MockTheta.N71FDefs
public import MockTheta.Theorem222
import Mathlib.Tactic

/-!
# The inputs of Theorem 231 of v218, as hypotheses

Theorem 231 of v218 is proved there "given Lemma P271, Lemma P250 of v212, Lemma P267 and
Corollary 81 of v217, Theorem 227 of v215 …". The results of the other `N71` helpers enter the
files `N71F*` through the following propositions (`τ = n71_tau t σ = t(1 + iσ)`):

* `n71_f_H271`: Lemma P271 (b) (the remainder after `J` terms for `0.4 ≤ σ ≤ 8`);
* `n71_f_H271a`: Lemma P271 (a) (`|β_j| ≤ K·j!·0.385^{−j}`);
* `n71_f_H250`: Lemma P250 (c) of v212, as `V211.H247` for a `BD` with `ρ = 0.28`, `σ₁ = 0.2`,
  `κ₀ ≥ 0.157` (used for `0 ≤ σ ≤ 0.4` only);
* `n71_f_H267b1`, `n71_f_H267b2`: Lemma P267 (b) of v217 at `Λ = √224`;
* `n71_f_H81`: Corollary 81 of v217 (the bound off the three sectors).
-/

@[expose] public section

open Complex Real Set

noncomputable section

namespace MockTheta.N71

open MockTheta.V210

/-- Lemma P271 (b) of v218. -/
def n71_f_H271 : Prop :=
  ∃ t₀ > 0, ∃ C : ℝ, ∃ k : ℕ, ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ t₀ → 0.4 ≤ σ → σ ≤ 8 → 1 ≤ J →
    ‖V189.gc I (n71_tau t σ) - ((√(2 / √3) : ℝ) : ℂ) * cexp (V211.A1 / n71_tau t σ) *
        ∑ j ∈ Finset.range J, V190.bP j * n71_tau t σ ^ j‖ ≤
      C / t ^ k * ‖cexp (V211.A1 / n71_tau t σ)‖ *
        (Real.exp (-(n71_gam σ / ‖n71_tau t σ‖)) + J * n71_MJ J ‖n71_tau t σ‖ σ)

/-- Lemma P271 (a) of v218. -/
def n71_f_H271a : Prop :=
  ∃ K : ℝ, ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * (1 / 0.385) ^ j

/-- Lemma P250 (c) of v212, in the form `V211.H247` (`ρ_i = 0.28`, `σ₁ = 0.2`, `κ₀ ≥ 0.157`). -/
def n71_f_H250 : Prop :=
  ∃ B : V211.BD, B.ρ = 0.28 ∧ B.s1 = 0.2 ∧
    ∃ t₀ κ₀ C : ℝ, 0 < t₀ ∧ 0.157 ≤ κ₀ ∧ V211.H247 B t₀ κ₀ C

/-- Lemma P267 (b) of v217 at `Λ = √224`, `0 ≤ σ ≤ Λ`. -/
def n71_f_H267b1 : Prop :=
  ∀ J : ℕ, 1 ≤ J → ∃ t₀ > 0, ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √224 →
    ∃ ε : ℂ, ‖ε‖ ≤ C * ‖n71_tau t σ‖ ^ J ∧
      V189.gc I (n71_tau t σ) = cexp (I * Vcl / (2 * n71_tau t σ)) *
        (((√(2 / √3) : ℝ) : ℂ) * (∑ j ∈ Finset.range J, V190.bP j * n71_tau t σ ^ j + ε))

/-- Lemma P267 (b) of v217 at `Λ = √224`, `−Λ ≤ σ ≤ 0`. -/
def n71_f_H267b2 : Prop :=
  ∃ t₀ > 0, ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, 0 < t → t ≤ t₀ → -√224 ≤ σ → σ ≤ 0 →
    ‖V189.gc I (n71_tau t σ)‖ ≤ C / t ^ k * Real.exp (0.035 / t)

/-- Corollary 81 of v217: `|θ₄(q)𝒪(q)| ≤ e^{π²/(180t) + Ct^{−1/2}log(1/t)}` off the sectors of
width `√224` at `q = −1` and `√15` at `q = ±i`, `q = e^{−t+iθ}`. -/
def n71_f_H81 : Prop :=
  ∃ t₀ > 0, ∃ C : ℝ, ∀ t θ : ℝ, 0 < t → t ≤ t₀ →
    (∀ k : ℤ, √224 * t ≤ |θ - π - 2 * π * k|) → (∀ k : ℤ, √15 * t ≤ |θ - π / 2 - π * k|) →
    ‖N14.n14_phi (-cexp (-((t : ℂ) - θ * I))) * V189.gc 1 ((t : ℂ) - θ * I)‖ ≤
      Real.exp (π ^ 2 / (180 * t) + C * t ^ (-(1 / 2 : ℝ)) * Real.log (1 / t))

end MockTheta.N71
