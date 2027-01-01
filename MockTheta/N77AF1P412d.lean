module

public import MockTheta.N76IT237
public import MockTheta.N76LT238c
import Mathlib.Tactic

/-!
# v290 Lemma P412 (4): exact matrix conjugation on `Re τ > 0`

Notation of v290 (and v227/v228, `MockTheta.N76EP288`): `G(c; q) = gc c τ`,
`K₊ = e₂G(i) + o₂G(−i)` (`n76_Kp`), `K₋ = o₁G(i) + e₁G(−i)` (`n76_Km`),
`J₁ = e₁G(i) − o₁G(−i)` (`n77_af1_J1`), `J₋₁ = −o₂G(i) + e₂G(−i)` (`n77_af1_Jm1`).
The conjugation formulas are `n76_iu_J1_conj`, `n76_lw_Jm1_conj` (real coefficients of `e_j`,
imaginary ones of `o_j`); the inversion uses `e₁e₂ − o₁o₂ = 1` (`n76_iv_T31`, v41 Theorem 31).
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N76 MockTheta.V189

/-- `J₁(τ) = e₁(p)G(i; q) − o₁(p)G(−i; q)`. -/
def n77_af1_J1 (τ : ℂ) : ℂ := n76_e1 τ * gc I τ - n76_o1 τ * gc (-I) τ

/-- `J₋₁(τ) = −o₂(p)G(i; q) + e₂(p)G(−i; q)`. -/
def n77_af1_Jm1 (τ : ℂ) : ℂ := -n76_o2 τ * gc I τ + n76_e2 τ * gc (-I) τ

lemma n77_af1_J1_conj (τ : ℂ) : n77_af1_J1 τ = starRingEnd ℂ (n76_Km (starRingEnd ℂ τ)) := by
  rw [n76_iu_J1_conj, n77_af1_J1]

lemma n77_af1_Jm1_conj (τ : ℂ) :
    n77_af1_Jm1 τ = starRingEnd ℂ (n76_Kp (starRingEnd ℂ τ)) := by
  rw [n76_lw_Jm1_conj, n77_af1_Jm1]; ring

/-- The inverse matrix: `G(i) = e₂J₁ + o₁J₋₁`, `G(−i) = o₂J₁ + e₁J₋₁` for `Re τ > 0`. -/
lemma n77_af1_G_of_J {τ : ℂ} (hτ : 0 < τ.re) :
    gc I τ = n76_e2 τ * n77_af1_J1 τ + n76_o1 τ * n77_af1_Jm1 τ ∧
    gc (-I) τ = n76_o2 τ * n77_af1_J1 τ + n76_e1 τ * n77_af1_Jm1 τ := by
  have h := n76_iv_T31 hτ
  constructor
  · rw [n77_af1_J1, n77_af1_Jm1]; linear_combination (-(gc I τ)) * h
  · rw [n77_af1_J1, n77_af1_Jm1]; linear_combination (-(gc (-I) τ)) * h

/-- **Lemma P412 (4)** of v290: for `Re τ > 0`, `J₁(τ) = conj K₋(τ̄)`, `J₋₁(τ) = conj K₊(τ̄)`,
`K₊ = (e₂² + o₂²)J₁ + (e₂o₁ + o₂e₁)J₋₁` and `K₋ = (o₁e₂ + e₁o₂)J₁ + (o₁² + e₁²)J₋₁`
(all `e_j, o_j` at `p = e^{−π²/τ}`).

Scope: `G(c; q) = gc c τ`, `e_j, o_j = n76_e1, n76_o1, n76_e2, n76_o2`, `K± = n76_Kp, n76_Km`,
`J₁ = n77_af1_J1`, `J₋₁ = n77_af1_Jm1`; the two conjugation identities hold for every `τ`.

[formalises: v290 Lemma P412 (4)] -/
theorem n77_af1_P412_four {τ : ℂ} (hτ : 0 < τ.re) :
    n77_af1_J1 τ = starRingEnd ℂ (n76_Km (starRingEnd ℂ τ)) ∧
    n77_af1_Jm1 τ = starRingEnd ℂ (n76_Kp (starRingEnd ℂ τ)) ∧
    n76_Kp τ = (n76_e2 τ ^ 2 + n76_o2 τ ^ 2) * n77_af1_J1 τ +
      (n76_e2 τ * n76_o1 τ + n76_o2 τ * n76_e1 τ) * n77_af1_Jm1 τ ∧
    n76_Km τ = (n76_o1 τ * n76_e2 τ + n76_e1 τ * n76_o2 τ) * n77_af1_J1 τ +
      (n76_o1 τ ^ 2 + n76_e1 τ ^ 2) * n77_af1_Jm1 τ := by
  obtain ⟨h1, h2⟩ := n77_af1_G_of_J hτ
  refine ⟨n77_af1_J1_conj τ, n77_af1_Jm1_conj τ, ?_, ?_⟩
  · rw [n76_Kp, h1, h2]; ring
  · rw [n76_Km, h1, h2]; ring

end MockTheta.N77
