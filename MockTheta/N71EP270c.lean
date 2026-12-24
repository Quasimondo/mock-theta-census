module

public import MockTheta.N71E2S6
import Mathlib.Tactic

/-!
# v218, Lemmas P270 and P271 (b) from steps 1–5 and the geometry of the lifts

Step 6 of the proof of Lemma P270 is `n71_e2_S6` (sub-helper E2). What remains of Lemma P270
is `n71_e_S15` (steps 1–5) and `n71_e_GeomLift` (the line condition on the lifts of `[0, v]`,
from (K) of Lemma P269 (d)).
-/

@[expose] public section

open Complex Real Set Metric

noncomputable section

namespace MockTheta.N71

open V211 (A1)

/-- Lemma P270 (`n71_e_P270`) from steps 1–5 and the line condition on the lifts, for any `b`
equal to `𝔟_i = n71_e_bM M` on `|ξ| ≤ 0.345`. -/
theorem n71_e_P270_of_S15 {ρ : ℝ} (hρ : 0.345 < ρ) (M : n71_MorseInv ρ) (h15 : n71_e_S15 M)
    (hG : n71_e_GeomLift M) {b : ℂ → ℂ}
    (hb : ∀ ξ ∈ closedBall (0 : ℂ) 0.345, b ξ = n71_e_bM M ξ) : n71_e_P270 b :=
  n71_e_P270_of_steps M h15 (n71_e2_S6 hρ M hG) hb

/-- Lemma P271 (b) from steps 1–5 of the proof of Lemma P270 and the line condition on the lifts. -/
theorem n71_e_P271_b_of_S15 (H : n71_e_BI) {ρ : ℝ} (hρ : 0.345 < ρ) (M : n71_MorseInv ρ)
    (h15 : n71_e_S15 M) (hG : n71_e_GeomLift M)
    (hb : ∀ ξ ∈ closedBall (0 : ℂ) 0.345, H.b ξ = n71_e_bM M ξ) :
    ∃ t₀ > 0, ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, ∀ J : ℕ, 0 < t → t ≤ t₀ → 0.4 ≤ σ → σ ≤ 8 →
      1 ≤ J →
      ‖V189.gc I (n71_tau t σ) - ((√(2 / √3) : ℝ) : ℂ) * cexp (A1 / n71_tau t σ) *
          ∑ j ∈ Finset.range J, V190.bP j * n71_tau t σ ^ j‖ ≤
        C / t ^ k * ‖cexp (A1 / n71_tau t σ)‖ *
          (Real.exp (-(n71_gam σ / ‖n71_tau t σ‖)) + J * n71_MJ J ‖n71_tau t σ‖ σ) :=
  n71_e_P271_b H (n71_e_P270_of_S15 hρ M h15 hG hb)

end MockTheta.N71
