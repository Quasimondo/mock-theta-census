module

public import MockTheta.N77EP287T
public import MockTheta.N77EHMain
import Mathlib.Tactic

/-!
# v225 Lemma P287 without hypotheses

Lemma P287 (b) and the whole Lemma P287, with Lemma P286 (`n77_lemP286`, `N77EHMain`) in place
of the hypothesis of `n77_lemP287_b` and `n77_lemP287` (`N77EP287T`).
-/

@[expose] public section

open Complex Real Set Metric

noncomputable section

namespace MockTheta.N77

open MockTheta.N60 MockTheta.N71 MockTheta.N75 MockTheta.N76
open V211 (A1)
open V210 (Vcl AV)

/-- **Lemma P287 (b)** of v225: for `0 < t ≤ t₀`, `0.35 ≤ σ ≤ 20`, `τ = t(1 + iσ)` and
`J ≥ 1`: `|g_i(τ) − (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J} β_jτ^j| ≤
C·t^{−k}·|e^{A₁/τ}|·(e^{−γ/|τ|} + J·𝔐_J)`, `R = 0.48` (`n77_e_MJ`).

Scope: as in `n77_lemP287_b` (`β_j = V190.bP j`, `γ = n76_ss_gam σ`, `𝔟_i = n75_c2_b`,
`t^{−k}` for `t^{−C}`, `𝔐_J` a supremum over real `x`); Lemma P286 is `n77_lemP286`.

[formalises: v225 Lemma P287 (b)] -/
theorem n77_lemP287_b_uncond :
    ∃ t₀ > 0, ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, ∀ J : ℕ, 0 < t → t ≤ t₀ → 0.35 ≤ σ → σ ≤ 20 →
      1 ≤ J →
      ‖V189.gc I (n71_tau t σ) - ((√(2 / √3) : ℝ) : ℂ) * cexp (A1 / n71_tau t σ) *
          ∑ j ∈ Finset.range J, V190.bP j * n71_tau t σ ^ j‖ ≤
        C / t ^ k * ‖cexp (A1 / n71_tau t σ)‖ *
          (Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖)) + J * n77_e_MJ J ‖n71_tau t σ‖ σ) :=
  n77_lemP287_b n77_lemP286

/-- **Lemma P287** of v225: (a), (b), (c) together.

Scope: as in the parts (`β_j = V190.bP j`, `R = 0.48`, `γ = n76_ss_gam σ`, `𝔟_i = n75_c2_b`;
the contour of (c) as in `n77_lemP287_c`).

[formalises: v225 Lemma P287] -/
theorem n77_lemP287_uncond :
    (∃ K, ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * (1 / 0.48) ^ j) ∧
    (∃ t₀ > 0, ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, ∀ J : ℕ, 0 < t → t ≤ t₀ → 0.35 ≤ σ → σ ≤ 20 →
      1 ≤ J →
      ‖V189.gc I (n71_tau t σ) - ((√(2 / √3) : ℝ) : ℂ) * cexp (A1 / n71_tau t σ) *
          ∑ j ∈ Finset.range J, V190.bP j * n71_tau t σ ^ j‖ ≤
        C / t ^ k * ‖cexp (A1 / n71_tau t σ)‖ *
          (Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖)) + J * n77_e_MJ J ‖n71_tau t σ‖ σ)) ∧
    (∃ K, ∀ j : ℕ, ∀ n : ℝ, 0 < n → ∀ r : ℝ, 0 < r →
      ‖V190.bP j * n60d_B AV n j‖ ≤ K * j.factorial * (1 / 0.48) ^ j *
        (r ^ ((j : ℝ) + 1 / 2) * Real.exp (√((Vcl / (2 * r)) ^ 2 + (n * r) ^ 2)) +
          Real.Gamma ((j : ℝ) + 1 / 2) * (1 / n) ^ ((j : ℝ) + 1 / 2))) :=
  n77_lemP287 n77_lemP286

end MockTheta.N77
