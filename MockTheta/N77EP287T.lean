module

public import MockTheta.N77EP287c
import Mathlib.Tactic

/-!
# v225 Lemma P287: the statements

(a) `|β_j| ≤ K·j!·R^{−j}`, `R = 0.48` (Theorem 235 (a) of v222); (b) the remainder after `J`
terms for `0.35 ≤ σ ≤ 20`, given Lemma P286 (`N77EP287`); (c) the single terms
`β_j·𝔅_j(A₁, n)` (`N77EP287c`).
-/

@[expose] public section

open Complex Real Set Metric

noncomputable section

namespace MockTheta.N77

open MockTheta.N60 MockTheta.N71 MockTheta.N75 MockTheta.N76
open V211 (A1)
open V210 (Vcl AV)

/-- **Lemma P287 (a)** of v225: `|β_j| ≤ K·j!·R^{−j}` for all `j ≥ 0`, `R = 0.48`.

Scope: `β_j = V190.bP j` (Theorem 226 of v213); this is Theorem 235 (a) of v222
(`N75.n75_c2_T235_a`).

[formalises: v225 Lemma P287 (a)] -/
theorem n77_lemP287_a : ∃ K, ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * (1 / 0.48) ^ j :=
  n75_c2_T235_a

/-- **Lemma P287 (b)** of v225, given Lemma P286: for `0 < t ≤ t₀`, `0.35 ≤ σ ≤ 20`,
`τ = t(1 + iσ)` and `J ≥ 1`: `|g_i(τ) − (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J} β_jτ^j| ≤
C·t^{−k}·|e^{A₁/τ}|·(e^{−γ/|τ|} + J·𝔐_J)`, `𝔐_J = max{Γ(x + ½)(|τ|/R)^x : min(J, 0.9γ/|τ|) ≤ x
≤ J}`, `R = 0.48` (`n77_e_MJ`).

Scope: `β_j = V190.bP j`, `γ = n76_ss_gam σ`, `𝔟_i` that of Lemma P282 of v222 (`n75_c2_b`);
Lemma P286 is the hypothesis `n77_e_P286 n75_c2_b`; `t^{−k}` is the `t^{−C}` of the text and
`𝔐_J` is a supremum over real `x`.

[formalises: v225 Lemma P287 (b, given Lemma P286)] -/
theorem n77_lemP287_b (hP : n77_e_P286 n75_c2_b) :
    ∃ t₀ > 0, ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, ∀ J : ℕ, 0 < t → t ≤ t₀ → 0.35 ≤ σ → σ ≤ 20 →
      1 ≤ J →
      ‖V189.gc I (n71_tau t σ) - ((√(2 / √3) : ℝ) : ℂ) * cexp (A1 / n71_tau t σ) *
          ∑ j ∈ Finset.range J, V190.bP j * n71_tau t σ ^ j‖ ≤
        C / t ^ k * ‖cexp (A1 / n71_tau t σ)‖ *
          (Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖)) + J * n77_e_MJ J ‖n71_tau t σ‖ σ) :=
  n77_e_P287_b_of hP

/-- **Lemma P287 (c)** of v225: for all `j ≥ 0`, `n > 0` and `r > 0`:
`|β_j·𝔅_j(A₁, n)| ≤ K·j!·R^{−j}·[r^{j+1/2}·exp(((V/(2r))² + (nr)²)^{1/2}) + Γ(j + ½)·n^{−j−1/2}]`.

Scope: `β_j = V190.bP j`, `𝔅_j(A₁, n) = n60d_B AV n j` (`𝔅^{½}_j` of Lemma P199 of v192),
`R = 0.48`, `n` real `> 0` (the text: `n ≥ 1`). The contour is not the two edges of the cut
but rays at a small distance from it (Lemma P199 (a) as formalised needs a path in the slit
plane); this only changes the constant.

[formalises: v225 Lemma P287 (c)] -/
theorem n77_lemP287_c : ∃ K, ∀ j : ℕ, ∀ n : ℝ, 0 < n → ∀ r : ℝ, 0 < r →
    ‖V190.bP j * n60d_B AV n j‖ ≤ K * j.factorial * (1 / 0.48) ^ j *
      (r ^ ((j : ℝ) + 1 / 2) * Real.exp (√((Vcl / (2 * r)) ^ 2 + (n * r) ^ 2)) +
        Real.Gamma ((j : ℝ) + 1 / 2) * (1 / n) ^ ((j : ℝ) + 1 / 2)) := by
  obtain ⟨K, hK⟩ := n75_c2_T235_a
  refine ⟨3 * max K 0, fun j n hn r hr ↦ ?_⟩
  have hB := n77_e_Bhank_le hn hr j
  set X := r ^ ((j : ℝ) + 1 / 2) * Real.exp (√((Vcl / (2 * r)) ^ 2 + (n * r) ^ 2))
  set G := Real.Gamma ((j : ℝ) + 1 / 2) * (1 / n) ^ ((j : ℝ) + 1 / 2)
  have hX : 0 ≤ X := by positivity
  have hG : 0 ≤ G := mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
  set W := (j.factorial : ℝ) * (1 / 0.48) ^ j
  have hW : 0 ≤ W := by positivity
  have hb : ‖V190.bP j‖ ≤ max K 0 * W := by
    refine (hK j).trans ?_
    simp only [W]
    rw [← mul_assoc]
    gcongr
    exact le_max_left _ _
  rw [norm_mul]
  calc ‖V190.bP j‖ * ‖n60d_B AV n j‖ ≤ (max K 0 * W) * (X + 3 * G) :=
        mul_le_mul hb hB (norm_nonneg _) (by positivity)
    _ ≤ (max K 0 * W) * (3 * (X + G)) := by
        gcongr
        linarith
    _ = 3 * max K 0 * j.factorial * (1 / 0.48) ^ j * (X + G) := by simp only [W]; ring

/-- **Lemma P287** of v225, given Lemma P286: (a), (b), (c) together.

Scope: as in the parts (`β_j = V190.bP j`, `R = 0.48`, `γ = n76_ss_gam σ`, `𝔟_i = n75_c2_b`;
Lemma P286 is the hypothesis `n77_e_P286 n75_c2_b`).

[formalises: v225 Lemma P287 (given Lemma P286)] -/
theorem n77_lemP287 (hP : n77_e_P286 n75_c2_b) :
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
  ⟨n77_lemP287_a, n77_lemP287_b hP, n77_lemP287_c⟩

end MockTheta.N77
