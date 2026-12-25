module

public import MockTheta.N71HLapC
public import MockTheta.N71FHyp
import Mathlib.Tactic

/-!
# v212, Lemma P250 (b), (c), and the input `n71_f_H250` of Theorem 231

With the Laplace formula `n71_h_laplace` (`N71HLapC`) for `𝔟_i = n71_e_bM n71_b_M`, the `BD`
`n71_h_B = n71_b_BD 0.2 0.28` (`σ₁ = 0.2`, `ρ_i = 0.28`, holomorphic on `|σ| < 0.3855`) satisfies
`HForm` with `t₀ = 1/50`, `κ₀ = 0.158` (`n71_h_HForm`); Lemma P247 (b) for `BD`
(`V211.BD.P247_b`, the proof of Lemma P247 of v211 with these constants) gives `V211.H247` with
`κ₁ = min(κ₀, σ₁) = 0.158`, and `V211.BD.bP_bound` the bound `|b_j| ≤ K·j!·0.28^{−j}`.

`n71_h_H250 : n71_f_H250` is the last open input of Theorem 231 (v218) in the files `N71F*`.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N71

open V211 (A1)

/-- `𝔟_i` as a `BD` with `σ₁ = 0.2`, `ρ_i = 0.28`. -/
def n71_h_B : V211.BD := n71_b_BD 0.2 0.28 (by norm_num) (by norm_num) (by norm_num)

lemma n71_h_B_ρ : n71_h_B.ρ = 0.28 := rfl

lemma n71_h_B_s1 : n71_h_B.s1 = 0.2 := rfl

lemma n71_h_B_b : n71_h_B.b = n71_e_bM n71_b_M := rfl

theorem n71_h_HForm : n71_h_B.HForm (1 / 50) 0.158 := by
  obtain ⟨C, hC⟩ := n71_h_laplace
  exact ⟨C, fun t σ ht h1 h2 h3 ↦ hC t σ ht h1 h2 h3⟩

lemma n71_h_min : min (0.158 : ℝ) n71_h_B.s1 = 0.158 := by
  rw [n71_h_B_s1]; norm_num

theorem n71_h_H247 : ∃ C : ℝ, V211.H247 n71_h_B (1 / 50) 0.158 C := by
  obtain ⟨C, hC⟩ := n71_h_B.P247_b (by norm_num) (by norm_num) (by norm_num) n71_h_HForm
  refine ⟨C, fun t σ J ht h1 h2 h3 hJ ↦ ?_⟩
  have := hC t σ J ht h1 h2 h3 hJ
  rwa [n71_h_min] at this

/-- **The input `n71_f_H250` of Theorem 231** (Lemma P250 (c) of v212 in the form `V211.H247`,
`ρ_i = 0.28`, `σ₁ = 0.2`, `κ₀ = 0.158 ≥ 0.157`). -/
theorem n71_h_H250 : n71_f_H250 := by
  obtain ⟨C, hC⟩ := n71_h_H247
  exact ⟨n71_h_B, rfl, rfl, 1 / 50, 0.158, C, by norm_num, by norm_num, hC⟩

/-- **Lemma P250 (b)** of v212: for `0 < t ≤ t₀` and `0 ≤ σ ≤ λ = √15`,
`g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}·[∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟_i(σ) dσ + ε]`,
`|ε| ≤ C·t^{−1}·e^{−κ₀ϰ}`, `σ₁ = 0.2`, `ϰ = Re(1/τ) = 1/(t(1 + σ²))`.

Scope: `g_i = V189.gc I` (Lemma P184), `τ = t(1 + iσ)`, `𝔟_i = n71_e_bM n71_b_M` built from the
Morse coordinate of Lemma P248 (b) with `ρ_G = 0.3855` (helper B), `t₀ = 1/50`. The exponent is
`κ₀ = 0.158`, larger than the text's `0.15709`, so the text's bound follows. The path differs
from the text's: the real points are `x₀ ± 0.68` (not the points `x^±` of Lemma P249 (a)), the
far part uses the bound (★) of v189 with the factor `11/32`, and the arcs `|𝗌| = 𝗌₁` are replaced
by the segments `[±𝗌₁, 𝗌^±]` (`𝗌^± = 𝗌(x₀ ± 0.68)`); the cut of the Laplace integral is `1/2`
(as in v211) in place of `s₁ = 0.4`.

[formalises: v212 Lemma P250 (b)] -/
theorem n71_h_P250_b : ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 →
    ∃ ε : ℂ,
      V189.gc I ((t : ℂ) * (1 + σ * I)) = (2 * π * ((t : ℂ) * (1 + σ * I))) ^ (-(1 / 2 : ℂ)) *
        cexp ((t : ℂ) * (1 + σ * I) / 8) * cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
        ((∫ x in (0 : ℝ)..0.2, cexp (-(x : ℂ) / ((t : ℂ) * (1 + σ * I))) *
          (((√x)⁻¹ : ℝ) : ℂ) * n71_e_bM n71_b_M x) + ε) ∧
      ‖ε‖ ≤ C / t * Real.exp (-(0.158 * (1 / ((t : ℂ) * (1 + σ * I))).re)) := by
  obtain ⟨C, hC⟩ := n71_h_laplace
  refine ⟨1 / 50, C, by norm_num, fun t σ ht h1 h2 h3 ↦ ?_⟩
  rw [V210.re_inv_tau ht]
  exact hC t σ ht h1 h2 h3

/-- **Lemma P250 (c)** of v212: `|b_j| ≤ K·j!·ρ_i^{−j}` for all `j`, and for `0 ≤ σ ≤ λ` and all
`J ≥ 1`: `|g_i(τ) − (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J} b_jτ^j| ≤
C·t^{−2}·|e^{A₁/τ}|·(e^{−κ₀ϰ} + J·𝔐_J(ϰ))`.

Scope: `ρ_i = 0.28`, `σ₁ = 0.2`, `𝔐_J = n71_h_B.MJ J` (the largest value of
`Γ(x + ½)(ρ_iϰ)^{−x}` for real `x` between `min(J, 0.9σ₁ϰ)` and `J`), `b_j = V190.bP j`,
`t₀ = 1/50`, and `κ₀ = 0.158` (the text: `0.15709`; the text's bound follows).

[formalises: v212 Lemma P250 (c)] -/
theorem n71_h_P250_c : (∃ K : ℝ, ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * 0.28⁻¹ ^ j) ∧
    n71_h_B.ρ = 0.28 ∧ n71_h_B.s1 = 0.2 ∧
    ∃ t₀ C : ℝ, 0 < t₀ ∧ V211.H247 n71_h_B t₀ 0.158 C := by
  obtain ⟨K, hK⟩ := n71_h_B.bP_bound (by norm_num) (by norm_num) n71_h_HForm
  obtain ⟨C, hC⟩ := n71_h_H247
  exact ⟨⟨K, hK⟩, rfl, rfl, 1 / 50, C, by norm_num, hC⟩

/-- **Lemma P250** of v212 (parts (a), (b), (c)).

Scope: the conjunction of `n71_b_P250_a` (helper B, for the Morse coordinate `n71_b_M`
restricted to `ρ_G = 0.30`), `n71_h_P250_b` and `n71_h_P250_c`, with their scope notes
(`κ₀ = 0.158 ≥ 0.15709`; a different path in (b)).

[formalises: v212 Lemma P250] -/
theorem n71_h_P250 :
    (DifferentiableOn ℂ (n71_e_bM n71_b_M) (ball 0 0.30) ∧
      ∃ K, ∀ σ ∈ closedBall (0 : ℂ) 0.28, ‖n71_e_bM n71_b_M σ‖ ≤ K) ∧
    (∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 →
      ∃ ε : ℂ,
        V189.gc I ((t : ℂ) * (1 + σ * I)) = (2 * π * ((t : ℂ) * (1 + σ * I))) ^ (-(1 / 2 : ℂ)) *
          cexp ((t : ℂ) * (1 + σ * I) / 8) * cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
          ((∫ x in (0 : ℝ)..0.2, cexp (-(x : ℂ) / ((t : ℂ) * (1 + σ * I))) *
            (((√x)⁻¹ : ℝ) : ℂ) * n71_e_bM n71_b_M x) + ε) ∧
        ‖ε‖ ≤ C / t * Real.exp (-(0.158 * (1 / ((t : ℂ) * (1 + σ * I))).re))) ∧
    ((∃ K : ℝ, ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * 0.28⁻¹ ^ j) ∧
      n71_h_B.ρ = 0.28 ∧ n71_h_B.s1 = 0.2 ∧
      ∃ t₀ C : ℝ, 0 < t₀ ∧ V211.H247 n71_h_B t₀ 0.158 C) :=
  ⟨n71_b_P250_a (n71_b_Mr 0.30 (by norm_num) (by norm_num)), n71_h_P250_b, n71_h_P250_c⟩

end MockTheta.N71
