module

public import MockTheta.MinusP247
import Mathlib.Tactic

/-!
# v211 Lemma P246, whole (soft form)

Part (a) for the function `𝔟_i = e^{−iπ/4}·bB û` of the soft form of (b) (`V211.lemmaP246_b`):
it is holomorphic on the disc `|σ| < R²/2` (which contains `σ₁ = r²/2`), bounded on every smaller
closed disc, and `𝔟_i(0)·Γ(½)/(2π)^{1/2} = (2/√3)^{1/2}`. The value at `0` is the coefficient
identity of Lemma P247 (a) (`BD.coeff_eq`, formal series compared on the ray `σ = 0`) at `j = 0`,
with `b₀ = 1` (`V190.bP_zero`).
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.Z4

open MockTheta.V211 MockTheta.V210

/-- **Lemma P246** (v211), soft form. There are `û` (holomorphic on `|𝗌| < R`, `R ≤ 1`, with
values in `G`), `0 < r < R` such that for `𝔟_i = e^{−iπ/4}·bB û`:
(a) `𝔟_i` is holomorphic on `|σ| < R²/2`, bounded on `|σ| ≤ ρ` for every `ρ < R²/2`, and
`𝔟_i(0)·Γ(½)/(2π)^{1/2} = (2/√3)^{1/2}`;
(b) there are `t₀, κ₀ > 0` and `C` such that for `τ = t(1 + iσ)`, `0 < t ≤ t₀`, `0 ≤ σ ≤ λ = √15`:
`g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}[∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟_i(σ) dσ + ε]`,
`|ε| ≤ C·t^{−1}·e^{−κ₀ϰ}`, `σ₁ = r²/2`, `ϰ = Re(1/τ)`.

Scope: as `V211.lemmaP246_b`: `û` from the holomorphic Morse lemma at the saddle `π/3`
(`exists_saddleData`), so `σ₁ = r²/2`, `ρ_i` (any `ρ` with `σ₁ < ρ < R²/2`), `κ₀`, `t₀` and `C`
are not the explicit values of v211 (`σ₁ = 0.2`, `ρ_i = 0.28`, from Lemma P245 (c), certified
computations); `t^{−1}` in place of `t^{−C}`; `g_i = gc i`, the series of Lemma P184.
[formalises: v211 Lemma P246 (a and b, with unspecified radii)] -/
theorem lemmaP246 : ∃ (uh : ℂ → ℂ) (R r : ℝ), HypL uh R ∧ 0 < r ∧ r < R ∧
    (DifferentiableOn ℂ (fun σ ↦ cexp (-(π / 4 : ℂ) * I) * bB uh σ) (ball 0 (R ^ 2 / 2)) ∧
      (∀ ρ : ℝ, ρ < R ^ 2 / 2 → ∃ M : ℝ, ∀ σ ∈ closedBall (0 : ℂ) ρ,
        ‖cexp (-(π / 4 : ℂ) * I) * bB uh σ‖ ≤ M) ∧
      cexp (-(π / 4 : ℂ) * I) * bB uh 0 * (Real.Gamma (1 / 2) : ℂ) *
        ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) = ((√(2 / √3) : ℝ) : ℂ)) ∧
    ∃ t₀ C κ₀ : ℝ, 0 < t₀ ∧ 0 < κ₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 → ∃ ε : ℂ,
      V189.gc I ((t : ℂ) * (1 + σ * I)) = (2 * π * ((t : ℂ) * (1 + σ * I))) ^ (-(1 / 2 : ℂ)) *
        cexp ((t : ℂ) * (1 + σ * I) / 8) * cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
        ((∫ x in (0 : ℝ)..(r ^ 2 / 2), cexp (-(x : ℂ) / ((t : ℂ) * (1 + σ * I))) *
          (((√x)⁻¹ : ℝ) : ℂ) * (cexp (-(π / 4 : ℂ) * I) * bB uh x)) + ε) ∧
      ‖ε‖ ≤ C / t * Real.exp (-(κ₀ * (1 / (t * (1 + σ ^ 2))))) := by
  obtain ⟨D⟩ := exists_saddleData
  obtain ⟨t₀, C, κ₀, h1, h2, h⟩ := D.laplace
  have hd : DifferentiableOn ℂ (fun σ ↦ cexp (-(π / 4 : ℂ) * I) * bB D.uh σ)
      (ball 0 (D.R ^ 2 / 2)) := (differentiableOn_bB' D.hypL).const_mul _
  refine ⟨D.uh, D.R, D.rr, D.hypL, D.rr_pos, D.rr_lt_R, ⟨hd, fun ρ hρ ↦ ?_, ?_⟩,
    t₀, C, κ₀, h1, h2, h⟩
  · obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
      (hd.continuousOn.mono (closedBall_subset_ball hρ))
    exact ⟨M, hM⟩
  · obtain ⟨t₁, κ₁, ht₁, -, hκ₁, hF⟩ := D.hForm
    have e := D.bd.coeff_eq ht₁ hκ₁ hF 0
    rw [V190.bP_zero, mul_one] at e
    rw [e]
    simp only [BD.dK, BD.cB, BD.bj, Finset.sum_range_one, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_zero, Nat.sub_self, CharP.cast_eq_zero, zero_add, mul_one]
    simp only [SaddleData.bd]
    ring

/-- **Lemma P247** (v211), soft form, for the `𝔟_i = e^{−iπ/4}·bB û` of `lemmaP246`: with
`B : BD` the data `𝔟_i`, `σ₁ = r²/2`, `σ₁ < ρ < ρ′ = R²/2`:
(a) `(2/√3)^{1/2}Σ_j b_jτ^j = (2π)^{−1/2}e^{τ/8}Σ_j 𝔟_{i,j}Γ(j + ½)τ^j` coefficientwise
(`B.dK j`), and `|b_j| ≤ K·j!·ρ^{−j}` for all `j`;
(b) there are `t₀, κ₁ > 0` and `C` such that for `0 < t ≤ t₀`, `0 ≤ σ ≤ λ = √15`,
`τ = t(1 + iσ)`, `ϰ = Re(1/τ)` and every `J ≥ 1`:
`|g_i(τ) − (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J} b_jτ^j| ≤ C·t^{−2}·|e^{A₁/τ}|·(e^{−κ₁ϰ} + J·𝔐_J(ϰ))`.

Scope: as `V211.lemmaP247_a`, `lemmaP247_b`, here for one `û` (that of `lemmaP246`): the radius
`ρ` (v211: `ρ_i = 0.28`), `σ₁`, `κ₁ = min(κ₀, σ₁)`, `t₀`, `C` are not explicit; `t^{−2}` stands
for `t^{−C}`; `𝔐_J(ϰ) = B.MJ J ϰ`, the maximum of `Γ(x + ½)(ρϰ)^{−x}` over real
`x ∈ [min(J, 0.9σ₁ϰ), J]`; `b_j = V190.bP j` (Lemma P192 (a) of v190).
[formalises: v211 Lemma P247 (a and b, with unspecified radii)] -/
theorem lemmaP247 : ∃ (uh : ℂ → ℂ) (R r : ℝ), HypL uh R ∧ 0 < r ∧ r < R ∧ ∃ B : BD,
    B.b = (fun σ ↦ cexp (-(π / 4 : ℂ) * I) * bB uh σ) ∧ B.s1 = r ^ 2 / 2 ∧
    B.ρ' = R ^ 2 / 2 ∧
    ((∀ j : ℕ, ((√(2 / √3) : ℝ) : ℂ) * V190.bP j = B.dK j) ∧
      ∃ K, ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * B.ρ⁻¹ ^ j) ∧
    ∃ t₀ κ₁ C : ℝ, 0 < t₀ ∧ 0 < κ₁ ∧
      ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 → 1 ≤ J →
        ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - ((√(2 / √3) : ℝ) : ℂ) *
            cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
            ∑ j ∈ Finset.range J, V190.bP j * ((t : ℂ) * (1 + σ * I)) ^ j‖ ≤
          C / t ^ 2 * ‖cexp (A1 / ((t : ℂ) * (1 + σ * I)))‖ *
            (Real.exp (-(κ₁ * (1 / ((t : ℂ) * (1 + σ * I))).re)) +
              J * B.MJ J (1 / ((t : ℂ) * (1 + σ * I))).re) := by
  obtain ⟨D⟩ := exists_saddleData
  obtain ⟨t₀, κ₀, ht₀, ht₀1, hκ₀, hF⟩ := D.hForm
  obtain ⟨C, hC⟩ := D.bd.P247_b ht₀ ht₀1 hκ₀ hF
  exact ⟨D.uh, D.R, D.rr, D.hypL, D.rr_pos, D.rr_lt_R, D.bd, rfl, rfl, rfl,
    ⟨D.bd.coeff_eq ht₀ hκ₀ hF, D.bd.bP_bound ht₀ hκ₀ hF⟩,
    t₀, min κ₀ D.bd.s1, C, ht₀, lt_min hκ₀ D.bd.hs1, hC⟩

end MockTheta.Z4
