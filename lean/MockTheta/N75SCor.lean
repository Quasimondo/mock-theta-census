module

public import MockTheta.N75SLem
import Mathlib.Tactic

/-!
# v179 Corollaries 44, 45, v180 Corollary 46 and v182 Corollary 48 without hypotheses

The numerical inequalities of Lemmas P173 (v179) and P175 (v180), hypotheses of
`n75_p_cor44`, `n75_p_cor45`, `n75_p_cor46`, `n75_p_cor48` (`N75PM.lean`), are discharged by
`n75_s_lemmaP173` and `n75_s_lemmaP175` (`N75SLem.lean`). In Corollaries 46 and 48 the forms are
those of the census (`n75_s_formsA`, `n75_p_forms7`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.N74 MockTheta.V189
  MockTheta.K159

/-- **v179 Corollary 44, the analytic part, without hypotheses**: for the functions with two
factors `1/(−q)`, no coupling factor, both quadratic coefficients odd and the seven forms
`(α, b, γ)` of Lemma P173 (a): at every primitive root `ζ` of even order `N = 2M`, `f` is bounded
on the radius, `f(ζe^{−t}) → f^♭(ζ)`, with an asymptotic expansion to all orders (Theorem 184);
at every primitive root of odd order the terms are bounded uniformly on the radius and
`f(ρζ) → f°(ζ)` (Theorem 156 of v165).

Scope: as in `n75_p_cor44`, with `S° < 0` from `n75_s_Sdeg_neg`. Not formalised: the classes and
counts of the census (12 classes, 126 functions, 2,436 cells) and the measured exponent.
[formalises: v179 Corollary 44 (the analytic part)] -/
theorem n75_s_cor44 :
    (∀ (M : ℕ) (ζ : ℂ), IsPrimitiveRoot ζ (2 * M) → 0 < M →
      ∀ α b γ : ℤ, (α, b, γ) ∈ n75_p_forms7 → ∀ (δ ε : ℤ) (σ σ' : ℂ), Odd δ → Odd ε →
      σ ^ 2 = 1 → σ' ^ 2 = 1 →
      (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ)))‖ ≤ C) ∧
      Tendsto (fun t : ℝ ↦ n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ)))) (𝓝[>] 0)
        (𝓝 (n75_fflat α δ b γ ε σ σ' ζ M)) ∧
      (∃ A : ℕ → ℂ, ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) - ∑ k ∈ range J, A k * (t : ℂ) ^ k‖ ≤
          C * t ^ J)) ∧
    (∀ (N : ℕ) (ζ : ℂ), Odd N → IsPrimitiveRoot ζ N →
      ∀ α b γ : ℤ, (α, b, γ) ∈ n75_p_forms7 → ∀ (δ ε : ℤ) (σ σ' : ℂ), Odd δ → Odd ε →
      (σ = 1 ∨ σ = -1) → (σ' = 1 ∨ σ' = -1) →
      ∃ ρ₀ C θ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ 0 ≤ θ ∧ θ < 1 ∧
        (∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 → ∀ p : ℕ × ℕ,
          ‖n74_a_ft (ρ * ζ) σ σ' α b γ δ ε p‖ ≤ C * θ ^ (p.1 / N + p.2 / N)) ∧
        (∃ B : ℝ, ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
          Summable (n74_a_ft (ρ * ζ) σ σ' α b γ δ ε) ∧
            ‖∑' p, n74_a_ft (ρ * ζ) σ σ' α b γ δ ε p‖ ≤ B) ∧
        Tendsto (fun ρ : ℝ ↦ ∑' p, n74_a_ft (ρ * ζ) σ σ' α b γ δ ε p) (𝓝[<] 1)
          (𝓝 (kf_fcirc N ζ σ σ' α b γ δ ε))) :=
  n75_p_cor44 fun _ _ _ h ↦ n75_s_Sdeg_neg h

/-- **v179 Corollary 45, the analytic part, without hypotheses**: Theorem 182 of v178 applies to
the forms `α = 3`, `b = −1, 1, 2`: `f/E → C_f(ζ)`, `t·log|f| → π²/(15N²)` where `C_f(ζ) ≠ 0`,
and `C_f(−1) ≠ 0`.

Scope: as in `n75_p_cor45`, with `S ≤ 0.359`, `S ≤ 0.171` from `n75_s_lemmaP173`. Not
formalised: the nine classes and 108 functions.
[formalises: v179 Corollary 45 (the analytic part)] -/
theorem n75_s_cor45 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ∀ (δ b : ℤ) (σ σ' : ℂ) (e : ℤ), b = -1 ∨ b = 1 ∨ b = 2 → Odd δ → σ ^ 2 = 1 →
      (σ' = 1 ∨ σ' = -1) →
      Tendsto (fun t ↦ n75_m_f182 ζ t σ' e 3 δ b σ / n74_a_E M ζ t) (𝓝[>] 0)
        (𝓝 (n75_m_Cf M ζ σ' e 3 δ b σ)) ∧
      (n75_m_Cf M ζ σ' e 3 δ b σ ≠ 0 →
        Tendsto (fun t ↦ t * Real.log ‖n75_m_f182 ζ t σ' e 3 δ b σ‖) (𝓝[>] 0)
          (𝓝 (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2)))) ∧
      (ζ = -1 → n75_m_Cf M ζ σ' e 3 δ b σ ≠ 0) := by
  refine n75_p_cor45 (fun b hb ↦ ?_) hζ hM
  rcases hb with rfl | rfl | rfl
  · exact ⟨0.359, n75_s_pi215, n75_s_S178m⟩
  · exact ⟨0.171, by linarith [n75_s_pi215], n75_s_S178p (Or.inl rfl)⟩
  · exact ⟨0.171, by linarith [n75_s_pi215], n75_s_S178p (Or.inr rfl)⟩

/-- **v180 Corollary 46, the analytic part, without hypotheses**: at every primitive root `ζ` of
even order `N = 2M`: case A with the twelve forms `(a_g, b, α)` of the census:
`f(ζe^{−t}) → f^♮(ζ)`; case B: `f(ζe^{−t}) → f(ζ)`; case C: `f/E` converges (Theorems 171, 187)
and `t·log|f| → π²/(15N²)` where the limit is not `0`.

Scope: as in `n75_p_cor46`; case A for `(a_g, b, α) ∈ n75_s_formsA` (the list of
`truncating.py`, part 1), with `S_F < 0` from `n75_s_lemmaP175`. Not formalised: the 62 classes
and the counts (616, 272, 200, 144, 916 = 598 + 288 + 30), the measured exponents.
[formalises: v180 Corollary 46 (the analytic part)] -/
theorem n75_s_cor46 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∀ (ag dg α δ b : ℤ) (sg σ : ℂ), (ag, b, α) ∈ n75_s_formsA → Odd δ →
      ‖sg‖ = 1 → σ ^ 2 = 1 →
      Tendsto (fun t : ℝ ↦ n75_fA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ)))) (𝓝[>] 0)
        (𝓝 (n75_fnat ag dg α δ b sg σ ζ M))) ∧
    (∀ (a b c d e : ℤ) (s₁ s₂ : ℂ), 0 < a → 0 < c → b ^ 2 < a * c → ‖s₁‖ = 1 → ‖s₂‖ = 1 →
      Tendsto (fun t : ℝ ↦ n75_fB a b c d e s₁ s₂ (ζ * cexp (-(t : ℂ)))) (𝓝[>] 0)
        (𝓝 (n75_fB a b c d e s₁ s₂ ζ))) ∧
    (∀ (a b d : ℤ) (s₁ : ℂ) (l : ℕ), (s₁ = 1 ∨ s₁ = -1) → 1 ≤ a → -1 ≤ b → b ^ 2 < a * 2 →
      Even (a - d) →
      Tendsto (fun t ↦ n74_b_f ζ t s₁ 1 a b 2 d (2 * l) (-1) 1 / n74_a_E M ζ t) (𝓝[>] 0)
        (𝓝 (∑ m ∈ range M, n74_b_A171z ζ s₁ a d m * n74_a_lam M ζ (l + b * m))) ∧
      (∑ m ∈ range M, n74_b_A171z ζ s₁ a d m * n74_a_lam M ζ (l + b * m) ≠ 0 →
        Tendsto (fun t ↦ t * Real.log ‖n74_b_f ζ t s₁ 1 a b 2 d (2 * l) (-1) 1‖) (𝓝[>] 0)
          (𝓝 (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2)))) ∧
      Tendsto (fun t ↦ n74_b_f ζ t s₁ (-1) a b 2 d (2 * l) (-1) 1 / n74_a_E M ζ t) (𝓝[>] 0)
        (𝓝 (∑ m ∈ range M, n74_b_A171z ζ s₁ a d m * ((√Real.goldenRatio : ℝ) : ℂ) *
          n74_a_lam M ζ (l + b * m + M))) ∧
      (∑ m ∈ range M, n74_b_A171z ζ s₁ a d m * ((√Real.goldenRatio : ℝ) : ℂ) *
          n74_a_lam M ζ (l + b * m + M) ≠ 0 →
        Tendsto (fun t ↦ t * Real.log ‖n74_b_f ζ t s₁ (-1) a b 2 d (2 * l) (-1) 1‖) (𝓝[>] 0)
          (𝓝 (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2))))) := by
  refine ⟨fun ag dg α δ b sg σ hf hδ hs hσ ↦ ?_, (n75_p_cor46 hζ hM).2⟩
  obtain ⟨hag, hα1, hα, hb⟩ := n75_s_formsA_mem hf
  exact (n75_p_cor46 hζ hM).1 ag dg α δ b sg σ hag hα1 hα hδ hb hs hσ (n75_s_formsA_SFneg hf)

lemma n75_s_forms7_mirror {α b γ : ℤ} (h : (α, b, γ) ∈ n75_p_forms7) (hα : 1 < α) :
    b ^ 2 < (α - 1) * γ ∧ n75_SFneg (α - 1) γ (-b) := by
  simp only [n75_p_forms7, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · norm_num at hα
  · norm_num at hα
  · exact ⟨by norm_num, (n75_lemmaP175.2 _ _ (by norm_num)).2⟩
  · exact ⟨by norm_num, (n75_lemmaP175.2 _ _ (by norm_num)).2⟩
  · exact ⟨by norm_num, n75_s_SFneg3 (Or.inl ⟨by norm_num, by norm_num⟩)⟩
  · exact ⟨by norm_num, n75_s_SFneg3 (Or.inr ⟨by norm_num, by norm_num⟩)⟩
  · exact ⟨by norm_num, n75_s_SFneg_two (by norm_num)⟩

/-- **v182 Corollary 48, the analytic part, without hypotheses**: at every primitive root `ζ` of
even order `N = 2M`, the pairs `(f, 𝔪_h f)` of the census are related to all orders: with the
other factor `(−q)` (Theorem 190 (a), the forms of case A), with `1/(−q)` and an odd coefficient
(Theorem 190 (b), the forms of Lemma P173 (a) with `α > 1`), with `1/(−q)` and the coefficient `2`
(Theorem 191, `α = 3`, `b = ±1`); the double mirrors of the class `(3, −1, 3; +, +)`:
`f − 4q^{2−(δ+ε)/2}𝔪_g𝔪_h f = O(t^J)`.

Scope: as in `n75_p_cor48`, with the inequalities of Lemmas P173, P175 from `n75_s_lemmaP173`,
`n75_s_lemmaP175` (and `S_F < 0` for the mirror form `(2, −2, 3)`, `n75_s_SFneg_two`). Not
formalised: the counts (528 variables, 144 pairs, 131 and 136 functions, 19 double mirrors) and
the identification of the six census functions d3926, …, d3711.
[formalises: v182 Corollary 48 (the analytic part)] -/
theorem n75_s_cor48 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∀ (ag dg α δ b : ℤ) (sg σ : ℂ), (ag, b, α) ∈ n75_s_formsA → 1 < α → b ^ 2 < ag * (α - 1) →
      Odd δ → ‖sg‖ = 1 → σ ^ 2 = 1 → ∀ J : ℕ,
      ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_fA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ))) + 2 * σ *
          (ζ * cexp (-(t : ℂ))) ^ ((α - δ) / 2) *
            n75_mirA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ)))‖ ≤ C * t ^ J) ∧
    (∀ (α δ b γ ε : ℤ) (σ σ' : ℂ), (α, b, γ) ∈ n75_p_forms7 → 1 < α → Odd δ →
      Odd ε → σ ^ 2 = 1 → σ' ^ 2 = 1 → ∀ J : ℕ,
      ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) + 2 * σ * (ζ * cexp (-(t : ℂ))) ^
          ((α - δ) / 2) * n75_fA (α - 1) (2 * α - 1 - δ) γ (ε - 2 * b) (-b) σ σ'
            (ζ * cexp (-(t : ℂ)))‖ ≤ C * t ^ J) ∧
    (∀ (δ b : ℤ) (σ σ' : ℂ) (e : ℤ), Odd δ → σ ^ 2 = 1 →
      (σ' = 1 ∨ σ' = -1) → (b = 1 ∨ b = -1) → ∀ J : ℕ,
      ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖(n75_m_f182 ζ t σ' e 3 δ b σ + 2 * σ * (ζ * cexp (-(t : ℂ))) ^ ((3 - δ) / 2) *
          n75_p_mir182 ζ t σ' e 3 δ b σ) / n74_a_E M ζ t‖ ≤ C * t ^ J) ∧
    (∀ δ ε : ℤ, Odd δ → Odd ε → ∀ J : ℕ,
      ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_fH 3 δ (-1) 3 ε 1 1 (ζ * cexp (-(t : ℂ))) - 4 * (ζ * cexp (-(t : ℂ))) ^
          (2 - (δ + ε) / 2) * n75_mirA 2 (5 - δ) 3 (ε + 2) 1 1 1 (ζ * cexp (-(t : ℂ)))‖ ≤
          C * t ^ J) := by
  have h := n75_p_cor48 hζ hM
  refine ⟨fun ag dg α δ b sg σ hf hα hb hδ hs hσ J ↦ ?_,
    fun α δ b γ ε σ σ' hf hα hδ hε hσ hσ' J ↦ ?_,
    fun δ b σ σ' e hδ hσ hσ' hb J ↦ ?_, fun δ ε hδ hε J ↦ ?_⟩
  · obtain ⟨hag, -, hαo, -⟩ := n75_s_formsA_mem hf
    exact h.1 ag dg α δ b sg σ hag hα hb hαo hδ hs hσ (n75_s_formsA_SFneg hf) J
  · obtain ⟨hα1, hγ1, -, hαo, hγo⟩ := n75_p_forms7_mem hf
    obtain ⟨hb, hSF⟩ := n75_s_forms7_mirror hf hα
    exact h.2.1 α δ b γ ε σ σ' hα (by omega) hb hαo hδ hγo hε hσ hσ' (n75_s_Sdeg_neg hf) hSF J
  · rcases hb with rfl | rfl
    · exact h.2.2.1 3 δ 1 σ σ' 0.171 e le_rfl (by decide) hδ hσ hσ' (Or.inl rfl)
        (by linarith [n75_s_pi215]) (n75_s_S178p (Or.inl rfl)) J
    · exact h.2.2.1 3 δ (-1) σ σ' 0.359 e le_rfl (by decide) hδ hσ hσ' (Or.inr rfl)
        n75_s_pi215 n75_s_S178m J
  · exact h.2.2.2 δ ε hδ hε (n75_s_Sdeg_neg (by decide))
      (n75_s_SFneg3 (Or.inl ⟨by norm_num, by norm_num⟩)) J

end MockTheta.N75
