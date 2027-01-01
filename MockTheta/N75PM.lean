module

public import MockTheta.N75PJ
public import MockTheta.N75PL
public import MockTheta.N74AT156
public import MockTheta.N74BT171
public import MockTheta.N75JT187
import Mathlib.Tactic

/-!
# The analytic parts of v179 Corollaries 44, 45, v180 Corollary 46 and v182 Corollary 48

The census corollaries combine the theorems with the numerical inequalities of Lemmas P173 and
P175 (bounds on the cells of a grid, not formalised); these enter as hypotheses. The counts of
classes and functions are not formalised.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.N74 MockTheta.V189
  MockTheta.K159

/-- The seven forms `(α, b, γ)` of Lemma P173 (a) of v179. -/
def n75_p_forms7 : Finset (ℤ × ℤ × ℤ) :=
  {(1, 1, 3), (1, -1, 3), (3, 1, 1), (3, -1, 1), (3, -1, 3), (3, 1, 3), (3, 2, 3)}

lemma n75_p_forms7_mem {α b γ : ℤ} (h : (α, b, γ) ∈ n75_p_forms7) :
    1 ≤ α ∧ 1 ≤ γ ∧ b ^ 2 < α * γ ∧ Odd α ∧ Odd γ := by
  simp only [n75_p_forms7, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

/-- **v179 Corollary 44, the analytic part**: for the functions with two factors `1/(−q)`, no
coupling factor, both quadratic coefficients odd and the forms `(α, b, γ)` of Lemma P173 (a),
given `S° < 0` for these forms (Lemma P173 (a)): at every primitive root of unity `ζ` of even order
`N = 2M`, `f` is bounded on the radius, `f(ζe^{−t}) → f^♭(ζ)`, and `f(ζe^{−t})` has an asymptotic
expansion to all orders (Theorem 184); at every primitive root of odd order the terms are bounded
uniformly on the radius and `f(ρζ) → f°(ζ)` (Theorem 156 of v165).

Scope: the even order as in `n75_p_thm184` (`f` is `n75_fH`), the odd order as in `n74_a_T156`
(`f` is the sum of `n74_a_ft`, the exponent `kf_E α b γ δ ε`); the linear coefficients odd and the
signs `±1`. Not formalised: the classes and counts of the census (12 classes, 126 functions, the
2,436 cells), the measured exponent, the counts 30, 144, 126 of the 300 functions, and the
numerical bounds of Lemma P173 (a), which are the hypothesis.
[formalises: v179 Corollary 44 (the analytic part, given Lemma P173 a)] -/
theorem n75_p_cor44 (hP173 : ∀ α b γ : ℤ, (α, b, γ) ∈ n75_p_forms7 → n75_p_Sdeg α b γ < 0) :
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
          (𝓝 (kf_fcirc N ζ σ σ' α b γ δ ε))) := by
  refine ⟨fun M ζ hζ hM α b γ hf δ ε σ σ' hδ hε hσ hσ' ↦ ?_,
    fun N ζ hN hζ α b γ hf δ ε σ σ' hδ hε hσ hσ' ↦ ?_⟩
  · obtain ⟨hα1, hγ1, hb, hα, hγ⟩ := n75_p_forms7_mem hf
    obtain ⟨h1, h2, h3, -⟩ := (n75_p_thm184 hζ hM).1 α δ b γ ε σ σ' hα1 hγ1 hb hα hδ hγ hε hσ hσ'
      (hP173 α b γ hf)
    exact ⟨h1, h2, h3⟩
  · obtain ⟨hα1, hγ1, hb, hα, hγ⟩ := n75_p_forms7_mem hf
    have had : Even (α - δ) := by
      obtain ⟨x, rfl⟩ := hα; obtain ⟨y, rfl⟩ := hδ; exact ⟨x - y, by ring⟩
    have hce : Even (γ - ε) := by
      obtain ⟨x, rfl⟩ := hγ; obtain ⟨y, rfl⟩ := hε; exact ⟨x - y, by ring⟩
    exact n74_a_T156 hN hζ hσ hσ' had hce (by omega) hb

/-- **v179 Corollary 45, the analytic part**: given the inequality `S < π²/15` for `α = 3` and
`b = −1, 1, 2` (Lemma P173 (b)), Theorem 182 of v178 applies to these forms: `f/E → C_f(ζ)`,
`t·log|f| → π²/(15N²)` where `C_f(ζ) ≠ 0`, and `C_f(−1) ≠ 0`.

Scope: as in `n75_p_thm182` (`f` is `n75_m_f182`, `S < π²/15` is `n75_m_Shyp 3 b s` with
`s < π²/15`). Not formalised: the nine classes and 108 functions, and the numerical bounds of
Lemma P173 (b), which are the hypothesis.
[formalises: v179 Corollary 45 (the analytic part, given Lemma P173 b)] -/
theorem n75_p_cor45 (hP173 : ∀ b : ℤ, b = -1 ∨ b = 1 ∨ b = 2 →
      ∃ s : ℝ, s < π ^ 2 / 15 ∧ n75_m_Shyp 3 b s)
    {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ∀ (δ b : ℤ) (σ σ' : ℂ) (e : ℤ), b = -1 ∨ b = 1 ∨ b = 2 → Odd δ → σ ^ 2 = 1 →
      (σ' = 1 ∨ σ' = -1) →
      Tendsto (fun t ↦ n75_m_f182 ζ t σ' e 3 δ b σ / n74_a_E M ζ t) (𝓝[>] 0)
        (𝓝 (n75_m_Cf M ζ σ' e 3 δ b σ)) ∧
      (n75_m_Cf M ζ σ' e 3 δ b σ ≠ 0 →
        Tendsto (fun t ↦ t * Real.log ‖n75_m_f182 ζ t σ' e 3 δ b σ‖) (𝓝[>] 0)
          (𝓝 (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2)))) ∧
      (ζ = -1 → n75_m_Cf M ζ σ' e 3 δ b σ ≠ 0) := by
  intro δ b σ σ' e hb hδ hσ hσ'
  obtain ⟨s, hs, hS⟩ := hP173 b hb
  have hb6 : b ^ 2 < 6 := by rcases hb with rfl | rfl | rfl <;> norm_num
  exact (n75_p_cor43 hζ hM).2 δ b σ σ' e s hδ hb6 hσ hσ' hs hS

/-- **v180 Corollary 46, the analytic part**: at every primitive root of unity `ζ` of even order
`N = 2M`: case A (a factor `(−q)` and an alternating variable, given `S_F < 0`, Lemma P175):
`f(ζe^{−t}) → f^♮(ζ)`; case B (two factors `(−q)`): `f(ζe^{−t}) → f(ζ)`; case C (factors
`(−q)_m`, `1/(−q)_n` with `c = 2`, `a ≥ 1`, `b ≥ −1`): `f/E` converges, to
`Σ_{m<M} s₁^m ζ^{(am²+dm)/2}(−ζ; ζ)_m λ_{e+2bm}(ζ)` without a sign on the growing variable
(Theorem 171) and with `φ^{1/2}λ_{e+2bm+N}` with the sign `−` (Theorem 187), and `t·log|f| →
π²/(15N²)` where the limit is not `0`.

Scope: case A as in `n75_m_thm185` (`n75_fA`, `S_F < 0` is `n75_SFneg`, the hypothesis), case B as
in `n75_thm186` (`n75_fB`), case C as in `n74_b_theorem171` and `n75_j_theorem187` (`n74_b_f`,
`e = 2l`, `l ≥ 0`, `b² < 2a`). Not formalised: the 62 classes and the counts (616, 272, 200, 144,
916 = 598 + 288 + 30), the measured exponents, and the numerical bounds of Lemma P175.
[formalises: v180 Corollary 46 (the analytic part, given Lemma P175)] -/
theorem n75_p_cor46 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∀ (ag dg α δ b : ℤ) (sg σ : ℂ), 0 < ag → 1 ≤ α → Odd α → Odd δ → b ^ 2 < ag * α →
      ‖sg‖ = 1 → σ ^ 2 = 1 → n75_SFneg ag α b →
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
  refine ⟨fun ag dg α δ b sg σ hag hα1 hα hδ hb hs hσ hSF ↦
      (n75_m_thm185 (dg := dg) hζ hM hag hα1 hα hδ hb hs hσ hSF).2.1,
    fun a b c d e s₁ s₂ ha hc hb hs₁ hs₂ ↦ (n75_thm186 hζ hM d e ha hc hb hs₁ hs₂).2.2.1,
    fun a b d s₁ l hs₁ ha hb hb2 had ↦ ?_⟩
  obtain ⟨-, h1, -, -, h2, -⟩ := n74_b_theorem171 hζ hM hs₁ ha hb hb2 had l
  obtain ⟨-, h3, -, -, h4, -⟩ := n75_j_theorem187 hζ hM hs₁ ha hb hb2 had l
  exact ⟨h1, h2, h3, h4⟩

/-- **v182 Corollary 48, the analytic part**: at every primitive root of unity `ζ` of even order
`N = 2M`, the pairs `(f, 𝔪_h f)` of the census are related to all orders: with the other factor
`(−q)` by Theorem 190 (a) (given `S_F < 0`, Lemma P175), with `1/(−q)` and an odd coefficient by
Theorem 190 (b) (given `S° < 0` for `f`, Lemma P173 (a), and `S_F < 0` for `𝔪_h f`), with `1/(−q)`
and the coefficient `2` by Theorem 191 (given `S < π²/15`, Lemma P173 (b)); the double mirrors of
the class `(3, −1, 3; +, +)`: `f − 4q^{2−(δ+ε)/2}𝔪_g𝔪_h f = O(t^J)`, where `𝔪_g𝔪_h f` has the
form `(2, 1, 2)` and the linear coefficients `3 − δ`, `3 − ε` (the class of d1152).

Scope: as in `n75_p_thm190` and `n75_p_thm191`; the numerical inequalities of Lemmas P173, P175
are hypotheses. Not formalised: the counts (528 variables, 144 pairs, 131 and 136 functions, 19
double mirrors) and the identification of the six census functions d3926, …, d3711.
[formalises: v182 Corollary 48 (the analytic part, given Lemmas P173 and P175)] -/
theorem n75_p_cor48 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∀ (ag dg α δ b : ℤ) (sg σ : ℂ), 0 < ag → 1 < α → b ^ 2 < ag * (α - 1) → Odd α → Odd δ →
      ‖sg‖ = 1 → σ ^ 2 = 1 → n75_SFneg ag α b → ∀ J : ℕ,
      ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_fA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ))) + 2 * σ *
          (ζ * cexp (-(t : ℂ))) ^ ((α - δ) / 2) *
            n75_mirA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ)))‖ ≤ C * t ^ J) ∧
    (∀ (α δ b γ ε : ℤ) (σ σ' : ℂ), 1 < α → 0 < γ → b ^ 2 < (α - 1) * γ → Odd α → Odd δ →
      Odd γ → Odd ε → σ ^ 2 = 1 → σ' ^ 2 = 1 → n75_p_Sdeg α b γ < 0 →
      n75_SFneg (α - 1) γ (-b) → ∀ J : ℕ,
      ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) + 2 * σ * (ζ * cexp (-(t : ℂ))) ^
          ((α - δ) / 2) * n75_fA (α - 1) (2 * α - 1 - δ) γ (ε - 2 * b) (-b) σ σ'
            (ζ * cexp (-(t : ℂ)))‖ ≤ C * t ^ J) ∧
    (∀ (α δ b : ℤ) (σ σ' : ℂ) (s : ℝ) (e : ℤ), 3 ≤ α → Odd α → Odd δ → σ ^ 2 = 1 →
      (σ' = 1 ∨ σ' = -1) → (b = 1 ∨ b = -1) → s < π ^ 2 / 15 → n75_m_Shyp α b s → ∀ J : ℕ,
      ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖(n75_m_f182 ζ t σ' e α δ b σ + 2 * σ * (ζ * cexp (-(t : ℂ))) ^ ((α - δ) / 2) *
          n75_p_mir182 ζ t σ' e α δ b σ) / n74_a_E M ζ t‖ ≤ C * t ^ J) ∧
    (∀ δ ε : ℤ, Odd δ → Odd ε → n75_p_Sdeg 3 (-1) 3 < 0 → n75_SFneg 2 3 1 → ∀ J : ℕ,
      ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_fH 3 δ (-1) 3 ε 1 1 (ζ * cexp (-(t : ℂ))) - 4 * (ζ * cexp (-(t : ℂ))) ^
          (2 - (δ + ε) / 2) * n75_mirA 2 (5 - δ) 3 (ε + 2) 1 1 1 (ζ * cexp (-(t : ℂ)))‖ ≤
          C * t ^ J) := by
  have h := n75_p_thm190 hζ hM
  refine ⟨h.1, h.2.1, fun α δ b σ σ' s e hα3 hα hδ hσ hσ' hb hs hS J ↦
    n75_p_thm191 hζ hM hα3 hα hδ hσ hσ' hb hs hS e J, fun δ ε hδ hε hS hSF J ↦ ?_⟩
  have h3 := h.2.2 3 δ (-1) 3 ε 1 1 (by norm_num) (by norm_num) (by norm_num) (by decide) hδ
    (by decide) hε (by norm_num) (by norm_num) hS (by simpa using hSF) J
  obtain ⟨C, hC⟩ := h3
  refine ⟨C, fun t ht ht1 ↦ ?_⟩
  have e1 : (3 - δ) / 2 + (3 - ε) / 2 + -1 = 2 - (δ + ε) / 2 := by
    obtain ⟨x, rfl⟩ := hδ; obtain ⟨y, rfl⟩ := hε; omega
  have e2 : (2 * 3 - 1 - δ : ℤ) = 5 - δ := by ring
  have e3 : (ε - 2 * -1 : ℤ) = ε + 2 := by ring
  have := hC t ht ht1
  simp only [e1, e2, e3, mul_one, show (3 : ℤ) - 1 = 2 by norm_num, neg_neg] at this
  exact this

end MockTheta.N75
