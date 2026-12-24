module

public import MockTheta.N75MT181k
public import MockTheta.N75ET190b
import Mathlib.Tactic

/-!
# v180 Theorem 185 and v182 Theorem 190 with Theorem 181 proved

Theorem 181 of v178 (`n75_m_thm181`) discharges the hypothesis `n75_H181` of
`n75_thm185`, `n75_thm190a` and `n75_thm190`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N69 MockTheta.V189

/-- **v180 Theorem 185** (case A: a factor `(−q)` and an alternating variable), at
`q = ζe^{−t}`, `ζ` a primitive root of unity of even order `N = 2M`, `f = Σ_g T_g·I_g`,
`T_g = s_g^g q^{(a_g g²+d_g g)/2}(−q)_g`, `I_g = Σ_h σ^h q^{(αh²+δh)/2+bgh}/(−q)_h`, `α` odd,
`S_F < 0` (`n75_SFneg`): (1) for every `J`, `f = −Σ_{g<NJ} Σ_{j=1}^{NJ} T_g c_j(g) + O(t^J)`,
the series over `g` converging absolutely; (2) `f(ζe^{−t}) → f^♮(ζ)` (`n75_fnat`); (3) `f`
has an asymptotic expansion `Σ_k A_k t^k` to all orders; (4) `f^♮(−1) = −2σ(−1)^{(α−δ)/2}`.

Scope: as in `n75_thm185`, with Theorem 181 of v178 proved (`n75_m_thm181`) instead of assumed.
Hypotheses that differ: `δ` odd and `σ = ±1` (stated as `σ² = 1`) as in the notation of v178;
`a_g > 0` and `a_gα > b²` (the positive definite form of the setting). `s_g` any complex number
of modulus `1`. Not formalised: nothing.
[formalises: v180 Theorem 185] -/
theorem n75_m_thm185 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {ag dg α δ b : ℤ} (hag : 0 < ag) (hα1 : 1 ≤ α) (hα : Odd α) (hδ : Odd δ)
    (hb : b ^ 2 < ag * α) {sg σ : ℂ} (hs : ‖sg‖ = 1) (hσ : σ ^ 2 = 1)
    (hSF : n75_SFneg ag α b) :
    (∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun g : ℕ ↦ n75_T ag dg sg (ζ * cexp (-(t : ℂ))) g *
        n75_I α δ b σ (ζ * cexp (-(t : ℂ))) g) ∧
      ‖n75_fA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ))) +
        ∑ p ∈ range (2 * M * J) ×ˢ Icc 1 (2 * M * J),
          n75_T ag dg sg (ζ * cexp (-(t : ℂ))) p.1 *
            n75_c α δ b σ (ζ * cexp (-(t : ℂ))) p.1 p.2‖ ≤ C * t ^ J) ∧
    Tendsto (fun t : ℝ ↦ n75_fA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ)))) (𝓝[>] 0)
      (𝓝 (n75_fnat ag dg α δ b sg σ ζ M)) ∧
    (∃ A : ℕ → ℂ, ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_fA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ))) -
        ∑ k ∈ range J, A k * (t : ℂ) ^ k‖ ≤ C * t ^ J) ∧
    (ζ = -1 → n75_fnat ag dg α δ b sg σ ζ M = -2 * σ * (-1) ^ ((α - δ) / 2)) :=
  n75_thm185 hζ hM hag (by omega) hb hs (n75_m_norm_sigma hσ)
    (n75_m_thm181 hζ hM hα1 hα hδ hσ) hSF

lemma n75_m_two_dvd_sub {α δ : ℤ} (hα : Odd α) (hδ : Odd δ) : 2 ∣ α - δ := by
  obtain ⟨a, rfl⟩ := hα; obtain ⟨d, rfl⟩ := hδ; exact ⟨a - d, by ring⟩

/-- **v182 Theorem 190 (a)** (the mirror of a function of case A), at `q = ζe^{−t}`, `ζ` a
primitive root of unity of even order `N = 2M`: for `f = Σ_g T_g I_g` of case A with `S_F < 0`
and the mirror `𝔪_h f = Σ_{g,h≥0} s_g^g σ^h q^{E(g,h)}(−q)_g(−q)_h`,
`E(g, h) = (a_g g² + (d_g − 2b)g)/2 − bgh + ((α − 1)h² + (2α − 1 − δ)h)/2`, with a positive
definite form: for every `J`, `f(ζe^{−t}) + 2σ·q^{(α−δ)/2}·𝔪_h f(ζe^{−t}) = O(t^J)`.

Scope: as in `n75_thm190a`, with Theorem 181 of v178 proved (`n75_m_thm181`). Hypotheses that
differ: `α`, `δ` odd, `σ = ±1` (`σ² = 1`), `s_g` of modulus `1`. Not formalised: parts (b) and
(c) (they need Theorem 183 (b) of v179; see `n75_m_thm190`).
[formalises: v182 Theorem 190 (a)] -/
theorem n75_m_thm190a {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {ag dg α δ b : ℤ} (hag : 0 < ag) (hα1 : 1 < α) (hα : Odd α) (hδ : Odd δ)
    (hb : b ^ 2 < ag * (α - 1)) {sg σ : ℂ} (hs : ‖sg‖ = 1) (hσ : σ ^ 2 = 1)
    (hSF : n75_SFneg ag α b) (J : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_fA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ))) + 2 * σ *
        (ζ * cexp (-(t : ℂ))) ^ ((α - δ) / 2) * n75_mirA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ)))‖
        ≤ C * t ^ J :=
  n75_thm190a hζ hM hag hα1 hb (n75_m_two_dvd_sub hα hδ) hs (n75_m_norm_sigma hσ)
    (n75_m_thm181 hζ hM hα1.le hα hδ hσ) hSF J

/-- **v182 Theorem 190** (the mirror, bounded functions), the three parts together at a primitive
root of unity `ζ` of even order `N = 2M`, `q = ζe^{−t}`: (a) case A, `f + 2σq^{(α−δ)/2}𝔪_h f
= O(t^J)`; (b) two factors `1/(−q)`, `f + 2σq^{(α−δ)/2}𝔪_h f = O(t^J)`; (c) both variables
alternating, `f − 4σσ′q^{(α−δ)/2+(γ−ε)/2+b}𝔪_g𝔪_h f = O(t^J)`.

Scope: as in `n75_thm190`, with Theorem 181 of v178 proved (`n75_m_thm181`). Hypotheses that
differ: Theorem 183 (b) of v179 is the hypothesis `n75_H183b`; the coefficients of the
alternating variables are odd and their signs `±1` (stated as squares equal to `1`) where
Theorem 181 is used. Not formalised: Theorem 183 (b).
[formalises: v182 Theorem 190 (given Theorem 183)] -/
theorem n75_m_thm190 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∀ (ag dg α δ b : ℤ) (sg σ : ℂ), 0 < ag → 1 < α → b ^ 2 < ag * (α - 1) → Odd α → Odd δ →
      ‖sg‖ = 1 → σ ^ 2 = 1 → n75_SFneg ag α b → ∀ J : ℕ,
      ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_fA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ))) + 2 * σ *
          (ζ * cexp (-(t : ℂ))) ^ ((α - δ) / 2) *
            n75_mirA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ)))‖ ≤ C * t ^ J) ∧
    (∀ (α δ b γ ε : ℤ) (σ σ' : ℂ), 1 < α → 0 < γ → b ^ 2 < (α - 1) * γ → 2 ∣ α - δ →
      Odd γ → Odd ε → ‖σ‖ = 1 → σ' ^ 2 = 1 → n75_H183b M ζ α δ b γ ε σ σ' →
      n75_SFneg (α - 1) γ (-b) → ∀ J : ℕ,
      ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) + 2 * σ * (ζ * cexp (-(t : ℂ))) ^
          ((α - δ) / 2) * n75_fA (α - 1) (2 * α - 1 - δ) γ (ε - 2 * b) (-b) σ σ'
            (ζ * cexp (-(t : ℂ)))‖ ≤ C * t ^ J) ∧
    (∀ (α δ b γ ε : ℤ) (σ σ' : ℂ), 1 < α → 1 < γ → b ^ 2 < (α - 1) * (γ - 1) →
      2 ∣ α - δ → Odd γ → Odd ε → ‖σ‖ = 1 → σ' ^ 2 = 1 → n75_H183b M ζ α δ b γ ε σ σ' →
      n75_SFneg (α - 1) γ (-b) → ∀ J : ℕ,
      ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) - 4 * σ * σ' * (ζ * cexp (-(t : ℂ))) ^
          ((α - δ) / 2 + (γ - ε) / 2 + b) * n75_mirA (α - 1) (2 * α - 1 - δ) γ (ε - 2 * b)
            (-b) σ σ' (ζ * cexp (-(t : ℂ)))‖ ≤ C * t ^ J) := by
  have h := n75_thm190 hζ hM
  refine ⟨fun ag dg α δ b sg σ hag hα1 hb hα hδ hs hσ hSF J ↦
      n75_m_thm190a hζ hM hag hα1 hα hδ hb hs hσ hSF J,
    fun α δ b γ ε σ σ' hα hγ hb hpar hγo hεo hσ hσ' h183 hSF J ↦
      h.2.1 α δ b γ ε σ σ' hα hγ hb hpar hσ (n75_m_norm_sigma hσ') h183
        (n75_m_thm181 hζ hM (by omega) hγo (hεo.sub_even (even_two_mul b)) hσ') hSF J,
    fun α δ b γ ε σ σ' hα hγ hb hpar hγo hεo hσ hσ' h183 hSF J ↦
      h.2.2 α δ b γ ε σ σ' hα hγ hb hpar (n75_m_two_dvd_sub hγo hεo) hσ
        (n75_m_norm_sigma hσ') h183
        (n75_m_thm181 hζ hM (by omega) hγo (hεo.sub_even (even_two_mul b)) hσ') hSF J⟩

end MockTheta.N75
