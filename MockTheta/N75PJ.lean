module

public import MockTheta.N75PI
public import MockTheta.N75MT185
import Mathlib.Tactic

/-!
# v179 Theorems 183, 184 and v182 Theorem 190 without hypotheses

With Theorem 183 (b) proved (`n75_p_thm183b`), the hypotheses `n75_H183b`, `n75_H183a` of
Theorem 184 and `n75_H183b` of Theorem 190 are discharged.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ}

lemma n75_p_Walpha_le_Sdeg (α b γ : ℤ) : n75_Walpha α ≤ n75_p_Sdeg α b γ :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- **v179 Theorem 183** (terms at negative indices), at `q = ζe^{−t}`, `ζ` a primitive root of
unity of even order `N = 2M`, `0 < t ≤ 1`: (a) if `W(α) < 0`, then `I = −Σ_{j=1}^{NJ} c_j + O(t^J)`
for every `J`; (b) if `S° < 0`, then `f = Σ_{j,j′=1}^{NJ} c_{j,j′} + O(t^J)` for every `J`;
`|c_j| ≤ C·t^{⌊(j−1+M)/N⌋}`, `|c_{j,j′}| ≤ C·t^{⌊(j−1+M)/N⌋+⌊(j′−1+M)/N⌋}`.

Scope: as in `n75_m_thm183a` and `n75_p_thm183b` (`α, γ ≥ 1` odd, `δ, ε` odd, `αγ > b²`,
`σ, σ′ = ±1` stated as squares equal to `1`); `S°` is `n75_p_Sdeg`, `W(α)` is `n75_Walpha`. The
bounds on the terms hold for all integer coefficients and all signs of modulus `1`.
[formalises: v179 Theorem 183] -/
theorem n75_p_thm183 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∀ (α δ : ℤ) (σ : ℂ), 1 ≤ α → Odd α → Odd δ → σ ^ 2 = 1 → n75_Walpha α < 0 →
      n75_H183a M ζ α δ σ) ∧
    (∀ (α δ b γ ε : ℤ) (σ σ' : ℂ), 1 ≤ α → 1 ≤ γ → b ^ 2 < α * γ → Odd α → Odd δ → Odd γ →
      Odd ε → σ ^ 2 = 1 → σ' ^ 2 = 1 → n75_p_Sdeg α b γ < 0 → n75_H183b M ζ α δ b γ ε σ σ') ∧
    (∀ (α δ b γ ε : ℤ) (σ σ' : ℂ), ‖σ‖ = 1 → ‖σ'‖ = 1 →
      (∀ j : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_c α δ 0 σ (ζ * cexp (-(t : ℂ))) 0 j‖ ≤ C * t ^ ((j - 1 + M) / (2 * M))) ∧
      (∀ j j' : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_cc α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) j j'‖ ≤
          C * t ^ ((j - 1 + M) / (2 * M) + (j' - 1 + M) / (2 * M)))) :=
  ⟨fun _ _ _ hα1 hα hδ hσ hW ↦ n75_m_thm183a hζ hM hα1 hα hδ hσ hW,
    fun _ _ _ _ _ _ _ hα1 hγ1 hb hα hδ hγ hε hσ hσ' hS ↦
      n75_p_thm183b hζ hM hα1 hγ1 hb hα hδ hγ hε hσ hσ' hS,
    fun α δ b γ ε _ _ hσ hσ' ↦ n75_thm183_bounds hζ hM α δ b γ ε hσ hσ'⟩

/-- **v179 Theorem 184** (radial limits and expansions), at `q = ζe^{−t}`, `ζ` a primitive root of
unity of even order `N = 2M`. If `S° < 0`: (1) `f` is bounded on the radius; (2) `f(ζe^{−t}) →
f^♭(ζ) = Σ_{j,j′=1}^{M} c_{j,j′}(ζ)`; (3) `f(ζe^{−t})` has an asymptotic expansion `Σ_n a_n t^n` to
all orders; (4) at `ζ = −1`: `f^♭(−1) = 4σσ′(−1)^{(α−δ)/2+b+(γ−ε)/2}`. One variable, if
`W(α) < 0`: `I → −2·Σ_{j=1}^{M} σ^j ζ^{((α−1)j²−(δ−1)j)/2}(−ζ; ζ)_{j−1}`, with an expansion to all
orders.

Scope: setting of v179 as in `n75_p_thm183` (`α, γ ≥ 1` odd, `δ, ε` odd, `αγ > b²`, signs `±1`
stated as squares equal to `1`); `S°` is `n75_p_Sdeg`. Under `S° < 0` the one-variable statements
for `I(α, δ, σ)` are included (`W(α) ≤ S°`). Not formalised: that the coefficient `a_n` is the
coefficient of the formal series `Σ c_{j,j′}` (the expansion is shown to exist, with coefficients
from the finite sums), as in `n75_thm184`.
[formalises: v179 Theorem 184 (without the formal series of the coefficients)] -/
theorem n75_p_thm184 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∀ (α δ b γ ε : ℤ) (σ σ' : ℂ), 1 ≤ α → 1 ≤ γ → b ^ 2 < α * γ → Odd α → Odd δ → Odd γ →
      Odd ε → σ ^ 2 = 1 → σ' ^ 2 = 1 → n75_p_Sdeg α b γ < 0 →
      (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ)))‖ ≤ C) ∧
      Tendsto (fun t : ℝ ↦ n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ)))) (𝓝[>] 0)
        (𝓝 (n75_fflat α δ b γ ε σ σ' ζ M)) ∧
      (∃ A : ℕ → ℂ, ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) - ∑ k ∈ range J, A k * (t : ℂ) ^ k‖ ≤
          C * t ^ J) ∧
      (ζ = -1 → n75_fflat α δ b γ ε σ σ' ζ M =
        4 * σ * σ' * (-1) ^ ((α - δ) / 2 + b + (γ - ε) / 2)) ∧
      Tendsto (fun t : ℝ ↦ n75_I α δ 0 σ (ζ * cexp (-(t : ℂ))) 0) (𝓝[>] 0)
        (𝓝 (-2 * ∑ j ∈ Icc 1 M, σ ^ j * ζ ^ n75_E0 α δ j * qPochhammer (-ζ) ζ (j - 1))) ∧
      (∃ A : ℕ → ℂ, ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_I α δ 0 σ (ζ * cexp (-(t : ℂ))) 0 - ∑ k ∈ range J, A k * (t : ℂ) ^ k‖ ≤
          C * t ^ J)) ∧
    (∀ (α δ : ℤ) (σ : ℂ), 1 ≤ α → Odd α → Odd δ → σ ^ 2 = 1 → n75_Walpha α < 0 →
      Tendsto (fun t : ℝ ↦ n75_I α δ 0 σ (ζ * cexp (-(t : ℂ))) 0) (𝓝[>] 0)
        (𝓝 (-2 * ∑ j ∈ Icc 1 M, σ ^ j * ζ ^ n75_E0 α δ j * qPochhammer (-ζ) ζ (j - 1))) ∧
      (∃ A : ℕ → ℂ, ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_I α δ 0 σ (ζ * cexp (-(t : ℂ))) 0 - ∑ k ∈ range J, A k * (t : ℂ) ^ k‖ ≤
          C * t ^ J)) :=
  ⟨fun α δ b γ _ _ _ hα1 hγ1 hb hα hδ hγ hε hσ hσ' hS ↦
      n75_thm184 hζ hM (n75_p_thm183b hζ hM hα1 hγ1 hb hα hδ hγ hε hσ hσ' hS)
        (n75_m_thm183a hζ hM hα1 hα hδ hσ ((n75_p_Walpha_le_Sdeg α b γ).trans_lt hS)),
    fun _ _ _ hα1 hα hδ hσ hW ↦ n75_m_thm184_one hζ hM hα1 hα hδ hσ hW⟩

/-- **v182 Theorem 190** (the mirror, bounded functions), the three parts at a primitive root of
unity `ζ` of even order `N = 2M`, `q = ζe^{−t}`: (a) case A with `S_F < 0`,
`f + 2σq^{(α−δ)/2}𝔪_h f = O(t^J)`; (b) two factors `1/(−q)`, the other coefficient odd, `S° < 0`
for `f` and `S_F < 0` for `𝔪_h f`: `f + 2σq^{(α−δ)/2}𝔪_h f = O(t^J)`; (c) both variables
alternating with `α, γ ≥ 3`: `f − 4σσ′q^{(α−δ)/2+(γ−ε)/2+b}𝔪_g𝔪_h f = O(t^J)`.

Scope: as in `n75_m_thm190`, with Theorem 183 (b) of v179 proved (`n75_p_thm183b`). Hypotheses
that differ: the coefficients of the alternating variables are odd and their signs `±1` (stated
as squares equal to `1`); the forms of the mirrors positive definite as in the text (they imply
`αγ > b²` for `f`); `S°` is `n75_p_Sdeg`. Nothing else is left out.
[formalises: v182 Theorem 190] -/
theorem n75_p_thm190 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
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
    (∀ (α δ b γ ε : ℤ) (σ σ' : ℂ), 1 < α → 1 < γ → b ^ 2 < (α - 1) * (γ - 1) → Odd α →
      Odd δ → Odd γ → Odd ε → σ ^ 2 = 1 → σ' ^ 2 = 1 → n75_p_Sdeg α b γ < 0 →
      n75_SFneg (α - 1) γ (-b) → ∀ J : ℕ,
      ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) - 4 * σ * σ' * (ζ * cexp (-(t : ℂ))) ^
          ((α - δ) / 2 + (γ - ε) / 2 + b) * n75_mirA (α - 1) (2 * α - 1 - δ) γ (ε - 2 * b)
            (-b) σ σ' (ζ * cexp (-(t : ℂ)))‖ ≤ C * t ^ J) := by
  have h := n75_m_thm190 hζ hM
  refine ⟨h.1, fun α δ b γ ε σ σ' hα hγ hb hαo hδo hγo hεo hσ hσ' hS hSF J ↦ ?_,
    fun α δ b γ ε σ σ' hα hγ hb hαo hδo hγo hεo hσ hσ' hS hSF J ↦ ?_⟩
  · have hb' : b ^ 2 < α * γ := by nlinarith
    exact h.2.1 α δ b γ ε σ σ' hα hγ hb (n75_m_two_dvd_sub hαo hδo) hγo hεo
      (n75_p_norm_sign hσ) hσ'
      (n75_p_thm183b hζ hM hα.le hγ hb' hαo hδo hγo hεo hσ hσ' hS) hSF J
  · have hb' : b ^ 2 < α * γ := by nlinarith
    exact h.2.2 α δ b γ ε σ σ' hα hγ hb (n75_m_two_dvd_sub hαo hδo) hγo hεo
      (n75_p_norm_sign hσ) hσ'
      (n75_p_thm183b hζ hM hα.le hγ.le hb' hαo hδo hγo hεo hσ hσ' hS) hSF J

end MockTheta.N75
