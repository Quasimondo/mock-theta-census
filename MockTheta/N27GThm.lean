module

public import MockTheta.N27GLaw
public import MockTheta.N26T48c
import Mathlib.Tactic

/-!
# Theorem 41 of v59, Theorems 45 and 46 of v61, Theorem 50 of v65 (conditional; helper G of N27)

Conditional theorems: the hypotheses are Theorem 40 of v59 (`N = n27_T40`), Theorem 49 of v65
(third form), Proposition T (i) of v39 (`M·V₊(P) = ρ₊·V₊(R)`) and Proposition T′ of v59
(`M·V₋(P) = ρ₋·V₋(R)`), for every `τ` with `Im τ < 0`.

* `n27_g_law_inv`, `n27_g_S1`: the law at `−1/τ` (`R(−1/τ) = P`, `P(−1/τ) = R`) and
  `N + M·N′ = 𝔱(R)·V₋(R)`;
* `n27_g_solutions`: the solutions of `𝒢(τ) = N(τ) + M(τ)·𝒢(−1/τ)` are exactly
  `G(R) + s(τ)·V₊(R)` with `s(τ) = ρ₊(τ)·s(−1/τ)`;
* `n27_g_theorem41`, `n27_g_theorem45`, `n27_g_theorem46`, `n27_g_theorem50`.
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N27

open QSeries.AppellLerch QSeries.Identities QSeries.Analytic QSeries.Modular MockTheta.N14
  MockTheta.N18 MockTheta.N20 MockTheta.N26

/-- The continued law at `τ`, from the hypotheses for all `τ`. -/
theorem n27_g_law_all
    (h40 : ∀ τ : ℂ, τ.im < 0 → n27_N τ = n27_T40 τ)
    (h49 : ∀ τ : ℂ, τ.im < 0 → n27_mu τ (1 / 2) = cexp (π * I * τ / 4) * n14_frakm (n27_R τ ^ 2) -
      I * n27_cc τ * n27_Pp τ (-(1 / 4)) * n14_frakm (n27_P τ ^ 2) -
      cexp (π * I * τ / 4) * n14_phi (n27_R τ) ^ 4 / (4 * (n27_R τ ^ 2; n27_R τ ^ 2)_∞ ^ 3))
    (hT : ∀ τ : ℂ, τ.im < 0 → n27_M τ (n20_Vp (n27_P τ)) = n27_rhoP τ • n20_Vp (n27_R τ))
    (hT2 : ∀ τ : ℂ, τ.im < 0 → n27_M τ (n20_Vm (n27_P τ)) = n27_rhoM τ • n20_Vm (n27_R τ))
    {τ : ℂ} (hτ : τ.im < 0) :
    n27_N τ = n20_G (n27_R τ) - n27_M τ (n20_G (n27_P τ)) :=
  n27_g_law hτ (h40 τ hτ) (h49 τ hτ) (hT τ hτ) (hT2 τ hτ)

/-- The continued law at `−1/τ`: `N′ = G(P) − M′·G(R)`. -/
theorem n27_g_law_inv
    (h40 : ∀ τ : ℂ, τ.im < 0 → n27_N τ = n27_T40 τ)
    (h49 : ∀ τ : ℂ, τ.im < 0 → n27_mu τ (1 / 2) = cexp (π * I * τ / 4) * n14_frakm (n27_R τ ^ 2) -
      I * n27_cc τ * n27_Pp τ (-(1 / 4)) * n14_frakm (n27_P τ ^ 2) -
      cexp (π * I * τ / 4) * n14_phi (n27_R τ) ^ 4 / (4 * (n27_R τ ^ 2; n27_R τ ^ 2)_∞ ^ 3))
    (hT : ∀ τ : ℂ, τ.im < 0 → n27_M τ (n20_Vp (n27_P τ)) = n27_rhoP τ • n20_Vp (n27_R τ))
    (hT2 : ∀ τ : ℂ, τ.im < 0 → n27_M τ (n20_Vm (n27_P τ)) = n27_rhoM τ • n20_Vm (n27_R τ))
    {τ : ℂ} (hτ : τ.im < 0) :
    n27_N (-1 / τ) = n20_G (n27_P τ) - n27_M (-1 / τ) (n20_G (n27_R τ)) := by
  have h := n27_g_law_all h40 h49 hT hT2 (n27_g_neg_inv_im hτ)
  rwa [n27_g_R_neg_inv, n27_g_P_neg_inv hτ] at h

/-- `M′·(x·V₋(R) + y·V₊(R)) = x·ρ₋′·V₋(P) + y·ρ₊′·V₊(P)` (the eigen-relations at `−1/τ`). -/
theorem n27_g_M_inv_apply
    (hT : ∀ τ : ℂ, τ.im < 0 → n27_M τ (n20_Vp (n27_P τ)) = n27_rhoP τ • n20_Vp (n27_R τ))
    (hT2 : ∀ τ : ℂ, τ.im < 0 → n27_M τ (n20_Vm (n27_P τ)) = n27_rhoM τ • n20_Vm (n27_R τ))
    {τ : ℂ} (hτ : τ.im < 0) (x y : ℂ) :
    n27_M (-1 / τ) (x • n20_Vm (n27_R τ) + y • n20_Vp (n27_R τ)) =
      (x * n27_rhoM (-1 / τ)) • n20_Vm (n27_P τ) + (y * n27_rhoP (-1 / τ)) • n20_Vp (n27_P τ) := by
  have h1 := hT (-1 / τ) (n27_g_neg_inv_im hτ)
  have h2 := hT2 (-1 / τ) (n27_g_neg_inv_im hτ)
  rw [n27_g_R_neg_inv, n27_g_P_neg_inv hτ] at h1 h2
  rw [map_add, map_smul, map_smul, h1, h2, smul_smul, smul_smul]

/-- Observation S1 of v57: `N + M·N′ = 𝔱(R)·V₋(R)`. -/
theorem n27_g_S1
    (h40 : ∀ τ : ℂ, τ.im < 0 → n27_N τ = n27_T40 τ)
    (h49 : ∀ τ : ℂ, τ.im < 0 → n27_mu τ (1 / 2) = cexp (π * I * τ / 4) * n14_frakm (n27_R τ ^ 2) -
      I * n27_cc τ * n27_Pp τ (-(1 / 4)) * n14_frakm (n27_P τ ^ 2) -
      cexp (π * I * τ / 4) * n14_phi (n27_R τ) ^ 4 / (4 * (n27_R τ ^ 2; n27_R τ ^ 2)_∞ ^ 3))
    (hT : ∀ τ : ℂ, τ.im < 0 → n27_M τ (n20_Vp (n27_P τ)) = n27_rhoP τ • n20_Vp (n27_R τ))
    (hT2 : ∀ τ : ℂ, τ.im < 0 → n27_M τ (n20_Vm (n27_P τ)) = n27_rhoM τ • n20_Vm (n27_R τ))
    {τ : ℂ} (hτ : τ.im < 0) :
    n27_N τ + n27_M τ (n27_N (-1 / τ)) = n20_frt (n27_R τ) • n20_Vm (n27_R τ) := by
  have hP := n27_g_rhoP_mul hτ
  have hM := n27_g_rhoM_mul hτ
  rw [n27_g_law_inv h40 h49 hT hT2 hτ, n27_g_law_all h40 h49 hT hT2 hτ]
  simp only [n20_G, map_sub, n27_g_M_inv_apply hT hT2 hτ, n27_g_M_apply (hT τ hτ) (hT2 τ hτ)]
  have e1 : 1 / 2 * n20_frt (n27_R τ) * n27_rhoM (-1 / τ) * n27_rhoM τ =
      -(1 / 2 * n20_frt (n27_R τ)) := by linear_combination (1 / 2 * n20_frt (n27_R τ)) * hM
  have e2 : 1 / 2 * n18_W (n27_R τ) * n27_rhoP (-1 / τ) * n27_rhoP τ = 1 / 2 * n18_W (n27_R τ) := by
    linear_combination (1 / 2 * n18_W (n27_R τ)) * hP
  rw [e1, e2]
  module

/-- The solutions of the continued law `𝒢(τ) = N(τ) + M(τ)·𝒢(−1/τ)` (for all `τ` with
`Im τ < 0`) are exactly `𝒢(τ) = G(R) + s(τ)·V₊(R)` with `s(τ) = ρ₊(τ)·s(−1/τ)`. -/
theorem n27_g_solutions
    (h40 : ∀ τ : ℂ, τ.im < 0 → n27_N τ = n27_T40 τ)
    (h49 : ∀ τ : ℂ, τ.im < 0 → n27_mu τ (1 / 2) = cexp (π * I * τ / 4) * n14_frakm (n27_R τ ^ 2) -
      I * n27_cc τ * n27_Pp τ (-(1 / 4)) * n14_frakm (n27_P τ ^ 2) -
      cexp (π * I * τ / 4) * n14_phi (n27_R τ) ^ 4 / (4 * (n27_R τ ^ 2; n27_R τ ^ 2)_∞ ^ 3))
    (hT : ∀ τ : ℂ, τ.im < 0 → n27_M τ (n20_Vp (n27_P τ)) = n27_rhoP τ • n20_Vp (n27_R τ))
    (hT2 : ∀ τ : ℂ, τ.im < 0 → n27_M τ (n20_Vm (n27_P τ)) = n27_rhoM τ • n20_Vm (n27_R τ))
    (𝒢 : ℂ → ℂ × ℂ) :
    (∀ τ : ℂ, τ.im < 0 → 𝒢 τ = n27_N τ + n27_M τ (𝒢 (-1 / τ))) ↔
      ∃ s : ℂ → ℂ, (∀ τ : ℂ, τ.im < 0 → s τ = n27_rhoP τ * s (-1 / τ)) ∧
        ∀ τ : ℂ, τ.im < 0 → 𝒢 τ = n20_G (n27_R τ) + s τ • n20_Vp (n27_R τ) := by
  constructor
  · intro hG
    -- `D = 𝒢 − G(R)` satisfies `D(τ) = M(τ)·D(−1/τ)`
    set D : ℂ → ℂ × ℂ := fun τ ↦ 𝒢 τ - n20_G (n27_R τ) with hDdef
    have hD : ∀ τ : ℂ, τ.im < 0 → D τ = n27_M τ (D (-1 / τ)) := fun τ hτ ↦ by
      simp only [hDdef]
      rw [hG τ hτ, n27_g_law_all h40 h49 hT hT2 hτ, map_sub, n27_g_R_neg_inv]
      abel
    set α : ℂ → ℂ := fun τ ↦ (n20_B0 (n27_R τ) * (D τ).1 +
      n20_B1 (n27_R τ) * (D τ).2 / n27_R τ) / 2 with hα
    set β : ℂ → ℂ := fun τ ↦ (n20_A0 (n27_R τ) * (D τ).1 -
      n20_A1 (n27_R τ) * (D τ).2 / n27_R τ) / 2 with hβ
    have hc : ∀ τ : ℂ, τ.im < 0 → D τ = α τ • n20_Vp (n27_R τ) + β τ • n20_Vm (n27_R τ) :=
      fun τ hτ ↦ n27_g_coord (n27_g_R_ne τ) (n27_g_norm_R hτ) (D τ)
    have key : ∀ τ : ℂ, τ.im < 0 →
        α τ = n27_rhoP τ * α (-1 / τ) ∧ β τ = n27_rhoM τ * β (-1 / τ) := fun τ hτ ↦ by
      have h1 := hD τ hτ
      rw [hc (-1 / τ) (n27_g_neg_inv_im hτ), n27_g_R_neg_inv, add_comm, n27_g_M_apply
        (hT τ hτ) (hT2 τ hτ), hc τ hτ, add_comm ((β (-1 / τ) * n27_rhoM τ) • _)] at h1
      obtain ⟨e1, e2⟩ := n27_g_coord_unique (n27_g_R_ne τ) (n27_g_norm_R hτ) h1
      exact ⟨by rw [e1]; ring, by rw [e2]; ring⟩
    have hβ0 : ∀ τ : ℂ, τ.im < 0 → β τ = 0 := fun τ hτ ↦ by
      have h1 := (key τ hτ).2
      have h2 := (key (-1 / τ) (n27_g_neg_inv_im hτ)).2
      rw [n27_g_neg_inv_neg_inv hτ] at h2
      have hM := n27_g_rhoM_mul hτ
      have : β τ * 2 = 0 := by
        linear_combination h1 + n27_rhoM τ * h2 + β τ * hM
      linear_combination this / 2
    refine ⟨α, fun τ hτ ↦ (key τ hτ).1, fun τ hτ ↦ ?_⟩
    have h1 := hc τ hτ
    rw [hβ0 τ hτ, zero_smul, add_zero] at h1
    rw [← h1]
    simp only [hDdef]
    abel
  · rintro ⟨s, hs, hG⟩ τ hτ
    rw [hG τ hτ, hG (-1 / τ) (n27_g_neg_inv_im hτ), n27_g_law_all h40 h49 hT hT2 hτ,
      n27_g_R_neg_inv, map_add, map_smul, hT τ hτ, smul_smul, hs τ hτ]
    module

/-! ### The four results of the text -/

/-- **Theorem 41 of v59** and the first two items of its Corollary (conditional theorem).
For `Im τ < 0`: `N = n₊·V₊(R) + n₋·V₋(R)` with `n₋ = ½[𝔱(R) − ρ₋𝔱(P)]`,
`n₊ = ½[W(R) − ρ₊W(P)]`; Corollary: `N = G(R) − M·G(P)` with `G = ½𝔱·V₋ + ½W·V₊`, and
(S1) `N + M·N′ = 𝔱(R)·V₋(R)`, `N′ = N(−1/τ)`.

Scope: `τ ∈ ℂ`, `Im τ < 0`, `R = e^{−πiτ}`, `P = e^{πi/τ}`; `N`, `M` are `n27_N`, `n27_M` (v39 §1
below the axis), `ρ_±` are `n27_rhoP`, `n27_rhoM`, `𝔱`, `V_±` are `n20_frt`, `n20_Vp`, `n20_Vm`;
`W = s₀ + (−t; t²)∞·y`, `y = ¼μ(−t) − A(t)` with McIntosh's `μ`, `A` is the `W` of v59
(`MockTheta.N26.n26_t48_W`), and `G` is written out with it. Clauses covered: the two
formulas of Theorem 41 (the coordinates are unique, `n27_g_coord_unique`) and the Corollary's
items `N = G(R) − M·G(P)` and S1. Not covered: the Corollary's item S2 (Theorem 39, `k₂Π₂`).
Hypotheses (for all `τ` with `Im τ < 0`, since S1 needs them at `−1/τ`): Theorem 40 of v59
(`h40`), Theorem 49 of v65 in its third form (`h49`), Proposition T (i) of v39 (`hT`) and
Proposition T′ of v59 (`hT2`). Proof: not that of v59 (Lemma P13, (I4), (L1), (L3)) but that of
Theorem 50 of v65 (`n27_g_components`: Theorem 40 with (P), (I1)–(I3), the laws of `𝔣` and `η`,
Theorem 49 and Theorem 47 of v64), with `y = 𝔪(−t)` (Theorem 48 (1) of v64,
`n26_t48_W_eq_holds`). -/
theorem n27_g_theorem41
    (h40 : ∀ τ : ℂ, τ.im < 0 → n27_N τ = n27_T40 τ)
    (h49 : ∀ τ : ℂ, τ.im < 0 → n27_mu τ (1 / 2) = cexp (π * I * τ / 4) * n14_frakm (n27_R τ ^ 2) -
      I * n27_cc τ * n27_Pp τ (-(1 / 4)) * n14_frakm (n27_P τ ^ 2) -
      cexp (π * I * τ / 4) * n14_phi (n27_R τ) ^ 4 / (4 * (n27_R τ ^ 2; n27_R τ ^ 2)_∞ ^ 3))
    (hT : ∀ τ : ℂ, τ.im < 0 → n27_M τ (n20_Vp (n27_P τ)) = n27_rhoP τ • n20_Vp (n27_R τ))
    (hT2 : ∀ τ : ℂ, τ.im < 0 → n27_M τ (n20_Vm (n27_P τ)) = n27_rhoM τ • n20_Vm (n27_R τ))
    {τ : ℂ} (hτ : τ.im < 0) :
    n27_N τ = (1 / 2 * (n26_t48_W (n27_R τ) - n27_rhoP τ * n26_t48_W (n27_P τ))) •
        n20_Vp (n27_R τ) +
      (1 / 2 * (n20_frt (n27_R τ) - n27_rhoM τ * n20_frt (n27_P τ))) • n20_Vm (n27_R τ) ∧
    n27_N τ = ((1 / 2 * n20_frt (n27_R τ)) • n20_Vm (n27_R τ) +
        (1 / 2 * n26_t48_W (n27_R τ)) • n20_Vp (n27_R τ)) -
      n27_M τ ((1 / 2 * n20_frt (n27_P τ)) • n20_Vm (n27_P τ) +
        (1 / 2 * n26_t48_W (n27_P τ)) • n20_Vp (n27_P τ)) ∧
    n27_N τ + n27_M τ (n27_N (-1 / τ)) = n20_frt (n27_R τ) • n20_Vm (n27_R τ) := by
  rw [(n26_t48_W_eq_holds (n27_g_R_ne τ) (n27_g_norm_R hτ)).2,
    (n26_t48_W_eq_holds (n27_g_P_ne τ) (n27_g_norm_P hτ)).2]
  refine ⟨n27_g_components hτ (h40 τ hτ) (h49 τ hτ), ?_, n27_g_S1 h40 h49 hT hT2 hτ⟩
  exact n27_g_law_all h40 h49 hT hT2 hτ

/-- **Theorem 45 of v61** (conditional theorem). For `Im τ < 0`, with `N = n₊·V₊(R) + n₋·V₋(R)`:
(i) `n₋ = ½[𝔱(R) − ρ₋𝔱(P)]`; (ii) `n₊ = R^{1/6}𝔣(u)^{−2}·μ(½; τ) + ½Δ(R) − ½ρ₊Δ(P)`, and
`n₊ + ρ₊·n₊′ = 0`; (iii) `N + M·N′ = 𝔱(R)·V₋(R)` (Observation S1 of v57), and
`(1 + E)(N + M·N′) = 0` with `E = M·M′` (Observation T of v39). A prime means "at `−1/τ`".

Scope: `τ ∈ ℂ`, `Im τ < 0`, `u = −τ`, `R = e^{−πiτ}`, `P = e^{πi/τ}`, `R^{1/6} = e^{−πiτ/6}`;
`𝔣` is Weber's function `QSeries.Modular.weberF`, `μ(½; τ)` is `n27_mu τ (1/2)`,
`Δ(t) = S[θ]/((−t; t²)∞(t²; t²)∞)` is `n18_Delta (−t)`; `N`, `M`, `ρ_±`, `𝔱`, `V_±` as in
`n27_g_theorem41`. In (ii) the second clause is stated for coordinates: whenever
`N = n₊·V₊(R) + n₋·V₋(R)` and `N′ = n₊′·V₊(R′) + n₋′·V₋(R′)` (`R′ = R(−1/τ) = P`), then
`n₊ + ρ₊n₊′ = 0`; `(1 + E)(x)` is written `x + M(M′(x))`. All clauses are covered.
Hypotheses (for all `τ` with `Im τ < 0`): Theorem 40 of v59 (`h40`; alone it gives (i) and the
first formula of (ii), `n27_g_T45`), Theorem 49 of v65, third form (`h49`), Proposition T (i)
of v39 (`hT`), Proposition T′ of v59 (`hT2`). Deviation in the proof: the clause
`n₊ + ρ₊n₊′ = 0` is derived from `n₊ = ½[W(R) − ρ₊W(P)]` at `τ` and `−1/τ` (Theorem 49 and
Theorem 47) and `ρ₊ρ₊′ = 1`, not from Mordell's reciprocity for `μ(½; τ)`. -/
theorem n27_g_theorem45
    (h40 : ∀ τ : ℂ, τ.im < 0 → n27_N τ = n27_T40 τ)
    (h49 : ∀ τ : ℂ, τ.im < 0 → n27_mu τ (1 / 2) = cexp (π * I * τ / 4) * n14_frakm (n27_R τ ^ 2) -
      I * n27_cc τ * n27_Pp τ (-(1 / 4)) * n14_frakm (n27_P τ ^ 2) -
      cexp (π * I * τ / 4) * n14_phi (n27_R τ) ^ 4 / (4 * (n27_R τ ^ 2; n27_R τ ^ 2)_∞ ^ 3))
    (hT : ∀ τ : ℂ, τ.im < 0 → n27_M τ (n20_Vp (n27_P τ)) = n27_rhoP τ • n20_Vp (n27_R τ))
    (hT2 : ∀ τ : ℂ, τ.im < 0 → n27_M τ (n20_Vm (n27_P τ)) = n27_rhoM τ • n20_Vm (n27_R τ))
    {τ : ℂ} (hτ : τ.im < 0) :
    n27_N τ = (cexp (-(π * I * τ / 6)) / weberF (-τ) ^ 2 * n27_mu τ (1 / 2) +
        1 / 2 * n18_Delta (-n27_R τ) - 1 / 2 * n27_rhoP τ * n18_Delta (-n27_P τ)) •
        n20_Vp (n27_R τ) +
      (1 / 2 * (n20_frt (n27_R τ) - n27_rhoM τ * n20_frt (n27_P τ))) • n20_Vm (n27_R τ) ∧
    (∀ np nm np' nm' : ℂ, n27_N τ = np • n20_Vp (n27_R τ) + nm • n20_Vm (n27_R τ) →
      n27_N (-1 / τ) = np' • n20_Vp (n27_R (-1 / τ)) + nm' • n20_Vm (n27_R (-1 / τ)) →
      np + n27_rhoP τ * np' = 0) ∧
    n27_N τ + n27_M τ (n27_N (-1 / τ)) = n20_frt (n27_R τ) • n20_Vm (n27_R τ) ∧
    (n27_N τ + n27_M τ (n27_N (-1 / τ))) +
      n27_M τ (n27_M (-1 / τ) (n27_N τ + n27_M τ (n27_N (-1 / τ)))) = 0 := by
  have hτ' := n27_g_neg_inv_im hτ
  have hS1 := n27_g_S1 h40 h49 hT hT2 hτ
  refine ⟨n27_g_T45 hτ (h40 τ hτ), fun np nm np' nm' hN hN' ↦ ?_, hS1, ?_⟩
  · have hc := n27_g_components hτ (h40 τ hτ) (h49 τ hτ)
    have hc' := n27_g_components hτ' (h40 _ hτ') (h49 _ hτ')
    rw [hN] at hc
    rw [hN'] at hc'
    have e := (n27_g_coord_unique (n27_g_R_ne τ) (n27_g_norm_R hτ) hc).1
    have e' := (n27_g_coord_unique (n27_g_R_ne _) (n27_g_norm_R hτ') hc').1
    rw [n27_g_R_neg_inv, n27_g_P_neg_inv hτ] at e'
    have hP := n27_g_rhoP_mul hτ
    rw [e, e']
    linear_combination (-(1 / 2 * n18_W (n27_R τ))) * hP
  · have h2 := hT2 (-1 / τ) hτ'
    rw [n27_g_R_neg_inv, n27_g_P_neg_inv hτ] at h2
    have hM := n27_g_rhoM_mul hτ
    rw [hS1, map_smul, h2, map_smul, map_smul, hT2 τ hτ, smul_smul, smul_smul]
    have e : n20_frt (n27_R τ) * n27_rhoM (-1 / τ) * n27_rhoM τ = -n20_frt (n27_R τ) := by
      linear_combination n20_frt (n27_R τ) * hM
    rw [e, neg_smul, add_neg_cancel]

/-- **Theorem 50 of v65** (conditional theorem). Let `W(t) = s₀(t) + (−t; t²)∞·𝔪(−t)`. For
`Im τ < 0`: `n₊ = ½[W(R) − ρ₊W(P)]`, `N = G(R) − M·G(P)`, `G = ½𝔱·V₋ + ½W·V₊`. The solutions
of the continued law `G = N + M·G′` are exactly `G(R) + s(τ)·V₊(R)` with
`s(τ) = ρ₊(τ)·s(−1/τ)`.

Scope: `τ ∈ ℂ`, `Im τ < 0`, `R = e^{−πiτ}`, `P = e^{πi/τ}`; `W` is `n18_W`, `G` is `n20_G`,
`N`, `M`, `ρ_±`, `𝔱`, `V_±` as in `n27_g_theorem41`. The first clause is stated as
`N = ½[W(R) − ρ₊W(P)]·V₊(R) + ½[𝔱(R) − ρ₋𝔱(P)]·V₋(R)` (the coordinates are unique,
`n27_g_coord_unique`; the formula for `n₋` is Theorem 45 (i) of v61). The last clause is
rendered for functions `𝒢 : ℂ → ℂ × ℂ` on the lower half-plane, as in the proof (the splitting
of v57 §1): `𝒢(τ) = N(τ) + M(τ)·𝒢(−1/τ)` for all `τ` with `Im τ < 0` if and only if there is
`s : ℂ → ℂ` with `s(τ) = ρ₊(τ)·s(−1/τ)` and `𝒢(τ) = G(R) + s(τ)·V₊(R)` for all `τ` with
`Im τ < 0` (no regularity is required of `𝒢` or `s`; values off the lower half-plane play no
role). All clauses are covered except the remark on the second proof (Theorem 89 of v88).
Hypotheses (for all `τ` with `Im τ < 0`): Theorem 40 of v59 (`h40`, the text's "given
Theorems 20, 37, 38"), Theorem 49 of v65, third form (`h49`), Proposition T (i) of v39 (`hT`) and
Proposition T′ of v59 (`hT2`). The proof is that of the text: Theorem 45 (ii) (`n27_g_T45`),
Theorem 49 with Theorem 47 of v64 (`n27_g_nplus`), then the eigen-relations
(`n27_g_law`, `n27_g_solutions`). -/
theorem n27_g_theorem50
    (h40 : ∀ τ : ℂ, τ.im < 0 → n27_N τ = n27_T40 τ)
    (h49 : ∀ τ : ℂ, τ.im < 0 → n27_mu τ (1 / 2) = cexp (π * I * τ / 4) * n14_frakm (n27_R τ ^ 2) -
      I * n27_cc τ * n27_Pp τ (-(1 / 4)) * n14_frakm (n27_P τ ^ 2) -
      cexp (π * I * τ / 4) * n14_phi (n27_R τ) ^ 4 / (4 * (n27_R τ ^ 2; n27_R τ ^ 2)_∞ ^ 3))
    (hT : ∀ τ : ℂ, τ.im < 0 → n27_M τ (n20_Vp (n27_P τ)) = n27_rhoP τ • n20_Vp (n27_R τ))
    (hT2 : ∀ τ : ℂ, τ.im < 0 → n27_M τ (n20_Vm (n27_P τ)) = n27_rhoM τ • n20_Vm (n27_R τ)) :
    (∀ τ : ℂ, τ.im < 0 →
      n27_N τ = (1 / 2 * (n18_W (n27_R τ) - n27_rhoP τ * n18_W (n27_P τ))) • n20_Vp (n27_R τ) +
        (1 / 2 * (n20_frt (n27_R τ) - n27_rhoM τ * n20_frt (n27_P τ))) • n20_Vm (n27_R τ) ∧
      n27_N τ = n20_G (n27_R τ) - n27_M τ (n20_G (n27_P τ))) ∧
    ∀ 𝒢 : ℂ → ℂ × ℂ,
      (∀ τ : ℂ, τ.im < 0 → 𝒢 τ = n27_N τ + n27_M τ (𝒢 (-1 / τ))) ↔
        ∃ s : ℂ → ℂ, (∀ τ : ℂ, τ.im < 0 → s τ = n27_rhoP τ * s (-1 / τ)) ∧
          ∀ τ : ℂ, τ.im < 0 → 𝒢 τ = n20_G (n27_R τ) + s τ • n20_Vp (n27_R τ) :=
  ⟨fun τ hτ ↦ ⟨n27_g_components hτ (h40 τ hτ) (h49 τ hτ), n27_g_law_all h40 h49 hT hT2 hτ⟩,
    n27_g_solutions h40 h49 hT hT2⟩

lemma n27_g_rR (τ : ℂ) : cexp (-(π * I * τ / 2)) ^ 2 = n27_R τ := by
  rw [← Complex.exp_nat_mul, n27_R]; congr 1; push_cast; ring

lemma n27_g_rP (τ : ℂ) : cexp (π * I / (2 * τ)) ^ 2 = n27_P τ := by
  rw [← Complex.exp_nat_mul, n27_P]; congr 1; push_cast; ring

lemma n27_g_norm_sqrt {r t : ℂ} (h : r ^ 2 = t) (ht : ‖t‖ < 1) : ‖r‖ < 1 := by
  rw [← h, norm_pow] at ht
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg r) two_ne_zero).mp ht

/-- `W*(√t) = W(t)` and `G*(√t) = G(t)` for `t = r²`, `0 < |r| < 1` (Theorem 48 (1), (3), (4) of
v64). -/
lemma n27_g_star {r : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    n26_t48_Wstar r = n18_W (r ^ 2) ∧ n26_t48_Gstar r = n20_G (r ^ 2) := by
  have ht := n18_norm_sq_lt hr
  refine ⟨?_, (n26_theorem48_4 hr0 hr).2.symm⟩
  rw [← (n26_theorem48_3 hr0 hr).2, (n26_t48_W_eq_holds (pow_ne_zero 2 hr0) ht).2]

/-- **Theorem 46 of v61** (conditional theorem). Let `Ω₀(t) = [μ(t²) − 4A(−t²) − 4t·B_o(t)]/
(4(−t; t²)∞²)` and `W* = Ω₀ + Δ`. Then `n₊ = ½[W*(R) − ρ₊W*(P)]`, `N = G*(R) − M·G*(P)`,
`G* = ½𝔱·V₋ + ½W*·V₊`. The solutions of the continued law `G = N + M·G′` are exactly
`G*(R) + s(τ)·V₊(R)` with `s(τ) = ρ₊(τ)·s(−1/τ)`.

Scope: `τ ∈ ℂ`, `Im τ < 0`, `R = e^{−πiτ}`, `P = e^{πi/τ}`; `W*`, `G*` are
`MockTheta.N26.n26_t48_Wstar`, `n26_t48_Gstar`, which take a square root of the variable:
`W*(R) = n26_t48_Wstar (e^{−πiτ/2})`, `W*(P) = n26_t48_Wstar (e^{πi/(2τ)})` (`μ`, `A`, `B` are
McIntosh's series, `B_o(t) = (B(√t) − B(−√t))/(2√t)`); `N`, `M`, `ρ_±`, `𝔱`, `V_±` as in
`n27_g_theorem41`. The first clause is stated with both coordinates, as in
`n27_g_theorem50`, and the last clause is rendered as there. All clauses are covered.
Hypotheses (for all `τ` with `Im τ < 0`): Theorem 40 of v59, Theorem 49 of v65 (third form),
Proposition T (i) of v39, Proposition T′ of v59. Deviation in the proof: the text uses Lemma P13
of v59 (from (L1), (L3)); here `W* = W` and `G* = G` (Theorem 48 of v64,
`MockTheta.N26.n26_theorem48`, proved without hypotheses) reduce the claim to Theorem 50 of
v65 (`n27_g_theorem50`). -/
theorem n27_g_theorem46
    (h40 : ∀ τ : ℂ, τ.im < 0 → n27_N τ = n27_T40 τ)
    (h49 : ∀ τ : ℂ, τ.im < 0 → n27_mu τ (1 / 2) = cexp (π * I * τ / 4) * n14_frakm (n27_R τ ^ 2) -
      I * n27_cc τ * n27_Pp τ (-(1 / 4)) * n14_frakm (n27_P τ ^ 2) -
      cexp (π * I * τ / 4) * n14_phi (n27_R τ) ^ 4 / (4 * (n27_R τ ^ 2; n27_R τ ^ 2)_∞ ^ 3))
    (hT : ∀ τ : ℂ, τ.im < 0 → n27_M τ (n20_Vp (n27_P τ)) = n27_rhoP τ • n20_Vp (n27_R τ))
    (hT2 : ∀ τ : ℂ, τ.im < 0 → n27_M τ (n20_Vm (n27_P τ)) = n27_rhoM τ • n20_Vm (n27_R τ)) :
    (∀ τ : ℂ, τ.im < 0 →
      n27_N τ = (1 / 2 * (n26_t48_Wstar (cexp (-(π * I * τ / 2))) -
          n27_rhoP τ * n26_t48_Wstar (cexp (π * I / (2 * τ))))) • n20_Vp (n27_R τ) +
        (1 / 2 * (n20_frt (n27_R τ) - n27_rhoM τ * n20_frt (n27_P τ))) • n20_Vm (n27_R τ) ∧
      n27_N τ = n26_t48_Gstar (cexp (-(π * I * τ / 2))) -
        n27_M τ (n26_t48_Gstar (cexp (π * I / (2 * τ))))) ∧
    ∀ 𝒢 : ℂ → ℂ × ℂ,
      (∀ τ : ℂ, τ.im < 0 → 𝒢 τ = n27_N τ + n27_M τ (𝒢 (-1 / τ))) ↔
        ∃ s : ℂ → ℂ, (∀ τ : ℂ, τ.im < 0 → s τ = n27_rhoP τ * s (-1 / τ)) ∧
          ∀ τ : ℂ, τ.im < 0 →
            𝒢 τ = n26_t48_Gstar (cexp (-(π * I * τ / 2))) + s τ • n20_Vp (n27_R τ) := by
  have hR : ∀ τ : ℂ, τ.im < 0 → n26_t48_Wstar (cexp (-(π * I * τ / 2))) = n18_W (n27_R τ) ∧
      n26_t48_Gstar (cexp (-(π * I * τ / 2))) = n20_G (n27_R τ) := fun τ hτ ↦ by
    rw [← n27_g_rR τ]
    exact n27_g_star (Complex.exp_ne_zero _) (n27_g_norm_sqrt (n27_g_rR τ) (n27_g_norm_R hτ))
  have hP : ∀ τ : ℂ, τ.im < 0 → n26_t48_Wstar (cexp (π * I / (2 * τ))) = n18_W (n27_P τ) ∧
      n26_t48_Gstar (cexp (π * I / (2 * τ))) = n20_G (n27_P τ) := fun τ hτ ↦ by
    rw [← n27_g_rP τ]
    exact n27_g_star (Complex.exp_ne_zero _) (n27_g_norm_sqrt (n27_g_rP τ) (n27_g_norm_P hτ))
  obtain ⟨h1, h2⟩ := n27_g_theorem50 h40 h49 hT hT2
  refine ⟨fun τ hτ ↦ ?_, fun 𝒢 ↦ ?_⟩
  · rw [(hR τ hτ).1, (hR τ hτ).2, (hP τ hτ).1, (hP τ hτ).2]
    exact h1 τ hτ
  · rw [h2 𝒢]
    constructor
    · rintro ⟨s, hs, hG⟩
      exact ⟨s, hs, fun τ hτ ↦ by rw [(hR τ hτ).2]; exact hG τ hτ⟩
    · rintro ⟨s, hs, hG⟩
      exact ⟨s, hs, fun τ hτ ↦ by rw [← (hR τ hτ).2]; exact hG τ hτ⟩

end MockTheta.N27
