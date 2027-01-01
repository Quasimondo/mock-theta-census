module

public import MockTheta.N77AJAMTC
public import MockTheta.N77AJ2Theta
import Mathlib.Tactic

/-!
# Andrews–Garvan's ten identities and v286 Theorem 332, Corollary 155 given only Watson's relations

With the mock theta conjectures proved (`n77_aja_MTC`) and the eight theta identities proved
(`n77_aj2_Theta`), Andrews–Garvan's reduction `n77_aj1_AG_of` needs only Watson's relations
`χ₀ = 2F₀ − φ₀(−q)`, `χ₁ = 2F₁ + φ₁(−q)/q` for the defining series (`n77_aj1_WatsonChi`):

* `n77_aja_AG_of`, `n77_aja_cor155_in_of`: `n77_aj2_AG_of`, `n77_aj2_cor155_in_of` without the
  hypothesis `n77_aj1_MTC`;
* `n77_aja_theorem332_four_in`, `n77_aja_theorem332`, `n77_aja_cor155_in`, `n77_aja_cor155`:
  the tagged results `n77_ac2_theorem332_four_in`, `n77_ac2_theorem332_given`,
  `n77_ac2_cor155_in`, `n77_ac2_cor155_given` with Watson's relations on the punctured disc in
  place of Andrews–Garvan's identities.
-/

@[expose] public section

open Complex Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic

/-- Andrews–Garvan's ten identities `n77_ac2_AG0`, `n77_ac2_AG1`, `n77_ac2_AG8` at every
`0 < ‖Q‖ < 1` from Watson's relations for `χ₀`, `χ₁` alone (the mock theta conjectures
`n77_aja_MTC` and the theta identities `n77_aj2_Theta` are proved). -/
theorem n77_aja_AG_of (hW : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_aj1_WatsonChi q) {Q : ℂ}
    (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) : n77_ac2_AG0 Q ∧ n77_ac2_AG1 Q ∧ n77_ac2_AG8 Q :=
  n77_aj2_AG_of n77_aja_MTC hW hQ0 hQ

/-- `n77_aj2_cor155_in_of` without the hypothesis `n77_aj1_MTC` (Watson's relations for `χ₀`,
`χ₁` remain a hypothesis). -/
theorem n77_aja_cor155_in_of (hW : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_aj1_WatsonChi q) {q : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_ac2_chi0S q = n77_ac1_chi0 q ∧ n77_ac2_chi1S q = n77_ac1_chi1 q ∧
      ∀ i : Fin 8, n77_ac2_starVec q i = n77_ac2_funVec q i :=
  n77_aj2_cor155_in_of n77_aja_MTC hW hq0 hq

/-- **v286 Theorem 332 (4)** inside the disc, given Watson's relations for `χ₀`, `χ₁`: for
`0 < ‖q‖ < 1`, `χ₀⋆(q) = χ₀(q)` and `χ₁⋆(q) = χ₁(q)`.
Scope: `q ≠ 0`; Watson's relations `χ₀ = 2F₀ − φ₀(−q)`, `χ₁ = 2F₁ + φ₁(−q)/q` for the defining
series on the punctured disc (`n77_aj1_WatsonChi`) are a hypothesis; Andrews–Garvan's identities,
the mock theta conjectures and the theta identities are proved.
[formalises: v286 Theorem 332 (4, given Watson relations for chi0 and chi1)] -/
theorem n77_aja_theorem332_four_in (hW : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_aj1_WatsonChi q)
    {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_ac2_chi0S q = n77_ac1_chi0 q ∧ n77_ac2_chi1S q = n77_ac1_chi1 q :=
  n77_ac2_theorem332_four_in hq0 hq (n77_aja_AG_of hW hq0 hq).1 (n77_aja_AG_of hW hq0 hq).2.1

/-- **v286 Theorem 332**, given Watson's relations for `χ₀`, `χ₁`: parts (1)–(4) together.
Scope: `0 < ‖q‖ < 1`; Watson's relations for the defining series of `χ₀`, `χ₁` on the punctured
disc are a hypothesis (used only in part (4) inside the disc); everything else is proved.
[formalises: v286 Theorem 332 (given Watson relations for chi0 and chi1)] -/
theorem n77_aja_theorem332 (hW : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_aj1_WatsonChi q) {q : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (n77_ac2_h 1 q = n77_ac2_Phi q ∧ n77_ac2_h 4 q = n77_ac2_Phi q ∧
      n77_ac2_h 2 q = n77_ac2_Psi q ∧ n77_ac2_h 3 q = n77_ac2_Psi q) ∧
    (n77_ac2_ht 1 q + n77_ac2_ht 4 q = -n77_ac1_FA q ∧
      n77_ac2_ht 2 q + n77_ac2_ht 3 q = -(q * n77_ac1_FB q)) ∧
    (n77_ac2_J0 q = (q ^ 2; q ^ 5)_∞ * (q ^ 3; q ^ 5)_∞ * (q ^ 5; q ^ 5)_∞ /
        ((q; q ^ 5)_∞ * (q ^ 4; q ^ 5)_∞) ∧
      q⁻¹ * n77_ac2_J1 q = (q; q ^ 5)_∞ * (q ^ 4; q ^ 5)_∞ * (q ^ 5; q ^ 5)_∞ /
        ((q ^ 2; q ^ 5)_∞ * (q ^ 3; q ^ 5)_∞) ∧
      n77_ac2_J0 q⁻¹ = 0 ∧ n77_ac2_J1 q⁻¹ = 0) ∧
    (n77_ac2_chi0S q = n77_ac1_chi0 q ∧ n77_ac2_chi1S q = n77_ac1_chi1 q ∧
      n77_ac2_chi0S q⁻¹ = 2 - 3 / 2 * n77_ac1_FA q ∧
      n77_ac2_chi1S q⁻¹ = -(3 / 2) * (q * n77_ac1_FB q)) :=
  n77_ac2_theorem332_given hq0 hq (n77_aja_AG_of hW hq0 hq).1 (n77_aja_AG_of hW hq0 hq).2.1

/-- **v286 Corollary 155** inside the disc, given Watson's relations for `χ₀`, `χ₁`: for
`0 < ‖q‖ < 1`, `M⋆(q) = M(q)` for all ten fifth-order functions `M`.
Scope: `q ≠ 0`; Watson's relations for the defining series of `χ₀`, `χ₁` on the punctured disc
are a hypothesis; everything else is proved.
[formalises: v286 Corollary 155 (inside the disc, given Watson relations for chi0 and chi1)] -/
theorem n77_aja_cor155_in (hW : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_aj1_WatsonChi q) {q : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_ac2_chi0S q = n77_ac1_chi0 q ∧ n77_ac2_chi1S q = n77_ac1_chi1 q ∧
      ∀ i : Fin 8, n77_ac2_starVec q i = n77_ac2_funVec q i :=
  n77_aja_cor155_in_of hW hq0 hq

/-- **v286 Corollary 155**, given Watson's relations for `χ₀`, `χ₁`: the representations equal
the functions inside the disc and take the continued-law values at `1/q`.
Scope: `0 < ‖q‖ < 1`; Watson's relations for the defining series of `χ₀`, `χ₁` on the punctured
disc are a hypothesis (used only inside the disc); everything else is proved.
[formalises: v286 Corollary 155 (given Watson relations for chi0 and chi1)] -/
theorem n77_aja_cor155 (hW : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_aj1_WatsonChi q) {q : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (n77_ac2_chi0S q = n77_ac1_chi0 q ∧ n77_ac2_chi1S q = n77_ac1_chi1 q ∧
      ∀ i : Fin 8, n77_ac2_starVec q i = n77_ac2_funVec q i) ∧
    n77_ac2_starVec q⁻¹ = ![1 - 1 / 2 * n77_ac1_FA q, -(1 / 2) * (q * n77_ac1_FB q),
      1 / 2 * n77_ac1_FA q, -(1 / 2) * n77_ac1_FB q, -(1 / 2) * n77_ac1_FA (q ^ 2),
      -(1 / 2) * (q * n77_ac1_FB (q ^ 2)), n77_ac1_FA (q ^ 2), q * n77_ac1_FB (q ^ 2)] ∧
    n77_ac2_chi0S q⁻¹ = 2 - 3 / 2 * n77_ac1_FA q ∧
    n77_ac2_chi1S q⁻¹ = -(3 / 2) * (q * n77_ac1_FB q) :=
  n77_ac2_cor155_given hq0 hq (n77_aja_AG_of hW hq0 hq).1 (n77_aja_AG_of hW hq0 hq).2.1
    (n77_aja_AG_of hW hq0 hq).2.2

end MockTheta.N77
