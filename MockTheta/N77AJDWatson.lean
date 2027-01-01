module

public import MockTheta.N77AJAAG
import Mathlib.Tactic

/-!
# Watson's relations for `χ₀`, `χ₁` from their expressions through `Φ` and `Ψ`

With the mock theta conjectures (`n77_aja_MTC`) and the theta identities (`n77_aj2_Theta`)
proved, Andrews–Garvan's reduction `n77_aj1_step` turns Watson's relations
`χ₀ = 2F₀ − φ₀(−q)`, `χ₁ = 2F₁ + φ₁(−q)/q` (`n77_aj1_WatsonChi`) into

`χ₀(q) = 2 + 3Φ(q) − (q; q)_∞G(q)³`, `χ₁(q) = 3Ψ(q) + (q; q)_∞H(q)³`

with `(q)_∞G³ = Z₀ = (q², q³, q⁵; q⁵)_∞/(q, q⁴; q⁵)_∞²` and `(q)_∞H³ = Z₁` (`n77_aj1_Z0`,
`n77_aj1_Z1`):

* `n77_ajd_watson_of`: these two identities at `Q` give `n77_aj1_WatsonChi Q`;
* `n77_ajd_AG_of`: Andrews–Garvan's ten identities from the two identities on the punctured
  disc.
-/

@[expose] public section

open Complex Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic MockTheta.N6

/-- `χ₀ = 2 + 3Φ − Z₀` and `χ₁ = 3Ψ + Z₁` at `Q` (the form of Watson's relations through `Φ`,
`Ψ`). -/
def n77_ajd_ChiPhi (Q : ℂ) : Prop :=
  n77_ac1_chi0 Q = 2 + 3 * n77_ac2_Phi Q - n77_aj1_Z0 Q ∧
    n77_ac1_chi1 Q = 3 * n77_ac2_Psi Q + n77_aj1_Z1 Q

/-- **Watson's relations from `n77_ajd_ChiPhi`**: for `0 < ‖Q‖ < 1`, `χ₀ = 2 + 3Φ − Z₀` and
`χ₁ = 3Ψ + Z₁` give `χ₀ = 2F₀ − φ₀(−Q)` and `χ₁ = 2F₁ + φ₁(−Q)/Q`. -/
theorem n77_ajd_watson_of {Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (h : n77_ajd_ChiPhi Q) :
    n77_aj1_WatsonChi Q := by
  obtain ⟨q, rfl, hq0, hq⟩ := n77_aj1_sqrt hQ0 hQ
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  obtain ⟨a0, a1, a2, a3, -, -⟩ := n77_aj1_step hq0 hq (n77_aja_MTC q hq0 hq)
    (n77_aja_MTC (-q) (neg_ne_zero.mpr hq0) hq') (n77_aj2_Theta q hq0 hq)
  obtain ⟨-, -, -, -, -, -, t7, t8⟩ := n77_aj2_Theta (q ^ 2) hQ0 hQ
  obtain ⟨h0, h1⟩ := h
  refine ⟨?_, ?_⟩
  · rw [h0]
    change _ = 2 * n6_c101_F0 (q ^ 2) - n6_c101_phi0 (-q ^ 2)
    rw [a0, a2, ← t7]
    ring
  · rw [h1]
    change _ = 2 * n6_c101_F1 (q ^ 2) + n6_c101_phi1 (-q ^ 2) / q ^ 2
    rw [a1, a3, ← t8]
    field_simp
    ring

/-- Andrews–Garvan's ten identities at every `0 < ‖Q‖ < 1` from `χ₀ = 2 + 3Φ − Z₀`,
`χ₁ = 3Ψ + Z₁` on the punctured disc. -/
theorem n77_ajd_AG_of (h : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_ajd_ChiPhi q) {Q : ℂ}
    (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) : n77_ac2_AG0 Q ∧ n77_ac2_AG1 Q ∧ n77_ac2_AG8 Q :=
  n77_aja_AG_of (fun q hq0 hq ↦ n77_ajd_watson_of hq0 hq (h q hq0 hq)) hQ0 hQ

end MockTheta.N77
