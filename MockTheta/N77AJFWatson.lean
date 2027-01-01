module

public import MockTheta.N77AJFChi
public import MockTheta.N77AJFPhi
public import MockTheta.N77AJDWatson
import Mathlib.Tactic

/-!
# Watson's relations for `χ₀`, `χ₁` from two theta identities

Over `ℂ`, `0 < ‖q‖ < 1`, with `M(e) = m(−qᵉ, q⁶⁰, −1)`, `J₁ = (q; q)_∞`, `J̄ = j(−1; q⁶⁰)`,
`D(x, z) = alSplitTwoCorr (q¹⁵) x z`, `R₀ = qJ₁₅³/(J₅ j(q³; q¹⁵))`,
`R₁ = qJ₁₅³/(J₅ j(q⁶; q¹⁵))`:
`J₁χ₀ = 2J₁ − 3J₁(M(29) + q⁻⁷M(1) + q⁻¹M(19) + q⁻³M(11)) + Θ₀/J̄` (`n77_ajf_chi0_red`) and
`Φ = −(M(29) + q⁻⁷M(1) + q⁻¹M(19) + q⁻³M(11)) − D(q⁷, q⁵) − q⁻¹D(q², q¹⁰) + R₀`
(`n77_ajf_Phi_red`), similarly for `χ₁`, `Ψ`. So `χ₀ = 2 + 3Φ − Z₀` and `χ₁ = 3Ψ + Z₁`
(`n77_ajd_ChiPhi`) are equivalent to the pure theta identities

* `n77_ajf_TI0`: `Θ₀/J̄ = −3J₁(D(q⁷, q⁵) + q⁻¹D(q², q¹⁰)) + 3J₁R₀ − J₁Z₀`,
* `n77_ajf_TI1`: `Θ₁/J̄ = −3J₁(q⁻²D(q, q⁵) + q⁻⁵D(q⁻⁴, q¹⁰)) + 3J₁R₁ + J₁Z₁`

(checked numerically: scratch `tmp/t357/AJF/chk.py`, and as `q`-series in
`tmp/t357/AJD/ti0.py`). Here:

* `n77_ajf_chiPhi_of`: `TI0 ∧ TI1 → n77_ajd_ChiPhi`, hence Watson's relations
  (`n77_ajf_watson_of`);
* v286 Theorem 332 and Corollary 155 given `TI0`, `TI1` on the punctured disc.
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Identities QSeries.Analytic

/-- `R₀ = qJ₁₅³/(J₅ j(q³; q¹⁵))`. -/
def n77_ajf_R0 (q : ℂ) : ℂ :=
  q * qPochhammerInf (q ^ 15) (q ^ 15) ^ 3 /
    (qPochhammerInf (q ^ 5) (q ^ 5) * jTheta (q ^ 15) (q ^ 3))

/-- `R₁ = qJ₁₅³/(J₅ j(q⁶; q¹⁵))`. -/
def n77_ajf_R1 (q : ℂ) : ℂ :=
  q * qPochhammerInf (q ^ 15) (q ^ 15) ^ 3 /
    (qPochhammerInf (q ^ 5) (q ^ 5) * jTheta (q ^ 15) (q ^ 6))

/-- The theta identity for `χ₀`: `Θ₀/J̄ = −3J₁(D(q⁷, q⁵) + q⁻¹D(q², q¹⁰)) + 3J₁R₀ − J₁Z₀`. -/
def n77_ajf_TI0 (q : ℂ) : Prop :=
  n77_ajf_Th0 q / jTheta (q ^ 60) (-1) =
    -(3 * qPochhammerInf q q * (alSplitTwoCorr (q ^ 15) (q ^ (7 : ℤ)) (q ^ 5) +
      alSplitTwoCorr (q ^ 15) (q ^ (2 : ℤ)) (q ^ 10) / q)) +
    3 * qPochhammerInf q q * n77_ajf_R0 q - qPochhammerInf q q * n77_aj1_Z0 q

/-- The theta identity for `χ₁`: `Θ₁/J̄ = −3J₁(q⁻²D(q, q⁵) + q⁻⁵D(q⁻⁴, q¹⁰)) + 3J₁R₁ + J₁Z₁`. -/
def n77_ajf_TI1 (q : ℂ) : Prop :=
  n77_ajf_Th1 q / jTheta (q ^ 60) (-1) =
    -(3 * qPochhammerInf q q * (alSplitTwoCorr (q ^ 15) q (q ^ 5) / q ^ 2 +
      alSplitTwoCorr (q ^ 15) (q ^ (-4 : ℤ)) (q ^ 10) / q ^ 5)) +
    3 * qPochhammerInf q q * n77_ajf_R1 q + qPochhammerInf q q * n77_aj1_Z1 q

/-- **`χ₀ = 2 + 3Φ − Z₀`, `χ₁ = 3Ψ + Z₁` from the theta identities** `TI0`, `TI1` at `q`. -/
theorem n77_ajf_chiPhi_of {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (h0 : n77_ajf_TI0 q)
    (h1 : n77_ajf_TI1 q) : n77_ajd_ChiPhi q := by
  have hJ : qPochhammerInf q q ≠ 0 :=
    QSeries.AppellLerch.qPochhammerInf_self_ne_zero hq
  unfold n77_ajf_TI0 n77_ajf_R0 at h0
  unfold n77_ajf_TI1 n77_ajf_R1 at h1
  refine ⟨mul_left_cancel₀ hJ ?_, mul_left_cancel₀ hJ ?_⟩
  · rw [n77_ajf_chi0_red hq0 hq, n77_ajf_Phi_red hq0 hq]
    linear_combination h0
  · rw [n77_ajf_chi1_red hq0 hq, n77_ajf_Psi_red hq0 hq]
    linear_combination h1

/-- Watson's relations `n77_aj1_WatsonChi q` for `0 < ‖q‖ < 1` from `TI0 q` and `TI1 q`
(via `n77_ajd_watson_of`). -/
theorem n77_ajf_watson_of {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (h0 : n77_ajf_TI0 q)
    (h1 : n77_ajf_TI1 q) : n77_aj1_WatsonChi q :=
  n77_ajd_watson_of hq0 hq (n77_ajf_chiPhi_of hq0 hq h0 h1)

/-- The hypothesis of the results below: `TI0` and `TI1` on the punctured disc. -/
def n77_ajf_TI : Prop := ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_ajf_TI0 q ∧ n77_ajf_TI1 q

lemma n77_ajf_hW (hTI : n77_ajf_TI) :
    ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_aj1_WatsonChi q := fun q hq0 hq ↦
  n77_ajf_watson_of hq0 hq (hTI q hq0 hq).1 (hTI q hq0 hq).2

/-- **v286 Theorem 332 (4)** inside the disc, given the theta identities `TI0`, `TI1`: for
`0 < ‖q‖ < 1`, `χ₀⋆(q) = χ₀(q)` and `χ₁⋆(q) = χ₁(q)`.
Scope: `q ≠ 0`; the theta identities `n77_ajf_TI0`, `n77_ajf_TI1` on the punctured disc are a
hypothesis (they are equivalent to Watson's relations for `χ₀`, `χ₁` given the proved
Appell–Lerch reductions); everything else is proved.
[formalises: v286 Theorem 332 (part 4, given theta identities TI0 and TI1)] -/
theorem n77_ajf_theorem332_four_in (hTI : n77_ajf_TI) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_ac2_chi0S q = n77_ac1_chi0 q ∧ n77_ac2_chi1S q = n77_ac1_chi1 q :=
  n77_aja_theorem332_four_in (n77_ajf_hW hTI) hq0 hq

/-- **v286 Theorem 332**, given the theta identities `TI0`, `TI1`: parts (1)–(4) together.
Scope: `0 < ‖q‖ < 1`; the theta identities `n77_ajf_TI0`, `n77_ajf_TI1` on the punctured disc
are a hypothesis (used only in part (4) inside the disc); everything else is proved.
[formalises: v286 Theorem 332 (given theta identities TI0 and TI1)] -/
theorem n77_ajf_theorem332 (hTI : n77_ajf_TI) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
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
  n77_aja_theorem332 (n77_ajf_hW hTI) hq0 hq

/-- **v286 Corollary 155** inside the disc, given the theta identities `TI0`, `TI1`: for
`0 < ‖q‖ < 1`, `M⋆(q) = M(q)` for all ten fifth-order functions `M`.
Scope: `q ≠ 0`; the theta identities `n77_ajf_TI0`, `n77_ajf_TI1` on the punctured disc are a
hypothesis; everything else is proved.
[formalises: v286 Corollary 155 (inside the disc, given theta identities TI0 and TI1)] -/
theorem n77_ajf_cor155_in (hTI : n77_ajf_TI) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_ac2_chi0S q = n77_ac1_chi0 q ∧ n77_ac2_chi1S q = n77_ac1_chi1 q ∧
      ∀ i : Fin 8, n77_ac2_starVec q i = n77_ac2_funVec q i :=
  n77_aja_cor155_in (n77_ajf_hW hTI) hq0 hq

/-- **v286 Corollary 155**, given the theta identities `TI0`, `TI1`: the representations equal
the functions inside the disc and take the continued-law values at `1/q`.
Scope: `0 < ‖q‖ < 1`; the theta identities `n77_ajf_TI0`, `n77_ajf_TI1` on the punctured disc
are a hypothesis (used only inside the disc); everything else is proved.
[formalises: v286 Corollary 155 (given theta identities TI0 and TI1)] -/
theorem n77_ajf_cor155 (hTI : n77_ajf_TI) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (n77_ac2_chi0S q = n77_ac1_chi0 q ∧ n77_ac2_chi1S q = n77_ac1_chi1 q ∧
      ∀ i : Fin 8, n77_ac2_starVec q i = n77_ac2_funVec q i) ∧
    n77_ac2_starVec q⁻¹ = ![1 - 1 / 2 * n77_ac1_FA q, -(1 / 2) * (q * n77_ac1_FB q),
      1 / 2 * n77_ac1_FA q, -(1 / 2) * n77_ac1_FB q, -(1 / 2) * n77_ac1_FA (q ^ 2),
      -(1 / 2) * (q * n77_ac1_FB (q ^ 2)), n77_ac1_FA (q ^ 2), q * n77_ac1_FB (q ^ 2)] ∧
    n77_ac2_chi0S q⁻¹ = 2 - 3 / 2 * n77_ac1_FA q ∧
    n77_ac2_chi1S q⁻¹ = -(3 / 2) * (q * n77_ac1_FB q) :=
  n77_aja_cor155 (n77_ajf_hW hTI) hq0 hq

end MockTheta.N77

end
