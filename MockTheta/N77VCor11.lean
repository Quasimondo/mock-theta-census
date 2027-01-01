module

public import MockTheta.N77VLower
import Mathlib.Tactic

/-!
# v115 Corollary 11 with the clause "in particular"

`N77TCusp.n77_tt_cor11` proves v115 Corollary 11 without its last clause: none of `G(±1)`,
`G′(±1)` has modular growth at `p = −1`, so none is in the classes of the Lemma of v28. The clause
"in particular none is a Hecke-type double sum over a cone with rational data, or an Appell–Lerch
sum, divided by a modular form, nor a finite sum of such" is added here. The text obtains it from
the theorems of Zwegers and Hickerson–Mortenson (such sums are mock modular); here it follows
from modular growth directly (`N77VLower.n77_vv_not_quot_half`): the sums grow at most
polynomially in `1/Im X` (`N77VQuot`), and `1/f` has modular growth for a modular form `f ≢ 0`.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N67 MockTheta.N74 MockTheta.V118C MockTheta.V189

/-- Hecke-type double sums over a cone (`n77_vv_coneTheta 2`) and Appell–Lerch sums
(`n77_vv_appellLerch`). -/
def n77_vv_HeckeAL (H : ℂ → ℂ) : Prop := n77_vv_coneTheta 2 H ∨ n77_vv_appellLerch H

lemma n77_vv_heckeAL_poly {H : ℂ → ℂ} (h : n77_vv_HeckeAL H) : n77_vv_polyIm H :=
  h.elim n77_vv_coneTheta_poly n77_vv_appellLerch_poly

/-- `F` is a finite sum `Σᵢ Hᵢ/fᵢ` on the upper half-plane of Hecke-type double sums or
Appell–Lerch sums `Hᵢ` divided by weakly holomorphic modular forms `fᵢ ≢ 0`. -/
def n77_vv_QuotHAL (F : ℂ → ℂ) : Prop :=
  ∃ (m : ℕ) (H f : Fin m → ℂ → ℂ), (∀ i, n77_vv_HeckeAL (H i)) ∧ (∀ i, n77_nn_WHF (f i)) ∧
    (∀ i, ∃ X : ℂ, 0 < X.im ∧ f i X ≠ 0) ∧ ∀ X : ℂ, 0 < X.im → F X = ∑ i, H i X / f i X

/-- A function of `p` without modular growth at `p = −1` is, as a function of `X` with
`p = e(X)`, not such a finite sum of quotients. -/
theorem n77_vv_not_quotHAL {G : ℂ → ℂ} (h : ¬ n74_d_modGrowth fun x ↦ G (n74_d_p x)) :
    ¬ n77_vv_QuotHAL fun X ↦ G (cexp (2 * π * I * X)) := by
  rintro ⟨m, H, f, hH, hf, hne, hG⟩
  exact n77_vv_not_quot_half h (fun i ↦ n77_vv_heckeAL_poly (hH i)) hf hne hG

/-- **v115 Corollary 11.** None of `G(1)`, `G(−1)`, `G′(1)`, `G′(−1)` (as functions of `x`,
`p = −e^{πix}`) has modular growth at the cusp `p = −1`; so none of them, as a function of `X`
with `p = e(X)`, is a weakly holomorphic modular form, a mock modular form, a false or partial
theta function, or a finite sum of products of these, for any weight, level and multiplier. In
particular none is a Hecke-type double sum over a cone with rational data, or an Appell–Lerch
sum, divided by a modular form, nor a finite sum of such.

Scope: the text derives this from the law of Observation M22 (iv), (v) (its hypothesis); the
conclusion is proved without it, so the implication holds a fortiori. The classes are those of
the Lemma of v28 (`n77_nn_Mixed`). Hecke-type double sums are `n77_vv_coneTheta 2` (bounded
coefficients on `ℤ²`, real quadratic exponent whose quadratic part is `≥ ε|ν|²` on the support:
cones with positive boundary rays; rational data is a special case), Appell–Lerch sums are
`n77_vv_appellLerch`, modular forms are weakly holomorphic (`n77_nn_WHF`) and not identically
`0`; the clause is proved by modular growth, not through Zwegers' completion.
[formalises: v115 Corollary 11] -/
theorem n77_vv_cor11 :
    (¬ n74_d_modGrowth (fun x ↦ n74_d_G 1 (n74_d_p x)) ∧
      ¬ n77_nn_Mixed (fun X ↦ n74_d_G 1 (cexp (2 * π * I * X))) ∧
      ¬ n77_vv_QuotHAL (fun X ↦ n74_d_G 1 (cexp (2 * π * I * X)))) ∧
    (¬ n74_d_modGrowth (fun x ↦ n74_d_G (-1) (n74_d_p x)) ∧
      ¬ n77_nn_Mixed (fun X ↦ n74_d_G (-1) (cexp (2 * π * I * X))) ∧
      ¬ n77_vv_QuotHAL (fun X ↦ n74_d_G (-1) (cexp (2 * π * I * X)))) ∧
    (¬ n74_d_modGrowth (fun x ↦ n74_d_Gp 1 (n74_d_p x)) ∧
      ¬ n77_nn_Mixed (fun X ↦ n74_d_Gp 1 (cexp (2 * π * I * X))) ∧
      ¬ n77_vv_QuotHAL (fun X ↦ n74_d_Gp 1 (cexp (2 * π * I * X)))) ∧
    (¬ n74_d_modGrowth (fun x ↦ n74_d_Gp (-1) (n74_d_p x)) ∧
      ¬ n77_nn_Mixed (fun X ↦ n74_d_Gp (-1) (cexp (2 * π * I * X))) ∧
      ¬ n77_vv_QuotHAL (fun X ↦ n74_d_Gp (-1) (cexp (2 * π * I * X)))) := by
  obtain ⟨⟨h1, m1⟩, ⟨h2, m2⟩, ⟨h3, m3⟩, ⟨h4, m4⟩⟩ := n77_tt_cor11
  exact ⟨⟨h1, m1, n77_vv_not_quotHAL (G := fun p ↦ n74_d_G 1 p) h1⟩,
    ⟨h2, m2, n77_vv_not_quotHAL (G := fun p ↦ n74_d_G (-1) p) h2⟩,
    ⟨h3, m3, n77_vv_not_quotHAL (G := fun p ↦ n74_d_Gp 1 p) h3⟩,
    ⟨h4, m4, n77_vv_not_quotHAL (G := fun p ↦ n74_d_Gp (-1) p) h4⟩⟩

end MockTheta.N77

end
