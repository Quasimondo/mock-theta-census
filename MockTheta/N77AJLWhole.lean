module

public import MockTheta.N77AJAAG
public import MockTheta.N77AJLWatsonChi
import Mathlib.Tactic

/-!
# v286 Theorem 332 and Corollary 155 without hypotheses

With Watson's relations for `χ₀`, `χ₁` proved (`n77_ajl_WatsonChi`, following the proof of
`chi_master_identity` in the Ramanujan Lost Notebook Lean 4 project,
github.com/sneed-and-feed/ramanujan-lost-notebook-lean, Apache 2.0), the results
`n77_aja_theorem332`, `n77_aja_theorem332_four_in`, `n77_aja_cor155`, `n77_aja_cor155_in` of
`MockTheta.N77AJAAG` hold without hypotheses:

* `n77_ajl_theorem332`, `n77_ajl_theorem332_four`, `n77_ajl_cor155`, `n77_ajl_cor155_in`
  (supersede `n77_aja_theorem332`, `n77_aja_theorem332_four_in` together with
  `n77_ac2_theorem332_four_out`, `n77_aja_cor155`, `n77_aja_cor155_in`).
-/

@[expose] public section

open Complex Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic

/-- **v286 Theorem 332**: parts (1)–(4) together, for `0 < ‖q‖ < 1`.
Scope: `0 < ‖q‖ < 1`; Watson's relations for `χ₀`, `χ₁` (`n77_ajl_WatsonChi`) follow the proof of
`chi_master_identity` in the Ramanujan Lost Notebook Lean 4 project (Apache 2.0).
[formalises: v286 Theorem 332] -/
theorem n77_ajl_theorem332 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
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
  n77_aja_theorem332 n77_ajl_WatsonChi hq0 hq

/-- **v286 Theorem 332 (4)**: for `0 < ‖q‖ < 1`, `χ₀⋆(q) = χ₀(q)`, `χ₁⋆(q) = χ₁(q)` inside the
disc and `χ₀⋆(1/q) = 2 − (3/2)A(q)`, `χ₁⋆(1/q) = −(3/2)qB(q)` outside, where the constituent
series of `h_a` and `𝓔₅(a)` converge at `q` and at `1/q`.
Scope: `0 < ‖q‖ < 1`; Watson's relations for `χ₀`, `χ₁` follow the proof of `chi_master_identity`
in the Ramanujan Lost Notebook Lean 4 project (Apache 2.0).
[formalises: v286 Theorem 332 (4)] -/
theorem n77_ajl_theorem332_four {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (n77_ac2_chi0S q = n77_ac1_chi0 q ∧ n77_ac2_chi1S q = n77_ac1_chi1 q) ∧
    n77_ac2_chi0S q⁻¹ = 2 - 3 / 2 * n77_ac1_FA q ∧
      n77_ac2_chi1S q⁻¹ = -(3 / 2) * (q * n77_ac1_FB q) ∧
      (∀ a : ℕ, 1 ≤ a → a ≤ 4 →
        HasSum (fun n : ℕ ↦ q * (q ^ 5 / q ^ a) ^ n / (q ^ a; q ^ 5)_(n + 1)) (n77_ac2_h a q) ∧
        HasSum (fun n : ℕ ↦ q⁻¹ * (q⁻¹ ^ 5 / q⁻¹ ^ a) ^ n / (q⁻¹ ^ a; q⁻¹ ^ 5)_(n + 1))
          (n77_ac2_h a q⁻¹) ∧
        HasSum (fun n : ℕ ↦ q ^ (a * n) / (q ^ 5; q ^ 5)_n) (n77_ac2_E 5 a q) ∧
        HasSum (fun n : ℕ ↦ q⁻¹ ^ (a * n) / (q⁻¹ ^ 5; q⁻¹ ^ 5)_n) (n77_ac2_E 5 a q⁻¹)) :=
  ⟨n77_aja_theorem332_four_in n77_ajl_WatsonChi hq0 hq, n77_ac2_theorem332_four_out hq0 hq⟩

/-- **v286 Corollary 155**: the representations equal the functions inside the disc and take the
continued-law values at `1/q`, for `0 < ‖q‖ < 1`.
Scope: `0 < ‖q‖ < 1`; Watson's relations for `χ₀`, `χ₁` follow the proof of `chi_master_identity`
in the Ramanujan Lost Notebook Lean 4 project (Apache 2.0).
[formalises: v286 Corollary 155] -/
theorem n77_ajl_cor155 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (n77_ac2_chi0S q = n77_ac1_chi0 q ∧ n77_ac2_chi1S q = n77_ac1_chi1 q ∧
      ∀ i : Fin 8, n77_ac2_starVec q i = n77_ac2_funVec q i) ∧
    n77_ac2_starVec q⁻¹ = ![1 - 1 / 2 * n77_ac1_FA q, -(1 / 2) * (q * n77_ac1_FB q),
      1 / 2 * n77_ac1_FA q, -(1 / 2) * n77_ac1_FB q, -(1 / 2) * n77_ac1_FA (q ^ 2),
      -(1 / 2) * (q * n77_ac1_FB (q ^ 2)), n77_ac1_FA (q ^ 2), q * n77_ac1_FB (q ^ 2)] ∧
    n77_ac2_chi0S q⁻¹ = 2 - 3 / 2 * n77_ac1_FA q ∧
    n77_ac2_chi1S q⁻¹ = -(3 / 2) * (q * n77_ac1_FB q) :=
  n77_aja_cor155 n77_ajl_WatsonChi hq0 hq

/-- **v286 Corollary 155** inside the disc: for `0 < ‖q‖ < 1`, `M⋆(q) = M(q)` for all ten
fifth-order functions `M`.
Scope: `0 < ‖q‖ < 1`; Watson's relations for `χ₀`, `χ₁` follow the proof of `chi_master_identity`
in the Ramanujan Lost Notebook Lean 4 project (Apache 2.0).
[formalises: v286 Corollary 155 (inside the disc)] -/
theorem n77_ajl_cor155_in {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_ac2_chi0S q = n77_ac1_chi0 q ∧ n77_ac2_chi1S q = n77_ac1_chi1 q ∧
      ∀ i : Fin 8, n77_ac2_starVec q i = n77_ac2_funVec q i :=
  n77_aja_cor155_in n77_ajl_WatsonChi hq0 hq

end MockTheta.N77
