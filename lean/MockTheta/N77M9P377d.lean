module

public import MockTheta.N77M9P377c
import Mathlib.Tactic

/-!
# v276 Lemma P377 (3): the integrand bounds on all patches, combined

`n77_m9_UProp G P S κ`: there are `C_U, x₀ > 0` such that `|G_a(r e^{−iγ})| ≤ C_U e^{−κ|r|}`
for `a ∈ S`, every block `(γ, α₁, α₂) ∈ P` and every `x ≠ 0`, `|x| ≤ x₀`, with
`α = arg x − γ ∈ [α₁, α₂]`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N62

/-- The integrand bound of Lemma P377 (3) on the blocks `P` for `a ∈ S` and the integrand `G a`. -/
def n77_m9_UProp (G : ℝ → ℂ → ℂ → ℂ) (P : List (ℤ × ℤ × ℤ)) (S : Set ℝ) (κ : ℝ) : Prop :=
  ∃ C x0 : ℝ, 0 < C ∧ 0 < x0 ∧ ∀ a ∈ S, ∀ g lo hi : ℤ, (g, lo, hi) ∈ P → ∀ x : ℂ, x ≠ 0 →
    ‖x‖ ≤ x0 → n77_m9_deg lo ≤ arg x - n77_m9_deg g → arg x - n77_m9_deg g ≤ n77_m9_deg hi →
      ∀ r : ℝ, ‖G a x ((r : ℂ) * n62_s_eg x (n77_m9_deg g - arg x / 2))‖ ≤
        C * Real.exp (-(κ * |r|))

/-- **v276 Lemma P377 (3)**, the integrand bounds: for some `C_U, t₀ > 0`, on every block of each
of the patches A (`0 < a ≤ 0.11`, `H̃_a`, `κ = 0.035`), B (`0.10 ≤ a ≤ 0.16`, `κ = 0.019`),
C (`0.15 ≤ a ≤ 0.88`, `κ = 0.034`), D (`0.85 ≤ a ≤ 1`, `κ = 0.120`) and C5-5 (`a = ½`,
`κ = 0.143`), `|H_a(s)| ≤ C_U·e^{−κ|s|}` (`|H̃_a(s)|` on Patch A) on `Γ_γ` for `0 < |t| ≤ t₀`.

Scope: the blocks are those of the table of Lemma P377 (3) (`n77_m9_blocksA` to `…E`); the
kernel constant is `c_K = (1 − e^{−(π/2)cos γ})^{−1}` instead of the text's
`(1 − e^{−(π/2)cot γ_max})^{−1}` (both work). The analyticity of the integrals in `t`, their
independence of the block and their identification with `iPe^{−πia}(J − I)`, `iPe^{−πia}J` are
not formalised here.
[formalises: v276 Lemma P377 (3, the integrand bounds)] -/
theorem n77_m9_lemP377_three :
    n77_m9_UProp (fun a x s ↦ n77_m9_Ht x a s) n77_m9_blocksA {a | 0 < a ∧ a ≤ 11 / 100}
      (35 / 1000) ∧
    n77_m9_UProp (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksB {a | 10 / 100 ≤ a ∧ a ≤ 16 / 100}
      (19 / 1000) ∧
    n77_m9_UProp (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksC {a | 15 / 100 ≤ a ∧ a ≤ 88 / 100}
      (34 / 1000) ∧
    n77_m9_UProp (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksD {a | 85 / 100 ≤ a ∧ a ≤ 1}
      (120 / 1000) ∧
    n77_m9_UProp (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksE {a | 1 / 2 ≤ a ∧ a ≤ 1 / 2}
      (143 / 1000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨C, x0, h1, h2, h⟩ := n77_m9_lemP377_threeA
    exact ⟨C, x0, h1, h2, fun a ha ↦ h a ha.1 ha.2⟩
  · obtain ⟨C, x0, h1, h2, h⟩ := n77_m9_lemP377_threeB
    exact ⟨C, x0, h1, h2, fun a ha ↦ h a ha.1 ha.2⟩
  · obtain ⟨C, x0, h1, h2, h⟩ := n77_m9_lemP377_threeC
    exact ⟨C, x0, h1, h2, fun a ha ↦ h a ha.1 ha.2⟩
  · obtain ⟨C, x0, h1, h2, h⟩ := n77_m9_lemP377_threeD
    exact ⟨C, x0, h1, h2, fun a ha ↦ h a ha.1 ha.2⟩
  · obtain ⟨C, x0, h1, h2, h⟩ := n77_m9_lemP377_threeE
    exact ⟨C, x0, h1, h2, fun a ha ↦ h a ha.1 ha.2⟩

end MockTheta.N77
