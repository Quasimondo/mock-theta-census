module

public import MockTheta.N59G
public import MockTheta.N59H
import Mathlib.Tactic

/-!
# v258 Corollary 120: the growth of `F`, uniformly in `a`

Notation of `N59G.lean`. For `a` in a compact `K = [a₁, a₂] ⊂ (0, 1)`, odd `X ≥ X₀(K)` and
`|θ| < θ_c`: `F(z; ζe^{−s}) = Π(a, X)·𝔖(θ, 2 − 2a; τ)·(1 + ε_X(a) + o(1)) + O(1)` with
`|ε_X(a)| ≤ C_K/X`, and `log|F| = 2σ(θ)/(X²s) + ½·log(1/s) + O(1)`; `F` has no radial limit.
Proof as in the text: v257 Corollary 119 (b) (`n59_c119_b`), with
`iPe^{−πia}c_X(a) = Π(a, X)(1 + ε_X(a))` (`n59_amp_unif`, from v258 Theorem 288 and Lemma P351
(2)) and `c_X(a) ≠ 0` (Theorem 288).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N59

open MockTheta.Z9 MockTheta.N33 MockTheta.N45 MockTheta.N50 MockTheta.N53 MockTheta.N56

/-- Scope: `K = [a₁, a₂]` with `0 < a₁ ≤ a₂ < 1`; `θ = arg z^X` (`n59_th X a`), `|θ| < θ_c`;
`s → 0⁺` with `X`, `a` fixed. The `o(1)` is an explicit `o(s) → 0`, the `O(1)` terms are constant
bounds (depending on `X`, `a`), `ε_X(a) = e` with `|e| ≤ C/X`, `C` depending only on `K`;
`σ(θ)` is used at `|θ|`. "No radial limit" is `¬∃ L, F → L`.

[formalises: v258 Corollary 120] -/
theorem n59_c120 {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) (h12 : a₁ ≤ a₂) :
    ∃ C : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, Odd X → X₀ ≤ X → ∀ a ∈ Icc a₁ a₂,
      |n59_th X a| < n53_h_thetac →
      ∃ e : ℂ, ‖e‖ ≤ C / X ∧
        (∃ o : ℝ → ℂ, Tendsto o (𝓝[>] 0) (𝓝 0) ∧ ∃ C' : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ),
          ‖n59_F X a s - n53_Pi a X * n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s) *
            (1 + e + o s)‖ ≤ C') ∧
        (∃ C' : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), |Real.log ‖n59_F X a s‖ -
          2 * n50_p347_sigma |n59_th X a| / (X ^ 2 * s) - 1 / 2 * Real.log (1 / s)| ≤ C') ∧
        ¬ ∃ L : ℂ, Tendsto (n59_F X a) (𝓝[>] 0) (𝓝 L) := by
  have hpi := Real.pi_pos
  obtain ⟨C, X₁, hamp⟩ := n59_amp_unif h0 h1 h12
  obtain ⟨mK, -, -, -, X₂, h288⟩ := n56_thm288 h0 h1 h12
  refine ⟨C, max X₁ X₂, fun X hX hXX a ha hθ ↦ ?_⟩
  have ha0 : 0 < a := by linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2]
  obtain ⟨e, he, heq⟩ := hamp X hX (le_of_max_le_left hXX) a ha
  obtain ⟨ρ, -, -, -, -, -, hne, -⟩ :=
    h288 X hX (le_of_max_le_right hXX) a ha (π / 18) (by positivity) (by linarith)
  obtain ⟨⟨o, ho, C', hC'⟩, hlog⟩ := n59_c119_b hX a hθ
  obtain ⟨hl, hnl⟩ := hlog hne
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX.pos
  have hPi : n53_Pi a X ≠ 0 := n53_Pi_ne ha0 ha1 hX0
  set G := I * n33_P (n50_t282_x0 X) * cexp (-(π * I * a)) with hG
  refine ⟨e, he, ⟨fun s ↦ G * o s / n53_Pi a X, ?_, C', ?_⟩, hl, hnl⟩
  · have := (ho.const_mul G).div_const (n53_Pi a X)
    simpa using this
  · filter_upwards [hC'] with s hs
    set S := n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s)
    have e1 : n53_Pi a X * S * (1 + e + G * o s / n53_Pi a X) =
        S * (n53_Pi a X * (1 + e)) + G * S * o s := by
      field_simp
    have e2 : G * S * (n56_cX (π / 18) X a + o s) =
        S * (G * n56_cX (π / 18) X a) + G * S * o s := by ring
    rw [e1, ← heq]
    rw [e2] at hs
    exact hs

end MockTheta.N59
