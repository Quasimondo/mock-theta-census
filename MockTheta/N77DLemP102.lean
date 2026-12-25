module

public import MockTheta.N74KP102
public import MockTheta.N74DP102iv
public import MockTheta.N77DP102
public import MockTheta.N77DP102iii
import Mathlib.Tactic

/-!
# v121 Lemma P102, all four parts

(i) is `n74_k_P102_i`, (ii) is `n77_P102_ii`, (iii) is `n77_P102_iii`, (iv) is
`n74_d_lemmaP102_iv`.
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.V118C MockTheta.N74

/-- **v121 Lemma P102.** (i) products against integrals on every ray, with `g₁(∞)`, `g₂(∞)`;
(ii) the bounds for `N_c`, `M_c` at real `c ∈ [−0.2/|t|, 0]` and for `A_c`, `B_c`, `a_{−r−1}`;
(iii) the bounds for `G(±1)`, `G′(±1)` on the radius; (iv) the determinant identity and the
expressions of `A_c`, `B_c` by `M_c`, `N_c`.

Scope: the scope paragraphs of `n74_k_P102_i` (explicit `ρ₀ = e^{−1}`, every `z = t̂`),
`n77_P102_ii` (the contour estimates proved), `n77_P102_iii` (`|ε| ≤ 1`, `ρ ≤ 1`) and
`n74_d_lemmaP102_iv` (every `Im x > 0`, `c` real).
[formalises: v121 Lemma P102] -/
theorem n77_lemP102 :
    (∀ z : ℂ, ‖z‖ = 1 → 0 < z.re →
      (∀ h : ℝ, 0 < h → h ≤ Real.exp (-1) → ∀ σ ∈ ({1 / 2, 1, 3 / 2} : Set ℝ),
        (∀ m : ℕ,
          |Real.log ‖∏ j ∈ range m, (1 - n74_k_E z ((j + σ) * h))‖ + n74_k_g1 z (m * h) / h| ≤
            n74_k_C z * Real.log (1 / h) ∧
          |Real.log ‖∏ j ∈ range m, (1 + n74_k_E z ((j + σ) * h))‖ + n74_k_g2 z (m * h) / h| ≤
            n74_k_C z * Real.log (1 / h)) ∧
        |Real.log ‖∏' j : ℕ, (1 - n74_k_E z ((j + σ) * h))‖ + π ^ 2 / 6 * z.re / h| ≤
            n74_k_C z * Real.log (1 / h) ∧
        |Real.log ‖∏' j : ℕ, (1 + n74_k_E z ((j + σ) * h))‖ + -(π ^ 2 / 12) * z.re / h| ≤
            n74_k_C z * Real.log (1 / h)) ∧
      Tendsto (n74_k_g1 z) atTop (𝓝 (π ^ 2 / 6 * z.re)) ∧
      Tendsto (n74_k_g2 z) atTop (𝓝 (-(π ^ 2 / 12) * z.re)) ∧
      ∀ b : ℝ, 0 ≤ b → n74_k_g1 z b ≤ π ^ 2 / (6 * z.re) ∧ n74_k_g2 z b ≤ π ^ 2 / (6 * z.re)) ∧
    ((∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x →
        arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ ρ₀ → ∀ c : ℝ, c ≤ 0 → -c * ‖n74_d_t x‖ ≤ 0.2 →
        ‖n74_d_N x c‖ ≤ C * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖) ∧
        ‖cM x c‖ ≤ C / √‖n74_d_t x‖ *
          Real.exp ((-Cl2 (π / 3) + 0.0371) * Real.cos (arg x) / ‖n74_d_t x‖)) ∧
      (∀ ε₁ : ℝ, 0 < ε₁ → ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
        arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ ρ₀ →
        (∀ c : ℝ, c ≤ 0 → -c * ‖n74_d_t x‖ ≤ 0.2 →
          ‖cA x c‖ + ‖cB x c‖ ≤ C * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖)) ∧
        ∀ r : ℕ, (r : ℝ) * ‖n74_d_t x‖ ≤ 0.4 →
          ‖n74_d_a (n74_d_p x) (-(r : ℤ) - 1)‖ ≤
            C * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖))) ∧
    (∃ C : ℝ, ∀ ε : ℂ, ‖ε‖ ≤ 1 → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ‖n74_d_G ε (-(Real.exp (-(ρ / 2)) : ℂ))‖ ≤ C * ρ⁻¹ * Real.exp (π ^ 2 / (6 * ρ)) ∧
      ‖n74_d_Gp ε (-(Real.exp (-(ρ / 2)) : ℂ))‖ ≤
        C * (ρ ^ 2)⁻¹ * Real.exp (11 * π ^ 2 / (60 * ρ))) ∧
    (∀ x : ℂ, 0 < x.im → ∀ c : ℝ,
      (∀ Y : ℂ, cE (crt x) Y * cE (crt x) (crt x ^ 2 * Y) -
        cO (crt x) Y * cO (crt x) (crt x ^ 2 * Y) = 1) ∧
      cA x c = cE (crt x) (crt x ^ 2 * cYt x c) * cM x c - cO (crt x) (cYt x c) * n74_d_N x c ∧
      cB x c = cE (crt x) (cYt x c) * n74_d_N x c -
        cO (crt x) (crt x ^ 2 * cYt x c) * cM x c) :=
  ⟨fun _ hz1 hz ↦ n74_k_P102_i hz1 hz, n77_P102_ii, n77_P102_iii,
    fun _ hx c ↦ n74_d_lemmaP102_iv hx c⟩

end MockTheta.N77
