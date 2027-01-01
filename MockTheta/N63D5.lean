module

public import MockTheta.N63CT279
public import MockTheta.N63CT279One
public import MockTheta.N63GCor2
import Mathlib.Tactic

/-!
# v252 Theorem 279 as a whole

`n63_d_t279` (tagged): the conjunction of `n63_c_t279_one` (part (1)), `n63_c_t279_two`
(part (2)) and `n63_g_thm279_three` (part (3), for every `0 < a < 1`).
-/

@[expose] public section

open Complex Filter Topology Set Finset
open scoped Real QTheory

noncomputable section

namespace MockTheta.N63

open MockTheta.N47

/-- Scope: the conjunction of `n63_c_t279_one`, `n63_c_t279_two` and `n63_g_thm279_three`, with
their scopes: (1) at `X = 2M`, (2) for every natural `X ≥ 1` (both parities) with the `Θ` stated
as an upper bound for all `X` and a lower bound at some even `X`, (3) with the limit along
`X = 2M` and continuity on `(0, 1)` plus the one-sided end limits; the numerical remarks of (3)
(maximum `1.6327` at `a ≈ 0.441`, `|K(½)| = 1.5837`) are not formalised here; they are
certified in `N68.n68_k_thm279_three`, and the whole theorem is `N68.n68_k_t279`.
[formalises: v252 Theorem 279 (without the numerical remarks of 3)] -/
theorem n63_d_t279 :
    (∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ M : ℕ, 0 < M → ∀ a : ℝ, 0 < a → a < 1 →
      ‖(∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
          (-n47_q0 (2 * M); n47_q0 (2 * M))_n) / N53.n53_Pi a (2 * M : ℕ) - 1‖ ≤
        C / (2 * M : ℕ) + N53.n53_TJ a (2 * M : ℕ) + C' * N53.n53_Tdec a (2 * M : ℕ) ∧
      (a ≤ 0.15 →
        ‖(∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
          (-n47_q0 (2 * M); n47_q0 (2 * M))_n) / N53.n53_Pi a (2 * M : ℕ) - 1‖ ≤
        C / (2 * M : ℕ) + N53.n53_TJ a (2 * M : ℕ))) ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧
      (∀ X : ℕ, 0 < X → ∀ a : ℝ, 0 < a → a < 1 → ∃ ρ₂c : ℂ,
        n63_c_E0 a X = n63_c_L0 a X * (1 + ρ₂c) ∧ ‖ρ₂c‖ ≤ C₀ / X ∧
        |‖n63_c_E0 a X‖ / (‖N53.n53_Pi a X‖ * N53.n53_Tdec a X) - 1| ≤ C₀ / X) ∧
      (∀ X : ℕ, 0 < X → ∀ a : ℝ, 0.15 ≤ a → a < 1 →
        ‖n63_c_R1 a X - N53.n53_Pi a X‖ ≤ C₀ / X * ‖N53.n53_Pi a X‖) ∧
      (∀ a₀ : ℝ, 0 < a₀ → ∃ C : ℝ, ∀ X : ℕ, 0 < X → ∀ a : ℝ, a₀ ≤ a → a < 1 →
        ‖n63_c_R1 a X - N53.n53_Pi a X‖ ≤ C / X * ‖N53.n53_Pi a X‖) ∧
      (∀ X : ℕ, 0 < X → ∀ a : ℝ, 0 < a → a ≤ 0.15 →
        ‖n63_c_R1 a X - N53.n53_Pi a X‖ ≤
          (C₀ / X + (1 + C₀ / X) * N53.n53_Tdec a X) * ‖N53.n53_Pi a X‖) ∧
      (∃ c C : ℝ, 0 < c ∧
        (∀ X : ℕ, 0 < X → ∀ a : ℝ, 0 < a → a < 1 →
          ‖n63_c_R1 a X - N53.n53_Pi a X‖ ≤ C / (X * N53.n53_Vol a) * ‖N53.n53_Pi a X‖) ∧
        ∃ a₁ : ℝ, 0 < a₁ ∧ ∀ a : ℝ, 0 < a → a < a₁ → ∃ X : ℕ, Even X ∧ 2 ≤ X ∧
          c / (X * N53.n53_Vol a) * ‖N53.n53_Pi a X‖ ≤ ‖n63_c_R1 a X - N53.n53_Pi a X‖) ∧
      Tendsto (fun a ↦ 1 / N53.n53_Vol a) (𝓝[>] 0) atTop) ∧
    (∀ a : ℝ, 0 < a → a < 1 →
      Tendsto (fun M : ℕ ↦ ((2 * M : ℕ) : ℂ) * (N51.n51_F a M / N53.n53_Pi a (2 * M : ℕ) - 1))
        atTop (𝓝 (n63_d_K a)) ∧
      n63_d_K a = -(π * I * (N46.n46_W a + 1) * (20 * N46.n46_W a ^ 2 + 9 * N46.n46_W a + 2)) /
        (6 * (2 * N46.n46_W a + 1) ^ 3) ∧
      ContinuousOn n63_d_K (Ioo 0 1) ∧
      Tendsto n63_d_K (𝓝[>] 0) (𝓝 (-(11 * π * I / 30))) ∧
      Tendsto n63_d_K (𝓝[<] 1) (𝓝 (-(11 * π * I / 30))) ∧ ‖n63_d_K a‖ ≤ 1.633) :=
  ⟨n63_c_t279_one, n63_c_t279_two, fun _ h0 h1 ↦ n63_g_thm279_three h0 h1⟩

end MockTheta.N63
