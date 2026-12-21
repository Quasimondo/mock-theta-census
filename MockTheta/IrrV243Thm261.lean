module

public import MockTheta.IrrV243Kappa
public import MockTheta.IrrMockThm256N
public import MockTheta.IrrMockThm255
public import MockTheta.IrrEuler
public import MockTheta.IrrSigma
import Mathlib.Tactic

/-!
# v243 Theorem 261 (a)–(d): the bounds at `q = ±1/b` and the optimality of `κ*`

Each part pairs the irrationality bound for every integer `b` with `|b| ≥ 2` (v239 Theorems 253,
252, v240 Theorem 255, and Theorem 256 with its negative-base form `theorem256_abs`) with the
`κ`-optimisation of `IrrV243Kappa.lean`: the bound is the unique minimum over `κ` of
`μ(κ) = E(κ)/β(κ)`. Part (e), the new construction at the irrational `κ*`, is not covered here.
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace MockTheta.V243

open MockTheta.V239

/-- A statement about `f(1/b)` and `f(−1/b)` for all `b ≥ 2` holds at `1/b` for all `|b| ≥ 2`. -/
lemma t261_abs {P : ℝ → Prop} (h : ∀ b : ℤ, 2 ≤ b → P (b : ℝ)⁻¹ ∧ P (-(b : ℝ)⁻¹)) {b : ℤ}
    (hb : 2 ≤ |b|) : P (b : ℝ)⁻¹ := by
  rcases le_or_gt 0 b with h0 | h0
  · exact (h b (by rwa [abs_of_nonneg h0] at hb)).1
  · have := (h (-b) (by rwa [abs_of_neg h0] at hb)).2
    rwa [Int.cast_neg, inv_neg, neg_neg] at this

/-- **v243 Theorem 261 (a)**: Euler's product `(1/b; 1/b)_∞`, `μ ≤ 41π²/(21π² − 30)` for every
`|b| ≥ 2`, and `κ* = 3/2` is the unique minimum. [formalises: v243 Theorem 261 (a)] -/
theorem theorem261a :
    (∀ b : ℤ, 2 ≤ |b| → ∃ ξE : ℝ,
      Tendsto (fun N ↦ ∏ n ∈ range N, (1 - ((b : ℝ)⁻¹) ^ (n + 1))) atTop (𝓝 ξE) ∧
      Irrational ξE ∧ IrrExpLe ξE (41 * π ^ 2 / (21 * π ^ 2 - 30))) ∧
    (0 < kap243_betaA (3 / 2) ∧ kap243_muA (3 / 2) = 41 * π ^ 2 / (21 * π ^ 2 - 30) ∧
      ∀ κ, 0 < κ → κ ≠ 3 / 2 → 0 < kap243_betaA κ → kap243_muA (3 / 2) < kap243_muA κ) :=
  ⟨theorem253, kap243_thm261a⟩

/-- **v243 Theorem 261 (b)**: Cohen's `σ*(1/b)`, `μ ≤ 1025π²/(525π² − 1622)` for every
`|b| ≥ 2`, and `κ* = 3/2` is the unique minimum. [formalises: v243 Theorem 261 (b)] -/
theorem theorem261b :
    (∀ b : ℤ, 2 ≤ |b| → Irrational (sigmaStar (b : ℝ)⁻¹) ∧
      IrrExpLe (sigmaStar (b : ℝ)⁻¹) (1025 * π ^ 2 / (525 * π ^ 2 - 1622))) ∧
    (0 < kap243_betaB (3 / 2) ∧ kap243_muB (3 / 2) = 1025 * π ^ 2 / (525 * π ^ 2 - 1622) ∧
      ∀ κ, 0 < κ → κ ≠ 3 / 2 → 0 < kap243_betaB κ → kap243_muB (3 / 2) < kap243_muB κ) :=
  ⟨theorem252, kap243_thm261b⟩

/-- **v243 Theorem 261 (c)**: `ψ(1/b)`, `φ(1/b)`, `ν(1/b)` have `μ ≤ 3` for every `|b| ≥ 2`, and
`κ* = 1` is the unique minimum. [formalises: v243 Theorem 261 (c)] -/
theorem theorem261c :
    (∀ b : ℤ, 2 ≤ |b| →
      (Irrational (psi3 (b : ℝ)⁻¹) ∧ IrrExpLe (psi3 (b : ℝ)⁻¹) 3) ∧
      (Irrational (phi3 (b : ℝ)⁻¹) ∧ IrrExpLe (phi3 (b : ℝ)⁻¹) 3) ∧
      (Irrational (nu3 (b : ℝ)⁻¹) ∧ IrrExpLe (nu3 (b : ℝ)⁻¹) 3)) ∧
    (0 < kap243_betaC 1 ∧ kap243_muC 1 = 3 ∧
      ∀ κ, 0 < κ → κ ≠ 1 → 0 < kap243_betaC κ → kap243_muC 1 < kap243_muC κ) := by
  refine ⟨fun b hb ↦ ⟨?_, ?_, ?_⟩, kap243_thm261c⟩
  · exact t261_abs (P := fun ξ ↦ Irrational (psi3 ξ) ∧ IrrExpLe (psi3 ξ) 3)
      (fun b hb ↦ ⟨(theorem255 hb).1, (theorem255 hb).2.1⟩) hb
  · exact t261_abs (P := fun ξ ↦ Irrational (phi3 ξ) ∧ IrrExpLe (phi3 ξ) 3)
      (fun b hb ↦ ⟨(theorem255 hb).2.2.1, (theorem255 hb).2.2.2.1⟩) hb
  · exact t261_abs (P := fun ξ ↦ Irrational (nu3 ξ) ∧ IrrExpLe (nu3 ξ) 3)
      (fun b hb ↦ ⟨(theorem255 hb).2.2.2.2.1, (theorem255 hb).2.2.2.2.2⟩) hb

/-- **v243 Theorem 261 (d)**: `Ψ₃(1/b)` has `μ ≤ 7/3` for every `|b| ≥ 2`, and `κ* = 1` is the
unique minimum even with the full double divisibility. [formalises: v243 Theorem 261 (d)] -/
theorem theorem261d :
    (∀ b : ℤ, 2 ≤ |b| → Irrational (Psi3 (b : ℝ)⁻¹) ∧ IrrExpLe (Psi3 (b : ℝ)⁻¹) (7 / 3)) ∧
    (0 < kap243_betaD 1 ∧ kap243_muD 1 = 7 / 3 ∧
      ∀ κ, 0 < κ → κ ≠ 1 → 0 < kap243_betaD κ → kap243_muD 1 < kap243_muD κ) :=
  ⟨fun _ hb ↦ theorem256_abs hb, kap243_thm261d⟩

end MockTheta.V243
