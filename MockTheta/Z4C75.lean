module

public import MockTheta.Corollary75X
public import MockTheta.Corollary75Soft
import Mathlib.Tactic

/-!
# v213 Corollary 75, whole

The parts (a), (b) for every theorem the corollary names, and (c), proved in
`MockTheta/Corollary75.lean`, `Corollary75Soft.lean`, `Corollary75X.lean`, combined.
-/

@[expose] public section

open Complex Real

noncomputable section

namespace MockTheta.Z4

open MockTheta.V210 MockTheta.V213

/-- **Corollary 75** (v213). (a) `a_j = α_j`, `b_j = β_j` for every `j` (so Lemma P193 (ii) of
v190 holds for every `j`); (b) Theorems 197, 198 of v190, Theorem 221 and Corollary 73 of v210,
Theorems 222, 223 of v211 and Theorems 224, 225 of v212 with the series `M` and `W` of the note
(coefficients `α_j`, `β_j`), including the "in particular" for Theorem 225
(`|OE(n) − M_{J(n)}(n) − (−1)ⁿW_{⌊√n/4⌋}(n)| ≤ C·e^{0.994√n}`); (c) Corollary 50 of v190 with
`α_j`, `β_j`: the formal expansions of v45 at `q = ±1` are asymptotic to every order.

Scope: the conjunction of `V213.corollary75_a`, `corollary75_b`, `corollary75_b_soft`,
`corollary75_b_explicit` and `corollary75_c`, with their scopes: `α_j`, `β_j` in the form of
v213's notation paragraph (`alphaN`, `betaN`, recipe (S)); Theorems 222, 223 in their soft form
(as in v211); Theorem 225's cut-off `⌊0.5162√n⌋` as `J(n) = ⌊0.26/t_n⌋` (`Jn`).
[formalises: v213 Corollary 75] -/
theorem corollary75_whole :
    (V190.aP = alphaN ∧ V190.bP = betaN) ∧
    ((∀ J : ℕ, ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
        ‖(V189.OE n : ℂ) - Mstar Vcl n - (-1) ^ n * (WJ betaN J n : ℂ)‖ ≤
          C * (n : ℝ) ^ (-(3 / 4) - J / 2 : ℝ) * Real.exp (√(Vcl * n))) ∧
      (∀ J : ℕ, ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
        ‖Mstar Vcl n - MJnote J n‖ ≤
          C * (n : ℝ) ^ (-(3 / 4) - J / 2 : ℝ) * Real.exp (π * √((n : ℝ) / 5))) ∧
      (∀ V : ℝ, 0 < V → ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
        ‖Mstar V n - MJnote (Jn V n) n‖ ≤
          C * (n : ℝ) ^ (3 / 2 : ℝ) * Real.exp ((√V / 2 + A0 / √V) * √(n : ℝ))) ∧
      (∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
        ‖(V189.OE n : ℂ) - MJnote (Jn Vcl n) n - (-1) ^ n * Wstar Vcl n‖ ≤
          C * Real.exp (0.994 * √(n : ℝ))) ∧
      (∀ J : ℕ, 1 ≤ J → ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
        ‖(V189.OE n : ℂ) - MJnote (Jn Vcl n) n - (-1) ^ n * (WJ betaN J n : ℂ)‖ ≤
          C * (n : ℝ) ^ (-(3 / 4) - J / 2 : ℝ) * Real.exp (√(Vcl * n))) ∧
      (∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
        ‖(V189.OE n : ℂ) - MJnote (Jn Vcl n) n - (-1) ^ n * (W0 n : ℂ)‖ ≤
          C * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (√(Vcl * n)))) ∧
    ((∃ κs : ℝ, 0 < κs ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κs →
        ∃ c₂ : ℝ, c₂ < √Vcl ∧ ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
          ‖Wstar Vcl n - (WJ betaN (V211.Jpn κ n) n : ℂ)‖ ≤ C * Real.exp (c₂ * √(n : ℝ))) ∧
      (∃ κs : ℝ, 0 < κs ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κs →
        ∃ c : ℝ, c < √Vcl ∧ ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
          ‖(V189.OE n : ℂ) - MJnote (Jn Vcl n) n -
              (-1) ^ n * (WJ betaN (V211.Jpn κ n) n : ℂ)‖ ≤ C * Real.exp (c * √(n : ℝ)))) ∧
    ((∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
        ‖Wstar Vcl n - (WJ betaN ⌊√(n : ℝ) / 4⌋₊ n : ℂ)‖ ≤
          C * (n : ℝ) ^ 3 * Real.exp (0.9 * √Vcl * √(n : ℝ))) ∧
      (∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
        ‖(V189.OE n : ℂ) - MJnote (Jn Vcl n) n -
            (-1) ^ n * (WJ betaN ⌊√(n : ℝ) / 4⌋₊ n : ℂ)‖ ≤ C * Real.exp (0.994 * √(n : ℝ)))) ∧
    (∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 20 →
      (∃ ε : ℝ, |ε| ≤ C * t ^ J ∧
        HasSum (fun n : ℕ ↦ (-1) ^ n * (V189.OE n : ℝ) * Real.exp (-(n * t)))
          (√(2 / √3) * ((1 + I) * cexp (I * Vcl / (2 * t)) *
            ∑ j ∈ Finset.range J, betaN j * (t : ℂ) ^ j).re + ε)) ∧
      (∃ ε : ℂ, ‖ε‖ ≤ C * t ^ J ∧
        HasSum (fun n : ℕ ↦ (V189.OE n : ℂ) * cexp (-(n * t)))
          (((√(2 / √5) : ℝ) : ℂ) * cexp (π ^ 2 / (20 * t)) *
            (∑ j ∈ Finset.range J, alphaN j * (t : ℂ) ^ j + ε)))) :=
  ⟨corollary75_a, corollary75_b, corollary75_b_soft, corollary75_b_explicit, corollary75_c⟩

end MockTheta.Z4
