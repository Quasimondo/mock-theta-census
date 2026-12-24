module

public import MockTheta.N74FC123
public import MockTheta.N74FC122
public import MockTheta.N74DM23
import Mathlib.Tactic

/-!
# v120 Corollary 13 and v116 Observation M23 (a), unconditionally

`MockTheta.N74.n74_d_cor13` and `MockTheta.N74.n74_d_M23a` with their hypotheses, Theorems 122 and
123, discharged by `n74_f_thm122` and `n74_f_thm123`.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V118C MockTheta.V189

/-- **v120 Corollary 13.** Let `0 < ε₁ ≤ arg x ≤ arctan ½`, `x → 0`, `c` real and `n` an
integer. Then (i) `W(−i·Q^c) = κ·e^{iπc/3}·exp(−i·Cl₂/t)·(1 + O(|t|))`; (ii) `W(i·Q^c) =
κ·e^{−iπc/3}·exp(i·Cl₂/t)·(1 + O(|t|)) + i·κ·e^{7πic/3}·Q̃^{1/2}·exp(−i·Cl₂/t)·(1 + O(|t|))`;
(iii) at `p = −e^{−t/2}`, `ω₀(±p^{n+1}) = ½(1 ∓ si)·κ·e^{iπ(n+1)/6}·exp(−i·Cl₂/t)·(1 + O(|t|))`
with `s = (−1)^{n+1}`, and each of `ω₀(p^{n+1})`, `ω₀(−p^{n+1})` lacks modular growth at
`p = −1`. The errors are uniform for `ε₁ ≤ arg x ≤ arctan ½`.

Scope: `MockTheta.N74.n74_d_cor13` with its hypotheses discharged by `n74_f_thm122` and
`n74_f_thm123`; conventions as there (`A_c = cA x c`, `B_c = cB x c`, `Q̃^{1/2} = crt x ^ 2`,
`ω₀ = cω p`, `p = −e^{πix}`; (ii) with one error term `O(|t|)·(|first term| + |second term|)`).
Not formalised: the conclusion of (iii) about the classes of functions (Lemma of v28).
[formalises: v120 Corollary 13 (i, ii and the growth statement of iii)] -/
theorem n74_f_cor13 :
    (∀ (c : ℝ) {ε₁ : ℝ}, 0 < ε₁ → ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖cB x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
        C * ‖n74_d_t x‖ * ‖n74_d_fC x‖ ∧
      ‖cA x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x -
          I * n74_d_κ * cexp (7 * π * I * c / 3) * (crt x ^ 2 * n74_d_fC x)‖ ≤
        C * ‖n74_d_t x‖ * (‖n74_d_eC x‖ + ‖crt x ^ 2 * n74_d_fC x‖)) ∧
    (∀ (n : ℤ) {ε₁ : ℝ}, 0 < ε₁ → ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖cω (n74_d_p x) (n74_d_p x ^ (n + 1)) - (1 - (-1) ^ (n + 1) * I) / 2 * n74_d_κ *
          cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤ C * ‖n74_d_t x‖ * ‖n74_d_fC x‖ ∧
      ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1))) - (1 + (-1) ^ (n + 1) * I) / 2 * n74_d_κ *
          cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤ C * ‖n74_d_t x‖ * ‖n74_d_fC x‖) ∧
    (∀ n : ℤ, ¬ n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 1))) ∧
      ¬ n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 1))))) :=
  n74_d_cor13 n74_f_thm122 n74_f_thm123

/-- **v116 Observation M23 (a) on the rays `1.107 ≤ α < π/2`.** For real `c` and `x → 0` with
`0 < arg x ≤ arctan ½` (`α = π/2 − arg x ∈ [1.107, π/2)`): the block with `σ = −1` satisfies
`W(−i·Q^c) = κ·e^{iπc/3}·exp(−i·Cl₂/T)·(1 + O(|t|))`, and the decaying block (`σ = +1`)
satisfies `W(i·Q^c) = κ·e^{−iπc/3}·exp(i·Cl₂/T)·(1 + O(|t|))` on the rays with
`tan(arg x) > Cl₂/π²`.

Scope: `MockTheta.N74.n74_d_M23a` with its hypotheses discharged by `n74_f_thm122` and
`n74_f_thm123`; conventions as there (`T = t = −2πix`, only `α > 0`, errors uniform on
`ε₁ ≤ arg x ≤ arctan ½` resp. `ε₂ ≤ arg x ≤ arctan ½` with `Cl₂·cos ε₂ < π²·sin ε₂`). The
numerical table of (a) is not formalised.
[formalises: v116 Observation M23 (a on the rays 1.107 ≤ α < π/2)] -/
theorem n74_f_M23a (c : ℝ) :
    (∀ {ε₁ : ℝ}, 0 < ε₁ → ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖cB x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
        C * ‖n74_d_t x‖ * ‖n74_d_fC x‖) ∧
    (∀ {ε₂ : ℝ}, 0 < ε₂ → Cl2 (π / 3) * Real.cos ε₂ < π ^ 2 * Real.sin ε₂ →
      ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₂ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖cA x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ ≤
        C * ‖n74_d_t x‖ * ‖n74_d_eC x‖) :=
  n74_d_M23a n74_f_thm122 n74_f_thm123 c

end MockTheta.N74
