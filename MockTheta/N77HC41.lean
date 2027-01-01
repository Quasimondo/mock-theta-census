module

public import MockTheta.N75DC42
public import MockTheta.N75JC47
public import MockTheta.N74AT156
public import MockTheta.N74BT169
public import MockTheta.N74BT168
import Mathlib.Tactic

/-!
# v176 Corollary 41, the analytic part

The statement of Corollary 41 at `q = 1` for the four kinds of sign-twist functions:

* `(−, +; (−q)_m, (−q)_n)` and `(−, +; (−q)_m, 1/(−q)_n)` with the 19 forms: the hypotheses of
  Theorems 176, 177 and their limits (`N75.n75_d_cor41_hyp`, `N75.n75_d_cor41_lim`);
* two factors `1/(−q)`: bounded on the radius with the limit `f°(1)` (Theorem 156 at `N = 1`
  with Lemma P155, `N74.n74_a_M39`);
* the functions that grow with `κ(1) = κ_term`: a factor `1/(−q)` with a sign `±1` and a factor
  `(−q)` without a sign for the 19 forms (Theorem 169 of v174, `N74.n74_b_theorem169`), and two
  factors `(−q)` without signs for the form `(2, −1, 2)` (Theorem 168 of v173,
  `N74.n74_b_theorem168`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.N75 MockTheta.K159

/-- **v176 Corollary 41, the analytic part.** At `q = 1`: (a) for the 19 census forms the
hypotheses of Theorems 176 and 177 hold; (b) for all `d`, `e` the functions
`(−, +; (−q)_m, 1/(−q)_n)` tend to `2/3` and the functions `(−, +; (−q)_m, (−q)_n)` satisfy
`f/ψ → 1/(1 + 2e^{−bv_c})` and `t·log|f| → k_c(v_c)`; (c) the functions with two factors
`1/(−q)` (signs `±1`, positive definite form) are bounded on the radius and converge to `f°(1)`
(Lemma P155); (d) for the 19 forms the functions with `1/(−q)_m` (sign `s₁ = ±1`) and `(−q)_n`
satisfy `f/ψ^{(c,e)} → 1/(1 − s₁y_c^b/2)` and `t·log|f| → k_c(v_c) = max H_odd`, so
`κ(1) = κ_term` (Theorem 169); (e) the functions `(2, −1, 2; +, +)` with two factors `(−q)` are
positive and `t·log f → max H_odd` (Theorem 168).

Scope: (a), (b) as in `n75_d_cor41_hyp`, `n75_d_cor41_lim`; (c) as in `n74_a_M39` with `N = 1`,
`ζ = 1` (`f(ρ)`, `ρ → 1−`; "converge" for the census functions is replaced by "the form is
positive definite"); (d) as in `n74_b_theorem169` (`v_c = n74_b_vc c`); (e) as in
`n74_b_theorem168` with `ε₁ = ε₂ = −1`. Not formalised: the census counts (916 = 300 + 228 +
194 + 194, the 166 and 361 functions of the class "neither", the 14 with `1/240`) and which
census function falls under which statement (census data), and the agreement with the measured
exponents.
[formalises: v176 Corollary 41 (the analytic part)] -/
theorem n77_hh_cor41 :
    (n75_d_forms.length = 19 ∧ ∀ a b c : ℤ, (a, b, c) ∈ n75_d_forms →
      1 ≤ a ∧ 0 < a * c - b ^ 2 ∧
      Real.log 2 ^ 2 * (a + c - 2 * b) / (2 * (a * c - b ^ 2)) < π ^ 2 / (2 * a + 1) ∧
      Real.log 2 ^ 2 * c / (2 * (a * c - b ^ 2)) < π ^ 2 / (2 * a + 1)) ∧
    (∀ a b c : ℤ, (a, b, c) ∈ n75_d_forms → ∀ d e : ℝ,
      Tendsto (fun t ↦ n75_d_f177 a b c d e 1 t) (𝓝[>] 0) (𝓝 (2 / 3)) ∧
      ∃ vc : ℝ, 0 < vc ∧ c * vc = Real.log (1 + Real.exp (-vc)) ∧
        Tendsto (fun t ↦ n75_d_f176 a b c d e t / (n75_d_psi c e t : ℂ)) (𝓝[>] 0)
          (𝓝 (1 / (1 + 2 * (Real.exp (-(b * vc)) : ℂ)))) ∧
        Tendsto (fun t ↦ t * Real.log ‖n75_d_f176 a b c d e t‖) (𝓝[>] 0)
          (𝓝 (n75_d_k c vc))) ∧
    (∀ s₁ s₂ : ℂ, (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) → ∀ a b c d e : ℤ,
      Even (a - d) → Even (c - e) → 0 < a → b ^ 2 < a * c →
      (∃ ρ₀ B : ℝ, ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
        ‖∑' p, n74_a_ft (ρ * 1) s₁ s₂ a b c d e p‖ ≤ B) ∧
      Tendsto (fun ρ : ℝ ↦ ∑' p, n74_a_ft (ρ * 1) s₁ s₂ a b c d e p) (𝓝[<] 1)
        (𝓝 (kf_fcirc 1 1 s₁ s₂ a b c d e))) ∧
    (∀ a b c : ℤ, (a, b, c) ∈ n75_d_forms → ∀ d e : ℤ, Even (a - d) → Even (c - e) →
      ∀ s₁ : ℂ, (s₁ = 1 ∨ s₁ = -1) →
      Tendsto (fun t ↦ n74_b_f 1 t s₁ 1 a b c d e 1 (-1) / (n74_b_psi c e t : ℂ)) (𝓝[>] 0)
        (𝓝 (1 / (1 - s₁ * ((Real.exp (-n74_b_vc c) ^ (b : ℤ) / 2 : ℝ) : ℂ)))) ∧
      Tendsto (fun t ↦ t * Real.log ‖n74_b_f 1 t s₁ 1 a b c d e 1 (-1)‖) (𝓝[>] 0)
        (𝓝 (n74_b_kc c (n74_b_vc c))) ∧
      n74_b_Hmax 1 a b c 1 (-1) = n74_b_kc c (n74_b_vc c)) ∧
    (∀ d e : ℤ,
      (∀ t : ℝ, 0 < t → t ≤ 1 → n74_b_f 1 t 1 1 2 (-1) 2 d e (-1) (-1) =
        (‖n74_b_f 1 t 1 1 2 (-1) 2 d e (-1) (-1)‖ : ℂ) ∧
        0 < ‖n74_b_f 1 t 1 1 2 (-1) 2 d e (-1) (-1)‖) ∧
      Tendsto (fun t ↦ t * Real.log ‖n74_b_f 1 t 1 1 2 (-1) 2 d e (-1) (-1)‖) (𝓝[>] 0)
        (𝓝 (n74_b_Hmax 1 2 (-1) 2 (-1) (-1)))) := by
  refine ⟨n75_d_cor41_hyp, n75_d_cor41_lim, fun s₁ s₂ hs₁ hs₂ a b c d e had hce ha hdisc ↦
    n74_a_M39 (by decide) IsPrimitiveRoot.one hs₁ hs₂ had hce ha hdisc, ?_, fun d e ↦ ?_⟩
  · intro a b c h d e had hce s₁ hs₁
    obtain ⟨ha, hc, hb, hh⟩ := n75_j_cor47.1 a b c h
    obtain ⟨⟨-, -, -, -, hmax⟩, -, hlim, hlog⟩ := n74_b_theorem169 hs₁ ha hc hb had hce hh
    exact ⟨hlim, hlog, hmax⟩
  · obtain ⟨hpos, -, hlog⟩ := n74_b_theorem168 d e (a := 2) (b := -1) (c := 2) (by norm_num)
      (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl)
    exact ⟨hpos, hlog⟩

end MockTheta.N77
